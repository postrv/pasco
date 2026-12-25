//! Each command gets a fresh process. Only the source and logbook survive.
use pasco::digest::{Digest, sha256};
use pasco::evolution::{Action, COMPACT_RECORD_BYTES};
use std::fs;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Output, Stdio};

const PASCO: &str = env!("CARGO_BIN_EXE_pasco");
const FARM: &str = include_str!("../examples/farm.pasco");
const WIDE: &str = "52 61 48 55 63 50 57 60 49 54 58 51 56 62 53 59";

struct Farm {
    dir: PathBuf,
    source: PathBuf,
    book: PathBuf,
}

impl Farm {
    fn new(name: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("pasco-logbook-{}-{name}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let source = dir.join("farm.pasco");
        fs::write(&source, FARM).unwrap();
        Self {
            source,
            book: dir.join("farm.logbook"),
            dir,
        }
    }

    fn command(&self, action: &str) -> Command {
        let mut command = Command::new(PASCO);
        command
            .arg(action)
            .arg(&self.source)
            .arg("--logbook")
            .arg(&self.book);
        command
    }

    fn evolve_once(&self) -> String {
        success(
            self.command("evolve")
                .args(["--attempts", "1", "--proposer", "builtin"])
                .output()
                .unwrap(),
        )
    }

    fn bytes(&self) -> Vec<u8> {
        fs::read(&self.book).unwrap()
    }

    fn attempt(&self, action: &str) -> Output {
        if action == "run" {
            return self.batch(action, WIDE);
        }
        self.command(action).output().unwrap()
    }

    fn batch(&self, action: &str, weights: &str) -> Output {
        let mut cmd = self.command(action);
        cmd.args(["--batch", "-"]);
        if action == "evolve" {
            cmd.args(["--proposer", "builtin"]);
        }
        let mut child = cmd
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let written = child.stdin.take().unwrap().write_all(weights.as_bytes());
        let out = child.wait_with_output().unwrap();
        if out.status.success() {
            written.unwrap();
        }
        out
    }
}

impl Drop for Farm {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

fn success(out: Output) -> String {
    assert!(out.status.success(), "{out:?}");
    String::from_utf8(out.stdout).unwrap()
}

// Inspect the embedded compact records independently of the replay code.
fn history(farm: &Farm, text: &str, revision: usize, work: usize, depth: usize) -> Vec<Digest> {
    let bytes = farm.bytes();
    let (body, checksum) = bytes.split_last_chunk::<32>().unwrap();
    assert_eq!(sha256(body).as_bytes(), checksum);
    assert_eq!(&body[..4], b"PLB1");
    let mut events = &body[36..]; // magic and compiled source digest
    let (count, tail) = events.split_first_chunk().unwrap();
    assert_eq!(usize::from(u16::from_le_bytes(*count)), revision);
    events = tail;
    let mut hashes = Vec::new();
    let mut previous = Digest::ZERO;
    for _ in 0..revision {
        let (record, tail) = events.split_first_chunk::<COMPACT_RECORD_BYTES>().unwrap();
        let (len, tail) = tail.split_first_chunk().unwrap();
        let (frame, tail) = tail.split_at(u32::from_le_bytes(*len) as usize);
        assert_eq!(&record[..4], b"NLR3");
        assert_eq!(&record[70..102], previous.as_bytes());
        if record[4] == Action::Rollback as u8 {
            assert!(frame.is_empty());
        } else {
            assert!(frame.starts_with(b"PGR1"));
        }
        previous = sha256(record);
        hashes.push(previous);
        events = tail;
    }
    assert!(events.is_empty());
    assert!(
        text.contains(&format!("Verified {revision} records")),
        "{text}"
    );
    let prefix = format!("revision {revision}  work {work}  depth {depth}");
    assert!(
        text.lines()
            .any(|s| s.starts_with(&prefix) && s.contains(&previous.to_string())),
        "{text}"
    );
    hashes
}

#[test]
fn resume_verify_run_rollback_and_reoptimize_preserve_every_revision() {
    let farm = Farm::new("resume");
    let initial = history(&farm, &farm.evolve_once(), 2, 46, 16);
    let resumed = success(
        farm.command("evolve")
            .args(["--proposer", PASCO, "proposer"])
            .output()
            .unwrap(),
    );
    assert!(
        resumed.starts_with("revision 2  work 46  depth 16"),
        "{resumed}"
    );
    assert!(resumed.contains(&initial[1].to_string()));
    let evolved = history(&farm, &resumed, 3, 38, 5);
    assert!(evolved.starts_with(&initial));

    let saved = farm.bytes();
    let verified = success(farm.command("verify").output().unwrap());
    assert_eq!(history(&farm, &verified, 3, 38, 5), evolved);
    let fast = success(farm.batch("run", WIDE));
    assert!(fast.contains("fuel used 38  depth 5"), "{fast}");
    assert!(fast.contains("Difference = 15 kg"));
    assert!(fast.contains("yard  SpreadFlag(10) = true"));
    assert_eq!(farm.bytes(), saved);

    let rollback = success(farm.command("rollback").output().unwrap());
    let restored = history(&farm, &rollback, 4, 46, 17);
    assert!(restored.starts_with(&evolved));
    let baseline = success(farm.batch("run", WIDE));
    assert!(baseline.contains("fuel used 46  depth 17"), "{baseline}");
    assert_eq!(
        fast.lines()
            .filter(|s| s.contains(" = "))
            .collect::<Vec<_>>(),
        baseline
            .lines()
            .filter(|s| s.contains(" = "))
            .collect::<Vec<_>>()
    );

    let saved = farm.bytes();
    assert!(!farm.command("rollback").output().unwrap().status.success());
    assert_eq!(farm.bytes(), saved);
    let again = history(&farm, &farm.evolve_once(), 5, 46, 16);
    assert!(again.starts_with(&restored));
}

#[test]
fn private_readings_and_release_results_do_not_enter_the_logbook() {
    let wide = Farm::new("wide");
    let narrow = Farm::new("narrow");
    let first = success(wide.batch("evolve", WIDE));
    let second = success(narrow.batch("evolve", &"55 ".repeat(16)));
    assert!(first.contains("SpreadFlag(10) = true"));
    assert!(second.contains("SpreadFlag(10) = false"));
    assert_eq!(wide.bytes(), narrow.bytes());
    assert!(success(wide.batch("run", &"55 ".repeat(16))).contains("SpreadFlag(10) = false"));
}

#[test]
fn only_evolve_can_create_a_book_and_it_requires_the_same_compiled_source() {
    let farm = Farm::new("source");
    for action in ["verify", "rollback", "run"] {
        assert!(!farm.attempt(action).status.success());
        assert!(!farm.book.exists());
    }
    let first = history(&farm, &farm.evolve_once(), 2, 46, 16);
    let saved = farm.bytes();
    let formatted = format!(
        "// same plan\n{}",
        FARM.replace("gap = Diff(root)", "gap=Diff( root );")
    );
    fs::write(&farm.source, formatted).unwrap();
    let checked = success(farm.command("verify").output().unwrap());
    assert_eq!(history(&farm, &checked, 2, 46, 16), first);

    for source in [
        FARM.replace("YardWeighIn", "AnotherService"),
        FARM.replace("10..20", "10..21"),
        FARM.replace("2000", "1999"),
        FARM.replace("fuel <= 46", "fuel <= 45"),
    ] {
        fs::write(&farm.source, source).unwrap();
        for action in ["verify", "rollback", "run", "evolve"] {
            let out = farm.attempt(action);
            assert!(!out.status.success(), "{out:?}");
            assert_eq!(farm.bytes(), saved);
        }
    }
}

#[test]
fn malformed_archives_are_never_accepted_or_overwritten() {
    let farm = Farm::new("corrupt");
    farm.evolve_once();
    let saved = farm.bytes();
    let mut corruptions = vec![
        vec![],
        saved[..saved.len() - 1].to_vec(),
        [&saved[..], &[0]].concat(),
    ];
    // Give the inconsistent record, anchor and upgrade valid outer checksums.
    // Each must still fail when the host reconstructs the accepted history.
    for start in [
        saved.windows(4).rposition(|m| m == b"NLR3").unwrap(),
        saved.windows(4).position(|m| m == b"PGR1").unwrap(),
        saved.windows(4).rposition(|m| m == b"PGR1").unwrap(),
    ] {
        let mut corrupt = saved.clone();
        let (body, checksum) = corrupt.split_last_chunk_mut::<32>().unwrap();
        body[start + 12] ^= 1;
        checksum.copy_from_slice(sha256(body).as_bytes());
        corruptions.push(corrupt);
    }
    for bytes in corruptions {
        fs::write(&farm.book, &bytes).unwrap();
        for action in ["verify", "rollback", "run", "evolve"] {
            let out = farm.attempt(action);
            assert!(!out.status.success(), "{out:?}");
            assert!(
                String::from_utf8_lossy(&out.stderr)
                    .to_lowercase()
                    .contains("logbook"),
                "{out:?}"
            );
            assert!(out.stdout.is_empty(), "{out:?}");
            assert_eq!(farm.bytes(), bytes);
        }
    }
}

#[cfg(unix)]
#[test]
fn failed_child_does_not_commit_and_corruption_prevents_launch() {
    let farm = Farm::new("process");
    farm.evolve_once();
    let saved = farm.bytes();
    let marker = farm.dir.join("started");
    let mut cmd = farm.command("evolve");
    cmd.args([
        "--proposer",
        "/bin/sh",
        "-c",
        r#": > "$1"; "$2" proposer; exit 7"#,
        "child",
    ])
    .arg(&marker)
    .arg(PASCO);
    let out = cmd.output().unwrap();
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stdout).contains("revision 3"));
    assert_eq!(farm.bytes(), saved);
    fs::remove_file(&marker).unwrap();
    fs::write(&farm.book, b"invalid").unwrap();
    assert!(!cmd.output().unwrap().status.success());
    assert!(!marker.exists());
    assert_eq!(farm.bytes(), b"invalid");
}
