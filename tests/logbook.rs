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

fn sign_plb1(mut body: Vec<u8>) -> Vec<u8> {
    let checksum = sha256(&body);
    body.extend_from_slice(checksum.as_bytes());
    body
}

#[test]
fn plb1_framing_action_and_cross_family_tampering_are_rejected() {
    let farm = Farm::new("tamper");
    farm.evolve_once();
    let saved = farm.bytes();
    let source_digest = &saved[4..36];
    let deploy_record = &saved[38..38 + COMPACT_RECORD_BYTES];
    let deploy_len = u32::from_le_bytes(
        saved[38 + COMPACT_RECORD_BYTES..42 + COMPACT_RECORD_BYTES]
            .try_into()
            .unwrap(),
    ) as usize;
    let deploy_frame = &saved[42 + COMPACT_RECORD_BYTES..42 + COMPACT_RECORD_BYTES + deploy_len];

    let mut crafted = Vec::new();
    // 1) Wrong magic with valid checksum.
    let mut bad_magic = saved[..saved.len() - 32].to_vec();
    bad_magic[3] = b'2';
    crafted.push(sign_plb1(bad_magic));

    // 2) Zero entry count with valid checksum.
    let mut zero_count = b"PLB1".to_vec();
    zero_count.extend_from_slice(source_digest);
    zero_count.extend_from_slice(&0u16.to_le_bytes());
    crafted.push(sign_plb1(zero_count));

    // 3) Entry count > MAX_RECORDS (129) with valid checksum.
    let mut over_count = b"PLB1".to_vec();
    over_count.extend_from_slice(source_digest);
    over_count.extend_from_slice(&129u16.to_le_bytes());
    crafted.push(sign_plb1(over_count));

    // 4) Entry payload length > MAX_EVENT (8193) and u32::MAX with valid checksum.
    for huge_len in [8193u32, u32::MAX] {
        let mut body = b"PLB1".to_vec();
        body.extend_from_slice(source_digest);
        body.extend_from_slice(&1u16.to_le_bytes());
        body.extend_from_slice(deploy_record);
        body.extend_from_slice(&huge_len.to_le_bytes());
        crafted.push(sign_plb1(body));
    }

    // 5) Trailing garbage byte after complete entries with valid checksum.
    let mut trailing = saved[..saved.len() - 32].to_vec();
    trailing.push(0xaa);
    crafted.push(sign_plb1(trailing));

    // 6) Rollback at index 1 when no upgrade is active (empty frame), valid checksum.
    let mut bogus_rb = b"PLB1".to_vec();
    bogus_rb.extend_from_slice(source_digest);
    bogus_rb.extend_from_slice(&2u16.to_le_bytes());
    bogus_rb.extend_from_slice(deploy_record);
    bogus_rb.extend_from_slice(&(deploy_frame.len() as u32).to_le_bytes());
    bogus_rb.extend_from_slice(deploy_frame);
    let mut rb_hdr = deploy_record.to_vec();
    rb_hdr[4] = Action::Rollback as u8;
    bogus_rb.extend_from_slice(&rb_hdr);
    bogus_rb.extend_from_slice(&0u32.to_le_bytes());
    crafted.push(sign_plb1(bogus_rb));

    // 7) Rollback entry carrying a non-empty payload frame.
    let mut rb_with_frame = saved[..saved.len() - 32].to_vec();
    let rb_hdr_pos = rb_with_frame
        .windows(4)
        .rposition(|w| w == b"NLR3")
        .unwrap();
    rb_with_frame[rb_hdr_pos + 4] = Action::Rollback as u8;
    crafted.push(sign_plb1(rb_with_frame));

    // 8) Forbidden action tags (Migrate, RegisterLemma, 0, 255) at index 1.
    for action in [Action::Migrate as u8, Action::RegisterLemma as u8, 0, 255] {
        let mut bad_action = saved[..saved.len() - 32].to_vec();
        let pos = bad_action.windows(4).rposition(|w| w == b"NLR3").unwrap();
        bad_action[pos + 4] = action;
        crafted.push(sign_plb1(bad_action));
    }

    for bytes in crafted {
        fs::write(&farm.book, &bytes).unwrap();
        let out = farm.command("verify").output().unwrap();
        assert!(!out.status.success(), "{out:?}");
        assert!(out.stdout.is_empty(), "{out:?}");
        assert!(
            String::from_utf8_lossy(&out.stderr)
                .to_lowercase()
                .contains("logbook"),
            "{out:?}"
        );
        assert_eq!(farm.bytes(), bytes);
    }

    // 9) Cross-family replay: a graph logbook cannot verify against flock.pasco.
    fs::write(&farm.book, &saved).unwrap();
    let cross = Command::new(PASCO)
        .args(["verify", "examples/flock.pasco", "--logbook"])
        .arg(&farm.book)
        .output()
        .unwrap();
    assert!(!cross.status.success());
    assert!(cross.stdout.is_empty());
}

#[test]
fn flock_logbook_tampering_and_ledger_logbook_atomicity() {
    let dir = std::env::temp_dir().join(format!("pasco-flock-lb-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let flock_book = dir.join("flock.logbook");
    let evolve_out = Command::new(PASCO)
        .args(["evolve", "examples/flock.pasco", "--logbook"])
        .arg(&flock_book)
        .output()
        .unwrap();
    assert!(evolve_out.status.success(), "{evolve_out:?}");
    let saved = fs::read(&flock_book).unwrap();

    // Tamper the deploy entry to have a non-empty payload (valid outer checksum).
    let mut bad_deploy = saved[..saved.len() - 32].to_vec();
    let len_off = 38 + COMPACT_RECORD_BYTES;
    bad_deploy[len_off..len_off + 4].copy_from_slice(&1u32.to_le_bytes());
    bad_deploy.insert(len_off + 4, 0x42);
    let bad_deploy = sign_plb1(bad_deploy);
    fs::write(&flock_book, &bad_deploy).unwrap();
    let out = Command::new(PASCO)
        .args(["verify", "examples/flock.pasco", "--logbook"])
        .arg(&flock_book)
        .output()
        .unwrap();
    assert!(!out.status.success());

    // Tamper the lemma frame byte while updating checksum -> replay must decline.
    let mut bad_lemma = saved[..saved.len() - 32].to_vec();
    let lemma_pos = bad_lemma.windows(4).position(|w| w == b"NLG1").unwrap();
    bad_lemma[lemma_pos + 10] ^= 1;
    let bad_lemma = sign_plb1(bad_lemma);
    fs::write(&flock_book, &bad_lemma).unwrap();
    let out = Command::new(PASCO)
        .args(["verify", "examples/flock.pasco", "--logbook"])
        .arg(&flock_book)
        .output()
        .unwrap();
    assert!(!out.status.success());

    // --ledger must not be created if --logbook commit fails (e.g. concurrent edit conflict).
    #[cfg(unix)]
    {
        let farm_book = dir.join("farm.logbook");
        let ledger = dir.join("should-not-exist.ledger");
        let init = Command::new(PASCO)
            .args([
                "evolve",
                "examples/farm.pasco",
                "--attempts",
                "1",
                "--logbook",
            ])
            .arg(&farm_book)
            .output()
            .unwrap();
        assert!(init.status.success(), "{init:?}");
        // Proposer mutates the logbook on disk mid-session so Storage::save detects a conflict.
        let conflict = Command::new(PASCO)
            .args([
                "evolve",
                "examples/farm.pasco",
                "--attempts",
                "1",
                "--logbook",
            ])
            .arg(&farm_book)
            .arg("--ledger")
            .arg(&ledger)
            .args([
                "--proposer",
                "/bin/sh",
                "-c",
                r#"printf 'external' > "$1"; exec "$2" proposer"#,
                "racer",
            ])
            .arg(&farm_book)
            .arg(PASCO)
            .output()
            .unwrap();
        assert!(!conflict.status.success(), "{conflict:?}");
        assert!(
            !ledger.exists(),
            "ledger should not be written when logbook save fails"
        );

        // --ledger must also reject a broken symlink before launching any proposer.
        let broken = dir.join("broken.ledger");
        std::os::unix::fs::symlink(dir.join("missing-target"), &broken).unwrap();
        let sym = Command::new(PASCO)
            .args(["evolve", "examples/farm.pasco", "--ledger"])
            .arg(&broken)
            .output()
            .unwrap();
        assert!(!sym.status.success(), "{sym:?}");
        assert!(sym.stdout.is_empty());
    }

    fs::remove_dir_all(dir).unwrap();
}
