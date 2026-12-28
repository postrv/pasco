//! Every call starts a new host. No permit or receipt crosses the CLI boundary.
use pasco::decision::temporal::TemporalMonitor;
use pasco::digest::{Digest, sha256};
use std::fs;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};

const LAW: &str = "examples/canary.law.pasco";
const FAST: &str = "examples/fast.strategy.pasco";
const SLOW: &str = "examples/slow.strategy.pasco";
const WRONG: &str = "examples/forgetful.strategy.pasco";
const PRIVATE: &str = "4294962777";
const BAD: &str = "3 40 600 200 4294962777 201 200\n";

struct Host {
    dir: PathBuf,
    owner: String,
    rank: Vec<u8>,
    count: Vec<u8>,
}

impl Drop for Host {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.dir).unwrap();
    }
}

impl Host {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let stamp = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!(
            "pasco-delivery-cli-{}-{stamp}-{id}",
            std::process::id()
        ));
        fs::create_dir(&dir).unwrap();
        fs::create_dir(dir.join("root")).unwrap();
        let m = TemporalMonitor::compile(&fs::read_to_string(LAW).unwrap()).unwrap();
        let owner = format!(
            "effects v1 monitor {} deployment 7 stage 2 sink 11 epoch 3 first_start 40 \
             first_tick 600 earliest 600 latest 900 initial_bps 500 allow rollback pause\n",
            m.monitor_id()
        );
        let rank = m.sensor().plan_bytes().unwrap();
        let count = m
            .sensor()
            .with_impl(include_str!("../examples/canary.impl.pasco"))
            .unwrap()
            .plan_bytes()
            .unwrap();
        assert_ne!(rank, count);
        fs::write(dir.join("effects"), &owner).unwrap();
        fs::write(dir.join("plan"), &rank).unwrap();
        Self {
            dir,
            owner,
            rank,
            count,
        }
    }

    fn command(&self, op: &str) -> Command {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_pasco"));
        let plan = self.dir.join("plan");
        cmd.args(["delivery", op, "--law", LAW, "--plan"])
            .arg(&plan)
            .arg("--expect-plan")
            .arg(sha256(&fs::read(&plan).unwrap()).to_string())
            .arg("--effects")
            .arg(self.dir.join("effects"))
            .arg("--expect-effects")
            .arg(sha256(self.owner.as_bytes()).to_string())
            .arg("--root")
            .arg(self.dir.join("root"));
        cmd
    }

    fn op(&self, name: &str, code: i32) -> String {
        invoke(&mut self.command(name), "", code)
    }

    fn tick(&self, strategy: &str, line: &str, code: i32) -> String {
        invoke(
            self.command("tick").args(["--strategy", strategy]),
            line,
            code,
        )
    }
}

fn invoke(cmd: &mut Command, input: &str, code: i32) -> String {
    let mut child = cmd
        .arg("--json")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    // An oversized request may be rejected before the final byte.
    let _ = child.stdin.take().unwrap().write_all(input.as_bytes());
    let out = child.wait_with_output().unwrap();
    assert_eq!(out.status.code(), Some(code), "{out:?}");
    assert!(out.stderr.is_empty(), "{out:?}");
    let text = String::from_utf8(out.stdout).unwrap();
    assert!(!text.contains(PRIVATE), "private sample in CLI response");
    assert_eq!(text.lines().count(), 1);
    assert!(text.starts_with('{') && text.trim_end().ends_with('}'));
    assert_eq!(field(&text, "schema"), r#""pasco.delivery/v1""#);
    assert_eq!(field(&text, "code"), code.to_string());
    text
}

// Only inspect flat scalar fields in Pasco's compact JSON output.
fn field<'a>(line: &'a str, name: &str) -> &'a str {
    let (_, rest) = line
        .split_once(&format!(r#""{name}":"#))
        .unwrap_or_else(|| panic!("missing {name} in {line}"));
    rest.split([',', '}']).next().unwrap()
}

#[test]
fn lost_ack_and_plan_swaps_preserve_the_exact_rollback() {
    let h = Host::new();
    h.op("status", 1);
    let initial = h.op("init", 0);
    assert_eq!(field(&initial, "phase"), r#""open""#);
    assert_eq!(field(&initial, "intent_key"), "null");
    assert_eq!(field(&initial, "candidate_bps"), "500");
    h.op("init", 1);
    h.op("deliver", 3);
    let held = h.tick(SLOW, BAD, 0);
    assert_eq!(field(&held, "action"), r#""hold""#);
    assert_eq!(field(&held, "signal"), r#""failed""#);
    assert_eq!(field(&held, "remaining"), "4");
    h.tick(SLOW, BAD, 1);
    fs::write(h.dir.join("plan"), &h.count).unwrap();
    let pending = h.tick(FAST, "3 44 660 4294962777 201 199 200\n", 0);
    assert_eq!(field(&pending, "phase"), r#""pending""#);
    assert_eq!(field(&pending, "action"), r#""rollback""#);
    assert_eq!(field(&pending, "candidate_bps"), "500");
    assert_eq!(field(&pending, "tick"), "660");
    assert_ne!(
        field(&pending, "controller_id"),
        field(&held, "controller_id")
    );
    assert_eq!(
        field(&pending, "plan_digest"),
        format!(r#""{}""#, sha256(&h.count))
    );
    assert_eq!(
        field(&pending, "effects_digest"),
        format!(r#""{}""#, sha256(h.owner.as_bytes()))
    );
    let key = field(&pending, "intent_key");
    assert!(key.trim_matches('"').parse::<Digest>().is_ok());
    let applied = h.op("apply", 0);
    assert_eq!(field(&applied, "disposition"), r#""applied""#);
    fs::write(h.dir.join("plan"), &h.rank).unwrap();
    h.tick(SLOW, "3 48 720 missing\n", 1);
    let restarted = h.op("status", 0);
    assert_eq!(field(&restarted, "phase"), r#""applied""#);
    assert_eq!(field(&restarted, "disposition"), "null");
    let done = h.op("deliver", 0);
    assert_eq!(field(&done, "disposition"), r#""replayed""#);
    assert_eq!(field(&done, "phase"), r#""done""#);
    h.op("apply", 3);
    h.op("deliver", 3);
    for row in [applied, restarted, done, h.op("status", 0)] {
        assert_eq!(field(&row, "intent_key"), key);
        assert_eq!(field(&row, "stage_scope"), field(&initial, "stage_scope"));
        assert_eq!(field(&row, "candidate_bps"), "0");
        assert_eq!(field(&row, "frozen"), "false");
    }
}

#[test]
fn a_withheld_advance_cannot_be_reauthorized_by_repinning() {
    let mut h = Host::new();
    h.op("init", 0);
    for i in 0..3 {
        let row = format!("3 {} {} 1 2 3 4294962777\n", 40 + i * 4, 600 + i * 60);
        h.tick(FAST, &row, 0);
    }
    let withheld = h.op("status", 0);
    assert_eq!(field(&withheld, "phase"), r#""withheld""#);
    assert_eq!(field(&withheld, "action"), r#""advance""#);
    assert_eq!(field(&withheld, "candidate_bps"), "500");
    h.op("apply", 2);
    h.op("deliver", 2);
    assert_eq!(h.op("status", 0), withheld);
    h.owner = h.owner.replace("allow rollback", "allow advance rollback");
    fs::write(h.dir.join("effects"), &h.owner).unwrap();
    h.op("deliver", 1);
    h.op("init", 1);
}

#[test]
fn require_pinned_regular_files_and_strict_owner_fields_before_provisioning() {
    let mut h = Host::new();
    let plan = h.dir.join("plan");
    let mut stale = h.command("init");
    fs::write(&plan, &h.count).unwrap();
    invoke(&mut stale, "", 1);
    let effects = h.dir.join("effects");
    fs::write(&effects, format!("{}\n", h.owner)).unwrap();
    h.op("init", 1);
    let original = h.owner.clone();
    for bad in [
        original.replace("effects v1", "effects v2"),
        original.replace(
            original.split_ascii_whitespace().nth(3).unwrap(),
            &Digest::ZERO.to_string(),
        ),
        original.replace("epoch 3", "epoch -1"),
        original.replace("sink 11", "sink 11 sink 12"),
        original.replace("first_start 40", "first_start 18446744073709551615"),
        original.replace("first_tick 600", "first_tick 18446744073709551616"),
        original.replace("latest 900", "latest 899"),
        original.replace("initial_bps 500", "initial_bps 10000"),
        original.replace("rollback pause", "hold"),
        original.replace("rollback pause", "pause pause"),
        original.replace("allow rollback pause", "allow"),
        format!("{original:1025}"),
    ] {
        h.owner = bad;
        fs::write(&effects, &h.owner).unwrap();
        h.op("init", 1);
    }
    assert_eq!(fs::read_dir(h.dir.join("root")).unwrap().count(), 0);
    h.owner = original;
    fs::write(&effects, &h.owner).unwrap();
    #[cfg(unix)]
    {
        let real = h.dir.join("real");
        fs::rename(&effects, &real).unwrap();
        std::os::unix::fs::symlink(&real, &effects).unwrap();
        h.op("init", 1);
        fs::remove_file(&effects).unwrap();
        fs::rename(real, &effects).unwrap();
    }
    h.op("init", 0);
}

#[test]
fn invalid_ticks_leave_the_original_window_available_for_missing_evidence() {
    let h = Host::new();
    h.op("init", 0);
    let before = h.op("status", 0);
    assert_eq!(field(&before, "action"), "null");
    h.op("reset", 1);
    invoke(h.command("deliver").args(["--strategy", FAST]), "", 1);
    invoke(&mut h.command("tick"), BAD, 1);
    h.tick(WRONG, BAD, 1);
    let mut full = String::from("3 40 600 missing");
    full.push_str(&" ".repeat(96 * 1024 - full.len() - 1));
    full.push('\n');
    for bad in [
        "",
        "3 40 600 1 2 3\n",
        "3 40 600 1 2 3 4 5\n",
        "3 40 600 4294967296 1 2 3\n",
        "3 40 600 4294962777 1 -2 3\n",
        "3 40 600 missing 4294962777\n",
        "3 40 600 missing\n3 44 660 missing\n",
        "4 40 600 missing\n",
        "3 44 600 missing\n",
        "3 40 660 missing\n",
        &format!(" {full}"),
    ] {
        h.tick(FAST, bad, 1);
    }
    assert_eq!(h.op("status", 0), before);
    let pause = h.tick(FAST, &full, 0);
    assert_eq!(field(&pause, "action"), r#""pause""#);
    let done = h.op("deliver", 0);
    assert_eq!(field(&done, "phase"), r#""done""#);
    assert_eq!(field(&done, "disposition"), r#""applied""#);
    assert_eq!(field(&done, "candidate_bps"), "500");
    assert_eq!(field(&done, "frozen"), "true");
}
