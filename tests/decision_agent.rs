//! Exercise the public decision proposer wire format across actual process
//! boundaries. Python's standard library serves as an independent JSON reader.
use pasco::decision::DecisionHistory;
use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};

const CLI: &str = env!("CARGO_BIN_EXE_pasco");
const LAW: &str = include_str!("../examples/latency.law.pasco");

// Exit unsuccessfully if a request has the wrong schema, feedback or public
// state. The host suppresses proposer stderr and must check its exit status.
const PROPOSER: &str = r#"
import json, struct, sys, time
mode = sys.argv[1]
reader, writer = sys.stdin.buffer, sys.stdout.buffer

def receive():
    length, = struct.unpack("<I", reader.read(4))
    body = reader.read(length)
    assert len(body) == length
    q = json.loads(body)
    assert q["schema"] == "pasco.propose/v1"
    assert "service Latency" in q["law"]
    assert "owner-note" not in q["law"] and "//" not in q["law"]
    for key in ("contract_id", "impl_id", "head"):
        assert len(bytes.fromhex(q[key])) == 32
    return q

def send(body):
    writer.write(struct.pack("<I", len(body)) + body)
    writer.flush()

def propose(q, cutoff):
    text = f"implement breach = CountAtLeast(batch, 201ms) >= {cutoff}"
    send(b"PDI1" + bytes.fromhex(q["head"]) + text.encode())

def feedback(prev, code):
    q = receive()
    report = q["previous"]
    assert report["schema"] == "pasco.diff/v1" and report["code"] == code
    assert q["contract_id"] == prev["contract_id"]
    assert 0 < report["verify_used"] <= prev["verify"]
    assert q["verify"] == prev["verify"] - report["verify_used"]
    if code == 0:
        assert (q["work"], q["depth"]) == (100, 101)
        assert q["head"] != prev["head"] and q["impl_id"] != prev["impl_id"]
    else:
        assert all(q[k] == prev[k] for k in ("head", "impl_id", "work", "depth"))
    return q

first = receive()
assert first["previous"] is None and first["verify"] == 1000
assert (first["work"], first["depth"]) == (3232, 3233)
if mode in ("retry", "decline"):
    propose(first, 5)
    second = feedback(first, 2)
    report = second["previous"]
    assert report["status"] == "disproved" and report["slot"] == 0
    assert (report["original"], report["proposed"]) == ("false", "true")
    assert len(report["witness"]) == 100
    assert sum(v >= 201 for v in report["witness"]) == 5
    if mode == "retry":
        propose(second, 6)
        feedback(second, 0)
    send(b"")
elif mode in ("stale", "extra", "exit"):
    propose(first, 6)
    feedback(first, 0)
    if mode == "stale":
        propose(first, 6)
    else:
        send(b"")
        if mode == "extra":
            send(b"extra")
        else:
            sys.exit(7)
elif mode == "large":
    writer.write(b"\xff" * 4)
elif mode == "truncated":
    writer.write(struct.pack("<I", 40) + b"PDI1")
elif mode == "utf8":
    send(b"PDI1" + bytes.fromhex(first["head"]) + b"\xff")
elif mode == "sleep":
    time.sleep(3)
else:
    raise AssertionError(mode)
"#;

struct Session {
    dir: PathBuf,
    law: PathBuf,
    book: PathBuf,
}

impl Session {
    fn new(name: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("pasco-agent-{}-{name}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let law = dir.join("latency.law.pasco");
        fs::write(&law, format!("# owner-note\n{LAW}\n// owner-note\n")).unwrap();
        let book = dir.join("history.plb");
        Self { dir, law, book }
    }

    fn command(&self, verb: &str) -> Command {
        let mut cmd = Command::new(CLI);
        cmd.arg(verb)
            .arg(&self.law)
            .arg("--logbook")
            .arg(&self.book);
        cmd
    }

    fn evolve(&self, mode: &str) -> Output {
        self.command("evolve")
            .args(["--attempts", "3", "--verify-total", "1000", "--timeout-ms"])
            .arg(if mode == "sleep" { "150" } else { "5000" })
            .args(["--proposer", "python3", "-I", "-B", "-c", PROPOSER, mode])
            .output()
            .unwrap()
    }

    fn refused(&self, mode: &str, why: &str) {
        let original = fs::read(&self.book).ok();
        let output = self.evolve(mode);
        assert!(!output.status.success(), "{mode}: {output:?}");
        assert!(output.stdout.is_empty(), "{mode}: {output:?}");
        assert!(
            String::from_utf8_lossy(&output.stderr).contains(why),
            "{mode}: {output:?}"
        );
        match original {
            None => assert!(!self.book.exists()),
            Some(bytes) => assert_eq!(fs::read(&self.book).unwrap(), bytes, "{mode}"),
        }
    }
}

impl Drop for Session {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

#[test]
fn retry_after_feedback_publishes_exactly_one_replayable_upgrade() {
    let s = Session::new("retry");
    let out = s.evolve("retry");
    assert!(out.status.success(), "{out:?}");
    assert!(String::from_utf8_lossy(&out.stderr).contains("Declined proposal"));
    let bytes = fs::read(&s.book).unwrap();
    let history = DecisionHistory::open(LAW, &bytes, None).unwrap();
    assert_eq!(history.revision(), 2);
    assert_eq!(history.active().cost().work, 100);
    let head = history.head_digest().to_string();
    assert!(String::from_utf8_lossy(&out.stdout).contains(&head));
    let verify = s
        .command("verify")
        .args(["--expect-head", &head])
        .output()
        .unwrap();
    assert!(verify.status.success(), "{verify:?}");
    let preview = s
        .command("run")
        .args(["--expect-head", &head, "--batch"])
        .args(["201"; 100])
        .output()
        .unwrap();
    assert!(preview.status.success(), "{preview:?}");
    assert!(String::from_utf8_lossy(&preview.stdout).contains("breach = true"));
    assert_eq!(bytes, fs::read(&s.book).unwrap());
}

#[test]
fn declined_only_creates_no_archive_and_preserves_existing_bytes() {
    let s = Session::new("decline");
    s.refused("decline", "No proposal was admitted");
    fs::write(&s.book, DecisionHistory::new(LAW).unwrap().encode()).unwrap();
    s.refused("decline", "No proposal was admitted");
}

#[test]
fn stale_reply_or_bad_finish_discards_even_a_checked_upgrade() {
    let s = Session::new("stale");
    fs::write(&s.book, DecisionHistory::new(LAW).unwrap().encode()).unwrap();
    s.refused("stale", "bound to the live head");
    s.refused("extra", "Unexpected extra output");
    s.refused("exit", "exited unsuccessfully");
}

#[test]
fn malformed_or_unresponsive_child_cannot_publish() {
    let s = Session::new("malformed");
    s.refused("large", "reply too large");
    s.refused("truncated", "Truncated proposer reply body");
    s.refused("utf8", "Invalid proposal text");
    s.refused("sleep", "timed out");
}

#[test]
fn sample_proposer_derives_the_cutoff_from_rejected_windows() {
    let s = Session::new("search");
    let out = s
        .command("evolve")
        .args([
            "--attempts",
            "8",
            "--proposer",
            "python3",
            "-I",
            "tools/latency_proposer.py",
        ])
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    assert!(
        String::from_utf8_lossy(&out.stderr)
            .matches("Declined proposal")
            .count()
            >= 2
    );
    let bytes = fs::read(&s.book).unwrap();
    let history = DecisionHistory::open(LAW, &bytes, None).unwrap();
    let expected = pasco::decision::Decision::compile(LAW)
        .unwrap()
        .with_impl(include_str!("../examples/latency.impl.pasco"))
        .unwrap();
    assert_eq!(history.revision(), 2);
    assert_eq!(history.active().impl_id(), expected.impl_id());
}
