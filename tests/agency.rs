//! End-to-end owner evidence and search accounting. Tests use no Wasmtime.
use pasco::decision::temporal::{
    Limits, TemporalMonitor,
    trial::{Policy, Submission, Trial, TrialError},
};
use pasco::digest::{Digest, sha256};
use std::{fs, process::Command};

const LAW: &str = include_str!("../examples/canary.law.pasco");
const SLOW: &str = include_str!("../examples/slow.strategy.pasco");
const FAST: &str = include_str!("../examples/fast.strategy.pasco");
const WRONG: &str = include_str!("../examples/forgetful.strategy.pasco");
const TRAIN: &str = "alpha safe HHHHH\nbeta unsafe FF\n";
const TEST: &str = "green safe HHHH\nred unsafe HFF\n";
const VETO: &str = "green safe HHHHH\nred unsafe HHHFF\n";

fn mid() -> String {
    FAST.replacen("healthy advance", "healthy hold deadline pause", 1)
}

fn pin(text: &str) -> Digest {
    sha256(text.as_bytes())
}
fn policy(m: &TemporalMonitor, test: &str) -> String {
    format!(
        "trial v1
monitor {}
baseline {}
training {}
holdout {}
objective safe_delay
min_gain 1
min_safe 1
min_unsafe 1
max_unsafe_advances 0
max_unsafe_exposure 6
max_aborts 0
max_pauses 1
max_open 1
attempts 4
edges 240\n",
        m.monitor_id(),
        m.admit(SLOW, Limits::default()).unwrap().id(),
        pin(TRAIN),
        pin(test)
    )
}

fn start<'a>(m: &'a TemporalMonitor, p: &str) -> Trial<'a> {
    Trial::start(m, SLOW, p, pin(p), TRAIN).unwrap()
}

#[test]
fn only_eligible_training_results_compete_and_first_minimum_wins() {
    let m = TemporalMonitor::compile(LAW).unwrap();
    let p = policy(&m, TEST);
    let mut t = start(&m, &p);
    assert!(matches!(
        t.submit(WRONG).unwrap(),
        Submission::Unsafe { .. }
    ));
    assert!(
        matches!(t.submit(&mid()).unwrap(), Submission::Admitted{metrics, failures,..}
        if metrics.safe_delay == 4 && failures.is_empty())
    );
    let untrusted = format!("// discard this\n{FAST}");
    t.submit(&untrusted).unwrap();
    // A different action on an unreachable deadline leaves training tied.
    let tied = FAST.replacen("deadline pause", "deadline rollback", 1);
    let id = m.admit(FAST, Limits::default()).unwrap().id();
    assert_ne!(m.admit(&tied, Limits::default()).unwrap().id(), id);
    t.submit(&tied).unwrap();
    assert_eq!(t.attempts(), 4);
    let report = t.finish(TEST).unwrap();
    let finalist = report.evaluation.as_ref().unwrap();
    assert_eq!((finalist.attempt, finalist.id), (3, id));
    assert_eq!(finalist.baseline.safe_delay, 7);
    assert_eq!(finalist.candidate.safe_delay, 3);
    let source = report.recommended_source().unwrap();
    assert!(!source.contains("discard"));
    assert_eq!(m.admit(source, Limits::default()).unwrap().id(), id);
}

#[test]
fn holdout_veto_does_not_promote_the_runner_up() {
    let m = TemporalMonitor::compile(LAW).unwrap();
    let p = policy(&m, VETO);
    let mut t = start(&m, &p);
    t.submit(&mid()).unwrap();
    t.submit(FAST).unwrap();
    let report = t.finish(VETO).unwrap();
    assert!(report.recommended_source().is_none());
    let finalist = report.evaluation.unwrap();
    assert_eq!(finalist.attempt, 2);
    assert!(finalist.failures.contains(&"max_unsafe_advances"));
    let mut separate = start(&m, &p);
    separate.submit(&mid()).unwrap();
    assert!(
        separate
            .finish(VETO)
            .unwrap()
            .recommended_source()
            .is_some()
    );
}

#[test]
fn trial_pins_every_input_and_separates_cases() {
    let m = TemporalMonitor::compile(LAW).unwrap();
    let p = policy(&m, TEST);
    assert!(Trial::start(&m, SLOW, &p, Digest::ZERO, TRAIN).is_err());
    assert!(Trial::start(&m, FAST, &p, pin(&p), TRAIN).is_err());
    assert!(Trial::start(&m, WRONG, &p, pin(&p), TRAIN).is_err());
    assert!(Trial::start(&m, SLOW, &p, pin(&p), TEST).is_err());
    let other = TemporalMonitor::compile(&LAW.replace("holds 5", "holds 4")).unwrap();
    assert!(Trial::start(&other, SLOW, &p, pin(&p), TRAIN).is_err());
    assert!(start(&m, &p).finish(&format!("{TEST}\n")).is_err());
    let overlap = TEST.replace("green", "alpha");
    assert!(start(&m, &policy(&m, &overlap)).finish(&overlap).is_err());
    let mut tie = start(&m, &p);
    tie.submit(SLOW).unwrap();
    assert!(tie.finish(TEST).unwrap().evaluation.is_none());
}

#[test]
fn strict_owner_file_rejects_missing_duplicate_weak_or_overflowing_fields() {
    let m = TemporalMonitor::compile(LAW).unwrap();
    let p = policy(&m, TEST);
    for bad in [
        p.replace("v1", "v2"),
        p.replace("safe_delay", "time"),
        p.replace("min_gain 1", ""),
        p.replace("min_safe 1", "min_safe 0"),
        p.replace("min_unsafe 1", "min_unsafe +1"),
        p.replace("min_gain 1", "min_gain 0"),
        p.replace("max_aborts 0", "max_aborts 4294967296"),
        p.replace("max_pauses", "max_open"),
        p.replace("edges 240", "edges 0"),
        p.replace("attempts 4", "attempts 513"),
        p.replace("edges 240", "edges 25165825"),
        format!("{p} min_gain 4"),
        policy(&m, TRAIN),
        format!("{p}{}", " ".repeat(65536)),
    ] {
        assert!(Policy::parse(&bad, pin(&bad)).is_err(), "{bad}");
    }
}

#[test]
fn no_partial_result_after_an_error_or_exhausted_cumulative_budget() {
    let m = TemporalMonitor::compile(LAW).unwrap();
    let p = policy(&m, TEST);
    let mut t = start(&m, &p.replace("edges 240", "edges 60"));
    t.submit(FAST).unwrap();
    assert_eq!(t.edges(), 60);
    assert_eq!(t.submit(SLOW).unwrap_err(), TrialError::Exhausted("edges"));
    assert!(t.finish(TEST).is_err());
    let mut t = start(&m, &p.replace("attempts 4", "attempts 1"));
    t.submit(FAST).unwrap();
    assert_eq!(
        t.submit(WRONG).unwrap_err(),
        TrialError::Exhausted("attempts")
    );
    assert!(t.finish(TEST).is_err());
    let mut t = start(&m, &p.replace("edges 240", "edges 60"));
    t.submit(WRONG).unwrap();
    assert_eq!(t.submit(FAST).unwrap_err(), TrialError::Exhausted("edges"));
    assert_eq!(t.edges(), 60);
    let mut t = start(&m, &p);
    t.submit(FAST).unwrap();
    assert!(t.submit("not a table").is_err());
    assert!(t.submit(FAST).is_err());
    assert!(t.finish(TEST).is_err());
}

#[test]
fn cli_reports_witnesses_unknown_and_veto_and_only_exports_a_winner_once() {
    let m = TemporalMonitor::compile(LAW).unwrap();
    let path = std::env::temp_dir().join(format!(
        "pasco-agency-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    fs::create_dir(&path).unwrap();
    let output = path.join("result.pasco");
    fs::write(path.join("train"), TRAIN).unwrap();
    let invoke = |p: &str, test: &str, extra: &[&str], code: i32| {
        fs::write(path.join("test"), test).unwrap();
        fs::write(path.join("policy"), p).unwrap();
        let result = Command::new(env!("CARGO_BIN_EXE_pasco"))
            .args([
                "compete",
                "--law",
                "examples/canary.law.pasco",
                "--baseline",
                "examples/slow.strategy.pasco",
                "--trial",
            ])
            .arg(path.join("policy"))
            .args(["--expect-trial", &pin(p).to_string(), "--train"])
            .arg(path.join("train"))
            .arg("--holdout")
            .arg(path.join("test"))
            .arg("--out")
            .arg(&output)
            .args(extra)
            .arg("--json")
            .output()
            .unwrap();
        let text = String::from_utf8(result.stdout).unwrap();
        assert_eq!(result.status.code(), Some(code), "{text}");
        assert!(result.stderr.is_empty());
        assert_eq!(text.lines().count(), 1);
        assert!(text.contains(r#""schema":"pasco.compete/v1""#));
        assert!(text.contains(&format!(r#""code":{code}"#)));
        text
    };
    let p = policy(&m, TEST);
    let fast = ["--strategy", "examples/fast.strategy.pasco"];
    let wrong = ["--strategy", "examples/forgetful.strategy.pasco"];
    let unsafe_only = invoke(&p, TEST, &wrong, 2);
    assert!(unsafe_only.contains(r#""signals":["failed","failed"]"#));
    assert!(unsafe_only.contains(r#""holdout":null"#));
    let tie = invoke(&p, TEST, &["--strategy", "examples/slow.strategy.pasco"], 3);
    assert!(tie.contains(r#""failures":["min_gain"]"#));
    assert!(invoke(&policy(&m, VETO), VETO, &fast, 3).contains("max_unsafe_advances"));
    invoke(&p.replace("edges 240", "edges 59"), TEST, &fast, 4);
    invoke(&p, VETO, &fast, 1);
    invoke(&p, TEST, &[], 1);
    invoke(&p, TEST, &["--out", "a"], 1);
    invoke(&p, TEST, &["--strategy", "examples/canary.law.pasco"], 1);
    #[cfg(unix)]
    {
        let link = path.join("link");
        std::os::unix::fs::symlink(fs::canonicalize(fast[1]).unwrap(), &link).unwrap();
        invoke(&p, TEST, &["--strategy", link.to_str().unwrap()], 1);
    }
    assert!(!output.exists());
    let good = invoke(&p, TEST, &[wrong, fast].concat(), 0);
    assert!(good.contains(r#""holdout":{"attempt":2"#));
    assert!(good.contains(r#""status":"recommended""#));
    let written = fs::read_to_string(&output).unwrap();
    assert_eq!(
        m.admit(&written, Limits::default()).unwrap().id(),
        m.admit(FAST, Limits::default()).unwrap().id()
    );
    invoke(&p, TEST, &fast, 1);
    assert_eq!(fs::read_to_string(&output).unwrap(), written);
    fs::remove_dir_all(path).unwrap();
}
