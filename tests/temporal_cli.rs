use pasco::decision::temporal::TemporalMonitor;
use pasco::decision::{Decision, review};
use pasco::digest::sha256;
use std::process::{Command, Stdio};
use std::{fs, io::Write};

const BIN: &str = env!("CARGO_BIN_EXE_pasco");
const LAW: &str = "examples/canary.law.pasco";
const FAST: &str = "examples/fast.strategy.pasco";
const SLOW: &str = "examples/slow.strategy.pasco";
const WRONG: &str = "examples/forgetful.strategy.pasco";
const SENSOR: &str = "examples/canary.impl.pasco";

#[test]
fn require_complete_admission_and_preserve_solver_status() {
    let check = |strategy: &str, args: &[&str], code: i32| {
        let out = Command::new(BIN)
            .args(["monitor", "--law", LAW, "--strategy", strategy])
            .args(args)
            .arg("--json")
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(code));
        let report = String::from_utf8(out.stdout).unwrap();
        assert_eq!(report.lines().count(), 1);
        assert!(report.contains(r#""schema":"pasco.monitor/v1""#));
        assert!(report.contains(&format!(r#""code":{code}"#)));
        report
    };
    assert!(check(FAST, &["--max-edges", "60"], 0).contains(r#""edges":60"#));
    assert!(check(SLOW, &["--max-edges", "59"], 4).contains("unknown"));
    assert!(check(WRONG, &[], 2).contains(r#""signals":["failed","failed"]"#));
    assert!(!check(WRONG, &["--max-witness", "1"], 4).contains("signals"));
    check(FAST, &["--max-states", "3", "--max-states", "8"], 1);
    check(FAST, &["--bad", "3"], 1);
    check(LAW, &[], 1);
    let src = fs::read_to_string(LAW).unwrap();
    let candidate = fs::read_to_string(SENSOR).unwrap();
    assert_eq!(review(&src, &candidate).code, 0);
    assert_eq!(
        review(&src.replace("verify <= 2000", "verify <= 1"), &candidate).code,
        4
    );
    assert_eq!(
        review(&src.replace("observe breach", "observe true"), &candidate).code,
        3
    );
    assert!(Decision::compile(&src).is_err());
    assert!(Decision::compile_sensor(&src.replace("initial fresh", "initial missing")).is_err());
}

#[test]
fn shadow_checks_both_pins_all_swaps_and_entire_input_before_output() {
    let temp = std::env::temp_dir().join(format!(
        "pasco-shadow-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    fs::create_dir(&temp).unwrap();
    let path = temp.join("sensor.pdp");
    let plan = Command::new(BIN)
        .args(["plan", "--law", LAW, "--impl", SENSOR, "--out"])
        .arg(&path)
        .output()
        .unwrap();
    assert!(plan.status.success());
    let monitor = TemporalMonitor::compile(&fs::read_to_string(LAW).unwrap())
        .unwrap()
        .monitor_id()
        .to_string();
    let pin = sha256(&fs::read(&path).unwrap()).to_string();
    assert_eq!(
        pin,
        "811deb0df5f50684138b8353170c0e69c2ee79219f780ec460384ae9adfa7a3a"
    );
    assert_eq!(
        monitor,
        "6f6b2ac28b783a121a94fe9f312be1f14ac154d56093483578d69571b24b19de"
    );
    let run = |digest: &str, id: &str, extra: &[&str], input: &str, ok: bool| {
        let mut child = Command::new(BIN)
            .args(["shadow", "--law", LAW, "--strategy", SLOW, "--plan"])
            .arg(&path)
            .args(["--expect-plan", digest, "--expect-monitor", id])
            .args(extra)
            .arg("--jsonl")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let _ = child.stdin.take().unwrap().write_all(input.as_bytes());
        let output = child.wait_with_output().unwrap();
        assert_eq!(output.status.success(), ok, "{output:?}");
        if !ok {
            assert!(output.stdout.is_empty());
        }
        String::from_utf8(output.stdout).unwrap()
    };
    let input = "0 200 200 201 201\n60 201 200 201 200\n120 missing\n";
    let out = run(&pin, &monitor, &["--swap", "1", FAST], input, true);
    let rows = out.lines().collect::<Vec<_>>();
    assert_eq!(rows.len(), 3);
    assert!(rows[0].contains(r#""action":"hold""#));
    assert!(rows[1].contains(r#""action":"rollback""#));
    assert!(rows[2].contains(r#""signal":null,"action":null"#));
    assert!(run(&pin, &monitor, &[], "0 missing\n", true).contains(r#""action":"pause""#));
    run(&monitor, &monitor, &[], input, false);
    run(&pin, &pin, &[], input, false);
    run(&pin, &monitor, &["--swap", "5", WRONG], input, false);
    run(
        &pin,
        &monitor,
        &["--swap", "1", FAST, "--swap", "1", SLOW],
        input,
        false,
    );
    for bad in [
        "",
        "0 1 2\n",
        "0 1 2 3 4\n120 missing\n",
        "0 missing extra",
        "0 missing\n60 1 2 3 4294967296",
    ] {
        run(&pin, &monitor, &[], bad, false);
    }
    fs::remove_file(path).unwrap();
    fs::remove_dir(temp).unwrap();
}
