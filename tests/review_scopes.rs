use pasco::decision::{Decision, review_sensor};
use std::process::{Command, Output};

const LAW: &str = "examples/signalbook/evaluation.law.pasco";
const IMPL: &str = "examples/evaluation.impl.pasco";

fn cli(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_pasco"))
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn a_sensor_scope_is_explicit_and_bound_to_the_complete_law() {
    let source = include_str!("../examples/signalbook/evaluation.law.pasco");
    let (owner, monitor) = Decision::compile_sensor(source).unwrap();
    let review = review_sensor(source, include_str!("../examples/evaluation.impl.pasco"));
    assert!(monitor.is_some());
    assert_eq!(review.monitor_id, monitor);
    assert_eq!(review.contract_id, Some(owner.contract_id()));
    assert_eq!(review.recipients, ["release"]);
    let expected = review.json();
    assert!(expected.contains(r#""scope":"sensor""#));
    for flags in [&["--sensor"][..], &[]] {
        let args = [&["diff", "--impl", IMPL, "--law", LAW, "--json"][..], flags].concat();
        let result = cli(&args);
        assert!(result.status.success());
        assert_eq!(String::from_utf8(result.stdout).unwrap().trim(), expected);
    }
    let human = cli(&["diff", "--law", LAW, "--impl", IMPL]);
    assert!(
        String::from_utf8(human.stdout)
            .unwrap()
            .contains("Sensor only")
    );
    for args in [
        &["diff", "--sensor", LAW, LAW][..],
        &["diff", "--sensor", "--law", LAW, "--impl", IMPL, "--sensor"],
        &["cases", LAW, "--sensor", "--sensor", "--jsonl"],
        &["cases", LAW, "--jsonl"],
    ] {
        let result = cli(args);
        assert_eq!(result.status.code(), Some(1));
    }
    for flag in ["--jsonl", "--mutations"] {
        let result = cli(&["cases", LAW, "--sensor", flag]);
        assert!(result.status.success());
        let output = String::from_utf8(result.stdout).unwrap();
        assert!(!output.is_empty());
        for line in output.lines() {
            assert!(line.contains(r#""scope":"sensor""#));
            assert!(line.contains(&format!(r#""monitor_id":"{}""#, monitor.unwrap())));
            assert!(line.contains(&format!(r#""contract_id":"{}""#, owner.contract_id())));
        }
    }
}

#[test]
fn selecting_the_sensor_still_validates_the_surrounding_contract() {
    let invalid = include_str!("../examples/signalbook/evaluation.law.pasco")
        .replace("streak healthy 2 to 3", "streak healthy 3 to 2");
    assert!(Decision::compile_sensor(&invalid).is_err());
    let report = review_sensor(&invalid, include_str!("../examples/evaluation.impl.pasco"));
    assert_ne!(report.report.code, 0);
    assert_eq!(report.contract_id, None);
    assert!(report.recipients.is_empty());
    let plain = cli(&[
        "cases",
        "examples/evaluation.law.pasco",
        "--sensor",
        "--jsonl",
    ]);
    assert!(plain.status.success());
    assert!(
        String::from_utf8(plain.stdout)
            .unwrap()
            .contains(r#""monitor_id":null"#)
    );
}
