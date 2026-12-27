//! A malformed decision body must never select the legacy graph parser.
use pasco::decision::{Decision, is_decision, review};
use pasco::diff::compare;
use std::fs;
use std::io::Write;
use std::process::Command;

const LAW: &str = include_str!("../examples/latency.law.pasco");

#[test]
fn header_probe_skips_comments_and_leaves_body_errors_for_the_parser() {
    let header = "// { grant @\r\nservice Check<3> # { graph\r\n{ // @\ninput # @\n batch";
    for (body, expected) in [
        ("@", "unexpected character '@'"),
        ("λ", "unexpected character 'λ'"),
        ("\x1b", r"unexpected character '\u{1b}'"),
        (&format!(" {}", "x".repeat(97)), "token exceeds 96 bytes"),
        (&" ;".repeat(4097), "exceeded 4096 tokens"),
    ] {
        let bad = format!("{header}{body}");
        assert!(is_decision(&bad));
        let report = compare(LAW, &bad);
        assert_eq!(report.code, 1);
        assert!(report.message.contains(expected), "{}", report.message);
        assert!(report.message.contains("line 5, column "));
    }
}

#[test]
fn only_exact_header_tokens_route_to_decisions() {
    for source in [
        include_str!("../examples/farm.pasco"),
        include_str!("../examples/harvest.pasco"),
        include_str!("../examples/flock.pasco"),
        "service S { grant { input batch } }",
        "service S { input batches: Batch<u16,4> }",
        "service S { inputbatch: Batch<u16,4> }",
        "service S { input # batch",
        "// { input batch\nservice S { graph { input batch } }",
    ] {
        assert!(!is_decision(source));
    }
    let legacy = format!(
        "// {{ input batch\n{}",
        include_str!("../examples/farm.pasco")
    );
    assert_eq!(compare(&legacy, &legacy).code, 0);
}

#[test]
fn check_and_diff_report_the_typo_in_the_law_at_the_same_location() {
    let bad = LAW.replace("OrderStatistic", "@OrderStatistic");
    let offset = bad.find('@').unwrap();
    let diagnostic = format!("line 4, column 18, byte {offset}: unexpected character '@'");
    assert_eq!(Decision::compile(&bad).unwrap_err(), diagnostic);

    let path = std::env::temp_dir().join(format!("pasco-invalid-{}.law.pasco", std::process::id()));
    fs::File::create_new(&path)
        .unwrap()
        .write_all(bad.as_bytes())
        .unwrap();
    let bin = env!("CARGO_BIN_EXE_pasco");
    let check = Command::new(bin).arg("check").arg(&path).output().unwrap();
    let diff = Command::new(bin)
        .args(["diff", "examples/latency.law.pasco"])
        .arg(&path)
        .arg("--json")
        .output()
        .unwrap();
    fs::remove_file(path).unwrap();
    assert_eq!(check.status.code(), Some(1));
    assert!(
        String::from_utf8(check.stderr)
            .unwrap()
            .contains(&diagnostic)
    );
    assert_eq!(diff.status.code(), Some(1));
    let json = String::from_utf8(diff.stdout).unwrap();
    assert!(json.contains(r#""status":"invalid""#));
    assert!(json.contains(&diagnostic));
}

#[test]
fn implementation_diagnostic_counts_utf8_byte_offsets_and_single_crlf_lines() {
    let imp = "// π\r\nimplement breach = @ # owner-only note";
    let report = review(LAW, imp);
    assert_eq!(report.code, 1);
    assert_eq!(
        report.message,
        format!(
            "line 2, column 20, byte {}: unexpected character '@'",
            imp.find('@').unwrap()
        )
    );
}
