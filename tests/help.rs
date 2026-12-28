use std::process::{Command, Output};

fn run(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_pasco"))
        .args(args)
        .output()
        .unwrap()
}

fn stdout(args: &[&str]) -> String {
    let output = run(args);
    assert!(output.status.success(), "{args:?} failed: {output:?}");
    assert!(output.stderr.is_empty(), "{args:?} wrote to stderr");
    String::from_utf8(output.stdout).unwrap()
}

#[test]
fn version_matches_the_installed_package() {
    let expected = format!("pasco {}\n", env!("CARGO_PKG_VERSION"));
    assert_eq!(stdout(&["--version"]), expected);
    assert_eq!(stdout(&["-V"]), expected);
}

#[test]
fn every_command_has_an_index_entry_and_a_focused_manual() {
    let index = stdout(&["--help"]);
    assert_eq!(stdout(&["-h"]), index);
    assert_eq!(stdout(&["help"]), index);
    assert!(index.contains("Usage: pasco"));
    for command in [
        "cases",
        "check",
        "diff",
        "run",
        "monitor",
        "compose",
        "shadow",
        "compete",
        "delivery",
        "theories",
        "certify",
        "owner",
        "plan",
        "verify-plan",
        "evolve",
        "verify",
        "rollback",
        "emit",
        "bench",
        "search",
        "propose",
        "proposer",
        "selection-proposer",
        "help",
    ] {
        assert!(
            index
                .lines()
                .any(|line| line.starts_with(&format!("  {command} "))),
            "{command}"
        );
        let page = stdout(&[command, "--help"]);
        assert!(page.contains(&format!("Usage: pasco {command}")), "{page}");
        assert_eq!(stdout(&[command, "-h"]), page);
        assert_eq!(stdout(&["help", command]), page);
    }
    let delivery = stdout(&["delivery", "--help"]);
    for op in ["init", "tick", "status", "apply", "deliver"] {
        assert_eq!(stdout(&["delivery", op, "--help"]), delivery);
        assert_eq!(stdout(&["help", "delivery", op]), delivery);
    }
}

#[test]
fn help_examples_run_and_explain_their_scope() {
    let cases = stdout(&["help", "cases"]);
    for term in ["--sensor", "--mutations", "--jsonl", "truncated"] {
        assert!(cases.contains(term));
    }
    let diff = stdout(&["help", "diff"]);
    for term in [
        "--sensor",
        "0  admissible",
        "1  invalid",
        "2  disproved",
        "3  policy_change",
        "4  unknown",
    ] {
        assert!(diff.contains(term));
    }
    for page in [stdout(&["--help"]), cases, diff, stdout(&["monitor", "-h"])] {
        let mut examples = page
            .lines()
            .filter_map(|line| line.strip_prefix("  pasco "))
            .peekable();
        assert!(examples.peek().is_some());
        for line in examples {
            let args: Vec<_> = line.split_whitespace().collect();
            assert!(!stdout(&args).is_empty());
        }
    }
}

#[test]
fn metadata_flags_never_turn_a_malformed_request_into_success() {
    for args in [
        &["help", "unknown"][..],
        &["unknown", "--help"],
        &["help", "delivery", "unknown"],
        &["--version", "unexpected"],
        &["cases", "--help", "--jsonl"],
        &["plan", "--help", "--out", "ignored"],
    ] {
        let result = run(args);
        assert_eq!(result.status.code(), Some(1), "{args:?}");
        assert!(result.stdout.is_empty());
        assert!(!result.stderr.is_empty());
    }
    let result = run(&["diff", "--help", "--json"]);
    assert_eq!(result.status.code(), Some(1));
    assert!(
        String::from_utf8(result.stdout)
            .unwrap()
            .contains("\"status\":\"invalid\"")
    );
}
