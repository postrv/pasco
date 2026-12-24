use std::io::Write;
use std::process::{Command, Stdio};
const PASCO: &str = env!("CARGO_BIN_EXE_pasco");
const FARM: &str = "examples/farm.pasco";

#[test]
fn source_check_and_original_plan_check_coexist() {
    for (args, expected) in [
        (vec!["check", FARM], "6 nodes, 5 outputs"),
        (vec!["check", "01", "23", "02", "13"], "Extrema4  verified"),
    ] {
        let out = Command::new(PASCO).args(args).output().unwrap();
        assert!(out.status.success(), "{out:?}");
        assert!(String::from_utf8_lossy(&out.stdout).contains(expected));
    }
}

#[test]
fn run_reads_explicit_values_or_stdin_and_releases_both_outcomes() {
    let out = Command::new(PASCO)
        .args([
            "run",
            FARM,
            "--batch",
            "52,61,48,55,63,50,57,60,49,54,58,51,56,62,53,59",
        ])
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    let text = String::from_utf8(out.stdout).unwrap();
    for s in [
        "fuel used 46",
        "MinWeight = 48 kg",
        "MaxWeight = 63 kg",
        "Difference = 15 kg",
        "yard  SpreadFlag(10) = true",
    ] {
        assert!(text.contains(s), "{text}");
    }
    let mut child = Command::new(PASCO)
        .args(["run", FARM, "--batch", "-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all("55 ".repeat(16).as_bytes())
        .unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(out.status.success());
    assert!(String::from_utf8_lossy(&out.stdout).contains("yard  SpreadFlag(10) = false"));
}

#[test]
fn report_policy_errors_before_batch_errors() {
    let path = std::env::temp_dir().join(format!("pasco-invalid-{}.pasco", std::process::id()));
    let source = include_str!("../examples/farm.pasco").replace(
        "emit yard  <- SpreadFlag(gap, 10)",
        "emit yard <- SpreadFlag(gap, 10), SpreadFlag(gap, 20)",
    );
    std::fs::write(&path, source).unwrap();
    let out = Command::new(PASCO)
        .arg("run")
        .arg(&path)
        .args(["--batch", "bad-reading"])
        .output()
        .unwrap();
    std::fs::remove_file(path).unwrap();
    let stderr = String::from_utf8(out.stderr).unwrap();
    assert!(!out.status.success());
    assert!(out.stdout.is_empty());
    for s in [".pasco:13:", ".pasco:6:", "Difference", "quota", "^"] {
        assert!(stderr.contains(s), "{stderr}");
    }
    assert!(!stderr.contains("bad-reading"));
}

#[test]
fn malformed_batches_are_refused_without_echoing_readings() {
    for value in ["65535", "65535,,0", "99999"] {
        let out = Command::new(PASCO)
            .args(["run", FARM, "--batch", value])
            .output()
            .unwrap();
        assert!(!out.status.success());
        assert!(out.stdout.is_empty());
        assert!(!String::from_utf8_lossy(&out.stderr).contains(value));
    }
}
