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

#[test]
fn oversized_utf8_source_and_stdin_batches_report_size_errors() {
    let dir = std::env::temp_dir().join(format!("pasco-cli-utf8-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    // Place both a 2-byte UTF-8 char (`é`, complete at MAX_SOURCE+1) and a 3-byte char (`€`,
    // split mid-character at MAX_SOURCE+1) straddling the 64 KiB boundary.
    for (name, ch) in [("big2.pasco", 'é'), ("big3.pasco", '€')] {
        let src_path = dir.join(name);
        let mut big = String::from("// ");
        big.push_str(&"a".repeat(pasco::frontend::MAX_SOURCE - big.len() - 1));
        big.push(ch);
        assert!(big.len() > pasco::frontend::MAX_SOURCE);
        std::fs::write(&src_path, &big).unwrap();
        let out = Command::new(PASCO)
            .arg("check")
            .arg(&src_path)
            .output()
            .unwrap();
        assert!(!out.status.success());
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("source exceeds 64 KiB"),
            "{name}: {out:?}"
        );
    }

    // Invalid UTF-8 within 64 KiB fails cleanly.
    let bad_utf8 = dir.join("bad.pasco");
    std::fs::write(&bad_utf8, [0xff, 0xfe, 0xfd]).unwrap();
    let out = Command::new(PASCO)
        .arg("check")
        .arg(&bad_utf8)
        .output()
        .unwrap();
    assert!(!out.status.success());
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("UTF-8"),
        "{out:?}"
    );

    // Oversized UTF-8 stdin batch straddling 64 KiB reports the size error without echoing data.
    let mut child = Command::new(PASCO)
        .args(["run", FARM, "--batch", "-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut payload = vec![b' '; pasco::frontend::MAX_SOURCE - 1];
    payload.extend_from_slice("é".as_bytes());
    let _ = child.stdin.take().unwrap().write_all(&payload);
    let out = child.wait_with_output().unwrap();
    assert!(!out.status.success());
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("Batch text exceeds 64 KiB"),
        "{out:?}"
    );
    std::fs::remove_dir_all(dir).unwrap();
}
