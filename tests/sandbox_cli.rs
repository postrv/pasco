//! --sandbox must never dispatch its argument as a native command.
use std::process::Command;

const PASCO: &str = env!("CARGO_BIN_EXE_pasco");

#[test]
fn refuse_ambiguous_proposers_before_sending_the_first_request() {
    for args in [
        ["--sandbox", "program.wasm", "--proposer", PASCO],
        ["--proposer", PASCO, "--sandbox", "program.wasm"],
        ["--sandbox", "a.wasm", "--sandbox", "b.wasm"],
    ] {
        let output = Command::new(PASCO)
            .args(["evolve", "examples/farm.pasco"])
            .args(args)
            .output()
            .unwrap();
        assert!(!output.status.success());
        assert!(output.stdout.is_empty());
    }
    let out = Command::new(PASCO)
        .args([
            "evolve",
            "examples/flock.pasco",
            "--sandbox",
            "program.wasm",
        ])
        .output()
        .unwrap();
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("PGQ1"));
}

#[test]
fn sandbox_failure_has_no_native_fallback_and_cannot_save_a_session() {
    let path = std::env::temp_dir().join(format!("pasco-sandbox-{}.logbook", std::process::id()));
    let out = Command::new(PASCO)
        .args([
            "evolve",
            "examples/farm.pasco",
            "--sandbox",
            "examples/farm.pasco",
            "--logbook",
        ])
        .arg(&path)
        .output()
        .unwrap();
    assert!(!out.status.success());
    assert!(!String::from_utf8_lossy(&out.stdout).contains("revision 2"));
    assert!(!path.exists());
}
