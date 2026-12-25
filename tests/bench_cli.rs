use std::{
    fs,
    process::{Command, Output},
};
const CLI: &str = env!("CARGO_BIN_EXE_pasco");
const FARM: &str = "examples/farm.pasco";
fn success(out: Output) -> String {
    assert!(out.status.success(), "{out:?}");
    String::from_utf8(out.stdout).unwrap()
}
#[test]
fn only_checked_kernels_are_emitted_and_benchmarks_never_release() {
    let dir = std::env::temp_dir().join(format!("pasco-kernels-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let book = dir.join("farm.logbook");
    let path = dir.join("a.wasm");
    let cmd = |action| {
        let mut c = Command::new(CLI);
        c.args([action, FARM, "--logbook"]).arg(&book);
        c
    };
    success(cmd("evolve").output().unwrap());
    let mut emit = cmd("emit");
    emit.arg("--wasm").arg(&path);
    assert!(success(emit.output().unwrap()).contains("revision 3"));
    let bytes = fs::read(&path).unwrap();
    assert!(bytes.starts_with(b"\0asm"));
    assert!(!emit.output().unwrap().status.success());
    assert_eq!(bytes, fs::read(&path).unwrap());
    let before = fs::read(&book).unwrap();
    for wasm in [false, true] {
        if wasm && Command::new("node").arg("--version").output().is_err() {
            continue;
        }
        let mut bench = cmd("bench");
        bench.args(["--iterations", "50"]);
        if wasm {
            bench.arg("--wasm");
        }
        let text = success(bench.output().unwrap());
        for fragment in [
            "anchor  revision 1  work 46",
            "active  revision 3  work 38",
            "ns/batch",
            "million batches/s",
        ] {
            assert!(text.contains(fragment), "{text}");
        }
        assert!(!text.contains("yard"));
    }
    assert_eq!(before, fs::read(&book).unwrap());
    assert!(
        !cmd("bench")
            .args(["--iterations", "0"])
            .output()
            .unwrap()
            .status
            .success()
    );
    fs::write(&book, b"bad").unwrap();
    let bad = dir.join("bad.wasm");
    assert!(
        !cmd("emit")
            .arg("--wasm")
            .arg(&bad)
            .output()
            .unwrap()
            .status
            .success()
    );
    assert!(!bad.exists());
    fs::remove_dir_all(dir).unwrap();
}
