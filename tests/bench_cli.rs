use std::{
    fs,
    process::{Command, Output},
};
const CLI: &str = env!("CARGO_BIN_EXE_pasco");
const FARM: &str = "examples/farm.pasco";
const FLOCK: &str = "examples/flock.pasco";
fn success(out: Output) -> String {
    assert!(out.status.success(), "{out:?}");
    String::from_utf8(out.stdout).unwrap()
}

fn rejected(command: &mut Command) {
    let out = command.output().unwrap();
    assert!(!out.status.success(), "{command:?} unexpectedly succeeded");
    assert!(out.stdout.is_empty(), "{out:?}");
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
    let scalar = dir.join("scalar.wasm");
    success(
        cmd("emit")
            .arg("--wasm")
            .arg(&scalar)
            .arg("--scalar")
            .output()
            .unwrap(),
    );
    let scalar_bytes = fs::read(scalar).unwrap();
    assert!(scalar_bytes.starts_with(b"\0asm"));
    assert_ne!(bytes, scalar_bytes);
    let bad = dir.join("bad.wasm");
    rejected(
        cmd("emit")
            .args(["--scalar", "--scalar", "--wasm"])
            .arg(&bad),
    );
    assert!(!bad.exists());
    for options in [&["--scalar"][..], &["--wasm", "--scalar", "--scalar"]] {
        rejected(cmd("bench").args(options));
    }
    let before = fs::read(&book).unwrap();
    for options in [&[][..], &["--wasm"], &["--wasm", "--scalar"]] {
        if !options.is_empty() && Command::new("node").arg("--version").output().is_err() {
            continue;
        }
        let mut bench = cmd("bench");
        bench.args(["--iterations", "50"]);
        bench.args(options);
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
    rejected(cmd("bench").args(["--iterations", "0"]));
    fs::write(&book, b"bad").unwrap();
    rejected(cmd("emit").arg("--wasm").arg(&bad));
    assert!(!bad.exists());
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn tagged_bench_replays_and_charges_the_full_flock_without_publication() {
    let dir = std::env::temp_dir().join(format!("pasco-tagged-bench-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let book = dir.join("flock.logbook");
    let cmd = |action| {
        let mut c = Command::new(CLI);
        c.args([action, FLOCK, "--logbook"]).arg(&book);
        c
    };
    success(cmd("evolve").output().unwrap());
    let before = fs::read(&book).unwrap();
    let text = success(cmd("bench").args(["--iterations", "50"]).output().unwrap());
    for fragment in [
        "16 synthetic sheep, 50 batches per sample, median of 7 samples",
        "anchor  revision 1  work 15  depth 15  fuel 31",
        "active  revision 3  work 15  depth 4  fuel 31",
        "Rust anchor",
        "Rust active",
        "ns/batch",
    ] {
        assert!(text.contains(fragment), "{text}");
    }
    for options in [&["--wasm"][..], &["--scalar"], &["--wasm", "--scalar"]] {
        rejected(cmd("bench").args(options));
    }
    let dest = dir.join("flock.wasm");
    rejected(cmd("emit").args(["--scalar", "--wasm"]).arg(&dest));
    assert!(!dest.exists());
    assert_eq!(before, fs::read(&book).unwrap());
    rejected(Command::new(CLI).args(["bench", FLOCK]));
    success(cmd("rollback").output().unwrap());
    let text = success(cmd("bench").args(["--iterations", "1"]).output().unwrap());
    assert!(text.contains("active  revision 4  work 15  depth 15  fuel 31"));
    fs::write(&book, b"bad").unwrap();
    rejected(&mut cmd("bench"));
    fs::remove_dir_all(dir).unwrap();
}
