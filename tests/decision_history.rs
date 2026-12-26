//! Decision histories must reproduce admission, not just pass a checksum.
use pasco::decision::{Decision, DecisionHistory, history::MAX_PROPOSAL};
use pasco::digest::sha256;
use pasco::evolution::MAX_RECORDS;
use pasco::proof::VerifyFuel;
use std::fs;
use std::process::Command;

const LAW: &str = include_str!("../examples/latency.law.pasco");
const PLAN: &str = include_str!("../examples/latency.impl.pasco");

#[test]
fn rollback_restores_the_plan_and_advances_the_head() {
    let mut book = DecisionHistory::new(LAW).unwrap();
    let contract = book.contract_id();
    let anchor = book.active().impl_id();
    let first = book.head_digest();
    let original = book.encode();
    assert!(book.rollback().is_err());
    let mut budget = VerifyFuel::new(10_000);
    let result = book.try_upgrade(first, PLAN, &mut budget).unwrap();
    assert_eq!(budget.remaining() + result.verify_used, 10_000);
    let second = book.head_digest();
    assert_ne!(first, second);
    assert_eq!(contract, book.contract_id());
    assert_ne!(anchor, book.active().impl_id());
    assert_eq!(book.active().cost().work, 100);
    let upgraded = book.encode();
    assert!(DecisionHistory::open(LAW, &original, Some(second)).is_err());
    assert!(DecisionHistory::open(LAW, &upgraded, Some(first)).is_err());
    // A stale reply cannot spend the current revision's verifier balance.
    let balance = budget.remaining();
    assert_eq!(
        book.try_upgrade(first, PLAN, &mut budget).unwrap_err().code,
        3
    );
    assert_eq!(budget.remaining(), balance);
    assert_eq!(book.encode(), upgraded);
    let mut loaded = DecisionHistory::open(LAW, &upgraded, Some(second)).unwrap();
    loaded.rollback().unwrap();
    assert_eq!(loaded.revision(), 3);
    assert_eq!(loaded.contract_id(), contract);
    assert_eq!(loaded.active().impl_id(), anchor);
    assert!(![first, second].contains(&loaded.head_digest()));
    let archived = loaded.encode();
    let reopened = DecisionHistory::open(LAW, &archived, Some(loaded.head_digest())).unwrap();
    assert_eq!(reopened.encode(), archived);
    assert_eq!(reopened.active().cost().work, 3232);
}

#[test]
fn refusal_spends_only_metered_work_and_never_mutates_history() {
    let mut book = DecisionHistory::new(LAW).unwrap();
    let original = book.encode();
    let mut budget = VerifyFuel::new(8000);
    for (proposal, code) in [
        ("".to_string(), 1),
        (" ".repeat(MAX_PROPOSAL + 1), 1),
        ("implement breach = Min(batch) > 1s".into(), 1),
        ("implement breach = breach".into(), 3),
        (PLAN.replace(">= 6", ">= 5"), 2),
    ] {
        let before = budget.remaining();
        let r = book
            .try_upgrade(book.head_digest(), &proposal, &mut budget)
            .unwrap_err();
        assert_eq!(r.code, code);
        assert_eq!(before - budget.remaining(), r.verify_used);
        assert_eq!(original, book.encode());
    }
    for cap in [0, PLAN.len() - 1, PLAN.len(), PLAN.len() + 1] {
        let mut short = VerifyFuel::new(cap);
        let r = book
            .try_upgrade(book.head_digest(), PLAN, &mut short)
            .unwrap_err();
        assert_eq!(r.code, 4);
        assert_eq!(cap - short.remaining(), r.verify_used);
        assert_eq!(original, book.encode());
    }
    book.try_upgrade(book.head_digest(), PLAN, &mut budget)
        .unwrap();
    let same = book.encode();
    // A replacement cheaper than the anchor may tie the live plan.
    assert!(book.active().with_impl(PLAN).is_ok());
    assert_eq!(
        book.try_upgrade(book.head_digest(), PLAN, &mut budget)
            .unwrap_err()
            .code,
        3
    );
    assert_eq!(same, book.encode());
}

#[test]
fn canonical_replay_rejects_changed_fields_even_with_fresh_outer_checksum() {
    let mut book = DecisionHistory::new(LAW).unwrap();
    let mut budget = VerifyFuel::new(2000);
    book.try_upgrade(book.head_digest(), PLAN, &mut budget)
        .unwrap();
    book.rollback().unwrap();
    let archive = book.encode();
    let changed = LAW.replace("fixed(10)", "fixed(20)");
    assert!(DecisionHistory::open(&changed, &archive, None).is_err());
    assert!(DecisionHistory::open(&format!("# comment\n{LAW}"), &archive, None).is_ok());
    for n in 0..archive.len() {
        assert!(DecisionHistory::open(LAW, &archive[..n], None).is_err());
    }
    let payload = &archive[..archive.len() - 32];
    for i in 0..=payload.len() {
        let mut altered = payload.to_vec();
        if i == payload.len() {
            altered.push(0);
        } else {
            altered[i] ^= 1;
        }
        altered.extend(sha256(&altered).as_bytes());
        assert!(
            DecisionHistory::open(LAW, &altered, None).is_err(),
            "altered offset {i}"
        );
    }
}

#[test]
fn admission_keeps_space_for_rollback() {
    let mut book = DecisionHistory::new(LAW).unwrap();
    let mut budget = VerifyFuel::new(1_000_000);
    for _ in 0..(MAX_RECORDS - 1) / 2 {
        book.try_upgrade(book.head_digest(), PLAN, &mut budget)
            .unwrap();
        book.rollback().unwrap();
    }
    let original = book.encode();
    let result = book
        .try_upgrade(book.head_digest(), PLAN, &mut budget)
        .unwrap_err();
    assert!(result.message.contains("rollback reserve"));
    assert_eq!(book.encode(), original);
    assert!(DecisionHistory::open(LAW, &original, Some(book.head_digest())).is_ok());
}

#[test]
fn cli_pins_mutations_and_exports_reconstructed_evidence() {
    let dir = std::env::temp_dir().join(format!("pasco-plb2-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let path = dir.join("history");
    let cert = dir.join("plan.pdc");
    let run = |verb: &str, args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_pasco"))
            .args([verb, "examples/latency.law.pasco", "--logbook"])
            .arg(&path)
            .args(args)
            .output()
            .unwrap()
            .status
            .success()
    };
    let initial = DecisionHistory::new(LAW).unwrap().head_digest().to_string();
    assert!(!run("evolve", &["--expect-head", &initial]));
    assert!(!path.exists());
    assert!(run("evolve", &[]));
    let upgraded = fs::read(&path).unwrap();
    let head = DecisionHistory::open(LAW, &upgraded, None)
        .unwrap()
        .head_digest()
        .to_string();
    for verb in ["verify", "rollback", "evolve"] {
        assert!(!run(verb, &["--expect-head", &initial]));
        assert_eq!(fs::read(&path).unwrap(), upgraded);
    }
    let export = ["--expect-head", &head, "--out", cert.to_str().unwrap()];
    assert!(run("verify", &export));
    assert!(!run("verify", &export));
    let reference = Decision::compile(LAW).unwrap().with_impl(PLAN).unwrap();
    assert_eq!(fs::read(&cert).unwrap(), reference.certificate().unwrap());
    assert!(!run("rollback", &export));
    assert!(run("rollback", &["--expect-head", &head]));
    let rolled = fs::read(&path).unwrap();
    let pin = DecisionHistory::open(LAW, &rolled, None)
        .unwrap()
        .head_digest()
        .to_string();
    assert!(run(
        "evolve",
        &[
            "--expect-head",
            &pin,
            "--impl",
            "examples/latency.impl.pasco"
        ]
    ));
    assert!(!run("verify", &["--expect-head", &head]));
    fs::remove_dir_all(dir).unwrap();
}
