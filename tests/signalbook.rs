use pasco::frontend::{Program, compile, compile_program};
use pasco::proof::VerifyFuel;
use pasco::protocol::Decision;
use pasco::selection::FlockSession;
use pasco::tags::{RuntimeFlock, Sheep, Tag};
use pasco::{Arena, Fuel};
use std::process::Command;
const HARVEST: &str = include_str!("../examples/harvest.pasco");
const FLOCK: &str = include_str!("../examples/flock.pasco");
const CLI: &str = env!("CARGO_BIN_EXE_pasco");

#[test]
fn refinements_must_be_closed_bounded_and_below_their_ceiling() {
    let graph = compile(HARVEST).unwrap();
    assert_eq!(graph.cost().work, 498);
    assert_eq!(graph.outputs().len(), 9);
    for (from, to) in [
        ("= Diff(x)", "= Max(x)"),
        ("= Diff(x)", "= Diff(Extrema(batch))"),
        ("= Diff(x)", "= Gap(x)"),
        ("= Diff(x)", "= Diff(y)"),
        ("Review(Extrema(batch))", "Review(Diff(Extrema(batch)))"),
        ("SpreadFlag(Gap(x), 10)", "WithinRange(Gap(x), 10)"),
        ("observe Sorted", "observe Extrema"),
        ("TopK(batch, 2)", "TopK(batch, 5)"),
        ("TopK(batch, 2)", "TopK(batch, 0)"),
        ("Sorted(batch)", "OrderStatistic(batch,4)"),
        ("fuel <= 498", "fuel <= 497"),
    ] {
        assert!(compile(&HARVEST.replace(from, to)).is_err(), "{to}");
    }
    let mut text = String::from("theory A0(x) from Extrema observe Extrema = Identity(x)\n");
    for i in 0..6 {
        text.push_str(&format!(
            "theory A{}(x) from Extrema observe Extrema = A{i}(A{i}(x))\n",
            i + 1
        ));
    }
    assert!(compile(&(text + HARVEST)).is_err());
}

#[test]
fn ordered_slots_and_aggregates_survive_sharing() {
    let result = Command::new(CLI)
        .args(["run", "examples/harvest.pasco", "--batch", "1,50,65535,42"])
        .output()
        .unwrap();
    assert!(result.status.success());
    let lines = String::from_utf8(result.stdout).unwrap();
    let values: Vec<_> = lines
        .lines()
        .filter_map(|line| line.split_once(" = ").map(|v| v.1))
        .collect();
    assert_eq!(
        values,
        [
            "1 kg", "42 kg", "50 kg", "65535 kg", "65535 kg", "50 kg", "2", "65535 kg", "true"
        ]
    );
    let out = Command::new(CLI)
        .args(["evolve", "examples/harvest.pasco"])
        .output()
        .unwrap();
    assert!(out.status.success());
    assert!(String::from_utf8_lossy(&out.stdout).contains("work 338"));
}

#[test]
fn tagged_contracts_are_owner_only_and_charge_the_input_copy() {
    for (from, to) in [
        ("31", "30"),
        ("oblivious", "adaptive"),
        ("emit owner", "emit yard"),
        ("quota 0", "quota 1"),
        ("Canonical(batch)", "Independent(batch)"),
        ("Flock<16>", "Flock<0>"),
    ] {
        assert!(compile_program(&FLOCK.replace(from, to)).is_err(), "{to}");
    }
    let bad = Command::new(CLI)
        .args(["run", "examples/flock.pasco", "--batch", &"1:4 ".repeat(16)])
        .output()
        .unwrap();
    assert!(!bad.status.success());
    assert!(!String::from_utf8_lossy(&bad.stderr).contains("1:4"));
}

#[test]
fn tagged_lemmas_are_scoped_metered_replayable_and_reused_after_rollback() {
    for kind in ["Canonical", "Independent"] {
        let Program::Flock(source) = compile_program(&FLOCK.replace("Canonical", kind)).unwrap()
        else {
            panic!()
        };
        let mut s = FlockSession::open(&source, None).unwrap();
        let start = s.head();
        let mut budget = VerifyFuel::new(10000);
        let next = |s: &FlockSession| {
            s.request(Decision::Initial)
                .unwrap()
                .propose()
                .unwrap()
                .unwrap()
        };
        let lemma = next(&s);
        assert!(s.submit(&mut VerifyFuel::new(1), &lemma).is_err());
        assert_eq!(s.head(), start);
        s.submit(&mut budget, &lemma).unwrap();
        let registered = s.head();
        assert!(s.submit(&mut budget, &lemma).is_err());
        assert_eq!(s.head(), registered);
        let bytes = s.encode().unwrap();
        let mut s = FlockSession::open(&source, Some(&bytes)).unwrap();
        let upgrade = next(&s);
        s.submit(&mut budget, &upgrade).unwrap();
        assert_eq!(s.head().revision, 3);
        assert_eq!(s.cost().depth, 4);
        let sheep: Vec<_> = (1..=16)
            .rev()
            .map(|i| Sheep {
                tag: Tag(i),
                kg: if i % 5 == 0 { 3 } else { 50 },
            })
            .collect();
        let input = RuntimeFlock::try_from(sheep).unwrap();
        let run = |s: &FlockSession| {
            s.run_in(&input, &mut Arena::try_new(16).unwrap(), &mut Fuel::new(31))
                .unwrap()
        };
        assert_eq!(run(&s), Tag(5));
        s.rollback().unwrap();
        assert_eq!(s.cost().depth, 15);
        assert_eq!(run(&s), Tag(5));
        let bytes = s.encode().unwrap();
        let mut s = FlockSession::open(&source, Some(&bytes)).unwrap();
        s.submit(&mut budget, &next(&s)).unwrap();
        assert_eq!((s.head().revision, s.cost().depth, run(&s)), (5, 4, Tag(5)));
        let Program::Flock(other) = compile_program(&FLOCK.replace("2000", "1999")).unwrap() else {
            panic!()
        };
        assert!(FlockSession::open(&other, Some(&bytes)).is_err());
    }
}
