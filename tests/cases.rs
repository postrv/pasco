use pasco::Fuel;
use pasco::decision::{
    Decision,
    cases::{MAX_CASES, MAX_READINGS},
};
use std::collections::HashSet;
use std::process::Command;

const LATENCY: &str = include_str!("../examples/latency.law.pasco");
const COUNT: &str = include_str!("../examples/latency.impl.pasco");

#[test]
fn every_example_replays_and_the_oracle_survives_replacement() {
    for (law, proposal) in [
        (LATENCY, COUNT),
        (
            include_str!("../examples/evaluation.law.pasco"),
            include_str!("../examples/evaluation.impl.pasco"),
        ),
        (
            include_str!("../examples/quality.law.pasco"),
            include_str!("../examples/quality.impl.pasco"),
        ),
    ] {
        let d = Decision::compile(law).unwrap();
        let cases = d.cases(None, MAX_CASES, None).unwrap();
        assert!(!cases.truncated);
        assert_eq!(
            cases,
            d.with_impl(proposal)
                .unwrap()
                .cases(Some("release"), MAX_CASES, Some(proposal))
                .unwrap()
        );
        let mut seen = HashSet::new();
        for c in cases.cases {
            assert!(seen.insert(c.id));
            assert_eq!(
                d.evaluate(&c.input, &mut Fuel::new(d.fuel_limit()))
                    .unwrap(),
                c.expected
            );
        }
    }
}

#[test]
fn both_sides_of_a_disclosure_have_stable_recipient_scoped_ids() {
    let d = Decision::compile(LATENCY).unwrap();
    let bad = COUNT.replace(">= 6", ">= 5");
    let suite = d.cases(None, 2, Some(&bad)).unwrap();
    assert!(suite.truncated);
    let [a, b] = suite.cases.as_slice() else {
        panic!()
    };
    assert_ne!(a.input, b.input);
    assert_eq!(a.expected, b.expected);
    assert_eq!(a.input.iter().filter(|&&x| x >= 201).count(), 5);
    assert_eq!(a.expected, [false]);
    assert!(d.cases(None, 1, Some(&bad)).is_err());
    let ordinary = d.cases(None, MAX_CASES, None).unwrap();
    assert!(
        ordinary
            .cases
            .iter()
            .any(|c| c.id == a.id && c.input == a.input)
    );
    let opposite = d
        .cases(None, 1, Some("implement breach = !breach"))
        .unwrap();
    assert_eq!(opposite.cases[0].reason, "implementation counterexample");
    assert!(d.cases(None, 2, Some("oops")).is_err());
    assert!(d.cases(None, 0, None).is_err());
    assert!(d.cases(None, MAX_CASES + 1, None).is_err());
    let prefix = d.cases(None, ordinary.cases.len(), None).unwrap();
    assert_eq!(prefix, ordinary);
    assert!(
        d.cases(None, ordinary.cases.len() - 1, None)
            .unwrap()
            .truncated
    );
}

#[test]
fn only_one_recipient_in_slot_order_including_repeated_names() {
    let law = "service Mixed { input batch: Batch<u64,3>
        law allow = Max(batch) >= 18446744073709551615
        law secret = CountBelow(batch, 9) == 2
        law zero = Min(batch) == 0
        grant { fuel <= 100 cost oblivious
          domain admin { observe secret; quota 1 }
          domain public { observe allow, zero; quota 3 }
          domain unused { observe true; quota 0 } }
        emit public <- allow
        emit admin <- secret
        emit public <- zero, allow
        evolve { preserves exact_output improves work verify <= 8000 } }";
    let d = Decision::compile(law).unwrap();
    for name in [None, Some("unused"), Some("bogus")] {
        assert!(d.cases(name, 8, None).is_err());
    }
    let s = d.cases(Some("public"), MAX_CASES, None).unwrap();
    let other = d.cases(Some("admin"), MAX_CASES, None).unwrap();
    assert_ne!(s.cases[0].id, other.cases[0].id);
    assert_eq!(s.outputs, ["allow", "zero", "allow"]);
    assert_eq!(s.cases[1].input, [u64::MAX; 3]);
    let mut patterns = HashSet::new();
    for c in s.cases {
        assert_eq!(
            c.expected,
            [
                c.input.contains(&u64::MAX),
                c.input.contains(&0),
                c.input.contains(&u64::MAX)
            ]
        );
        patterns.insert(c.expected);
    }
    assert_eq!(patterns.len(), 4);
    let bad = "implement allow = allow implement secret = !secret implement zero = zero";
    assert!(d.cases(Some("public"), 8, Some(bad)).is_err());
}

#[test]
fn wide_windows_respect_total_reading_limit() {
    let tests = (1..=7)
        .map(|i| format!("CountAtLeast(batch, {i}) >= {}", 10 - i))
        .collect::<Vec<_>>()
        .join(" || ");
    let d = Decision::compile(&format!(
        "service Wide {{ input batch: Batch<u64,4096>
        law any = {tests}
        grant {{ fuel <= 30000 cost oblivious domain out {{ observe any; quota 1 }} }}
        emit out <- any evolve {{ preserves exact_output improves work verify <= 256000 }} }}"
    ))
    .unwrap();
    let suite = d.cases(None, MAX_CASES, None).unwrap();
    assert!(suite.truncated);
    assert_eq!(suite.cases.len() * 4096, MAX_READINGS);
}

#[test]
fn cli_rejects_invalid_requests_before_writing_and_announces_truncation() {
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_pasco"))
            .args(["cases", "examples/latency.law.pasco"])
            .args(args)
            .output()
            .unwrap()
    };
    for args in [
        &[][..],
        &["--jsonl", "--jsonl"],
        &["--jsonl", "--limit", "0"],
        &["--jsonl", "--limit", "-1"],
        &["--jsonl", "--recipient", "owner"],
        &["--jsonl", "--batch", "1"],
        &["--jsonl", "--impl", "examples/farm.pasco"],
    ] {
        let output = run(args);
        assert!(!output.status.success());
        assert!(output.stdout.is_empty());
    }
    let output = run(&["--limit", "1", "--jsonl"]);
    assert!(output.status.success());
    assert!(
        String::from_utf8(output.stderr)
            .unwrap()
            .contains("truncated")
    );
    let text = String::from_utf8(output.stdout).unwrap();
    assert_eq!(text.lines().count(), 1);
    assert!(text.contains("\"truncated\":true"));
}

#[test]
fn minimum_cases_expose_an_order_dependent_first_reading() {
    let d = Decision::compile(
        "service MinTest { input batch: Batch<u16,3>
        law enough = Min(batch) >= 4
        grant { fuel <= 3 cost oblivious domain out { observe enough; quota 1 } }
        emit out <- enough evolve { preserves exact_output improves work verify <= 2000 } }",
    )
    .unwrap();
    let suite = d.cases(None, MAX_CASES, None).unwrap();
    assert!(
        suite
            .cases
            .iter()
            .any(|c| c.input == [4, 4, 3] && c.expected == [false])
    );
}

#[test]
fn nested_cases_span_multiple_formulas_and_more_than_a_machine_word() {
    let gate = |start| {
        (start..start + 64)
            .map(|t| format!("Max(batch) >= {t}"))
            .collect::<Vec<_>>()
            .join(" && ")
    };
    let law = format!(
        "service Wide {{ input batch: Batch<u16,1>
        law a = {} law b = {}
        grant {{ fuel <= 192 cost oblivious domain out {{ observe a, b; quota 3 }} }}
        emit out <- a, b, a evolve {{ preserves exact_output improves work verify <= 256000 }} }}",
        gate(1),
        gate(65)
    );
    let d = Decision::compile(&law).unwrap();
    assert!(d.certificate().unwrap().starts_with(b"PDC3"));
    let suite = d.cases(None, MAX_CASES, None).unwrap();
    // The 129 feasible rows all duplicate boundary cases. Exhausting this
    // generator must finish, including when the last unique case just fits.
    assert_eq!(suite.cases.len(), 130);
    assert!(!suite.truncated);
    assert_eq!(d.cases(None, 130, None).unwrap(), suite);
    for case in &suite.cases {
        let x = case.input[0];
        assert_eq!(case.expected, [x >= 64, x >= 128, x >= 64]);
    }
    let prefix = d.cases(None, 129, None).unwrap();
    assert!(prefix.truncated);
    assert_eq!(prefix.cases, suite.cases[..129]);
}

#[test]
fn independent_patterns_stop_after_the_requested_prefix() {
    let tests = (1..=32)
        .map(|i| format!("CountAtLeast(batch, {i}) >= {}", 33 - i))
        .collect::<Vec<_>>()
        .join(" && ");
    let law = format!(
        "service Many {{ input batch: Batch<u16,32>
        law all = {tests}
        grant {{ fuel <= 1024 cost oblivious domain out {{ observe all; quota 1 }} }}
        emit out <- all evolve {{ preserves exact_output improves work verify <= 256000 }} }}"
    );
    let d = Decision::compile(&law).unwrap();
    let suite = d.cases(None, MAX_CASES, None).unwrap();
    assert!(suite.truncated);
    assert_eq!(suite.cases.len(), MAX_CASES);
    assert!(
        suite
            .cases
            .last()
            .unwrap()
            .reason
            .starts_with("joint threshold pattern 0x")
    );
    for c in &suite.cases {
        assert_eq!(
            c.expected,
            d.evaluate(&c.input, &mut Fuel::new(1024)).unwrap()
        );
    }
}
