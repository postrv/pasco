use pasco::decision::{
    Decision,
    cases::{MAX_CASES, MAX_SEARCH_WORK, MAX_VARIANTS, Outcome},
};
use std::process::Command;

fn law(expression: &str, n: usize) -> Decision {
    Decision::compile(&format!(
        "service Changes {{ input batch: Batch<u16,{n}>
         law accept = {expression}
         grant {{ fuel <= 30000 cost oblivious domain review {{ observe accept; quota 1 }} }}
         emit review <- accept
         evolve {{ preserves exact_output improves work verify <= 256000 }} }}"
    ))
    .unwrap()
}

#[test]
fn reported_cases_replay_the_specific_change() {
    let d = law("Min(batch) >= 3 && Max(batch) >= 2", 3);
    let suite = d.cases(None, MAX_CASES, None).unwrap();
    assert!(!suite.truncated);
    assert_eq!(suite.coverage.variants.len(), 11);
    assert_eq!(suite.coverage.omitted, 0);
    // Representatives of all intervals induced by the original and edited tests.
    let eval = |xs: &[u64], term, change| {
        let (mut left, mut right) = ((3, 3), (2, 1));
        let (t, k) = if term == 0 { &mut left } else { &mut right };
        match change {
            "threshold-1" => *t -= 1,
            "threshold+1" => *t += 1,
            "count-1" => *k -= 1,
            "count+1" => *k += 1,
            _ => (),
        }
        let hit = |(t, k)| xs.iter().filter(|&&x| x >= t).count() >= k;
        match change {
            "swap-and-or" => hit(left) || hit(right),
            "drop-left" => hit(right),
            "drop-right" => hit(left),
            _ => hit(left) && hit(right),
        }
    };
    for v in &suite.coverage.variants {
        let differs = |xs: &[u64]| eval(xs, v.term, v.change) != eval(xs, 0, "");
        match v.outcome {
            Outcome::Detected(id) => {
                let c = suite.cases.iter().find(|c| c.id == id).unwrap();
                assert!(differs(&c.input));
            }
            Outcome::Equivalent => {
                for a in 0..=4 {
                    for b in 0..=4 {
                        for c in 0..=4 {
                            assert!(!differs(&[a, b, c]));
                        }
                    }
                }
            }
            other => panic!("unexpected {other:?}"),
        }
    }
    assert!(
        suite
            .coverage
            .variants
            .iter()
            .any(|v| v.outcome == Outcome::Equivalent)
    );
}

#[test]
fn bounded_reports_distinguish_misses_exhaustion_and_omissions() {
    let d = law("Min(batch) >= 3 && Max(batch) >= 2", 3);
    let suite = d.cases(None, 1, None).unwrap();
    assert!(suite.truncated);
    assert!(
        suite
            .coverage
            .variants
            .iter()
            .any(|v| v.outcome == Outcome::Missed)
    );
    // Independent atoms give exponentially many feasible assignments.
    let clauses = (1..=64)
        .map(|i| format!("CountAtLeast(batch,{i}) >= {}", 65 - i))
        .collect::<Vec<_>>();
    let d = law(&clauses.join(" && "), 64);
    let suite = d.cases(None, 1, None).unwrap();
    assert_eq!(suite.coverage.variants.len(), MAX_VARIANTS);
    assert_eq!(suite.coverage.omitted, 64 * 4 + 63 * 3 - MAX_VARIANTS);
    assert!(suite.coverage.search_work <= MAX_SEARCH_WORK);
    assert!(
        suite
            .coverage
            .variants
            .iter()
            .any(|v| v.outcome == Outcome::Unresolved)
    );
}

#[test]
fn cli_reports_coverage_separately_from_cases() {
    let run = |flags: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_pasco"))
            .args(["cases", "examples/evaluation.law.pasco", "--mutations"])
            .args(flags)
            .output()
            .unwrap()
    };
    let full = run(&[]);
    assert!(full.status.success());
    let json = String::from_utf8(full.stdout).unwrap();
    assert_eq!(json.lines().count(), 1);
    assert!(json.contains(r#""schema":"pasco.mutations/v1""#));
    assert!(json.contains(r#""detected":11,"missed":0,"equivalent":0,"unresolved":0"#));
    let small = run(&["--limit", "1"]);
    assert!(small.status.success());
    assert!(
        String::from_utf8(small.stdout)
            .unwrap()
            .contains(r#""status":"missed""#)
    );
    for flag in ["--jsonl", "--mutations"] {
        let invalid = run(&[flag]);
        assert!(!invalid.status.success());
        assert!(invalid.stdout.is_empty());
    }
}
