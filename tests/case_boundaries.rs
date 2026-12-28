//! Compare law-only fixtures with small, independent implementations of the gates.
use pasco::decision::{Decision, cases::MAX_CASES};

fn gate(expression: &str) -> Decision {
    Decision::compile(&format!(
        "service Small {{ input batch: Batch<u16,3>
         law accept = {expression}
         grant {{ fuel <= 100 cost oblivious domain review {{ observe accept; quota 1 }} }}
         emit review <- accept
         evolve {{ preserves exact_output improves work verify <= 4000 }} }}"
    ))
    .unwrap()
}

#[test]
fn single_edits_match_exhaustive_search_with_masked_clauses() {
    // Every reading above 5 behaves like 5 under these comparisons, including
    // all the edits. These 6^3 ordered windows cover the whole quotient domain.
    let mut windows = Vec::new();
    for a in 0..=5 {
        for b in 0..=5 {
            for c in 0..=5 {
                windows.push([a, b, c]);
            }
        }
    }
    for (expression, use_or, bound, threshold) in [
        ("!(Min(batch) < 2 || CountBelow(batch, 4) > 1)", false, 2, 4),
        ("Max(batch) >= 4 || CountAtLeast(batch, 2) >= 2", true, 4, 2),
        // With the cutoffs swapped, the count clause is redundant. These
        // also exercise edits for which there is no distinguishing input.
        (
            "Min(batch) >= 4 && CountAtLeast(batch, 2) >= 2",
            false,
            4,
            2,
        ),
        ("Max(batch) >= 2 || CountAtLeast(batch, 4) >= 2", true, 2, 4),
    ] {
        let law = gate(expression);
        let suite = law.cases(None, MAX_CASES, None).unwrap();
        assert!(!suite.truncated);
        let clauses = |xs: &[u64], limit, cutoff, needed| {
            let enough = xs.iter().filter(|&&x| x >= cutoff).count() >= needed;
            let edge = if use_or {
                xs.iter().any(|&x| x >= limit)
            } else {
                xs.iter().all(|&x| x >= limit)
            };
            (edge, enough)
        };
        let evaluate = |xs: &[u64], limit, cutoff, needed| {
            let (edge, enough) = clauses(xs, limit, cutoff, needed);
            if use_or {
                edge || enough
            } else {
                edge && enough
            }
        };
        // Every realizable pair catches any changed Boolean combination
        // that differs there, including accidentally dropping either term.
        let observed: std::collections::HashSet<_> = suite
            .cases
            .iter()
            .map(|c| clauses(&c.input, bound, threshold, 2))
            .collect();
        for xs in &windows {
            assert!(observed.contains(&clauses(xs, bound, threshold, 2)));
            assert_eq!(
                law.evaluate(xs, &mut pasco::Fuel::new(law.fuel_limit()))
                    .unwrap(),
                [evaluate(xs, bound, threshold, 2)]
            );
        }
        for case in &suite.cases {
            assert_eq!(case.expected, [evaluate(&case.input, bound, threshold, 2)]);
        }
        for (limit, cutoff, needed) in [
            (bound - 1, threshold, 2),
            (bound + 1, threshold, 2),
            (bound, threshold - 1, 2),
            (bound, threshold + 1, 2),
            (bound, threshold, 1),
            (bound, threshold, 3),
        ] {
            let differs = |xs: &[u64]| {
                evaluate(xs, limit, cutoff, needed) != evaluate(xs, bound, threshold, 2)
            };
            assert_eq!(
                suite.cases.iter().any(|c| differs(&c.input)),
                windows.iter().any(|xs| differs(xs)),
                "{expression} with bound {limit}, threshold {cutoff}, count {needed}"
            );
        }
    }
}

#[test]
fn zero_and_u64_maximum_are_distinguishable_even_with_repeated_outputs() {
    let law = Decision::compile(
        "service Edges { input batch: Batch<u64,3>
         law inside = Min(batch) > 0 && Max(batch) < 18446744073709551615
         law outside = !inside
         grant { fuel <= 100 cost oblivious domain review { observe inside; quota 3 } }
         emit review <- inside, outside, inside
         evolve { preserves exact_output improves work verify <= 4000 } }",
    )
    .unwrap();
    let suite = law.cases(None, MAX_CASES, None).unwrap();
    assert!(!suite.truncated);
    assert_eq!(suite.outputs, ["inside", "outside", "inside"]);
    for c in &suite.cases {
        let valid = !c.input.contains(&0) && !c.input.contains(&u64::MAX);
        assert_eq!(c.expected, [valid, !valid, valid]);
    }
    for (lower, upper) in [
        (0, u64::MAX - 1),
        (2, u64::MAX - 1),
        (1, u64::MAX - 2),
        (1, u64::MAX),
    ] {
        assert!(
            suite
                .cases
                .iter()
                .any(|c| c.input.iter().all(|x| (lower..=upper).contains(x)) != c.expected[0])
        );
    }
}

#[test]
fn evaluation_gate_exposes_skipped_floor_checks_without_a_proposal() {
    let law = Decision::compile(include_str!("../examples/evaluation.law.pasco")).unwrap();
    let suite = law.cases(Some("release"), 32, None).unwrap();
    assert!(!suite.truncated);
    for required in [94, 96] {
        assert!(suite.cases.iter().any(|c| {
            let enough = c.input.iter().filter(|&&x| x >= 80).count() >= required;
            let actual = enough && c.input.iter().all(|&x| x >= 40);
            actual != c.expected[0]
        }));
    }
    for skipped in [0, 49, 99] {
        assert!(
            suite.cases.iter().any(|c| {
                c.input[skipped] == 39
                    && c.input.iter().filter(|&&x| x < 40).count() == 1
                    && c.input.iter().filter(|&&x| x >= 80).count() >= 95
                    && c.expected == [false]
            }),
            "missing a decisive 39 at index {skipped}"
        );
    }
}
