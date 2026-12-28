//! Cross-check the bounded decision procedures against concrete windows.
use pasco::Fuel;
use pasco::decision::{Decision, review};
use pasco::diff::compare;
use std::process::Command;

const LATENCY: &str = include_str!("../examples/latency.law.pasco");
const COUNT: &str = include_str!("../examples/latency.impl.pasco");
const GATE: &str = include_str!("../examples/evaluation.law.pasco");
const FLOOR: &str = include_str!("../examples/evaluation.impl.pasco");

fn law(ty: &str, body: &str) -> String {
    format!(
        "service Test {{ input batch: Batch<{ty},3> law flag = {body}
    grant {{ fuel <= 3000 cost oblivious domain release {{ observe flag; quota 1 }} }}
    emit release <- flag evolve {{ preserves exact_output improves work verify <= 4000 }} }}"
    )
}
fn eval(d: &Decision, xs: &[u64]) -> bool {
    let mut fuel = Fuel::new(d.cost().work);
    let result = d.evaluate(xs, &mut fuel).unwrap();
    assert_eq!(fuel.remaining(), 0);
    result[0]
}
#[test]
fn immutable_contract_and_replayable_windows() {
    for (src, imp, before, after) in [(LATENCY, COUNT, 3232, 100), (GATE, FLOOR, 1716, 200)] {
        let d = Decision::compile(src).unwrap();
        let new = d.with_impl(imp).unwrap();
        assert_eq!(new.contract_id(), d.contract_id());
        assert_ne!(new.impl_id(), d.impl_id());
        assert_eq!((d.cost().work, new.cost().work), (before, after));
        assert_eq!(&new.certificate().unwrap()[..4], b"PDC1");
        for i in 0..=100 {
            let xs = (0..100)
                .map(|j| if j < i { 201 } else { 200 })
                .collect::<Vec<_>>();
            assert_eq!(eval(&d, &xs), eval(&new, &xs));
            if src == LATENCY {
                assert_eq!(eval(&new, &xs), i >= 6);
            }
        }
    }
    for k in [0, 5, 7, 101] {
        let err = review(LATENCY, &COUNT.replace(">= 6", &format!(">= {k}")));
        assert_eq!(err.code, 2);
        let xs = err.witness.unwrap();
        let a = eval(&Decision::compile(LATENCY).unwrap(), &xs);
        let b = xs.iter().filter(|&&x| x >= 201).count() >= k;
        assert_ne!(a, b);
        assert_eq!(err.original, Some(a.to_string()));
        assert_eq!(err.proposed, Some(b.to_string()));
    }
}

#[test]
fn machine_boundaries_never_wrap() {
    for (ty, m) in [
        ("u16", u16::MAX as u64),
        ("u32", u32::MAX as u64),
        ("u64", u64::MAX),
    ] {
        for (expression, b) in [
            (format!("Max(batch) > {m}"), false),
            (format!("Min(batch) <= {m}"), true),
            (format!("CountAtLeast(batch, {m}) > {}", u64::MAX), false),
            ("CountBelow(batch, 0) == 0".into(), true),
            ("Max(batch) < 0".into(), false),
            ("Min(batch) >= 0".into(), true),
        ] {
            let base = law(ty, &expression);
            let d = Decision::compile(&base).unwrap();
            assert_eq!(eval(&d, &[m, m, m]), b);
            assert_eq!(review(&base, &format!("implement flag = {b}")).code, 0);
        }
        let expr = format!("OrderStatistic(batch, 1) >= {m}");
        let d = Decision::compile(&law(ty, &expr)).unwrap();
        assert!(!eval(&d, &[0, m, m - 1]));
        assert!(eval(&d, &[m, 0, m]));
    }
}

#[test]
fn compare_with_exhaustive_small_domain() {
    // Each threshold bucket has a representative in 0..=3.
    let forms = [
        "OrderStatistic(batch,1) >= 2",
        "CountAtLeast(batch,2) >= 2",
        "CountBelow(batch,2) <= 1",
        "Min(batch) > 1",
        "Max(batch) <= 2",
        "!(Max(batch) >= 3 || Min(batch) < 1)",
        "Min(batch) >= 1 && Max(batch) < 3",
        "CountAtLeast(batch,1) == 2",
        "CountBelow(batch,1) != 1",
        "true",
        "false",
        "Min(batch) >= 2 || Max(batch) > 0",
    ];
    let compiled: Vec<_> = forms
        .iter()
        .map(|f| Decision::compile(&law("u16", f)).unwrap())
        .collect();
    for (a, fa) in forms.iter().enumerate() {
        for (b, fb) in forms.iter().enumerate() {
            let equivalent = (0..64).all(|i| {
                let xs = [i / 16, i / 4 % 4, i % 4];
                eval(&compiled[a], &xs) == eval(&compiled[b], &xs)
            });
            let r = review(&law("u16", fa), &format!("implement flag = {fb}"));
            assert_eq!(r.code, if equivalent { 0 } else { 2 }, "{fa}, {fb} {r:?}");
            // Force the same comparison through PDC2 by adding a separate
            // domain covering all nine nontrivial tests for this batch.
            let views = (1..=3)
                .flat_map(|t| (1..=3).map(move |k| format!("CountAtLeast(batch,{t}) >= {k}")))
                .collect::<Vec<_>>()
                .join(", ");
            let expanded = law("u16", fa).replace(
                "domain release",
                &format!("domain audit {{ observe {views}; quota 0 }} domain release"),
            );
            let v2 = review(&expanded, &format!("implement flag = {fb}"));
            assert_eq!(r.code, v2.code, "{fa}, {fb} {v2:?}");
            if let Some(ref x) = v2.witness {
                assert_ne!(eval(&compiled[a], x), eval(&compiled[b], x));
            }
            if let Some(ref x) = r.witness {
                assert_ne!(eval(&compiled[a], x), eval(&compiled[b], x));
                if let Some(y) = r.second_witness {
                    assert_eq!(eval(&compiled[a], x), eval(&compiled[a], &y));
                    assert_ne!(eval(&compiled[b], x), eval(&compiled[b], &y));
                }
            }
        }
    }
}

#[test]
fn correlations_and_disclosure_are_distinct_from_equality() {
    let correlated = LATENCY
        .replace("3232", "6464")
        .replace(">= 201ms", ">= 201ms && OrderStatistic(batch,98) >= 100ms");
    assert_eq!(review(&correlated, COUNT).code, 0);
    let neg = review(
        LATENCY,
        &format!("implement breach = !({})", COUNT.split_once('=').unwrap().1),
    );
    assert_eq!(neg.code, 2);
    assert!(neg.second_witness.is_none());
    let exposed = GATE
        .replace("emit release <- pass", "emit release <- enough, floor")
        .replace("quota 1", "quota 2");
    assert!(Decision::compile(&exposed).is_err());
    let r = compare(GATE, &exposed);
    assert_eq!(r.code, 3);
    let (x, y) = (r.witness.unwrap(), r.second_witness.unwrap());
    let gate = Decision::compile(GATE).unwrap();
    assert_eq!(eval(&gate, &x), eval(&gate, &y));
    let allowed =
        Decision::compile(&exposed.replace("observe pass", "observe enough, floor")).unwrap();
    assert_ne!(
        allowed.evaluate(&x, &mut Fuel::new(1800)),
        allowed.evaluate(&y, &mut Fuel::new(1800))
    );
    assert_eq!(compare(GATE, &GATE.replace("fixed(1)", "fixed(2)")).code, 3);
}

#[test]
fn budgets_and_untrusted_parser_limits() {
    assert_eq!(review(&LATENCY.replace("2000", "1"), COUNT).code, 4);
    assert_eq!(
        review(
            LATENCY,
            &format!("implement breach = {}true", "!".repeat(1000))
        )
        .code,
        1
    );
    for src in [
        "",
        "implement bad = true",
        "implement breach = true; grant {}",
        "implement breach = Min(batch) > 200us",
        "implement breach = false implement breach = true",
        "implement breach = OrderStatistic(batch,100) >= 0ms",
        "implement breach = Max(batch) > 4294967296ms",
        "implement breach = CountAtLeast(batch, 2ms) >= 2ms",
    ] {
        assert_eq!(review(LATENCY, src).code, 1, "{src}");
    }
    let high = Decision::compile(LATENCY).unwrap();
    assert!(high.evaluate(&[1; 99], &mut Fuel::new(3232)).is_err());
    assert!(
        high.evaluate(&[u64::MAX; 100], &mut Fuel::new(3232))
            .is_err()
    );
    let mut short = Fuel::new(3231);
    assert!(high.evaluate(&[1; 100], &mut short).is_err());
    assert_eq!(short.remaining(), 3231);
}

#[test]
fn split_cli_checks_without_any_private_data() {
    let bin = env!("CARGO_BIN_EXE_pasco");
    let report = Command::new(bin)
        .args([
            "diff",
            "--json",
            "--law",
            "examples/latency.law.pasco",
            "--impl",
            "examples/latency.impl.pasco",
        ])
        .output()
        .unwrap();
    assert!(report.status.success());
    assert!(
        String::from_utf8(report.stdout)
            .unwrap()
            .contains("\"improves\":true")
    );
    let run = Command::new(bin)
        .args([
            "run",
            "examples/latency.law.pasco",
            "--impl",
            "examples/latency.impl.pasco",
            "--batch",
        ])
        .args(["201"; 100])
        .output()
        .unwrap();
    assert!(run.status.success());
    assert!(
        String::from_utf8(run.stdout)
            .unwrap()
            .contains("breach = true")
    );
}

#[test]
fn family_detection_and_budget_priority() {
    let farm = include_str!("../examples/farm.pasco").replace("root", "input");
    assert_eq!(compare(&farm, &farm).code, 0);
    assert_eq!(compare(&farm, LATENCY).code, 3);
    assert_eq!(compare(LATENCY, &farm).code, 3);
    let easy = LATENCY
        .replace("OrderStatistic(batch, 94) >= 201ms", "true")
        .replace("2000", "36");
    assert_eq!(review(&easy, COUNT).code, 2);
}

#[test]
fn whole_file_review_protects_the_grant_and_split_review_checks_the_algorithm() {
    // Changing the contract encoding for theories must preserve existing
    // pins for a service that declares none.
    assert_eq!(
        Decision::compile(LATENCY)
            .unwrap()
            .contract_id()
            .to_string(),
        "921db1781f7139decb47f5cf5a6cc9fd5334cf1c1c566c413d560a38b6ef1fa5"
    );
    let same_view = LATENCY.replace(
        "OrderStatistic(batch, 94) >= 201ms",
        "CountAtLeast(batch, 201ms) >= 6",
    );
    // The named law itself is also the observation grant. Replacing that
    // definition in an owner file needs review even when it is equivalent.
    assert_eq!(compare(LATENCY, &same_view).code, 3);
    assert_eq!(review(LATENCY, COUNT).code, 0);
    // An independent fixed grant still leaves the named reference law
    // owner-controlled. Only a split-file proposal may replace its execution.
    let fixed = |s: &str| s.replace("observe breach", "observe CountAtLeast(batch, 201ms) >= 6");
    let report = compare(&fixed(LATENCY), &fixed(&same_view));
    assert_eq!(report.code, 3);
    assert_eq!(report.policy_changes, ["theories or helper laws"]);
    let approved = review(&fixed(LATENCY), COUNT);
    assert_eq!(approved.code, 0);
    assert_eq!(approved.improves, Some(true));
}

#[test]
fn nested_tautologies_prune_impossible_rows_but_respect_the_search_bound() {
    let base = law("u64", "true")
        .replace("3000", "10000")
        .replace("4000", "256000");
    // The maximum crosses these ordered thresholds in only n+1 ways.
    // PDC2 can explore all of them, including at the 16-atom boundary.
    // PDC3 cannot use search to equate true with true || conditions.
    for (n, code) in [(14, 0), (15, 0), (16, 0), (17, 4)] {
        let conditions = (1..=n)
            .map(|i| format!("Max(batch) >= {i}"))
            .collect::<Vec<_>>()
            .join(" || ");
        let r = review(&base, &format!("implement flag = true || {conditions}"));
        assert_eq!(r.code, code, "{r:?}");
        assert!(r.verify_used <= r.verify_limit.unwrap());
        assert!(r.witness.is_none());
    }
}
