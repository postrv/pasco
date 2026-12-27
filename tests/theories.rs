use pasco::Fuel;
use pasco::decision::{Decision, DecisionHistory, review};
use pasco::diff::compare;
use pasco::evolution::Cost;

const QUALITY: &str = include_str!("../examples/quality.law.pasco");
const FAST: &str = include_str!("../examples/quality.impl.pasco");
const ANY: &str = "theory Any { law = Max(batch) >= 1 implement = CountAtLeast(batch, 1) >= 1 }";

fn rules(declarations: &str, pass: &str, verify: usize) -> String {
    format!(
        "service Rules {{
            input batch: Batch<u16, 4>
            {declarations}
            law pass = {pass}
            grant {{ fuel <= 256 cost oblivious domain release {{ observe pass; quota 1 }} }}
            emit release <- pass
            evolve {{ preserves exact_output improves pareto(work, depth) verify <= {verify} }}
        }}"
    )
}

#[test]
fn reviews_are_replayable_and_implementation_changes_only_the_algorithm() {
    let law = Decision::compile(QUALITY).unwrap();
    let fast = law.with_impl(FAST).unwrap();
    assert_eq!(law.contract_id(), fast.contract_id());
    assert_ne!(law.impl_id(), fast.impl_id());
    assert_eq!(
        law.cost(),
        Cost {
            work: 8320,
            depth: 2083
        }
    );
    assert_eq!(
        fast.cost(),
        Cost {
            work: 256,
            depth: 67
        }
    );
    let reviews = law.theory_reviews().unwrap();
    assert_eq!(reviews, fast.theory_reviews().unwrap());
    assert_eq!(reviews.len(), 2);
    assert_eq!(reviews[0].name, "InTolerance");
    assert_eq!(reviews[1].name, "NoOutliers");
    for review in &reviews {
        assert_eq!(
            review.reference,
            Cost {
                work: 4160,
                depth: 2082
            }
        );
        assert_eq!(
            review.implementation,
            Cost {
                work: 128,
                depth: 66
            }
        );
        assert!(review.verify_used >= review.certificate.len());
        // PDC1 header, u32, width 64, one domain, one reference view.
        assert!(review.certificate.starts_with(b"PDC1\x20\x40\0\x01\x01"));
        assert_ne!(review.certificate, fast.certificate().unwrap());
    }
    assert_ne!(reviews[0].certificate, reviews[1].certificate);
}

#[test]
fn tolerance_gate_handles_boundaries_and_ties_on_both_sides() {
    let law = Decision::compile(QUALITY).unwrap();
    let fast = law.with_impl(FAST).unwrap();
    for (a, b, pass) in [
        (1000, 1000, true),
        (980, 1020, true),
        (980, 990, true),
        (1010, 1020, true),
        (989, 989, false),
        (1011, 1011, false),
        (979, 1000, false),
        (1000, 1021, false),
        (0, u64::from(u32::MAX), false),
    ] {
        let mut batch = [1000; 64];
        batch[29] = a;
        batch[61] = b;
        for plan in [&law, &fast] {
            let mut fuel = Fuel::new(plan.cost().work);
            assert_eq!(plan.evaluate(&batch, &mut fuel).unwrap(), [pass]);
            assert_eq!(fuel.remaining(), 0);
        }
    }
}

#[test]
fn unused_or_masked_broken_rewrite_still_produces_a_witness() {
    let bad = ANY.replace("batch, 1", "batch, 2");
    for pass in ["true", "Any || true"] {
        let result = review(&rules(&bad, pass, 1000), "implement pass = true");
        assert_eq!(result.code, 2);
        assert!(result.message.contains("Any"));
        assert!(result.slot.is_none());
        let batch = result.witness.unwrap();
        assert_eq!(batch.len(), 4);
        assert!(batch.contains(&1) && batch.iter().all(|x| *x < 2));
        assert_eq!(result.original.as_deref(), Some("true"));
        assert_eq!(result.proposed.as_deref(), Some("false"));
    }
}

#[test]
fn rules_share_a_budget_and_equal_cost_is_allowed() {
    let declarations = format!("{ANY} {}", ANY.replace("Any", "Other"));
    let source = rules(&declarations, "true", 1000);
    let law = Decision::compile(&source).unwrap();
    let reviews = law.theory_reviews().unwrap();
    assert!(reviews.iter().all(|r| r.reference == r.implementation));
    let total: usize = reviews.iter().map(|r| r.verify_used).sum();
    let check = |limit| {
        review(
            &rules(&declarations, "true", limit),
            "implement pass = true",
        )
    };
    assert_eq!(check(total).code, 0);
    let short = check(total - 1);
    assert_eq!(short.code, 4);
    assert!(short.message.contains("Other"));
    assert_eq!(short.verify_limit, Some(total - 1));
    assert!((reviews[0].verify_used..total).contains(&short.verify_used));
    assert!(short.witness.is_none());
}

#[test]
fn reject_more_work_or_depth_even_if_logically_equivalent() {
    for replacement in ["OrderStatistic(batch, 3) >= 1", "!!(Max(batch) >= 1)"] {
        let declaration = ANY.replace("CountAtLeast(batch, 1) >= 1", replacement);
        let result = review(&rules(&declaration, "true", 1000), "implement pass = true");
        assert_eq!(result.code, 1);
        assert!(result.message.contains("Any"));
        assert!(result.message.contains("work or depth"));
        assert!(result.witness.is_none());
    }
}

#[test]
fn nested_declarations_expand_in_the_correct_environment() {
    let source = rules(
        "theory Z { law = OrderStatistic(batch, 0) >= 1; implement = Min(batch) >= 1; };
         theory A { law = Z && true; implement = Z }",
        "A",
        1000,
    );
    let law = Decision::compile(&source).unwrap();
    let reviews = law.theory_reviews().unwrap();
    assert_eq!(reviews[0].name, "A");
    assert_eq!(reviews[0].reference.work, 80);
    assert_eq!(reviews[0].implementation.work, 4);
    let fast = law.with_impl("implement pass = A").unwrap();
    assert_eq!(fast.cost(), reviews[0].implementation);
    // Reimplementing with a service predicate refers to its original law.
    assert_eq!(
        law.with_impl("implement pass = pass").unwrap().cost(),
        law.cost()
    );
}

#[test]
fn no_recursion_forward_references_collisions_or_unbounded_expansion() {
    for declaration in [
        "theory A { law = A implement = false }",
        "theory A { law = true implement = A }",
        "theory A { law = B implement = true } theory B { law = true implement = true }",
        "theory A { law = true implement = true } theory A { law = true implement = true }",
        "theory pass { law = true implement = true }",
        "theory A { law = Max(batch) > 1ms implement = false }",
    ] {
        assert!(Decision::compile(&rules(declaration, "true", 1000)).is_err());
    }

    let mut declarations = ANY.replace("Any", "Layer0");
    for i in 0..7 {
        let expr = format!("Layer{i} || Layer{i}");
        declarations.push_str(&format!(
            " theory Layer{} {{ law = {expr} implement = {expr} }}",
            i + 1
        ));
    }
    let err = Decision::compile(&rules(&declarations, "true", 1000)).unwrap_err();
    assert!(err.contains("128 operations"));
}

#[test]
fn pure_helpers_cannot_create_a_new_release_or_redefine_the_owner() {
    let law = Decision::compile(QUALITY).unwrap();
    for invalid in [
        "implement InTolerance = true; implement pass = true",
        "theory X { law = true implement = true } implement pass = X",
        "implement pass = true emit release <- InTolerance",
    ] {
        assert_eq!(law.with_impl(invalid).unwrap_err().code, 1);
    }
    let leak = law.with_impl("implement pass = InTolerance").unwrap_err();
    assert_eq!(leak.code, 2);
    let first = leak.witness.unwrap();
    let second = leak.second_witness.unwrap();
    let mut fuel = Fuel::new(law.cost().work * 2);
    assert_eq!(
        law.evaluate(&first, &mut fuel).unwrap(),
        law.evaluate(&second, &mut fuel).unwrap()
    );
    let in_tolerance = |xs: &[u64]| {
        xs.iter().filter(|x| **x < 990).count() <= 1
            && xs.iter().filter(|x| **x > 1010).count() <= 1
    };
    assert_ne!(in_tolerance(&first), in_tolerance(&second));
}

#[test]
fn cli_exports_only_the_requested_checked_rule_to_a_new_path() {
    use std::fs;
    use std::process::Command;

    let command = || {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_pasco"));
        cmd.args(["theories", "examples/quality.law.pasco"]);
        cmd
    };
    let listing = command().output().unwrap();
    assert!(listing.status.success());
    let displayed = String::from_utf8(listing.stdout).unwrap();
    assert!(displayed.contains("InTolerance") && displayed.contains("NoOutliers"));

    let dir = std::env::temp_dir().join(format!("pasco-theories-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let path = dir.join("rule.pdc");
    let export = |name| {
        command()
            .args(["--cert", name, "--out"])
            .arg(&path)
            .output()
            .unwrap()
    };
    assert!(!export("pass").status.success());
    assert!(!path.exists());
    assert!(export("NoOutliers").status.success());
    assert!(!export("InTolerance").status.success());
    let bytes = fs::read(&path).unwrap();
    fs::remove_file(&path).unwrap();
    fs::remove_dir(&dir).unwrap();

    let law = Decision::compile(QUALITY).unwrap();
    assert_eq!(bytes, law.theory_reviews().unwrap()[1].certificate);
}

#[test]
fn an_existing_upgrade_cannot_silently_rebind_a_changed_rule() {
    use pasco::proof::VerifyFuel;

    let mut book = DecisionHistory::new(QUALITY).unwrap();
    book.try_upgrade(book.head_digest(), FAST, &mut VerifyFuel::new(4000))
        .unwrap();
    let bytes = book.encode();
    let head = book.head_digest();
    let original = DecisionHistory::open(QUALITY, &bytes, Some(head)).unwrap();
    assert_eq!(original.active().cost().work, 256);

    // Both alternatives preserve reference semantics and work, but replaying
    // the old named proposal against either one would run different code.
    for changed in [
        QUALITY.replace(
            "Min(batch) >= 980Micrometres",
            "CountBelow(batch, 980Micrometres) < 1",
        ),
        QUALITY.replace(
            "CountBelow(batch, 990Micrometres) <= 1",
            "CountAtLeast(batch, 990Micrometres) >= 63",
        ),
    ] {
        let new = Decision::compile(&changed)
            .unwrap()
            .with_impl(FAST)
            .unwrap();
        assert_ne!(new.contract_id(), original.contract_id());
        assert_ne!(new.impl_id(), original.active().impl_id());
        let report = compare(QUALITY, &changed);
        assert_eq!(report.code, 3);
        assert_eq!(report.policy_changes, ["theories or helper laws"]);
        assert_eq!(
            DecisionHistory::open(&changed, &bytes, None)
                .err()
                .as_deref(),
            Some("Decision contract mismatch.")
        );
    }
}

#[test]
fn unused_declarations_are_owner_controlled_and_canonical_by_name() {
    let other = ANY.replace("Any", "Other");
    let source = |defs: &str| rules(defs, "true", 1000);
    let base = source(&format!("{ANY} {other} law helper = false"));
    let book = DecisionHistory::new(&base).unwrap();
    let bytes = book.encode();
    let reordered = source(&format!("{other} # comment\n {ANY} law helper = false"));
    assert_eq!(compare(&base, &reordered).code, 0);
    assert!(DecisionHistory::open(&reordered, &bytes, Some(book.head_digest())).is_ok());

    for changed in [
        base.replace("CountAtLeast(batch, 1) >= 1", "Max(batch) >= 1"),
        base.replace("law helper = false", "law helper = true"),
        base.replace("law helper = false", ""),
        // Keep the same named reference expression while removing its rewrite.
        base.replace(&other, "law Other = Max(batch) >= 1"),
    ] {
        let candidate = Decision::compile(&changed).unwrap();
        assert_eq!(candidate.impl_id(), book.active().impl_id());
        assert_ne!(candidate.contract_id(), book.contract_id());
        let report = compare(&base, &changed);
        assert_eq!(report.code, 3);
        assert_eq!(report.policy_changes, ["theories or helper laws"]);
        assert_eq!(
            DecisionHistory::open(&changed, &bytes, None)
                .err()
                .as_deref(),
            Some("Decision contract mismatch.")
        );
    }
}

#[test]
fn trading_work_for_depth_requires_a_strict_gain_in_the_named_objective() {
    // Same Boolean, 4 work at depth 7 vs 8 work at depth 6.
    let serial = "!!(Max(batch) >= 1)";
    let parallel = "Max(batch) >= 1 && Max(batch) >= 1";
    for (reference, plan, goal, wrong_goal) in [
        (serial, parallel, "depth", "work"),
        (parallel, serial, "work", "depth"),
    ] {
        let rule = format!("theory Gate {{ law = {reference} implement = {plan} }}");
        let baseline = rules(&rule, "Gate", 1000);
        let source = baseline.replace("pareto(work, depth)", goal);
        let candidate = "implement pass = Gate";
        let review = review(&source, candidate);
        assert_eq!((review.code, review.improves), (0, Some(true)));
        let mut book = DecisionHistory::new(&source).unwrap();
        book.try_upgrade(
            book.head_digest(),
            candidate,
            &mut pasco::proof::VerifyFuel::new(1000),
        )
        .unwrap();
        assert_eq!(book.active().cost(), review.after.unwrap());
        assert!(Decision::compile(&baseline).is_err());
        assert!(Decision::compile(&baseline.replace("pareto(work, depth)", wrong_goal)).is_err());
        if goal == "depth" {
            let tight = source.replace("fuel <= 256", "fuel <= 4");
            assert!(Decision::compile(&tight).is_ok());
            assert_eq!(pasco::decision::review(&tight, candidate).code, 3);
        }
    }
    let deeper = ANY.replace("CountAtLeast(batch, 1) >= 1", serial);
    let tied = rules(&deeper, "Any", 1000).replace("pareto(work, depth)", "work");
    assert!(Decision::compile(&tied).is_err());
}
