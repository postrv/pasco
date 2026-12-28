//! Versioned verifier costs, disclosure, pruning, and measured budget boundaries.
use pasco::Fuel;
use pasco::decision::{Decision, review};

fn fixture(n: usize, nested: bool) -> (String, String) {
    let mut laws = Vec::new();
    let mut plans = Vec::new();
    let first = if n <= 17 { 80 } else { 100 - n };
    let fuel = 60000.max(3232 * n);
    for i in 0..n {
        let t = 100 + 10 * i;
        let idx = if nested { 94 } else { first + i };
        laws.push(format!("OrderStatistic(batch, {idx}) >= {t}"));
        plans.push(format!("CountAtLeast(batch, {t}) >= {}", 100 - idx));
    }
    let law = format!(
        "service Test {{ input batch: Batch<u32,100> law flag = {}
        grant {{ fuel <= {fuel} cost oblivious domain release {{ observe flag; quota 1 }} }}
        emit release <- flag evolve {{ preserves exact_output improves work verify <= 256000 }} }}",
        laws.join(" && ")
    );
    (law, format!("implement flag = {}", plans.join(" && ")))
}

fn exact_budget(law: &str, plan: &str, expected: usize) {
    let admitted = review(&law.replace("256000", &expected.to_string()), plan);
    assert_eq!(admitted.code, 0, "{admitted:?}");
    assert_eq!(admitted.verify_used, expected);
    let short = review(&law.replace("256000", &(expected - 1).to_string()), plan);
    assert_eq!(short.code, 4, "{short:?}");
    assert!(short.verify_used < expected);
    assert!(short.witness.is_none());
}

#[test]
fn version_selection_and_costs_match_the_independent_checker() {
    for nested in [false, true] {
        for n in [7, 8, 12, 15, 16, 17, 32, 64] {
            let (law, plan) = fixture(n, nested);
            let admitted = Decision::compile(&law).unwrap().with_impl(&plan).unwrap();
            let proof = admitted.certificate().unwrap();
            if n < 8 {
                assert!(proof.starts_with(b"PDC1"));
            } else if n > 16 {
                assert!(proof.starts_with(b"PDC3"));
                exact_budget(&law, &plan, 42 * n + 13);
            } else {
                assert!(proof.starts_with(b"PDC2"));
                exact_budget(&law, &plan, proof.len() + n * n + 1);
            }
            if n == 15 {
                exact_budget(&law, &plan, 780);
            }
        }
    }
}

#[test]
fn implication_pruning_is_exact_and_bounded() {
    let (law, _) = fixture(15, true);
    // All nested inequalities follow from the highest. This equivalence
    // needs a proof with 16 feasible rows out of 32,768 assignments.
    exact_budget(&law, "implement flag = CountAtLeast(batch, 240) >= 6", 1812);
    let bad = review(&law, "implement flag = CountAtLeast(batch, 230) >= 6");
    assert_eq!(bad.code, 2);
    let input = bad.witness.unwrap();
    assert!(input.iter().filter(|&&x| x >= 230).count() >= 6);
    assert!(input.iter().filter(|&&x| x >= 240).count() < 6);

    // A reordered, independent conjunction is equivalent, but beyond
    // this fallback's allowance. Incomplete exploration never admits it.
    let (independent, plan) = fixture(15, false);
    let reversed = plan
        .strip_prefix("implement flag = ")
        .unwrap()
        .split(" && ")
        .collect::<Vec<_>>()
        .into_iter()
        .rev()
        .collect::<Vec<_>>()
        .join(" && ");
    let unknown = review(&independent, &format!("implement flag = {reversed}"));
    assert_eq!(unknown.code, 4);
    assert!(unknown.witness.is_none());
    assert!(unknown.verify_used <= 256000);
}

#[test]
fn authorization_is_compositional_and_local_to_each_recipient() {
    let (law, plan) = fixture(15, false);
    let views = plan
        .trim_start_matches("implement flag = ")
        .replace(" && ", ", ");
    let allowed = law.replace("observe flag", &format!("observe {views}"));
    let d = Decision::compile(&allowed)
        .unwrap()
        .with_impl(&plan)
        .unwrap();
    exact_budget(
        &allowed,
        &plan,
        d.certificate().unwrap().len() + 15 * 15 + 1,
    );

    // The pair of private inputs has the same authorized conjunction,
    // but differs at a constituent. The second domain can observe it.
    let private = "CountAtLeast(batch, 100) >= 20";
    let law = law.replace(
        "domain release",
        &format!("domain audit {{ observe {private}; quota 1 }} domain release"),
    );
    let leaked = review(&law, &format!("implement flag = {private}"));
    assert_eq!(leaked.code, 2);
    let x = leaked.witness.unwrap();
    let y = leaked.second_witness.unwrap();
    let eval = |xs: &[u64]| {
        Decision::compile(&law)
            .unwrap()
            .evaluate(xs, &mut Fuel::new(60000))
            .unwrap()
    };
    assert_eq!(eval(&x), eval(&y));
    let hidden = |xs: &[u64]| xs.iter().filter(|&&v| v >= 100).count() >= 20;
    assert_ne!(hidden(&x), hidden(&y));

    // Equality by itself can never authorize the original service.
    let invalid = law
        .replace("grant {", &format!("law hidden = {private} grant {{"))
        .replace("emit release <- flag", "emit release <- hidden");
    let denied = review(&invalid, "implement hidden = hidden");
    assert_eq!(denied.code, 3);
    assert!(denied.second_witness.is_some());

    // One release bit may combine a whole compound view with a constant.
    let composed = law
        .replace("grant {", "law other = !(flag || false) grant {")
        .replace("emit release <- flag", "emit release <- other");
    let plan = "implement other = other";
    let cert = Decision::compile(&composed).unwrap().certificate().unwrap();
    exact_budget(&composed, plan, cert.len() + 15 * 15 + 1);
}

#[test]
fn wide_checks_require_complete_equality_and_recipient_local_projection() {
    let (law, plan) = fixture(64, false);
    let views = plan
        .trim_start_matches("implement flag = ")
        .replace(" && ", ", ");
    let granted = law.replace("observe flag", &format!("observe {views}"));
    let d = Decision::compile(&granted)
        .unwrap()
        .with_impl(&plan)
        .unwrap();
    let proof = d.certificate().unwrap();
    assert!(proof.starts_with(b"PDC3"));
    // 64 one-op views, 2 × 127 instructions, one domain and one slot.
    exact_budget(&granted, &plan, proof.len() + 64 + 2 * 127 + 2);

    let last = "CountAtLeast(batch, 730) >= 1";
    let changed = plan.replace(last, "CountAtLeast(batch, 730) >= 2");
    assert_ne!(changed, plan);
    // Only audit can observe the last constituent independently.
    let limited = law.replace(
        "domain release",
        &format!("domain audit {{ observe {last}; quota 1 }} domain release"),
    );
    let hidden = limited
        .replace("grant {", &format!("law hidden = {last} grant {{"))
        .replace("emit release <- flag", "emit release <- hidden");
    for report in [
        review(&granted, &changed),
        review(&hidden, "implement hidden = hidden"),
        review(&limited, &format!("implement flag = {last}")),
    ] {
        assert_eq!(report.code, 4, "{report:?}");
        assert!(report.message.contains("PDC3"));
        assert!(report.witness.is_none() && report.second_witness.is_none());
    }
    // The owner may still negate an entire authorized view.
    let composed = limited
        .replace("grant {", "law other = !flag grant {")
        .replace("emit release <- flag", "emit release <- other");
    assert_eq!(review(&composed, "implement other = other").code, 0);
}

#[test]
fn distinct_atoms_in_the_candidate_alone_can_cross_the_search_limit() {
    let (law, plan) = fixture(16, false);
    let extra = format!("{plan} && CountAtLeast(batch, 990) >= 1");
    let report = review(&law, &extra);
    assert_eq!(report.code, 4);
    assert!(report.message.contains("PDC3"));
    assert!(report.witness.is_none());
}
