//! Read-only review of two independently compiled sources. An identical
//! ordered observation is evidence for every input. A different description
//! alone proves nothing, so an adverse semantic verdict needs a witness.
//!
//! ```
//! let approved = include_str!("../examples/farm.pasco");
//! let plan = approved.replace("Band(gap,", "Band(root,")
//!                    .replace("SpreadFlag(gap,", "SpreadFlag(root,");
//! let review = pasco::diff::compare(approved, &plan);
//! assert_eq!(review.code, 0);
//! assert_eq!(review.improves, Some(true));
//! ```

mod report;
mod witness;

use crate::evolution::Cost;
use crate::frontend::{CompiledService, Domain, Program, compile_program};
use crate::proof::VerifyFuel;
pub use report::{Report, quote};
use std::fmt::Debug;

/// Check two complete graph or tagged selection services. There is no
/// private input, deployment, Logbook, proposer or release on this path.
/// Invalid input takes precedence over a policy change. A policy change
/// blocks approval regardless of execution cost and semantic evidence.
pub fn compare(base: &str, candidate: &str) -> Report {
    let kinds = (
        crate::decision::is_decision(base),
        crate::decision::is_decision(candidate),
    );
    if kinds == (true, true) {
        return crate::decision::compare(base, candidate);
    }
    if kinds.0 != kinds.1 {
        for (side, text, is_decision) in [
            ("baseline", base, kinds.0),
            ("candidate", candidate, kinds.1),
        ] {
            if is_decision {
                if let Err(e) = crate::decision::Decision::compile(text) {
                    return Report::invalid(format!("{side}: {e}"));
                }
            } else if let Err(errors) = compile_program(text) {
                return diagnostic(side, &errors);
            }
        }
        let mut r = Report::new(3, "The service family changed.");
        r.policy_changes.push("input family".into());
        return r;
    }
    let base = match compile_program(base) {
        Ok(p) => p,
        Err(errors) => return diagnostic("baseline", &errors),
    };
    let candidate = match compile_program(candidate) {
        Ok(p) => p,
        Err(errors) => return diagnostic("candidate", &errors),
    };
    review(&base, &candidate)
}

fn diagnostic(side: &str, errors: &[crate::frontend::Diagnostic]) -> Report {
    let Some(error) = errors.first() else {
        return Report::invalid(format!("Could not compile the {side}."));
    };
    let mut report = Report::invalid(format!(
        "{side} bytes {}..{} — {}",
        error.span.start, error.span.end, error.message
    ));
    if side == "candidate" {
        report.candidate_span = Some(error.span);
    }
    report
}

fn profile(p: &Program) -> (&str, usize, usize, Cost) {
    match p {
        Program::Graph(g) => (g.name(), g.width(), g.fuel_limit(), g.cost()),
        Program::Flock(f) => (
            f.name(),
            f.width(),
            f.fuel_limit(),
            Cost {
                work: 2 * f.width() - 1,
                depth: f.width() - 1,
            },
        ),
    }
}

fn changed<T: Eq + Debug>(changes: &mut Vec<String>, label: &str, a: T, b: T) {
    if a != b {
        changes.push(format!("{label} {a:?} → {b:?}"));
    }
}

fn check_bindings(a: &CompiledService, b: &CompiledService, changes: &mut Vec<String>) {
    // Ignore source offsets and producer indices. Only the trust domain,
    // quota, ceiling, ordered slots and their observations have meaning.
    let grant = |d: Domain| (d.ceiling, d.quota);
    changed(
        changes,
        "owner ceiling and quota",
        grant(a.owner()),
        grant(b.owner()),
    );
    changed(
        changes,
        "yard ceiling and quota",
        a.yard().map(grant),
        b.yard().map(grant),
    );
    changed(
        changes,
        "output count",
        a.outputs().len(),
        b.outputs().len(),
    );
    for (slot, (x, y)) in a.outputs().iter().zip(b.outputs()).enumerate() {
        if x.role != y.role {
            changes.push(format!("slot {slot} recipient {:?} → {:?}", x.role, y.role));
        }
    }
}

fn review(base: &Program, candidate: &Program) -> Report {
    let (name, width, fuel, before) = profile(base);
    let (new_name, new_width, new_fuel, after) = profile(candidate);
    let policy = base.policy();
    let new_policy = candidate.policy();
    let mut report = Report::new(0, "Ordered observations and authority agree.");
    report.before = Some(before);
    report.after = Some(after);
    report.improves = Some(policy.objective.accepts(before, after));
    report.verify_limit = Some(policy.max_verify);
    let changes = &mut report.policy_changes;
    changed(changes, "service", name, new_name);
    changed(changes, "width", width, new_width);
    changed(changes, "fuel", fuel, new_fuel);
    changed(changes, "objective", policy.objective, new_policy.objective);
    changed(changes, "verify", policy.max_verify, new_policy.max_verify);
    // The compiler already enforces oblivious cost and exact preservation.
    // Other policy fields are fixed at construction for both source families.
    match (base, candidate) {
        (Program::Graph(a), Program::Graph(b)) => check_bindings(a, b, changes),
        (Program::Flock(a), Program::Flock(b)) => {
            changed(changes, "tie policy", a.kind(), b.kind())
        }
        _ => changes.push("input family".into()),
    }
    if !changes.is_empty() {
        report.code = 3;
        report.message = "The owner must review the changed contract.".into();
        return report;
    }

    let mut budget = VerifyFuel::new(policy.max_verify);
    match (base, candidate) {
        (Program::Graph(a), Program::Graph(b)) => observations(a, b, &mut budget, &mut report),
        // Each tagged service has just one permitted observation and one
        // anchor, the left fold on normalized tags. Compare its type above.
        (Program::Flock(_), Program::Flock(_)) if budget.reserve(&[1]).is_err() => {
            report.code = 4;
            report.message = "Verification budget exhausted.".into();
        }
        _ => {}
    }
    report.verify_used = policy.max_verify - budget.remaining();
    report
}

fn observations(
    base: &CompiledService,
    candidate: &CompiledService,
    budget: &mut VerifyFuel,
    report: &mut Report,
) {
    for (slot, (a, b)) in base.outputs().iter().zip(candidate.outputs()).enumerate() {
        let verdict = if budget.reserve(&[1]).is_err() {
            witness::Outcome::Exhausted
        } else if a.observation == b.observation {
            continue;
        } else {
            witness::search(base.width(), a.observation, b.observation, budget)
        };
        // An unresolved pair cannot hide a later concrete difference.
        if report.code == 4 && matches!(verdict, witness::Outcome::Unresolved) {
            continue;
        }
        report.slot = Some(slot);
        report.candidate_span = Some(b.span);
        match verdict {
            witness::Outcome::Different(batch, old, new) => {
                report.code = 2;
                report.message = "The ordered results differ on a synthetic batch.".into();
                report.witness = Some(batch);
                report.original = Some(format!("{:?} = {old:?}", a.observation));
                report.proposed = Some(format!("{:?} = {new:?}", b.observation));
                return;
            }
            witness::Outcome::Exhausted => {
                report.code = 4;
                report.message = "Verification budget exhausted.".into();
                return;
            }
            witness::Outcome::Unresolved => {
                report.code = 4;
                report.message = format!(
                    "No proof or counterexample for {:?} versus {:?}.",
                    a.observation, b.observation
                );
            }
        }
    }
}
