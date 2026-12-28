//! Derived rules over the closed decision language. Each declaration is
//! independently checked, including unused rules. Bodies are already
//! expanded and type checked, so iteration order cannot introduce recursion.

use super::{Decision, Domain, Slot, checker};
use crate::diff::Report;
use crate::evolution::Cost;

/// One specialization to the enclosing decision's scalar type, unit and
/// width. The certificate is a normalized PDC statement about a single predicate.
/// It grants no access to a window or permission to release that predicate.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TheoryReview {
    pub name: String,
    pub reference: Cost,
    pub implementation: Cost,
    pub verify_used: usize,
    pub certificate: Vec<u8>,
}

impl Decision {
    /// Recheck the service's derived rules and return their costs and
    /// replayable evidence in name order. Each call gets one fresh
    /// verifier allowance shared across *all* declarations. Any failure
    /// discards the entire result.
    pub fn theory_reviews(&self) -> Result<Vec<TheoryReview>, Box<Report>> {
        let mut reviews = Vec::with_capacity(self.theories.len());
        check(self, |review| reviews.push(review))?;
        Ok(reviews)
    }
}

/// Compilation does not need to retain the evidence after checking.
pub(super) fn prove(decision: &Decision) -> Result<(), Box<Report>> {
    check(decision, drop)
}

fn check(decision: &Decision, mut emit: impl FnMut(TheoryReview)) -> Result<(), Box<Report>> {
    if decision.theories.is_empty() {
        return Ok(());
    }

    // Prove each pair in isolation. Neither a wider view of a real recipient
    // nor a conjunction that hides a broken rule can justify an invalid law.
    let mut base = Decision {
        name: decision.name.clone(),
        width: decision.width,
        scalar: decision.scalar,
        unit: decision.unit.clone(),
        fuel: decision.fuel,
        verify: decision.verify,
        objective: decision.objective,
        window: Default::default(),
        domains: Vec::new(),
        slots: Vec::new(),
        names: Default::default(),
        theories: Default::default(),
    };

    for (name, plan) in &decision.theories {
        let law = decision
            .names
            .get(name)
            .ok_or_else(|| Box::new(Report::invalid(format!("Missing theory law for {name}."))))?;
        base.domains = vec![Domain {
            name: String::from("owner"),
            quota: 0,
            views: vec![law.clone()],
        }];
        base.slots = vec![Slot {
            name: name.clone(),
            domain: 0,
            law: law.clone(),
            expr: law.clone(),
        }];
        let mut candidate = base.clone();
        for slot in &mut candidate.slots {
            slot.expr.clone_from(plan);
        }
        let used = decision.verify - base.verify;
        let (mut report, certificate) = checker::prove(&base, &candidate).map_err(|mut err| {
            err.message = format!("Theory {name} — {}", err.message);
            err.slot = None; // no real service slot in a theory proof
            err.verify_used += used;
            err.verify_limit = Some(decision.verify);
            err
        })?;
        base.verify -= report.verify_used;

        // No metadata supplied by the author can override the derived cost.
        // A rule with no regressions is reusable even at equal cost. A
        // tradeoff needs a strict gain under the owner's chosen objective.
        // The full plan must independently fit its grant and pass admission.
        let Some((reference, implementation)) = report.before.zip(report.after) else {
            return Err(Box::new(Report::invalid("Theory verifier omitted costs.")));
        };
        let regresses =
            implementation.work > reference.work || implementation.depth > reference.depth;
        if regresses && !decision.objective.accepts(reference, implementation) {
            report.code = 1;
            report.message =
                format!("Theory {name} increases work or depth without improving the objective.");
            report.verify_used += used;
            report.verify_limit = Some(decision.verify);
            return Err(Box::new(report));
        }
        emit(TheoryReview {
            name: name.clone(),
            reference,
            implementation,
            verify_used: report.verify_used,
            certificate,
        });
    }
    Ok(())
}
