use crate::{Counterexample, Plan, Theory, Verified, evolution::CostImprovement, verify};

impl<T: Theory> Verified<T> {
    /// Accept a cheaper implementation only after independently verifying it.
    /// An error leaves the current implementation intact. A valid plan that
    /// cannot improve the cost returns `Ok(false)`.
    pub fn try_improve(&mut self, proposal: &Plan) -> Result<bool, Counterexample> {
        let replacement = verify::<T>(proposal)?;
        if !CostImprovement::Work.accepts(self.plan().into(), proposal.into()) {
            return Ok(false);
        }
        *self = replacement;
        Ok(true)
    }
}

#[derive(Debug)]
pub struct Search<T: Theory> {
    pub best: Verified<T>,
    pub checked: usize,
    /// Minimal comparison count in this instruction set, for this theory.
    pub optimal: bool,
}

/// Look only for strict improvements. When out of checks, keep the known-good plan.
/// Search never sees private inputs, execution fuel or publication rights.
pub fn optimize<T: Theory>(baseline: Verified<T>, max_candidates: usize) -> Search<T> {
    let mut search = Search {
        best: baseline,
        checked: 0,
        optimal: false,
    };
    for candidate in search.best.plan().cheaper_plans() {
        if search.checked == max_candidates {
            return search;
        }
        search.checked += 1;
        if let Ok(true) = search.best.try_improve(&candidate) {
            break;
        }
    }
    search.optimal = true;
    search
}
