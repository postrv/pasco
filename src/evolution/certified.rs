//! A rewrite guarantees exact observations back to the epoch anchor by
//! transitivity. The owner separately chooses a strict cost objective.

use super::{
    Cost, CostImprovement, Deployment, EpochPermit, ExactObservational, Refusal, Rejected,
    check_limit,
};
use crate::proof::{Merge, Rewrite, Selection, SelectionContract, VerifyFuel};
use crate::tags::Flock;
use crate::{Fuel, OutOfFuel};

/// Owner's handle for a reduction with a fixed width and observation.
pub type ProofService<C, const N: usize> =
    Deployment<Selection<C, N>, CostImprovement, ExactObservational>;

/// Single-use owner authorization for a newly verified reduction.
pub type ProofMigrationPermit<'a, C, const N: usize> =
    EpochPermit<'a, Selection<C, N>, CostImprovement, ExactObservational>;

impl<C: SelectionContract, const N: usize> ProofService<C, N> {
    pub fn deploy(
        initial: &[Merge],
        limit: usize,
        objective: CostImprovement,
        fuel: &mut VerifyFuel,
    ) -> Result<Self, Rejected> {
        check_limit(initial.len(), limit)?;
        let anchor = Selection::verify(initial, fuel).map_err(Rejected::Proof)?;
        Ok(Self::new(anchor, limit, objective, ExactObservational))
    }

    pub fn cost(&self) -> Cost {
        self.active().cost()
    }

    pub fn run(&self, flock: &Flock<N>, fuel: &mut Fuel) -> Result<C::Output, OutOfFuel> {
        self.active().run(flock, fuel)
    }

    /// Delegate one shared verification budget across all proposals.
    pub fn auto_upgrade<'a>(&'a mut self, fuel: &'a mut VerifyFuel) -> ProofAutoUpgrade<'a, C, N> {
        ProofAutoUpgrade {
            service: self,
            fuel,
        }
    }

    /// A new epoch may change tie policy within the original contract.
    pub fn authorize_migration(
        &mut self,
        proposal: &[Merge],
        fuel: &mut VerifyFuel,
    ) -> Result<ProofMigrationPermit<'_, C, N>, Rejected> {
        check_limit(proposal.len(), self.limit)?;
        self.permit(Selection::verify(proposal, fuel).map_err(Rejected::Proof)?)
    }
}

/// A proposer can neither refill the verification budget nor start a new epoch.
///
/// ```compile_fail
/// use newlang::{evolution::ProofAutoUpgrade, proof::{Merge, VerifyFuel}, tags::MinSheepIndependent};
/// fn bypass(mut handle: ProofAutoUpgrade<'_, MinSheepIndependent, 16>, plan: &[Merge]) {
///     handle.authorize_migration(plan, &mut VerifyFuel::new(100)).unwrap().commit();
/// }
/// ```
pub struct ProofAutoUpgrade<'a, C, const N: usize> {
    service: &'a mut ProofService<C, N>,
    fuel: &'a mut VerifyFuel,
}

impl<C: SelectionContract, const N: usize> ProofAutoUpgrade<'_, C, N> {
    pub fn try_upgrade(&mut self, proposal: &[Merge], proof: &[Rewrite]) -> Result<(), Rejected> {
        let service = &mut self.service;
        check_limit(proposal.len(), service.limit)?;
        let next = service
            .active()
            .check_upgrade(proposal, proof, self.fuel)
            .map_err(Rejected::Proof)?;
        let before = service.cost();
        let after = next.cost();
        if !service.step.accepts(before, after) {
            return Err(Rejected::Step(Refusal::Cost { before, after }));
        }
        service.replacement = Some(next);
        Ok(())
    }
}
