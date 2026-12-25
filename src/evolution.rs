//! The host chooses a contract, a work ceiling and rules for changing the
//! implementation. Only the first two apply to a new epoch's initial program.

mod certified;
mod graph;
mod ledger;
pub use certified::{
    Action, COMPACT_RECORD_BYTES, Declined, MAX_LEMMAS, MAX_RECORDS, ProofAutoUpgrade, ProofLimits,
    ProofMigrationPermit, ProofService, Record, RefusedProposal, RollbackHandle,
};
pub use graph::{
    GraphAutoUpgrade, GraphMigrationPermit, GraphPolicy, GraphRollbackHandle, GraphService,
    GraphSlot, ServiceValues,
};

use crate::tags::{Checked, Contract, Flock, Selector, Violation, verify};
use crate::{Fuel, OutOfFuel, Plan};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Cost {
    pub work: usize,
    pub depth: usize,
}

impl From<&Plan> for Cost {
    fn from(plan: &Plan) -> Self {
        Self {
            work: plan.cost(),
            depth: plan.depth(),
        }
    }
}

impl From<&Selector> for Cost {
    fn from(selector: &Selector) -> Self {
        Self {
            work: selector.cost(),
            depth: selector.depth(),
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum Refusal {
    Observation(Violation),
    Cost { before: Cost, after: Cost },
    Policy(&'static str),
}

/// A host-defined relation between two implementations of the same contract.
pub trait Evolution<C: Contract> {
    fn check(&self, old: &Checked<C>, new: &Checked<C>) -> Result<(), Refusal>;
}

pub struct AnyVerified;

impl<C: Contract> Evolution<C> for AnyVerified {
    fn check(&self, _: &Checked<C>, _: &Checked<C>) -> Result<(), Refusal> {
        Ok(())
    }
}

/// Equal returned values on all inputs, given sufficient fuel for both runs.
pub struct ExactObservational;

impl<C: Contract> Evolution<C> for ExactObservational {
    fn check(&self, old: &Checked<C>, new: &Checked<C>) -> Result<(), Refusal> {
        old.check_replacement(new).map_err(Refusal::Observation)
    }
}

pub struct And<L, R>(pub L, pub R);

impl<C: Contract, L: Evolution<C>, R: Evolution<C>> Evolution<C> for And<L, R> {
    fn check(&self, old: &Checked<C>, new: &Checked<C>) -> Result<(), Refusal> {
        self.0.check(old, new)?;
        self.1.check(old, new)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CostImprovement {
    Work,
    Depth,
    /// Improve at least one dimension without increasing either.
    Pareto,
}

impl CostImprovement {
    pub fn accepts(self, before: Cost, after: Cost) -> bool {
        match self {
            Self::Work => after.work < before.work,
            Self::Depth => after.depth < before.depth,
            Self::Pareto => {
                after.work <= before.work && after.depth <= before.depth && after != before
            }
        }
    }
}

impl<C: Contract> Evolution<C> for CostImprovement {
    fn check(&self, old: &Checked<C>, new: &Checked<C>) -> Result<(), Refusal> {
        let before = old.selector().into();
        let after = new.selector().into();
        if self.accepts(before, after) {
            Ok(())
        } else {
            Err(Refusal::Cost { before, after })
        }
    }
}

/// An additive allowance relative to either the previous plan or the epoch start.
pub struct MaxWorkGrowth(pub usize);

impl<C: Contract> Evolution<C> for MaxWorkGrowth {
    fn check(&self, old: &Checked<C>, new: &Checked<C>) -> Result<(), Refusal> {
        let before = Cost::from(old.selector());
        let after = Cost::from(new.selector());
        if after.work.saturating_sub(before.work) <= self.0 {
            Ok(())
        } else {
            Err(Refusal::Cost { before, after })
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum Rejected {
    Graph(crate::graph::GraphError),
    AttemptsExhausted,
    Invalid(Violation),
    Proof(crate::proof::ProofError),
    WorkLimit { needed: usize, limit: usize },
    Step(Refusal),
    Anchor(Refusal),
    EpochExhausted,
    LedgerFull,
    LemmaTableFull,
    NoReplacement,
}

fn check_limit(needed: usize, limit: usize) -> Result<(), Rejected> {
    if needed > limit {
        return Err(Rejected::WorkLimit { needed, limit });
    }
    Ok(())
}

fn admit<C: Contract>(selector: &Selector, limit: usize) -> Result<Checked<C>, Rejected> {
    check_limit(selector.cost(), limit)?;
    verify(selector).map_err(Rejected::Invalid)
}

/// Keep this object with the owner. Delegate only an `AutoUpgrade` handle.
pub type Service<C, E, A = AnyVerified> = Deployment<Checked<C>, E, A>;

/// Shared epoch state for an enumerated or proof-carrying service.
pub struct Deployment<P, E, A> {
    limit: usize,
    step: E,
    anchor_rule: A,
    epoch: u64,
    anchor: P,
    // None means the epoch's starting program is still active.
    replacement: Option<P>,
}

impl<C: Contract, E: Evolution<C>> Service<C, E> {
    pub fn deploy(initial: &Selector, limit: usize, step: E) -> Result<Self, Rejected> {
        Self::with_anchor(initial, limit, step, AnyVerified)
    }
}

impl<C: Contract, E: Evolution<C>, A: Evolution<C>> Service<C, E, A> {
    pub fn with_anchor(
        initial: &Selector,
        limit: usize,
        step: E,
        anchor_rule: A,
    ) -> Result<Self, Rejected> {
        Ok(Self::new(admit(initial, limit)?, limit, step, anchor_rule))
    }

    pub fn cost(&self) -> Cost {
        self.active().selector().into()
    }

    pub fn run(&self, flock: &Flock, fuel: &mut Fuel) -> Result<C::Output, OutOfFuel> {
        self.active().run(flock, fuel)
    }

    pub fn try_upgrade(&mut self, proposal: &Selector) -> Result<(), Rejected> {
        let next = admit(proposal, self.limit)?;
        self.step
            .check(self.active(), &next)
            .map_err(Rejected::Step)?;
        self.anchor_rule
            .check(&self.anchor, &next)
            .map_err(Rejected::Anchor)?;
        self.replacement = Some(next);
        Ok(())
    }

    pub fn auto_upgrade(&mut self) -> AutoUpgrade<'_, C, E, A> {
        AutoUpgrade(self)
    }

    /// Authorize exactly this candidate on this service. Dropping the permit
    /// leaves both the live program and the epoch unchanged.
    pub fn authorize_migration(
        &mut self,
        proposal: &Selector,
    ) -> Result<MigrationPermit<'_, C, E, A>, Rejected> {
        self.permit(admit(proposal, self.limit)?)
    }
}

impl<P, E, A> Deployment<P, E, A> {
    fn new(anchor: P, limit: usize, step: E, anchor_rule: A) -> Self {
        Self {
            limit,
            step,
            anchor_rule,
            epoch: 0,
            anchor,
            replacement: None,
        }
    }

    fn active(&self) -> &P {
        self.replacement.as_ref().unwrap_or(&self.anchor)
    }

    pub fn epoch(&self) -> u64 {
        self.epoch
    }

    fn permit(&mut self, next: P) -> Result<EpochPermit<'_, P, E, A>, Rejected> {
        let epoch = self.epoch.checked_add(1).ok_or(Rejected::EpochExhausted)?;
        Ok(EpochPermit {
            service: self,
            next,
            epoch,
        })
    }
}

/// A proposer cannot authorize an epoch change through this handle.
///
/// ```compile_fail
/// use pasco::{evolution::{AnyVerified, AutoUpgrade}, tags::{MinWeight, Selector}};
/// fn bypass(mut handle: AutoUpgrade<'_, MinWeight, AnyVerified>, plan: &Selector) {
///     handle.authorize_migration(plan).unwrap().commit();
/// }
/// ```
pub struct AutoUpgrade<'a, C: Contract, E, A = AnyVerified>(&'a mut Service<C, E, A>);

impl<C: Contract, E: Evolution<C>, A: Evolution<C>> AutoUpgrade<'_, C, E, A> {
    pub fn try_upgrade(&mut self, proposal: &Selector) -> Result<(), Rejected> {
        self.0.try_upgrade(proposal)
    }
}

/// ```compile_fail
/// use pasco::{evolution::{AnyVerified, MigrationPermit}, tags::MinWeight};
/// fn repeat(permit: MigrationPermit<'_, MinWeight, AnyVerified>) {
///     permit.commit();
///     permit.commit();
/// }
/// ```
pub type MigrationPermit<'a, C, E, A = AnyVerified> = EpochPermit<'a, Checked<C>, E, A>;

/// Only the owner can obtain this permit, after fresh admission.
#[must_use = "dropping the permit cancels the migration"]
pub struct EpochPermit<'a, P, E, A> {
    service: &'a mut Deployment<P, E, A>,
    next: P,
    epoch: u64,
}

impl<P, E, A> EpochPermit<'_, P, E, A> {
    pub fn commit(self) {
        self.service.anchor = self.next;
        self.service.replacement = None;
        self.service.epoch = self.epoch;
    }
}

#[cfg(kani)]
#[kani::proof]
fn cost_improvement_is_strict_partial_order() {
    let cost = || Cost {
        work: kani::any(),
        depth: kani::any(),
    };
    let a = cost();
    let b = cost();
    let c = cost();
    let obj = match kani::any::<u8>() % 3 {
        0 => CostImprovement::Work,
        1 => CostImprovement::Depth,
        _ => CostImprovement::Pareto,
    };
    // Irreflexive: a no-op cost change is never accepted.
    assert!(!obj.accepts(a, a));
    // Asymmetric: no 2-cycle of accepted cost changes.
    if obj.accepts(a, b) {
        assert!(!obj.accepts(b, a));
    }
    // Transitive: composing accepted improvements stays an improvement.
    if obj.accepts(a, b) && obj.accepts(b, c) {
        assert!(obj.accepts(a, c));
    }
}
