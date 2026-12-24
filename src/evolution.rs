//! The host chooses a contract, a work ceiling and rules for changing the
//! implementation. Only the first two apply to a new epoch's initial program.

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
    Invalid(Violation),
    WorkLimit { needed: usize, limit: usize },
    Step(Refusal),
    Anchor(Refusal),
    EpochExhausted,
}

fn admit<C: Contract>(selector: &Selector, limit: usize) -> Result<Checked<C>, Rejected> {
    let needed = selector.cost();
    if needed > limit {
        return Err(Rejected::WorkLimit { needed, limit });
    }
    verify(selector).map_err(Rejected::Invalid)
}

/// Keep this object with the owner. Delegate only an `AutoUpgrade` handle.
pub struct Service<C: Contract, E, A = AnyVerified> {
    limit: usize,
    step: E,
    anchor_rule: A,
    epoch: u64,
    anchor: Checked<C>,
    // None means the epoch's starting program is still active.
    replacement: Option<Checked<C>>,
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
        Ok(Self {
            limit,
            step,
            anchor_rule,
            epoch: 0,
            anchor: admit(initial, limit)?,
            replacement: None,
        })
    }

    fn active(&self) -> &Checked<C> {
        self.replacement.as_ref().unwrap_or(&self.anchor)
    }

    pub fn epoch(&self) -> u64 {
        self.epoch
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
        let next = admit(proposal, self.limit)?;
        let epoch = self.epoch.checked_add(1).ok_or(Rejected::EpochExhausted)?;
        Ok(MigrationPermit {
            service: self,
            next,
            epoch,
        })
    }
}

/// A proposer cannot authorize an epoch change through this handle.
///
/// ```compile_fail
/// use newlang::{evolution::{AnyVerified, AutoUpgrade}, tags::{MinWeight, Selector}};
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
/// use newlang::{evolution::{AnyVerified, MigrationPermit}, tags::MinWeight};
/// fn repeat(permit: MigrationPermit<'_, MinWeight, AnyVerified>) {
///     permit.commit();
///     permit.commit();
/// }
/// ```
#[must_use = "dropping the permit cancels the migration"]
pub struct MigrationPermit<'a, C: Contract, E, A = AnyVerified> {
    service: &'a mut Service<C, E, A>,
    next: Checked<C>,
    epoch: u64,
}

impl<C: Contract, E, A> MigrationPermit<'_, C, E, A> {
    pub fn commit(self) {
        self.service.anchor = self.next;
        self.service.replacement = None;
        self.service.epoch = self.epoch;
    }
}
