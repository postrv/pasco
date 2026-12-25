//! Live graphs. The host owns the policy, epoch, destinations and verifier
//! budget. Only canonical construction proofs cross the upgrade boundary.

use std::collections::VecDeque;
use std::sync::atomic::{AtomicU64, Ordering};

use super::ledger::Ledger;
use super::{
    Action, Cost, CostImprovement, Declined, Deployment, ExactObservational, ProofLimits, Record,
    Refusal, RefusedProposal, Rejected,
};
use crate::graph::wire::{self, GraphHead, GraphPlan};
use crate::graph::{ContractGraph, GraphError, GraphValues, OutputId};
use crate::proof::{ProofError, VerifyFuel, reserved};
use crate::{Arena, Fuel, contract::Value};

const AUDIT_WINDOW: usize = 32;
static NEXT_SCOPE: AtomicU64 = AtomicU64::new(1);

fn fresh_scope() -> Result<u64, Rejected> {
    let mut current = NEXT_SCOPE.load(Ordering::Relaxed);
    loop {
        let next = current.checked_add(1).ok_or(Rejected::EpochExhausted)?;
        match NEXT_SCOPE.compare_exchange_weak(current, next, Ordering::Relaxed, Ordering::Relaxed)
        {
            Ok(_) => return Ok(current),
            Err(observed) => current = observed,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GraphPolicy {
    pub objective: CostImprovement,
    /// For graphs the proof cap covers the complete PGR1 frame.
    pub limits: ProofLimits,
    /// Per attempt, additionally bounded by the host's remaining balance.
    pub max_verify: usize,
    /// Maximum number of submissions on a single delegated handle.
    pub max_attempts: usize,
}

impl Default for GraphPolicy {
    fn default() -> Self {
        Self {
            objective: CostImprovement::Pareto,
            limits: ProofLimits::default(),
            max_verify: 2_000,
            max_attempts: 128,
        }
    }
}

/// An output index is meaningful only within its originating service and epoch.
#[derive(Clone)]
pub struct GraphSlot {
    scope: u64,
    pub(crate) id: OutputId,
}

pub struct ServiceValues {
    scope: u64,
    values: GraphValues,
}

impl ServiceValues {
    pub fn get(&self, slot: &GraphSlot) -> Option<Value> {
        if self.scope != slot.scope {
            return None;
        }
        self.values.get(slot.id)
    }
}

pub struct GraphService<const N: usize> {
    state: Deployment<ContractGraph<N>, CostImprovement, ExactObservational>,
    policy: GraphPolicy,
    ledger: Ledger,
    refused: VecDeque<RefusedProposal>,
    farm: bool,
    scope: u64,
}

impl<const N: usize> GraphService<N> {
    pub fn deploy(graph: ContractGraph<N>, policy: GraphPolicy) -> Result<Self, Rejected> {
        Self::start(graph, policy, false)
    }

    pub(crate) fn start(
        graph: ContractGraph<N>,
        policy: GraphPolicy,
        farm: bool,
    ) -> Result<Self, Rejected> {
        let limit = graph.fuel_limit();
        let mut ledger = Ledger::new(limit, policy.objective, policy.limits, false)?;
        let snapshot = graph.snapshot(policy, farm)?;
        let record = ledger.prepare(Action::Deploy, graph.cost(), &snapshot, 0, false)?;
        let mut refused = VecDeque::new();
        refused
            .try_reserve_exact(AUDIT_WINDOW)
            .map_err(|_| ProofError::AllocationFailed)?;
        let scope = fresh_scope()?;
        ledger.push(record);
        Ok(Self {
            state: Deployment::new(graph, limit, policy.objective, ExactObservational),
            policy,
            ledger,
            refused,
            farm,
            scope,
        })
    }

    pub(crate) fn active(&self) -> &ContractGraph<N> {
        self.state.active()
    }

    pub fn head(&self) -> GraphHead {
        GraphHead {
            revision: self.revision(),
            digest: self.ledger.head_digest(),
        }
    }

    pub fn plan(&self) -> Result<GraphPlan, ProofError> {
        self.active().public_plan()
    }

    pub fn epoch(&self) -> u64 {
        self.state.epoch()
    }

    pub fn revision(&self) -> u64 {
        self.ledger.revision()
    }

    pub fn history(&self) -> &[Record] {
        self.ledger.history()
    }

    pub fn ledger_bytes(&self) -> usize {
        self.ledger.ledger_bytes()
    }

    pub fn verify_chain(&self) -> bool {
        self.ledger.verify_chain()
    }

    pub fn refusals(&self) -> &VecDeque<RefusedProposal> {
        &self.refused
    }

    pub fn cost(&self) -> Cost {
        self.active().cost()
    }

    pub fn slot(&self, index: usize) -> Option<GraphSlot> {
        Some(GraphSlot {
            scope: self.scope,
            id: self.active().output_id(index)?,
        })
    }

    pub fn run(&self, input: &[u16; N], fuel: &mut Fuel) -> Result<ServiceValues, GraphError> {
        self.execute(input, None, fuel)
    }

    pub fn run_in(
        &self,
        input: &[u16; N],
        arena: &mut Arena,
        fuel: &mut Fuel,
    ) -> Result<ServiceValues, GraphError> {
        self.execute(input, Some(arena), fuel)
    }

    #[inline]
    pub(crate) fn execute(
        &self,
        input: &[u16],
        arena: Option<&mut Arena>,
        fuel: &mut Fuel,
    ) -> Result<ServiceValues, GraphError> {
        Ok(ServiceValues {
            scope: self.scope,
            values: self.active().execute(input, arena, fuel)?,
        })
    }

    pub fn auto_upgrade<'a>(&'a mut self, fuel: &'a mut VerifyFuel) -> GraphAutoUpgrade<'a, N> {
        GraphAutoUpgrade {
            attempts: self.policy.max_attempts,
            service: self,
            fuel,
        }
    }

    fn prepare(&self, action: Action, cost: Cost, frame: &[u8]) -> Result<Record, Rejected> {
        self.ledger.prepare(
            action,
            cost,
            frame,
            self.epoch(),
            self.state.replacement.is_some(),
        )
    }

    fn admit(
        &self,
        bytes: &[u8],
        fuel: &mut VerifyFuel,
    ) -> Result<(ContractGraph<N>, Record), Rejected> {
        let plan = wire::decode(
            self.state.anchor.width(),
            bytes,
            self.head(),
            self.state.anchor.output_count(),
            self.policy.limits.max_proof_bytes,
            fuel,
        )?;
        // The epoch determines all outputs. The active graph determines
        // the strongest mode and the cost we must beat at this revision.
        let next = self
            .state
            .anchor
            .rebuild(plan, self.active().cost_mode(), fuel)?;
        let before = self.cost();
        let after = next.cost();
        if !self.state.step.accepts(before, after) {
            return Err(Rejected::Step(Refusal::Cost { before, after }));
        }
        let record = self.prepare(Action::Upgrade, after, bytes)?;
        Ok((next, record))
    }

    pub fn authorize_migration(
        &mut self,
        next: ContractGraph<N>,
    ) -> Result<GraphMigrationPermit<'_, N>, Rejected> {
        if !self.state.anchor.same_grant(&next) {
            return Err(GraphError::GrantChanged.into());
        }
        let snapshot = next.snapshot(self.policy, self.farm)?;
        let record = self.prepare(Action::Migrate, next.cost(), &snapshot)?;
        let scope = fresh_scope()?;
        Ok(GraphMigrationPermit {
            service: self,
            next,
            record,
            scope,
        })
    }

    pub fn rollback_handle(&mut self) -> GraphRollbackHandle<'_, N> {
        GraphRollbackHandle(self)
    }

    pub fn rollback(&mut self) -> Result<(), Rejected> {
        if self.state.replacement.is_none() {
            return Err(Rejected::NoReplacement);
        }
        let anchor = self
            .history()
            .iter()
            .rev()
            .find(|r| matches!(r.action, Action::Deploy | Action::Migrate))
            .ok_or(Rejected::NoReplacement)?;
        let mut target = reserved(44)?;
        target.extend(b"PGB1");
        target.extend(anchor.anchor.to_le_bytes());
        target.extend(anchor.digest.as_bytes());
        let record = self.prepare(Action::Rollback, self.state.anchor.cost(), &target)?;
        self.state.replacement = None;
        self.ledger.push(record);
        Ok(())
    }
}

/// The only proposer operation is attempting an upgrade.
///
/// ```compile_fail,E0599
/// use pasco::evolution::GraphAutoUpgrade;
/// fn rollback(mut handle: GraphAutoUpgrade<'_, 16>) { handle.rollback().unwrap(); }
/// ```
/// ```compile_fail,E0599
/// use pasco::{evolution::GraphAutoUpgrade, graph::ContractGraph};
/// fn migrate(mut h: GraphAutoUpgrade<'_, 16>, graph: ContractGraph<16>) {
///     h.authorize_migration(graph).unwrap().commit();
/// }
/// ```
/// ```compile_fail,E0599
/// use pasco::{Fuel, evolution::GraphAutoUpgrade};
/// fn read(h: GraphAutoUpgrade<'_, 16>, fuel: &mut Fuel) { h.execute(fuel).unwrap(); }
/// ```
pub struct GraphAutoUpgrade<'a, const N: usize> {
    attempts: usize,
    service: &'a mut GraphService<N>,
    fuel: &'a mut VerifyFuel,
}

impl<const N: usize> GraphAutoUpgrade<'_, N> {
    pub fn try_upgrade(&mut self, frame: &[u8]) -> Result<(), Declined> {
        self.install(frame).map_err(|reason| {
            let revision = self.service.revision();
            let log = &mut self.service.refused;
            if log.len() == AUDIT_WINDOW {
                log.pop_front();
            }
            log.push_back(RefusedProposal { revision, reason });
            Declined
        })
    }

    fn install(&mut self, frame: &[u8]) -> Result<(), Rejected> {
        self.attempts = self
            .attempts
            .checked_sub(1)
            .ok_or(Rejected::AttemptsExhausted)?;
        let allowance = self.fuel.remaining().min(self.service.policy.max_verify);
        let mut attempt = VerifyFuel::new(allowance);
        let result = self.service.admit(frame, &mut attempt);
        // Exclusive borrow of the funding balance. Even a failed proof pays.
        self.fuel.reserve(&[allowance - attempt.remaining()])?;
        let (next, record) = result?;
        self.service.state.replacement = Some(next);
        self.service.ledger.push(record);
        Ok(())
    }
}

pub struct GraphRollbackHandle<'a, const N: usize>(&'a mut GraphService<N>);

impl<const N: usize> GraphRollbackHandle<'_, N> {
    pub fn rollback(self) -> Result<(), Rejected> {
        self.0.rollback()
    }
}

#[must_use = "dropping the permit cancels migration"]
pub struct GraphMigrationPermit<'a, const N: usize> {
    service: &'a mut GraphService<N>,
    next: ContractGraph<N>,
    record: Record,
    scope: u64,
}

impl<const N: usize> GraphMigrationPermit<'_, N> {
    pub fn commit(self) {
        self.service.state.anchor = self.next;
        self.service.state.replacement = None;
        self.service.state.epoch = self.record.epoch;
        self.service.scope = self.scope;
        self.service.ledger.push(self.record);
    }
}
