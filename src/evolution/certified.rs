//! Owner-controlled proof service. Only canonical bytes cross the proposal
//! boundary. History is bounded and local to this service.

use std::collections::VecDeque;

use super::{
    Cost, CostImprovement, Deployment, ExactObservational, Refusal, Rejected, check_limit,
};
use crate::Fuel;
use crate::digest::Digest;
use crate::memory::Arena;
use crate::proof::wire::{decode_header, encode_upgrade_width};
use crate::proof::{
    CertifiedLemma, Merge, ProofError, RunError, Selection, SelectionContract, VerifyFuel, reserved,
};
use crate::tags::{Flock, RuntimeFlock};

use super::ledger::Ledger;
pub use super::ledger::{Action, COMPACT_RECORD_BYTES, MAX_RECORDS, ProofLimits, Record};

pub const MAX_LEMMAS: usize = 32;
const AUDIT_WINDOW: usize = 32;

/// The entire negative response visible through the delegated handle.
#[derive(Debug, PartialEq, Eq)]
pub struct Declined;

#[derive(Debug, PartialEq, Eq)]
pub struct RefusedProposal {
    pub revision: u64,
    pub reason: Rejected,
}

pub struct ProofService<C, const N: usize> {
    state: Deployment<Selection<C, N>, CostImprovement, ExactObservational>,
    ledger: Ledger,
    refused: VecDeque<RefusedProposal>,
    lemmas: Vec<CertifiedLemma<C>>,
}

impl<C: SelectionContract> ProofService<C, 0> {
    /// Compact deployment with a checked runtime width. As in `deploy_compact`,
    /// the work limit counts merges. Execution also charges one copy per input.
    pub fn deploy_runtime(
        width: usize,
        initial: &[Merge],
        limit: usize,
        objective: CostImprovement,
        limits: ProofLimits,
        fuel: &mut VerifyFuel,
    ) -> Result<Self, Rejected> {
        Self::deploy_inner(width, initial, limit, objective, limits, false, fuel)
    }

    pub fn run_runtime(
        &self,
        flock: &RuntimeFlock,
        fuel: &mut Fuel,
    ) -> Result<C::Output, RunError> {
        self.state.active().run_runtime(flock, fuel)
    }

    pub fn run_runtime_in(
        &self,
        flock: &RuntimeFlock,
        arena: &mut Arena,
        fuel: &mut Fuel,
    ) -> Result<C::Output, RunError> {
        self.state.active().run_runtime_in(flock, arena, fuel)
    }
}

impl<C: SelectionContract, const N: usize> ProofService<C, N> {
    pub fn deploy(
        initial: &[Merge],
        limit: usize,
        objective: CostImprovement,
        fuel: &mut VerifyFuel,
    ) -> Result<Self, Rejected> {
        Self::deploy_with_limits(initial, limit, objective, ProofLimits::default(), fuel)
    }

    pub fn deploy_with_limits(
        initial: &[Merge],
        limit: usize,
        objective: CostImprovement,
        limits: ProofLimits,
        fuel: &mut VerifyFuel,
    ) -> Result<Self, Rejected> {
        Self::deploy_inner(N, initial, limit, objective, limits, true, fuel)
    }

    /// Deploy with a fixed-size hash-chained hot ledger (`COMPACT_RECORD_BYTES`
    /// per revision). Because raw proof frames are not retained in hot RAM,
    /// `limits.max_proof_bytes` may extend up to `MAX_FRAME`.
    pub fn deploy_compact(
        initial: &[Merge],
        limit: usize,
        objective: CostImprovement,
        limits: ProofLimits,
        fuel: &mut VerifyFuel,
    ) -> Result<Self, Rejected> {
        Self::deploy_inner(N, initial, limit, objective, limits, false, fuel)
    }

    fn deploy_inner(
        width: usize,
        initial: &[Merge],
        limit: usize,
        objective: CostImprovement,
        limits: ProofLimits,
        retain_frames: bool,
        fuel: &mut VerifyFuel,
    ) -> Result<Self, Rejected> {
        // Invalid owner policy must not spend verification fuel.
        limits.validate(retain_frames)?;
        check_limit(initial.len(), limit)?;
        let anchor = Selection::verify_width(width, initial, fuel).map_err(Rejected::Proof)?;
        let mut refused = VecDeque::new();
        refused
            .try_reserve_exact(AUDIT_WINDOW)
            .map_err(|_| Rejected::Proof(ProofError::AllocationFailed))?;
        let mut service = Self {
            state: Deployment::new(anchor, limit, objective, ExactObservational),
            ledger: Ledger::new(limit, objective, limits, retain_frames)?,
            lemmas: reserved(MAX_LEMMAS).map_err(Rejected::Proof)?,
            refused,
        };
        let frame = encode_upgrade_width::<C>(width, 0, initial, &[]).map_err(Rejected::Proof)?;
        let record = service.prepare(Action::Deploy, service.cost(), &frame)?;
        service.ledger.push(record);
        Ok(service)
    }

    pub fn head_digest(&self) -> Digest {
        self.ledger.head_digest()
    }

    /// Recompute the header chain and all retained frame commitments.
    pub fn verify_chain(&self) -> bool {
        self.ledger.verify_chain()
    }

    pub fn execution_fuel(&self) -> usize {
        self.state.active().execution_fuel()
    }

    pub fn width(&self) -> usize {
        self.state.anchor.width()
    }

    /// Only the current public schedule, independent of any input records.
    pub fn program(&self) -> &[Merge] {
        self.state.active().program()
    }

    /// IDs for lemma applications are the positions in this append-only list.
    pub fn lemma_digests(&self) -> impl ExactSizeIterator<Item = Digest> + '_ {
        self.lemmas.iter().map(CertifiedLemma::digest)
    }

    pub fn ledger_bytes(&self) -> usize {
        self.ledger.ledger_bytes()
    }

    pub fn cost(&self) -> Cost {
        self.state.active().cost()
    }

    pub fn epoch(&self) -> u64 {
        self.state.epoch()
    }

    /// One-based, monotone even through rollback. Zero denotes no parent.
    pub fn revision(&self) -> u64 {
        self.ledger.revision()
    }

    pub fn history(&self) -> &[Record] {
        self.ledger.history()
    }

    pub fn refusals(&self) -> &VecDeque<RefusedProposal> {
        &self.refused
    }

    /// The owner may separately admit a declaration from an external proposer.
    /// Reject incompatible headers before allocating the schedules.
    pub fn register_lemma_bytes(
        &mut self,
        bytes: &[u8],
        fuel: &mut VerifyFuel,
    ) -> Result<u16, Rejected> {
        let lemma = CertifiedLemma::verify_bounded(
            bytes,
            None,
            self.width(),
            self.ledger.limits().max_proof_bytes,
            fuel,
        )
        .map_err(Rejected::Proof)?;
        self.register_lemma(lemma)
    }

    /// Owner-only. IDs are local positions in this observation's immutable
    /// table. Re-registering identical bytes returns the original ID.
    pub fn register_lemma(&mut self, lemma: CertifiedLemma<C>) -> Result<u16, Rejected> {
        if lemma.proof_bytes() > self.ledger.limits().max_proof_bytes {
            return Err(Rejected::Proof(ProofError::TooLarge));
        }
        if lemma.width() > self.width() {
            return Err(Rejected::Proof(ProofError::InvalidWidth));
        }
        if let Some(id) = self.lemmas.iter().position(|old| {
            old.digest() == lemma.digest() && old.canonical_bytes() == lemma.canonical_bytes()
        }) {
            return u16::try_from(id).map_err(|_| Rejected::LemmaTableFull);
        }
        if self.lemmas.len() >= MAX_LEMMAS {
            return Err(Rejected::LemmaTableFull);
        }
        let record = self.prepare(Action::RegisterLemma, self.cost(), lemma.canonical_bytes())?;
        let id = u16::try_from(self.lemmas.len()).map_err(|_| Rejected::LemmaTableFull)?;
        self.lemmas.push(lemma);
        self.ledger.push(record);
        Ok(id)
    }

    pub fn run(&self, flock: &Flock<N>, fuel: &mut Fuel) -> Result<C::Output, RunError> {
        self.state.active().run(flock, fuel)
    }

    pub fn run_in(
        &self,
        flock: &Flock<N>,
        arena: &mut Arena,
        fuel: &mut Fuel,
    ) -> Result<C::Output, RunError> {
        self.state.active().run_in(flock, arena, fuel)
    }

    pub fn auto_upgrade<'a>(&'a mut self, fuel: &'a mut VerifyFuel) -> ProofAutoUpgrade<'a, C, N> {
        ProofAutoUpgrade {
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

    fn install(&mut self, bytes: &[u8], fuel: &mut VerifyFuel) -> Result<(), Rejected> {
        let (candidate, proof) = decode_header(bytes, fuel)
            .map_err(Rejected::Proof)?
            .selection::<C>(
                self.width(),
                self.revision(),
                self.state.limit,
                self.ledger.limits().max_proof_bytes,
                fuel,
            )?;
        let next = self
            .state
            .active()
            .check_with(&candidate, &proof, &self.lemmas, fuel)
            .map_err(Rejected::Proof)?;
        let before = self.cost();
        let after = next.cost();
        if !self.state.step.accepts(before, after) {
            return Err(Rejected::Step(Refusal::Cost { before, after }));
        }
        let record = self.prepare(Action::Upgrade, after, bytes)?;
        self.state.replacement = Some(next);
        self.ledger.push(record);
        Ok(())
    }

    pub fn authorize_migration(
        &mut self,
        proposal: &[Merge],
        fuel: &mut VerifyFuel,
    ) -> Result<ProofMigrationPermit<'_, C, N>, Rejected> {
        check_limit(proposal.len(), self.state.limit)?;
        let next =
            Selection::verify_width(self.width(), proposal, fuel).map_err(Rejected::Proof)?;
        let frame = encode_upgrade_width::<C>(self.width(), self.revision(), proposal, &[])
            .map_err(Rejected::Proof)?;
        let record = self.prepare(Action::Migrate, next.cost(), &frame)?;
        Ok(ProofMigrationPermit {
            service: self,
            next,
            record,
        })
    }

    /// Delegate just one attempt to restore this epoch's anchor.
    pub fn rollback_handle(&mut self) -> RollbackHandle<'_, C, N> {
        RollbackHandle(self)
    }

    /// Retain every revision and restore the verified anchor of
    /// this epoch, without restoring fuel or reusing an old revision.
    pub fn rollback(&mut self) -> Result<(), Rejected> {
        if self.state.replacement.is_none() {
            return Err(Rejected::NoReplacement);
        }
        let anchor = &self.state.anchor;
        let frame = encode_upgrade_width::<C>(self.width(), self.revision(), anchor.program(), &[])
            .map_err(Rejected::Proof)?;
        let record = self.prepare(Action::Rollback, anchor.cost(), &frame)?;
        self.state.replacement = None;
        self.ledger.push(record);
        Ok(())
    }
}

/// A single-use recovery capability with no migration or registration API.
///
/// ```compile_fail,E0599
/// use pasco::{evolution::RollbackHandle, proof::CertifiedLemma, tags::MinWeight};
/// fn add(mut h: RollbackHandle<'_, MinWeight, 4>, lemma: CertifiedLemma<MinWeight>) {
///     h.register_lemma(lemma).unwrap();
/// }
/// ```
///
/// ```compile_fail,E0599
/// use pasco::{evolution::RollbackHandle, proof::VerifyFuel, tags::MinWeight};
/// fn migrate(mut h: RollbackHandle<'_, MinWeight, 4>, fuel: &mut VerifyFuel) {
///     h.authorize_migration(&[], fuel).unwrap().commit();
/// }
/// ```
pub struct RollbackHandle<'a, C, const N: usize>(&'a mut ProofService<C, N>);

impl<C: SelectionContract, const N: usize> RollbackHandle<'_, C, N> {
    pub fn rollback(self) -> Result<(), Rejected> {
        self.0.rollback()
    }
}

#[must_use = "dropping the permit cancels the migration"]
pub struct ProofMigrationPermit<'a, C, const N: usize> {
    service: &'a mut ProofService<C, N>,
    next: Selection<C, N>,
    record: Record,
}

impl<C, const N: usize> ProofMigrationPermit<'_, C, N> {
    pub fn commit(self) {
        self.service.state.anchor = self.next;
        self.service.state.replacement = None;
        self.service.state.epoch = self.record.epoch;
        self.service.ledger.push(self.record);
    }
}

/// The proposer sees only the decision. It cannot inspect the host's
/// balance, history, policy diagnostics, migration or rollback capabilities.
///
/// ```compile_fail
/// use pasco::{evolution::ProofAutoUpgrade, tags::MinSheepIndependent};
/// fn bypass(mut handle: ProofAutoUpgrade<'_, MinSheepIndependent, 16>) {
///     handle.rollback().unwrap();
/// }
/// ```
pub struct ProofAutoUpgrade<'a, C, const N: usize> {
    service: &'a mut ProofService<C, N>,
    fuel: &'a mut VerifyFuel,
}

impl<C: SelectionContract, const N: usize> ProofAutoUpgrade<'_, C, N> {
    pub fn try_upgrade(&mut self, bytes: &[u8]) -> Result<(), Declined> {
        self.service.install(bytes, self.fuel).map_err(|reason| {
            let revision = self.service.revision();
            let log = &mut self.service.refused;
            if log.len() == AUDIT_WINDOW {
                log.pop_front();
            }
            log.push_back(RefusedProposal { revision, reason });
            Declined
        })
    }
}
