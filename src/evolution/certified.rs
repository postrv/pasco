//! Owner-controlled proof service. Only canonical bytes cross the proposal
//! boundary. History is bounded and local to this service.

use std::collections::VecDeque;

use super::{
    Cost, CostImprovement, Deployment, ExactObservational, Refusal, Rejected, check_limit,
};
use crate::Fuel;
use crate::digest::{Digest, sha256};
use crate::memory::Arena;
use crate::proof::wire::{MAX_FRAME, decode_header, encode_upgrade};
use crate::proof::{
    CertifiedLemma, Merge, ProofError, RunError, Selection, SelectionContract, VerifyFuel, reserved,
};
use crate::tags::Flock;

pub const MAX_RECORDS: usize = 128;
pub const MAX_LEMMAS: usize = 32;
const AUDIT_WINDOW: usize = 32;
/// Fixed byte size of a hash-chained record header (also the full size of a
/// compact-mode record).
pub const COMPACT_RECORD_BYTES: usize = 6 + 8 * 8 + 32 + 32;
const RECORD_PREFIX: usize = COMPACT_RECORD_BYTES;

/// Maximum encoded proof tail per submission and total canonical bytes
/// across the service history. Owners may tighten either ceiling.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProofLimits {
    pub max_proof_bytes: usize,
    pub max_ledger_bytes: usize,
}

impl Default for ProofLimits {
    fn default() -> Self {
        Self {
            max_proof_bytes: 8 * 1024,
            max_ledger_bytes: 1024 * 1024,
        }
    }
}

/// The entire negative response visible through the delegated handle.
#[derive(Debug, PartialEq, Eq)]
pub struct Declined;

#[derive(Debug, PartialEq, Eq)]
pub struct RefusedProposal {
    pub revision: u64,
    pub reason: Rejected,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Action {
    Deploy = 1,
    Upgrade = 2,
    Migrate = 3,
    Rollback = 4,
    RegisterLemma = 5,
}

/// An append position identifies a revision within one history. Every record
/// commits via SHA-256 to its parent digest, policy header and input frame.
#[derive(Debug, PartialEq, Eq)]
pub struct Record {
    pub action: Action,
    pub epoch: u64,
    pub anchor: u64,
    pub parent: u64,
    pub cost: Cost,
    pub prev_digest: Digest,
    pub frame_digest: Digest,
    pub digest: Digest,
    bytes: Vec<u8>,
}

impl Record {
    pub fn canonical_bytes(&self) -> &[u8] {
        &self.bytes
    }
}

pub struct ProofService<C, const N: usize> {
    state: Deployment<Selection<C, N>, CostImprovement, ExactObservational>,
    records: Vec<Record>,
    limits: ProofLimits,
    retain_frames: bool,
    refused: VecDeque<RefusedProposal>,
    lemmas: Vec<CertifiedLemma<C>>,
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
        let defaults = ProofLimits::default();
        if limits.max_proof_bytes > defaults.max_proof_bytes
            || limits.max_ledger_bytes > defaults.max_ledger_bytes
        {
            return Err(Rejected::Proof(ProofError::TooLarge));
        }
        Self::deploy_inner(initial, limit, objective, limits, true, fuel)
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
        let defaults = ProofLimits::default();
        if limits.max_proof_bytes > MAX_FRAME
            || limits.max_ledger_bytes > defaults.max_ledger_bytes
        {
            return Err(Rejected::Proof(ProofError::TooLarge));
        }
        Self::deploy_inner(initial, limit, objective, limits, false, fuel)
    }

    fn deploy_inner(
        initial: &[Merge],
        limit: usize,
        objective: CostImprovement,
        limits: ProofLimits,
        retain_frames: bool,
        fuel: &mut VerifyFuel,
    ) -> Result<Self, Rejected> {
        check_limit(initial.len(), limit)?;
        let anchor = Selection::verify(initial, fuel).map_err(Rejected::Proof)?;
        let mut refused = VecDeque::new();
        refused
            .try_reserve_exact(AUDIT_WINDOW)
            .map_err(|_| Rejected::Proof(ProofError::AllocationFailed))?;
        let mut service = Self {
            state: Deployment::new(anchor, limit, objective, ExactObservational),
            limits,
            retain_frames,
            records: reserved(MAX_RECORDS).map_err(Rejected::Proof)?,
            lemmas: reserved(MAX_LEMMAS).map_err(Rejected::Proof)?,
            refused,
        };
        let frame = encode_upgrade::<C, N>(0, initial, &[]).map_err(Rejected::Proof)?;
        let record = service.prepare(Action::Deploy, service.cost(), &frame)?;
        service.records.push(record);
        Ok(service)
    }

    pub fn head_digest(&self) -> Digest {
        self.records.last().map_or(Digest::ZERO, |r| r.digest)
    }

    /// Independently re-hash every record from genesis to head, verifying
    /// hash-chain continuity and (when frames are retained) frame commitments.
    pub fn verify_chain(&self) -> bool {
        let mut expected_prev = Digest::ZERO;
        for record in &self.records {
            if record.prev_digest != expected_prev {
                return false;
            }
            let Some(header) = record.bytes.get(..RECORD_PREFIX) else {
                return false;
            };
            if header.get(..4) != Some(b"NLR3".as_slice()) {
                return false;
            }
            if header.get(70..102) != Some(record.prev_digest.as_bytes().as_slice()) {
                return false;
            }
            if header.get(102..134) != Some(record.frame_digest.as_bytes().as_slice()) {
                return false;
            }
            if sha256(header) != record.digest {
                return false;
            }
            if self.retain_frames {
                let Some(frame) = record.bytes.get(RECORD_PREFIX..) else {
                    return false;
                };
                if sha256(frame) != record.frame_digest {
                    return false;
                }
            } else if record.bytes.len() != RECORD_PREFIX {
                return false;
            }
            expected_prev = record.digest;
        }
        true
    }

    pub fn execution_fuel(&self) -> usize {
        self.state.active().execution_fuel()
    }

    pub fn ledger_bytes(&self) -> usize {
        self.records.iter().map(|record| record.bytes.len()).sum()
    }

    pub fn cost(&self) -> Cost {
        self.state.active().cost()
    }

    pub fn epoch(&self) -> u64 {
        self.state.epoch()
    }

    /// One-based, monotone even through rollback. Zero denotes no parent.
    pub fn revision(&self) -> u64 {
        self.records.len() as u64
    }

    pub fn history(&self) -> &[Record] {
        &self.records
    }

    pub fn refusals(&self) -> &VecDeque<RefusedProposal> {
        &self.refused
    }

    /// Owner-only. IDs are local positions in this observation's immutable
    /// table. Re-registering identical bytes returns the original ID.
    pub fn register_lemma(&mut self, lemma: CertifiedLemma<C>) -> Result<u16, Rejected> {
        if lemma.proof_bytes() > self.limits.max_proof_bytes {
            return Err(Rejected::Proof(ProofError::TooLarge));
        }
        if lemma.width() > N {
            return Err(Rejected::Proof(ProofError::InvalidWidth));
        }
        if let Some(id) = self.lemmas.iter().position(|old| {
            old.digest() == lemma.digest() && old.canonical_bytes() == lemma.canonical_bytes()
        }) {
            return Ok(id as u16);
        }
        if self.lemmas.len() >= MAX_LEMMAS {
            return Err(Rejected::LemmaTableFull);
        }
        let record = self.prepare(Action::RegisterLemma, self.cost(), lemma.canonical_bytes())?;
        let id = self.lemmas.len() as u16;
        self.lemmas.push(lemma);
        self.records.push(record);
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

    // Finish all fallible work before changing the deployment. Reserve the
    // last available entry for an owner rollback after an automatic change.
    fn prepare(&self, action: Action, cost: Cost, frame: &[u8]) -> Result<Record, Rejected> {
        let parent = self.revision();
        if self.records.len() >= MAX_RECORDS
            || (matches!(action, Action::Upgrade | Action::RegisterLemma)
                && self.records.len() == MAX_RECORDS - 1)
        {
            return Err(Rejected::LedgerFull);
        }
        let epoch = if action == Action::Migrate {
            self.epoch()
                .checked_add(1)
                .ok_or(Rejected::EpochExhausted)?
        } else {
            self.epoch()
        };
        let anchor = match action {
            Action::Deploy | Action::Migrate => parent + 1,
            _ => self.records.last().ok_or(Rejected::NoReplacement)?.anchor,
        };
        // The rollback frame repeats the anchor schedule with a new revision
        // of exactly the same encoded length. Never spend its byte allowance.
        let needs_rollback = action == Action::Upgrade
            || (action == Action::RegisterLemma && self.state.replacement.is_some());
        let headroom = if needs_rollback {
            self.records
                .iter()
                .rev()
                .find(|r| matches!(r.action, Action::Deploy | Action::Migrate))
                .ok_or(Rejected::NoReplacement)?
                .bytes
                .len()
        } else {
            0
        };
        let payload_len = if self.retain_frames { frame.len() } else { 0 };
        let size = RECORD_PREFIX
            .checked_add(payload_len)
            .ok_or(Rejected::LedgerFull)?;
        if self
            .ledger_bytes()
            .checked_add(size)
            .and_then(|n| n.checked_add(headroom))
            .is_none_or(|n| n > self.limits.max_ledger_bytes)
        {
            return Err(Rejected::LedgerFull);
        }
        let objective = match self.state.step {
            CostImprovement::Work => 1,
            CostImprovement::Depth => 2,
            CostImprovement::Pareto => 3,
        };
        let prev_digest = self.head_digest();
        let frame_digest = sha256(frame);
        // Record version, action, policy, fixed-width metadata, chain digests
        // and (in full-frame mode) the canonical input frame.
        let mut bytes = reserved(size).map_err(Rejected::Proof)?;
        bytes.extend(b"NLR3");
        bytes.extend([action as u8, objective]);
        for field in [
            parent,
            epoch,
            anchor,
            self.state.limit as u64,
            self.limits.max_proof_bytes as u64,
            self.limits.max_ledger_bytes as u64,
            cost.work as u64,
            cost.depth as u64,
        ] {
            bytes.extend(field.to_le_bytes());
        }
        bytes.extend_from_slice(prev_digest.as_bytes());
        bytes.extend_from_slice(frame_digest.as_bytes());
        let digest = sha256(&bytes);
        if self.retain_frames {
            bytes.extend_from_slice(frame);
        }
        Ok(Record {
            action,
            parent,
            epoch,
            anchor,
            cost,
            prev_digest,
            frame_digest,
            digest,
            bytes,
        })
    }

    fn install(&mut self, bytes: &[u8], fuel: &mut VerifyFuel) -> Result<(), Rejected> {
        let (candidate, proof) = decode_header(bytes, fuel)
            .map_err(Rejected::Proof)?
            .selection::<C, N>(
                self.revision(),
                self.state.limit,
                self.limits.max_proof_bytes,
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
        self.records.push(record);
        Ok(())
    }

    pub fn authorize_migration(
        &mut self,
        proposal: &[Merge],
        fuel: &mut VerifyFuel,
    ) -> Result<ProofMigrationPermit<'_, C, N>, Rejected> {
        check_limit(proposal.len(), self.state.limit)?;
        let next = Selection::verify(proposal, fuel).map_err(Rejected::Proof)?;
        let frame =
            encode_upgrade::<C, N>(self.revision(), proposal, &[]).map_err(Rejected::Proof)?;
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
        let frame = encode_upgrade::<C, N>(self.revision(), anchor.program(), &[])
            .map_err(Rejected::Proof)?;
        let record = self.prepare(Action::Rollback, anchor.cost(), &frame)?;
        self.state.replacement = None;
        self.records.push(record);
        Ok(())
    }
}

/// A single-use recovery capability with no migration or registration API.
///
/// ```compile_fail,E0599
/// use newlang::{evolution::RollbackHandle, proof::CertifiedLemma, tags::MinWeight};
/// fn add(mut h: RollbackHandle<'_, MinWeight, 4>, lemma: CertifiedLemma<MinWeight>) {
///     h.register_lemma(lemma).unwrap();
/// }
/// ```
///
/// ```compile_fail,E0599
/// use newlang::{evolution::RollbackHandle, proof::VerifyFuel, tags::MinWeight};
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
        self.service.records.push(self.record);
    }
}

/// The proposer sees only the decision. It cannot inspect the host's
/// balance, history, policy diagnostics, migration or rollback capabilities.
///
/// ```compile_fail
/// use newlang::{evolution::ProofAutoUpgrade, tags::MinSheepIndependent};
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
