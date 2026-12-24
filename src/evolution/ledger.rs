//! Shared, append-only history for verified services. The caller owns the
//! program state. Preparing a record finishes every fallible ledger operation
//! before the caller changes its active program or commits a migration.

use super::{Cost, CostImprovement, Rejected};
use crate::digest::{Digest, sha256};
use crate::proof::{ProofError, reserved, wire::MAX_FRAME};

pub const MAX_RECORDS: usize = 128;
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

impl ProofLimits {
    pub(super) fn validate(self, retain_frames: bool) -> Result<(), Rejected> {
        let defaults = Self::default();
        let proof_cap = if retain_frames {
            defaults.max_proof_bytes
        } else {
            MAX_FRAME
        };
        if self.max_proof_bytes > proof_cap || self.max_ledger_bytes > defaults.max_ledger_bytes {
            return Err(Rejected::Proof(ProofError::TooLarge));
        }
        Ok(())
    }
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

pub(super) struct Ledger {
    limit: usize,
    objective: CostImprovement,
    limits: ProofLimits,
    retain_frames: bool,
    records: Vec<Record>,
}

impl Ledger {
    pub(super) fn new(
        limit: usize,
        objective: CostImprovement,
        limits: ProofLimits,
        retain_frames: bool,
    ) -> Result<Self, Rejected> {
        limits.validate(retain_frames)?;
        Ok(Self {
            limit,
            objective,
            limits,
            retain_frames,
            records: reserved(MAX_RECORDS).map_err(Rejected::Proof)?,
        })
    }

    pub(super) fn limits(&self) -> ProofLimits {
        self.limits
    }

    pub(super) fn head_digest(&self) -> Digest {
        self.records.last().map_or(Digest::ZERO, |r| r.digest)
    }

    /// Independently re-hash every record from genesis to head, verifying
    /// hash-chain continuity and (when frames are retained) frame commitments.
    pub(super) fn verify_chain(&self) -> bool {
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

    pub(super) fn ledger_bytes(&self) -> usize {
        self.records.iter().map(|record| record.bytes.len()).sum()
    }

    /// One-based, monotone even through rollback. Zero denotes no parent.
    pub(super) fn revision(&self) -> u64 {
        self.records.len() as u64
    }

    pub(super) fn history(&self) -> &[Record] {
        &self.records
    }

    // Finish all fallible work before changing the deployment. Reserve the
    // last available entry for an owner rollback after an automatic change.
    pub(super) fn prepare(
        &self,
        action: Action,
        cost: Cost,
        frame: &[u8],
        epoch: u64,
        has_replacement: bool,
    ) -> Result<Record, Rejected> {
        let parent = self.revision();
        if self.records.len() >= MAX_RECORDS
            || (matches!(action, Action::Upgrade | Action::RegisterLemma)
                && self.records.len() == MAX_RECORDS - 1)
        {
            return Err(Rejected::LedgerFull);
        }
        let epoch = if action == Action::Migrate {
            epoch.checked_add(1).ok_or(Rejected::EpochExhausted)?
        } else {
            epoch
        };
        let anchor = match action {
            Action::Deploy | Action::Migrate => parent + 1,
            _ => self.records.last().ok_or(Rejected::NoReplacement)?.anchor,
        };
        // Compact recovery needs one header. In full mode a rollback
        // repeats the anchor schedule with the same encoded length.
        let needs_rollback =
            action == Action::Upgrade || (action == Action::RegisterLemma && has_replacement);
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
        let objective = match self.objective {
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
            self.limit as u64,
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

    // The service keeps an exclusive borrow from prepare through commit.
    // Capacity for every permitted record was reserved at construction.
    pub(super) fn push(&mut self, record: Record) {
        self.records.push(record);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rollback_space_follows_the_latest_anchor_in_both_storage_modes() {
        let cost = Cost { work: 5, depth: 2 };
        for full in [true, false] {
            // Four slots for deploy, migrate, upgrade and rollback. In full
            // mode the two copies of the new anchor need six payload bytes.
            let limits = ProofLimits {
                max_ledger_bytes: 4 * COMPACT_RECORD_BYTES + if full { 8 } else { 0 },
                ..ProofLimits::default()
            };
            let mut ledger = Ledger::new(5, CostImprovement::Work, limits, full).unwrap();
            let initial = ledger
                .prepare(Action::Deploy, cost, b"A", 0, false)
                .unwrap();
            ledger.push(initial);
            let migration = ledger
                .prepare(Action::Migrate, cost, b"BBB", 0, false)
                .unwrap();
            assert_eq!(ledger.revision(), 1);
            assert_eq!((migration.epoch, migration.anchor), (1, 2));
            ledger.push(migration);
            let change = ledger
                .prepare(Action::Upgrade, cost, b"C", 1, false)
                .unwrap();
            ledger.push(change);
            assert_eq!(
                ledger.prepare(Action::RegisterLemma, cost, b"L", 1, true),
                Err(Rejected::LedgerFull)
            );
            let rollback = ledger
                .prepare(Action::Rollback, cost, b"BBB", 1, true)
                .unwrap();
            assert_eq!(
                (rollback.epoch, rollback.anchor, rollback.parent),
                (1, 2, 3)
            );
            ledger.push(rollback);
            assert_eq!(ledger.ledger_bytes(), limits.max_ledger_bytes);
            assert!(ledger.verify_chain());
        }
    }
}
