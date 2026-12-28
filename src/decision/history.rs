//! PLB2 is a decision-only archive. Loading reconstructs every revision from
//! the owner's source. An archive contains no window, release or capability.
use super::*;
use crate::evolution::MAX_RECORDS;
use crate::logbook::{MAX_BYTES, MAX_REPLAY_VERIFY};
use crate::proof::VerifyFuel;
use checker::Schedule;
use std::collections::BTreeSet;

const MAGIC: &[u8; 4] = b"PLB2";
const ANCHOR: u8 = 0;
const UPGRADE: u8 = 1;
const ROLLBACK: u8 = 2;
/// Limit on a single proposed implementation. Does not include its head.
pub const MAX_PROPOSAL: usize = 8192;
const BAD: &str = "Invalid decision history.";
const FIXED: usize = 1 + 32 + 32 + 2 + 4 + 32; // action, parent, plan, lengths, digest
const HEADER: usize = 4 + 32 + 2 + 32; // magic, contract, count, archive checksum

fn take<'a>(rem: &mut &'a [u8], n: usize) -> Result<&'a [u8], String> {
    let (head, tail) = rem.split_at_checked(n).ok_or(BAD)?;
    *rem = tail;
    Ok(head)
}
fn number<const N: usize>(rem: &mut &[u8]) -> Result<[u8; N], String> {
    take(rem, N)?.try_into().map_err(|_| BAD.into())
}

/// An owner-controlled history. Hold the last trusted head independently
/// when rejecting an older, internally valid archive matters.
pub struct DecisionHistory {
    anchor: Decision,
    active: Decision,
    contract: Digest,
    head: Digest,
    records: Vec<u8>,
    revision: usize,
    replay_used: usize,
}

impl DecisionHistory {
    pub fn new(source: &str) -> Result<Self, String> {
        let mut history = Self::empty(source)?;
        history.append_anchor(Schedule::Current)?;
        Ok(history)
    }

    fn empty(source: &str) -> Result<Self, String> {
        let anchor = Decision::compile(source)?;
        Ok(Self {
            contract: anchor.contract_id(),
            active: anchor.clone(),
            anchor,
            head: Digest::ZERO,
            records: Vec::new(),
            revision: 0,
            replay_used: 0,
        })
    }

    fn append_anchor(&mut self, schedule: Schedule) -> Result<(), String> {
        let (_, proof) = checker::bounded(&self.anchor, &self.anchor, self.anchor.verify, schedule)
            .map_err(|r| r.message)?;
        self.append(ANCHOR, self.anchor.clone(), "", &proof, 0)
    }

    pub fn active(&self) -> &Decision {
        &self.active
    }
    pub fn contract_id(&self) -> Digest {
        self.contract
    }
    pub fn head_digest(&self) -> Digest {
        self.head
    }
    pub fn revision(&self) -> usize {
        self.revision
    }

    /// Recheck an exact proposal with the live head and an independent
    /// verification balance. A declined proposal cannot mutate the history.
    pub fn try_upgrade(
        &mut self,
        head: Digest,
        source: &str,
        budget: &mut VerifyFuel,
    ) -> Verdict<Report> {
        self.upgrade(head, source, budget, Schedule::Current)
    }

    fn upgrade(
        &mut self,
        head: Digest,
        source: &str,
        budget: &mut VerifyFuel,
        schedule: Schedule,
    ) -> Verdict<Report> {
        if head != self.head {
            return Err(Box::new(Report::new(3, "Stale decision head.")));
        }
        if source.len() > MAX_PROPOSAL || source.is_empty() {
            return Err(Box::new(Report::invalid(
                "Expected 1..=8192 proposal bytes.",
            )));
        }
        let limit = budget.remaining().min(self.active.verify);
        let cost = source.len();
        if limit < cost {
            return Err(Box::new(Report::new(
                4,
                "Insufficient verifier budget for proposal bytes.",
            )));
        }
        budget
            .reserve(&[cost])
            .map_err(|_| Box::new(Report::new(4, "Verifier exhausted.")))?;
        let next = parser::implementation(&self.anchor, source).map_err(|e| {
            let mut r = Report::invalid(e);
            r.verify_used = cost;
            Box::new(r)
        })?;
        next.check_bounds().map_err(|mut e| {
            e.verify_used = cost;
            e
        })?;
        let result = checker::bounded(&self.active, &next, limit - cost, schedule);
        let used = match &result {
            Ok((r, _)) => r.verify_used,
            Err(e) => e.verify_used,
        };
        budget
            .reserve(&[used])
            .map_err(|_| Box::new(Report::new(4, "Verifier exhausted.")))?;
        let (mut r, proof) = result.map_err(|mut e| {
            e.verify_used += cost;
            e.verify_limit = Some(limit);
            e
        })?;
        r.verify_used += cost;
        r.verify_limit = Some(limit);
        if r.improves != Some(true) {
            r.code = 3;
            r.message = "No strict improvement under the live objective.".into();
            return Err(Box::new(r));
        }
        self.append(UPGRADE, next, source, &proof, r.verify_used)
            .map_err(|message| {
                r.code = 3;
                r.message = message;
                Box::new(r.clone())
            })?;
        Ok(r)
    }

    pub fn rollback(&mut self) -> Result<(), String> {
        if self.active.impl_id() == self.anchor.impl_id() {
            return Err("No active upgrade to roll back.".into());
        }
        self.append(ROLLBACK, self.anchor.clone(), "", &[], 0)
    }

    fn append(
        &mut self,
        action: u8,
        next: Decision,
        source: &str,
        proof: &[u8],
        used: usize,
    ) -> Result<(), String> {
        let extra = usize::from(action == UPGRADE);
        if self.revision + 1 + extra > MAX_RECORDS
            || HEADER + self.records.len() + FIXED * (1 + extra) + source.len() + proof.len()
                > MAX_BYTES
            || self.replay_used + used > MAX_REPLAY_VERIFY
        {
            return Err("Decision history would exceed its bounds or rollback reserve.".into());
        }
        let mut record = Vec::with_capacity(FIXED + source.len() + proof.len());
        record.push(action);
        record.extend(self.head.as_bytes());
        record.extend(next.impl_id().as_bytes());
        record.extend((source.len() as u16).to_le_bytes());
        record.extend((proof.len() as u32).to_le_bytes());
        record.extend(source.as_bytes());
        record.extend(proof);
        let mut h = crate::digest::Hasher::new();
        h.update(b"Pasco decision record v2\0");
        h.update(self.contract.as_bytes());
        h.update(&record);
        let head = h.finalize();
        record.extend(head.as_bytes());
        self.records
            .try_reserve(record.len())
            .map_err(|_| "Cannot allocate history.")?;
        self.records.extend(record);
        self.active = next;
        self.head = head;
        self.revision += 1;
        self.replay_used += used;
        Ok(())
    }

    pub fn encode(&self) -> Vec<u8> {
        let mut bytes = Vec::with_capacity(HEADER + self.records.len());
        bytes.extend(MAGIC);
        bytes.extend(self.contract.as_bytes());
        bytes.extend((self.revision as u16).to_le_bytes());
        bytes.extend(&self.records);
        bytes.extend(sha256(&bytes).as_bytes());
        bytes
    }

    /// Check framing, recompute the cost, admission decision, certificate
    /// and hash chain of every record, then compare the optional pinned head.
    pub fn open(source: &str, bytes: &[u8], expected: Option<Digest>) -> Result<Self, String> {
        if !(HEADER..=MAX_BYTES).contains(&bytes.len()) {
            return Err(BAD.into());
        }
        let (mut rem, sum) = bytes.split_last_chunk::<32>().ok_or(BAD)?;
        if sha256(rem).as_bytes() != sum || take(&mut rem, 4)? != MAGIC {
            return Err(BAD.into());
        }
        let mut history = Self::empty(source)?;
        if take(&mut rem, 32)? != history.contract.as_bytes() {
            return Err("Decision contract mismatch.".into());
        }
        let count = usize::from(u16::from_le_bytes(number(&mut rem)?));
        if !(1..=MAX_RECORDS).contains(&count) {
            return Err(BAD.into());
        }
        let mut budget = VerifyFuel::new(MAX_REPLAY_VERIFY);
        for index in 0..count {
            let raw = rem;
            let [action] = number(&mut rem)?;
            take(&mut rem, 64)?;
            let text_len = usize::from(u16::from_le_bytes(number(&mut rem)?));
            let proof_len = u32::from_le_bytes(number(&mut rem)?) as usize;
            if text_len > MAX_PROPOSAL || proof_len > 65536 {
                return Err(BAD.into());
            }
            let proposal = std::str::from_utf8(take(&mut rem, text_len)?).map_err(|_| BAD)?;
            // The magic selects a cost schedule only. Every byte, including
            // this header, must match evidence regenerated by that checker.
            let proof = take(&mut rem, proof_len)?;
            let schedule = if proof.starts_with(b"PDC1") {
                Schedule::Legacy
            } else {
                Schedule::Current
            };
            take(&mut rem, 32)?;
            let start = if index == 0 { 0 } else { history.records.len() };
            match (index, action) {
                (0, ANCHOR) => history.append_anchor(schedule)?,
                (0, _) => return Err(BAD.into()),
                (_, UPGRADE) => {
                    history
                        .upgrade(history.head, proposal, &mut budget, schedule)
                        .map_err(|_| "Decision replay rejected an upgrade.")?;
                }
                (_, ROLLBACK) => history.rollback()?,
                _ => return Err(BAD.into()),
            }
            if history.records.get(start..) != raw.get(..raw.len() - rem.len()) {
                return Err("Decision record differs from replay.".into());
            }
        }
        if !rem.is_empty() {
            return Err(BAD.into());
        }
        if expected.is_some_and(|head| head != history.head) {
            return Err("Decision head differs from trusted pin.".into());
        }
        Ok(history)
    }
}

impl Decision {
    /// A bounded untrusted suggestion. No proof status is attached to this
    /// string. Admission re-parses and rechecks it just like an agent reply.
    pub fn count_proposal(&self) -> Option<String> {
        // Match parser::boolean. Wrapping every binary operation would
        // exhaust its nesting limit even on a flat chain of 32 tests.
        fn operand((precedence, text): (u8, String), minimum: u8) -> String {
            if precedence < minimum {
                format!("({text})")
            } else {
                text
            }
        }

        let mut seen = BTreeSet::new();
        let mut source = String::new();
        for slot in &self.slots {
            if !seen.insert(&slot.name) {
                continue;
            }
            let mut stack = Vec::new();
            for term in slot.expr.normalize(self.width) {
                let part = match term {
                    Term::Const(b) => (3, b.to_string()),
                    Term::Hit(a) => (
                        3,
                        format!(
                            "CountAtLeast(batch, {}{}) >= {}",
                            a.threshold,
                            parser::unit_suffix(&self.unit),
                            a.needed
                        ),
                    ),
                    Term::Not => (3, format!("!{}", operand(stack.pop()?, 3))),
                    Term::And | Term::Or => {
                        let (p, op) = if term == Term::And {
                            (2, " && ")
                        } else {
                            (1, " || ")
                        };
                        // Both operators associate to the left. Preserve
                        // a right subtree even for equal precedence: the
                        // certificate commits to the exact postfix tree.
                        let right = operand(stack.pop()?, p + 1);
                        let mut left = operand(stack.pop()?, p);
                        left.push_str(op);
                        left.push_str(&right);
                        (p, left)
                    }
                };
                stack.push(part);
            }
            let (_, expression) = stack.pop()?;
            source.push_str(&format!("implement {} = {expression}\n", slot.name));
            if source.len() > MAX_PROPOSAL {
                return None;
            }
        }
        let plan = parser::implementation(self, &source).ok()?;
        self.objective
            .accepts(self.cost(), plan.cost())
            .then_some(source)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn replay_legacy_proofs_exactly_then_append_pdc2() {
        let laws = (0..8)
            .map(|i| format!("OrderStatistic(batch, {}) >= {}", 80 + i, 100 + i * 10))
            .collect::<Vec<_>>()
            .join(" && ");
        let plans = (0..8)
            .map(|i| format!("CountAtLeast(batch, {}) >= {}", 100 + i * 10, 20 - i))
            .collect::<Vec<_>>()
            .join(" && ");
        let law = format!(
            "service Test {{ input batch: Batch<u32,100> law flag = {laws}
            grant {{ fuel <= 60000 cost oblivious domain release {{ observe flag; quota 1 }} }}
            emit release <- flag evolve {{ preserves exact_output improves work verify <= 256000 }} }}"
        );
        let plan = format!("implement flag = {plans}");
        let mut legacy = DecisionHistory::empty(&law).unwrap();
        legacy.append_anchor(Schedule::Legacy).unwrap();
        let mut budget = VerifyFuel::new(30000);
        let prior = legacy
            .upgrade(legacy.head, &plan, &mut budget, Schedule::Legacy)
            .unwrap();
        // Exact costs and head exported by 7002daf.
        assert_eq!(prior.verify_used, 14667);
        assert_eq!(
            legacy.head.to_string(),
            "18228cd87e6072693a7f7db447d8fa5bbd936b1ad3eb616cac805239e68eb00e"
        );
        let bytes = legacy.encode();
        let mut mixed = DecisionHistory::open(&law, &bytes, Some(legacy.head)).unwrap();
        assert_eq!(mixed.replay_used, prior.verify_used);
        assert_eq!(mixed.encode(), bytes);
        mixed.rollback().unwrap();
        let current = mixed.try_upgrade(mixed.head, &plan, &mut budget).unwrap();
        assert_eq!(current.verify_used, 367 + plan.len());
        let archive = mixed.encode();
        let loaded = DecisionHistory::open(&law, &archive, Some(mixed.head)).unwrap();
        assert_eq!(loaded.replay_used, prior.verify_used + current.verify_used);
        assert_eq!(loaded.encode(), archive);
    }
}
