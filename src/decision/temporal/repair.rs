//! Bounded strategy repair over public monitor counterexamples.
//!
//! A guest sees only PTQ1, never the host's evaluation data. Its PTR1
//! answer is an untrusted table. Always call [TemporalMonitor::admit] on
//! the returned source before scoring it or using it in a stage.

use super::{Action, Signal, TemporalMonitor, Violation};
use crate::digest::{Digest, sha256};
use std::fmt::Write;

const WIDTH: usize = Signal::ALL.len() * 2;
const ALL: u8 = 0b1111;
const QUERY_HEADER: usize = 4 + 32 + 2 + 1;
const REPLY_HEADER: usize = 4 + 32;
/// Maximum PTR1 size excluding the transport length prefix.
pub const MAX_REPLY: usize = REPLY_HEADER + WIDTH * 64;
const INVALID: &str = "invalid PTQ1 request";
const REGRESSION: &str = "proposal violates a previously learned action mask";

/// One cell in a PTQ1 request. Only masks established by an earlier
/// counterexample constrain the guest at this point.
#[derive(Debug, Clone, Copy)]
pub struct Cell {
    /// Zero-based position in the owner's lexicographically sorted nodes.
    pub node: u8,
    pub signal: Signal,
    /// True exactly when the monitor has no remaining holds.
    pub deadline: bool,
    mask: u8,
}

impl Cell {
    /// Eligibility for a proposal. Admission still checks every reachable cell.
    pub fn allows(self, action: Action) -> bool {
        self.mask & action.bit() != 0
    }

    pub fn allowed(self) -> impl Iterator<Item = Action> {
        Action::ALL.into_iter().filter(move |a| self.allows(*a))
    }
}

/// Guest view of one bounded PTQ1 request.
pub struct Request<'a> {
    bytes: &'a [u8],
    masks: &'a [u8],
    monitor: Digest,
    round: u16,
}

impl<'a> Request<'a> {
    pub fn decode(bytes: &'a [u8]) -> Result<Self, &'static str> {
        let (id, rest) = bytes
            .strip_prefix(b"PTQ1")
            .and_then(|body| body.split_first_chunk::<32>())
            .ok_or(INVALID)?;
        let ([lo, hi, nodes], masks) = rest.split_first_chunk::<3>().ok_or(INVALID)?;
        let round = u16::from_le_bytes([*lo, *hi]);
        if !(1..=64).contains(nodes)
            || masks.len() != WIDTH * usize::from(*nodes)
            || masks.iter().filter(|&&m| m != ALL).count() != usize::from(round)
        {
            return Err(INVALID);
        }
        let request = Self {
            bytes,
            masks,
            monitor: Digest::from_bytes(*id),
            round,
        };
        for cell in request.cells().filter(|cell| cell.mask != ALL) {
            if !(1..ALL).contains(&cell.mask)
                || (cell.deadline && cell.allows(Action::Hold))
                || (cell.signal == Signal::Inconclusive && cell.mask != Action::Pause.bit())
            {
                return Err(INVALID);
            }
        }
        Ok(request)
    }

    pub fn monitor_id(&self) -> Digest {
        self.monitor
    }

    /// Number of learned cells. The first request is round zero.
    pub fn round(&self) -> u16 {
        self.round
    }

    pub fn cells(&self) -> impl Iterator<Item = Cell> + '_ {
        let columns = Signal::ALL
            .into_iter()
            .flat_map(|signal| [(signal, false), (signal, true)]);
        self.masks.iter().enumerate().zip(columns.cycle()).map(
            |((index, &mask), (signal, deadline))| Cell {
                node: (index / WIDTH) as u8,
                signal,
                deadline,
                mask,
            },
        )
    }

    /// Encode one complete PTR1 bound to the exact request. A guest may
    /// choose a new action in any cell within the learned constraints.
    pub fn reply(&self, mut choose: impl FnMut(Cell) -> Action) -> Result<Vec<u8>, &'static str> {
        let mut out = Vec::with_capacity(REPLY_HEADER + self.masks.len());
        out.extend(b"PTR1");
        out.extend(sha256(self.bytes).as_bytes());
        for cell in self.cells() {
            let action = choose(cell);
            if !cell.allows(action) {
                return Err(REGRESSION);
            }
            out.push(action as u8);
        }
        Ok(out)
    }
}

/// Host-owned state for a single search under one immutable monitor.
pub struct Repair<'a> {
    monitor: &'a TemporalMonitor,
    masks: Vec<u8>,
    round: u16,
}

impl<'a> Repair<'a> {
    pub fn new(monitor: &'a TemporalMonitor) -> Self {
        Self {
            monitor,
            masks: vec![ALL; WIDTH * monitor.spec.nodes.len()],
            round: 0,
        }
    }

    pub fn request(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(QUERY_HEADER + self.masks.len());
        out.extend(b"PTQ1");
        out.extend(self.monitor.monitor_id().as_bytes());
        out.extend(self.round.to_le_bytes());
        out.push(self.monitor.spec.nodes.len() as u8);
        out.extend(&self.masks);
        out
    }

    /// Validate framing, binding, action tags and all prior repairs.
    /// Only the host supplies names, syntax and table structure.
    pub fn proposal(&self, reply: &[u8]) -> Result<String, String> {
        let (digest, tags) = reply
            .strip_prefix(b"PTR1")
            .and_then(|body| body.split_first_chunk::<32>())
            .ok_or("invalid PTR1 reply")?;
        if tags.len() != self.masks.len() || digest != sha256(&self.request()).as_bytes() {
            return Err("wrong PTR1 length or request binding".into());
        }
        let mut actions = Vec::with_capacity(tags.len());
        for (&tag, &mask) in tags.iter().zip(&self.masks) {
            let action = *Action::ALL
                .get(usize::from(tag))
                .ok_or("invalid PTR1 action")?;
            if mask & action.bit() == 0 {
                return Err(REGRESSION.into());
            }
            actions.push(action);
        }
        render(self.monitor, actions.into_iter())
    }

    /// Learn one new mask from the monitor's shortest witness. Check its
    /// prefix of permitted holds against this owner before changing state.
    pub fn learn(&mut self, violation: &Violation) -> Result<(), String> {
        const BAD: &str = "invalid repair witness for this monitor";
        let (&last, past) = violation.signals.split_last().ok_or(BAD)?;
        let mut node = self.monitor.spec.initial;
        let mut remaining = self.monitor.holds();
        if past.len() > usize::from(remaining) {
            return Err(BAD.into());
        }
        for &signal in past {
            let rule = self.monitor.rule(node, signal).ok_or(BAD)?;
            if rule.allowed(remaining) & Action::Hold.bit() == 0 {
                return Err(BAD.into());
            }
            node = rule.next.ok_or(BAD)?;
            remaining -= 1;
        }
        let state = self.monitor.spec.nodes.get(usize::from(node)).ok_or(BAD)?;
        let mask = self.monitor.rule(node, last).ok_or(BAD)?.allowed(remaining);
        if violation.node != state.name
            || violation.remaining != remaining
            || mask & violation.proposed.bit() != 0
            || mask != violation.allowed().fold(0, |m, action| m | action.bit())
        {
            return Err(BAD.into());
        }
        let index = usize::from(node) * WIDTH + last as usize * 2 + usize::from(remaining == 0);
        let cell = self.masks.get_mut(index).ok_or(BAD)?;
        if *cell != ALL {
            return Err("duplicate repair witness".into());
        }
        *cell = mask;
        // Every update consumes a fresh cell. At most 64 × 6 can be learned.
        self.round += 1;
        Ok(())
    }
}

pub(super) fn render(
    m: &TemporalMonitor,
    mut actions: impl Iterator<Item = Action>,
) -> Result<String, String> {
    let mut source = String::from("strategy Proposed {\n");
    for node in &m.spec.nodes {
        writeln!(source, "    state {} {{", node.name).map_err(|e| e.to_string())?;
        for signal in Signal::ALL {
            let regular = actions.next().ok_or("missing regular action")?;
            let deadline = actions.next().ok_or("missing deadline action")?;
            writeln!(
                source,
                "        {} {} deadline {}",
                signal.name(),
                regular.name(),
                deadline.name(),
            )
            .map_err(|e| e.to_string())?;
        }
        source.push_str("    }\n");
    }
    if actions.next().is_some() {
        return Err("unexpected extra action".into());
    }
    source.push_str("}\n");
    Ok(source)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::decision::temporal::{AdmissionError, Limits};

    const LAW: &str = include_str!("../../../examples/canary.law.pasco");

    fn witness(m: &TemporalMonitor, proposed: &str) -> Violation {
        match m.admit(proposed, Limits::default()).unwrap_err() {
            AdmissionError::Unsafe { witness, .. } => witness,
            error => panic!("{error}"),
        }
    }

    #[test]
    fn strict_protocol_rejects_truncation_padding_wrong_tags_and_impossible_masks() {
        let monitor = TemporalMonitor::compile(LAW).unwrap();
        let host = Repair::new(&monitor);
        let query = host.request();
        assert_eq!(query.len(), 39 + 36);
        let req = Request::decode(&query).unwrap();
        assert_eq!(req.monitor_id(), monitor.monitor_id());
        assert_eq!(req.round(), 0);
        assert_eq!(req.cells().count(), 36);
        let answer = req.reply(|_| Action::Hold).unwrap();
        assert_eq!(answer.len(), 36 + 36);
        for i in 0..query.len() {
            assert!(Request::decode(&query[..i]).is_err());
        }
        for i in 0..answer.len() {
            assert!(host.proposal(&answer[..i]).is_err());
        }
        assert!(Request::decode(&[query.as_slice(), &[0]].concat()).is_err());
        assert!(host.proposal(&[answer.as_slice(), &[0]].concat()).is_err());
        for (i, byte) in [(0, 0), (36, 1), (37, 1), (38, 0), (38, 65), (39, 1)] {
            let mut bad = query.clone();
            bad[i] = byte;
            assert!(Request::decode(&bad).is_err());
        }
        for (i, byte) in [(39, 0), (39, 16), (40, 1), (43, 2), (44, 6)] {
            let mut bad = query.clone();
            bad[36] = 1;
            bad[i] = byte;
            assert!(Request::decode(&bad).is_err());
        }
        for (i, byte) in [(0, 1), (36, 4), (71, 255)] {
            let mut bad = answer.clone();
            bad[i] = byte;
            assert!(host.proposal(&bad).is_err());
        }
        let other = TemporalMonitor::compile(&LAW.replace("holds 5", "holds 4")).unwrap();
        assert!(Repair::new(&other).proposal(&answer).is_err());
        assert!(render(&monitor, std::iter::repeat_n(Action::Hold, 35)).is_err());
        assert!(render(&monitor, std::iter::repeat_n(Action::Hold, 37)).is_err());
    }

    #[test]
    fn learned_cell_is_mandatory_and_reply_commits_to_the_whole_query() {
        let m = TemporalMonitor::compile(LAW).unwrap();
        let mut host = Repair::new(&m);
        let q = host.request();
        let request = Request::decode(&q).unwrap();
        let original = request.reply(|_| Action::Advance).unwrap();
        let source = host.proposal(&original).unwrap();
        let bad = witness(&m, &source);
        assert_eq!(bad.signals, [Signal::Healthy]);
        host.learn(&bad).unwrap();
        assert!(host.learn(&bad).is_err());
        assert!(host.proposal(&original).is_err());

        let updated = host.request();
        let learned = Request::decode(&updated).unwrap();
        assert_eq!(learned.round(), 1);
        assert_eq!(learned.reply(|_| Action::Advance).unwrap_err(), REGRESSION);
        let mut forged = original;
        forged[4..36].copy_from_slice(sha256(&updated).as_bytes());
        assert_eq!(host.proposal(&forged).unwrap_err(), REGRESSION);

        // The same monitor and round can carry different repair histories.
        let mut other = Repair::new(&m);
        let holds = request.reply(|_| Action::Hold).unwrap();
        other
            .learn(&witness(&m, &other.proposal(&holds).unwrap()))
            .unwrap();
        let answer = learned
            .reply(|cell| match cell.signal {
                Signal::Inconclusive => Action::Pause,
                _ => Action::Hold,
            })
            .unwrap();
        assert!(host.proposal(&answer).is_ok());
        assert!(other.proposal(&answer).is_err());
        let mut rebound = answer;
        rebound[4..36].copy_from_slice(sha256(&other.request()).as_bytes());
        assert!(other.proposal(&rebound).is_ok());
    }

    #[test]
    fn learning_replays_an_inherited_failure_before_recording_a_mask() {
        let m = TemporalMonitor::compile(LAW).unwrap();
        let mut host = Repair::new(&m);
        let q = host.request();
        let mut bad = witness(
            &m,
            include_str!("../../../examples/forgetful.strategy.pasco"),
        );
        assert_eq!(bad.signals, [Signal::Failed, Signal::Failed]);
        bad.signals.clear();
        assert!(host.learn(&bad).is_err());
        bad.signals = vec![Signal::Failed; 7];
        assert!(host.learn(&bad).is_err());
        bad.signals = vec![Signal::Inconclusive, Signal::Failed];
        assert!(host.learn(&bad).is_err());
        bad.signals = vec![Signal::Healthy, Signal::Failed];
        assert!(host.learn(&bad).is_err());
        bad.signals = vec![Signal::Failed, Signal::Failed];
        bad.remaining = 0;
        assert!(host.learn(&bad).is_err());
        assert_eq!(host.request(), q);
        bad.remaining = 4;
        host.learn(&bad).unwrap();
        let updated = host.request();
        let learned = Request::decode(&updated).unwrap();
        let cell = learned.cells().find(|c| !c.allows(Action::Hold)).unwrap();
        assert_eq!(m.spec.nodes[usize::from(cell.node)].name, "red");
        assert_eq!(cell.signal, Signal::Failed);
        assert!(!cell.deadline);
        assert_eq!(cell.allowed().collect::<Vec<_>>(), [Action::Rollback]);
    }

    #[test]
    fn maximum_width_table_repairs_each_reachable_cell_once() {
        let mut law = LAW
            .split_once("monitor Canary")
            .unwrap()
            .0
            .replace("budget 6", "budget 65");
        let id = |i| format!("n{i:02}{}", "a".repeat(93));
        law.push_str(&format!(
            "monitor M {{ sensor release breach failed_when true holds 64 initial {}",
            id(0)
        ));
        for i in (0..64).rev() {
            let next = id((i + 1) % 64);
            law.push_str(&format!(
                " state {} {{ healthy require hold goto {next} failed require hold goto {next} inconclusive require pause }}",
                id(i)
            ));
        }
        law.push('}');
        let m = TemporalMonitor::compile(&law).unwrap();
        let mut host = Repair::new(&m);
        for round in 0..=64 * 3 + 3 {
            let bytes = host.request();
            assert_eq!(bytes.len(), 423);
            let request = Request::decode(&bytes).unwrap();
            assert_eq!(request.round(), round);
            let answer = request
                .reply(|cell| {
                    if cell.allows(Action::Advance) {
                        Action::Advance
                    } else {
                        cell.allowed().next().unwrap()
                    }
                })
                .unwrap();
            assert_eq!(answer.len(), MAX_REPLY);
            let source = host.proposal(&answer).unwrap();
            let result = m.admit(&source, Limits::default());
            if round == 64 * 3 + 3 {
                assert_eq!(result.unwrap().usage().states, 65);
            } else if let Err(AdmissionError::Unsafe { witness, .. }) = result {
                host.learn(&witness).unwrap();
            } else {
                panic!("unexpected result {result:?}");
            }
        }
    }
}
