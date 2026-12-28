//! Deterministic, public test vectors. These are examples, never authority
//! to release a result or a proof about a foreign implementation.
use super::{Atom, Decision, Term, truth};
use crate::digest::{Digest, Hasher};
use std::collections::BTreeSet;

/// Maximum requested number of distinct windows per suite.
pub const MAX_CASES: usize = 256;
/// Also bound memory and JSON output for wide windows.
pub const MAX_READINGS: usize = 131_072;

/// An ordered vector of expected bits for one recipient. Names, including
/// repeated bindings, are in the same order in [`CaseSuite::outputs`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Case {
    pub id: Digest,
    pub reason: String,
    pub input: Vec<u64>,
    pub expected: Vec<bool>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CaseSuite {
    pub contract_id: Digest,
    pub recipient: String,
    pub outputs: Vec<String>,
    pub cases: Vec<Case>,
    /// At least one distinct generated example did not fit. Even an
    /// untruncated suite only samples an arbitrary external implementation.
    pub truncated: bool,
}

impl Decision {
    /// Generate public boundary cases for a recipient. Omit the recipient
    /// only if all slots belong to the same domain. If a proposal is given,
    /// prioritize its synthetic counterexample(s), still using the owner's
    /// law as the oracle. A disclosure pair is never silently split.
    pub fn cases(
        &self,
        recipient: Option<&str>,
        limit: usize,
        proposal: Option<&str>,
    ) -> Result<CaseSuite, String> {
        if !(1..=MAX_CASES).contains(&limit) {
            return Err(format!("expected a case limit in 1..={MAX_CASES}"));
        }
        let limit = limit.min(MAX_READINGS / self.width);
        let recipient = match recipient {
            Some(name) => name,
            None => {
                let mut recipients = self.outputs().map(|(d, _)| d);
                let first = recipients.next().ok_or("no emitted law")?;
                if recipients.any(|d| d != first) {
                    return Err("multiple recipients, select one with --recipient NAME".into());
                }
                first
            }
        };
        let domain = self
            .domains
            .iter()
            .position(|d| d.name == recipient)
            .ok_or("unknown recipient, use a domain named in an emit statement")?;
        let slots = self.slots.iter().filter(|s| s.domain == domain);
        let outputs: Vec<_> = slots.clone().map(|s| s.name.clone()).collect();
        if outputs.is_empty() {
            return Err("recipient has no emitted laws".into());
        }
        let laws: Vec<_> = slots.map(|s| s.law.normalize(self.width)).collect();
        let mut suite = CaseSuite {
            contract_id: self.contract_id(),
            recipient: recipient.into(),
            outputs,
            cases: Vec::new(),
            truncated: false,
        };

        // Never accept caller-supplied report data as an oracle or input.
        let mut seeds = Vec::new();
        if let Some(text) = proposal
            && let Err(r) = self.candidate(text)
        {
            if r.code != 2 {
                return Err(r.human());
            }
            if r.slot
                .and_then(|i| self.slots.get(i))
                .is_none_or(|s| s.domain != domain)
            {
                return Err("counterexample belongs to a different recipient".into());
            }
            let first = r.witness.ok_or("missing counterexample")?;
            if let Some(second) = r.second_witness {
                if limit < 2 {
                    return Err("a disclosure pair requires --limit of at least 2".into());
                }
                seeds.push((first, "disclosure pair 1/2"));
                seeds.push((second, "disclosure pair 2/2"));
            } else {
                seeds.push((first, "implementation counterexample"));
            }
        }

        let mut seen = BTreeSet::new();
        let mut push = |input: Vec<u64>, reason: String| {
            if !seen.insert(input.clone()) {
                return true;
            }
            if suite.cases.len() == limit {
                suite.truncated = true;
                return false;
            }
            let mut id = Hasher::new();
            id.update(b"Pasco public case v1\0");
            id.update(suite.contract_id.as_bytes());
            id.update(recipient.as_bytes());
            id.update(&[0]);
            for x in &input {
                id.update(&x.to_le_bytes());
            }
            // Evaluate the normalized law over a sorted copy. No candidate
            // code, repeated rank scans or u64 threshold increments here.
            let mut sorted = input.clone();
            sorted.sort_unstable();
            let expected = laws
                .iter()
                .map(|f| {
                    truth(f, |atom| {
                        sorted.len() - sorted.partition_point(|x| *x < atom.threshold)
                            >= usize::from(atom.needed)
                    })
                })
                .collect();
            suite.cases.push(Case {
                id: id.finalize(),
                input,
                reason,
                expected,
            });
            true
        };
        for (input, reason) in seeds {
            push(input, reason.into());
        }
        let atoms: BTreeSet<_> = laws
            .iter()
            .flatten()
            .filter_map(|op| match op {
                Term::Hit(a) => Some(*a),
                _ => None,
            })
            .collect();
        generate(
            self.width,
            self.scalar.max(),
            &atoms.into_iter().collect::<Vec<_>>(),
            push,
        );
        Ok(suite)
    }
}

fn generate(n: usize, max: u64, atoms: &[Atom], mut push: impl FnMut(Vec<u64>, String) -> bool) {
    for (value, label) in [(0, "scalar minimum"), (max, "scalar maximum")] {
        if !push(vec![value; n], label.into()) {
            return;
        }
    }
    for a in atoms {
        // Positive, in-bounds thresholds and counts are guaranteed by
        // normalization, including at the maximum machine reading.
        let k = usize::from(a.needed);
        let t = a.threshold;
        for count in [k - 1, k, (k + 1).min(n), 0, n] {
            let mut xs = vec![t - 1; n - count];
            xs.resize(n, t);
            if !push(xs.clone(), format!("{count} at or above {t}, cutoff {k}")) {
                return;
            }
            // For Min, the cutoff itself is an all-equal window. Reverse
            // the last failing window instead to move its one low reading.
            if n > 1 && count == k.min(n - 1) {
                xs.reverse();
                if !push(xs, format!("reversed order near cutoff {k} for {t}")) {
                    return;
                }
            }
        }
    }
    // Enumerate feasible truth patterns, not subsets of raw readings. A
    // true bound forces every weaker one. Visit at most 2^16 small masks
    // and allocate a window only for a feasible pattern. Different patterns
    // give different windows. This hard cap is also enforced by admission.
    let demands: Vec<u32> = atoms
        .iter()
        .map(|a| {
            atoms.iter().enumerate().fold(0, |bits, (i, b)| {
                if a.threshold >= b.threshold && a.needed >= b.needed {
                    bits | (1 << i)
                } else {
                    bits
                }
            })
        })
        .collect();
    for mask in 0..(1u32 << atoms.len()) {
        if demands
            .iter()
            .enumerate()
            .any(|(i, d)| mask & (1 << i) != 0 && mask & d != *d)
        {
            continue;
        }
        let mut xs = vec![0; n];
        for (i, a) in atoms.iter().enumerate() {
            if mask & (1 << i) != 0 {
                for x in xs.iter_mut().rev().take(usize::from(a.needed)) {
                    *x = (*x).max(a.threshold);
                }
            }
        }
        if !push(xs, format!("joint threshold pattern {mask:#x}")) {
            return;
        }
    }
}
