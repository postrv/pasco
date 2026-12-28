//! Deterministic, public test vectors. These are examples, never authority
//! to release a result or a proof about a foreign implementation.
mod mutations;
use super::{Atom, Decision, Term, checker::Feasible, truth};
use crate::digest::{Digest, Hasher};
pub use mutations::{Coverage, MAX_SEARCH_WORK, MAX_VARIANTS, Mutation, Outcome};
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
    pub coverage: Coverage,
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
        let suite = CaseSuite {
            contract_id: self.contract_id(),
            recipient: recipient.into(),
            outputs,
            cases: Vec::new(),
            coverage: Coverage::default(),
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

        let mut builder = Builder {
            suite,
            laws: &laws,
            limit,
            sorted: Vec::new(),
            seen: BTreeSet::new(),
        };
        for (input, reason) in seeds {
            builder.push(input, reason.into());
        }
        let atoms: BTreeSet<_> = laws
            .iter()
            .flatten()
            .filter_map(|op| match op {
                Term::Hit(a) => Some(*a),
                _ => None,
            })
            .collect();
        let atoms: Vec<_> = atoms.into_iter().collect();
        generate(self.width, self.scalar.max(), &atoms, |xs, reason| {
            builder.push(xs, reason)
        });
        builder.enhance(self.width, self.scalar.max());
        Ok(builder.suite)
    }
}

struct Builder<'a> {
    suite: CaseSuite,
    laws: &'a [Vec<Term>],
    limit: usize,
    sorted: Vec<Vec<u64>>,
    seen: BTreeSet<Vec<u64>>,
}

fn evaluate(terms: &[Term], sorted: &[u64]) -> bool {
    truth(terms, |a| {
        sorted.len() - sorted.partition_point(|x| *x < a.threshold) >= usize::from(a.needed)
    })
}

impl Builder<'_> {
    fn push(&mut self, input: Vec<u64>, reason: String) -> bool {
        if self.seen.contains(&input) {
            return true;
        }
        if self.suite.cases.len() == self.limit {
            self.suite.truncated = true;
            return false;
        }
        self.seen.insert(input.clone());
        let mut id = Hasher::new();
        id.update(b"Pasco public case v1\0");
        id.update(self.suite.contract_id.as_bytes());
        id.update(self.suite.recipient.as_bytes());
        id.update(&[0]);
        for x in &input {
            id.update(&x.to_le_bytes());
        }
        // The owner's normalized laws remain the only oracle.
        let mut sorted = input.clone();
        sorted.sort_unstable();
        let expected = self.laws.iter().map(|f| evaluate(f, &sorted)).collect();
        self.sorted.push(sorted);
        self.suite.cases.push(Case {
            id: id.finalize(),
            input,
            reason,
            expected,
        });
        true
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
    // A single joint witness per feasible pattern. Stop as soon as the
    // suite is full, even when there are more atoms than machine bits.
    let mut feasible = Feasible::new(atoms);
    while let Some(bits) = feasible.next() {
        let mut xs = vec![0; n];
        for (a, &present) in atoms.iter().zip(bits) {
            if present {
                for x in xs.iter_mut().rev().take(usize::from(a.needed)) {
                    *x = (*x).max(a.threshold);
                }
            }
        }
        if !push(
            xs,
            format!("joint threshold pattern 0x{}", hex_pattern(bits)),
        ) {
            return;
        }
    }
}

// Keep the original diagnostic order and spelling, with no width limit.
fn hex_pattern(bits: &[bool]) -> String {
    let digits: String = bits
        .chunks(4)
        .rev()
        .map(|chunk| {
            let value = chunk.iter().rev().fold(0u32, |n, b| 2 * n + u32::from(*b));
            char::from_digit(value, 16).unwrap_or('0')
        })
        .skip_while(|&c| c == '0')
        .collect();
    if digits.is_empty() {
        "0".into()
    } else {
        digits
    }
}
