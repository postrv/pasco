//! Exact feasibility over threshold buckets, including correlations.
//! A positive atom (t,k) demands at least k values >= t. Give the k
//! largest positions that lower bound. A negative atom is feasible iff
//! none of the positive demands imply it. The pointwise maximum of the
//! demands realizes every such assignment. No raw domain enumeration.
use super::*;
use std::collections::{BTreeMap, BTreeSet};

pub(super) type Verdict<T> = Result<T, Box<Report>>;
type Formula = Vec<Term>;

/// Preserve the exact accounting and bytes of PDC1 records during replay.
/// An archive can mix versions after an existing history is extended.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Schedule {
    Current,
    Legacy,
}

/// Whether each result bit is obtained by applying Boolean operators to
/// *whole* authorized views. A view of (A && B) does not grant either A
/// or B. Postfix subtrees are contiguous, so matching needs no AST copies.
fn projected(views: &[Formula], terms: &[Term]) -> bool {
    let mut stack = Vec::with_capacity(terms.len());
    for (end, term) in terms.iter().enumerate() {
        let (start, composed) = match term {
            Term::Const(_) => (end, true),
            Term::Hit(_) => (end, false),
            Term::Not => {
                let Some(arg) = stack.pop() else { return false };
                arg
            }
            Term::And | Term::Or => {
                let (Some((_, right)), Some((start, left))) = (stack.pop(), stack.pop()) else {
                    return false;
                };
                (start, left && right)
            }
        };
        let allowed = composed
            || terms
                .get(start..=end)
                .is_some_and(|sub| views.iter().any(|v| v == sub));
        stack.push((start, allowed));
    }
    stack == [(0, true)]
}

/// At most one suspended sibling per level. Atom order is increasing
/// (threshold, needed), so an atom only forces bits at or below its own
/// position. Branch high to low, skipping the false branch of each forced
/// bit. Implication is transitive, so a single union closes the true branch.
struct Feasible<'a> {
    demands: &'a [u32],
    pending: Vec<(usize, u32)>,
}

impl<'a> Feasible<'a> {
    fn new(demands: &'a [u32]) -> Self {
        let mut pending = Vec::with_capacity(demands.len() + 1);
        pending.push((demands.len(), 0));
        Self { demands, pending }
    }
}

impl Iterator for Feasible<'_> {
    type Item = u32;
    fn next(&mut self) -> Option<u32> {
        let (depth, mask) = self.pending.pop()?;
        for (i, demand) in self.demands.iter().take(depth).enumerate().rev() {
            if mask & (1 << i) == 0 {
                self.pending.push((i, mask | demand));
            }
        }
        Some(mask)
    }
}

pub(super) struct Problem {
    scalar: Scalar,
    width: usize,
    views: Vec<Vec<Formula>>,
    slots: Vec<(usize, Formula, Formula)>,
}

fn unknown(report: &Report, why: &str) -> Box<Report> {
    let mut r = report.clone();
    r.code = 4;
    r.message = why.into();
    Box::new(r)
}

fn encode_expr(buf: &mut Vec<u8>, e: &[Term]) {
    buf.extend((e.len() as u16).to_le_bytes());
    for t in e {
        match t {
            Term::Const(b) => buf.push(u8::from(*b)),
            Term::Not => buf.push(2),
            Term::And => buf.push(3),
            Term::Or => buf.push(4),
            Term::Hit(a) => {
                buf.push(5);
                buf.extend(a.threshold.to_le_bytes());
                buf.extend(a.needed.to_le_bytes());
            }
        }
    }
}

impl Problem {
    fn encode(&self) -> Vec<u8> {
        let mut buf = b"PDC1".to_vec();
        buf.push(self.scalar.bits());
        buf.extend((self.width as u16).to_le_bytes());
        buf.push(self.views.len() as u8);
        for views in &self.views {
            buf.push(views.len() as u8);
            for e in views {
                encode_expr(&mut buf, e);
            }
        }
        buf.push(self.slots.len() as u8);
        for (domain, old, new) in &self.slots {
            buf.push(*domain as u8);
            encode_expr(&mut buf, old);
            encode_expr(&mut buf, new);
        }
        buf
    }

    fn check(
        &self,
        report: &mut Report,
        limit: usize,
        compare: bool,
        schedule: Schedule,
    ) -> Verdict<Vec<u8>> {
        let mut bytes = self.encode();
        if bytes.len() > 65536 {
            return Err(unknown(report, "Decision certificate exceeds 64 KiB."));
        }
        let charge = |amount: usize, report: &mut Report| -> Verdict<()> {
            if amount > limit.saturating_sub(report.verify_used) {
                return Err(unknown(report, "Verification budget exhausted."));
            }
            report.verify_used += amount;
            Ok(())
        };
        charge(bytes.len(), report)?;
        let mut atoms = BTreeSet::new();
        let mut terms = self.views.len();
        for formula in self
            .views
            .iter()
            .flatten()
            .chain(self.slots.iter().flat_map(|(_, a, b)| [a, b]))
        {
            terms += formula.len();
            for term in formula {
                if let Term::Hit(a) = term {
                    atoms.insert(*a);
                }
            }
        }
        if atoms.len() > 16 {
            return Err(unknown(report, "More than 16 distinct count tests."));
        }
        // Use the existing byte and row charges for small proofs and all
        // old records. With k >= 8 and at most 64 output slots, k² + slots
        // never exceeds 2^k. Even a full PDC2 search therefore costs at
        // most its PDC1 counterpart, including when owner budgets are tight.
        let k = atoms.len();
        let v2 = schedule == Schedule::Current && k >= 8;
        if v2 {
            let Some(version) = bytes.get_mut(3) else {
                return Err(unknown(report, "Missing certificate version."));
            };
            *version = b'2';
            charge(k * k + self.slots.len(), report)?;
            if self.slots.iter().all(|(domain, law, plan)| {
                law == plan
                    && self
                        .views
                        .get(*domain)
                        .is_some_and(|views| projected(views, plan))
            }) {
                return Ok(bytes);
            }
        }
        let atoms: Vec<_> = atoms.into_iter().collect();
        let demands: Vec<u32> = atoms
            .iter()
            .map(|a| {
                atoms.iter().enumerate().fold(0, |m, (j, b)| {
                    if a.threshold >= b.threshold && a.needed >= b.needed {
                        m | (1 << j)
                    } else {
                        m
                    }
                })
            })
            .collect();

        let witness = |row: u32| {
            let mut xs = vec![0u64; self.width];
            // Raise the upper tail only. Use the nearest lower boundary
            // in the bottom bucket for legible, reproducible examples.
            if let Some(a) = atoms.first() {
                xs.fill(a.threshold - 1);
            }
            for (i, a) in atoms.iter().enumerate() {
                if row & (1 << i) != 0 {
                    for x in xs.iter_mut().rev().take(usize::from(a.needed)) {
                        *x = (*x).max(a.threshold);
                    }
                }
            }
            xs
        };
        let mut partitions = vec![BTreeMap::<u64, (u64, u32)>::new(); self.views.len()];
        let mut difference = None;
        let mut legacy = 0..(1u32 << k);
        let mut feasible = Feasible::new(&demands);
        loop {
            let row = if v2 {
                if feasible.pending.is_empty() {
                    break;
                }
                // Reserve for the whole path and all domains before descent.
                if let Err(e) = charge(k + terms, report) {
                    if difference.is_some() {
                        break;
                    }
                    return Err(e);
                }
                let Some(row) = feasible.next() else { break };
                row
            } else {
                let Some(row) = legacy.next() else { break };
                if let Err(e) = charge(1 + k, report) {
                    if difference.is_some() {
                        break;
                    }
                    return Err(e);
                }
                if demands
                    .iter()
                    .enumerate()
                    .any(|(i, mask)| row & (1 << i) != 0 && row & mask != *mask)
                {
                    continue;
                }
                if let Err(e) = charge(terms, report) {
                    if difference.is_some() {
                        break;
                    }
                    return Err(e);
                }
                row
            };
            let eval = |formula: &Formula| {
                truth(formula, |a| {
                    atoms.binary_search(&a).is_ok_and(|i| row & (1 << i) != 0)
                })
            };
            let mut emitted = [0u64; 16];
            let mut original = 0u64;
            for (i, (d, a, b)) in self.slots.iter().enumerate() {
                let old = eval(a);
                let new = eval(b);
                if let Some(mask) = emitted.get_mut(*d) {
                    *mask |= u64::from(new) << i;
                }
                original |= u64::from(old) << i;
                if compare && old != new && difference.is_none() {
                    difference = Some((i, row, old, new));
                }
            }
            for (d, ((views, pairs), output)) in self
                .views
                .iter()
                .zip(&mut partitions)
                .zip(emitted)
                .enumerate()
            {
                let view = views
                    .iter()
                    .enumerate()
                    .fold(0u64, |mask, (i, f)| mask | (u64::from(eval(f)) << i));
                if let Some(&(other, earlier)) = pairs.get(&view) {
                    if other != output {
                        let slot = (output ^ other).trailing_zeros() as usize;
                        let bit = 1u64 << slot;
                        // The baseline was checked against this view. One of the
                        // two rows must also refute exact output preservation.
                        let (bad, second) = if (original ^ output) & bit != 0 {
                            (row, earlier)
                        } else {
                            (earlier, row)
                        };
                        let mut r = report.clone();
                        r.code = if compare { 2 } else { 3 };
                        r.message = format!(
                            "Domain {d} distinguishes two windows with identical authorized views."
                        );
                        r.slot = Some(slot);
                        r.witness = Some(witness(bad));
                        r.second_witness = Some(witness(second));
                        if compare {
                            r.original = Some((original & bit != 0).to_string());
                            r.proposed = Some((original & bit == 0).to_string());
                        }
                        return Err(Box::new(r));
                    }
                } else {
                    pairs.insert(view, (output, row));
                }
            }
        }
        if let Some((slot, row, old, new)) = difference {
            report.code = 2;
            report.slot = Some(slot);
            report.message = "The ordered decisions differ on the synthetic window.".into();
            report.original = Some(old.to_string());
            report.proposed = Some(new.to_string());
            report.witness = Some(witness(row));
            return Err(Box::new(report.clone()));
        }
        Ok(bytes)
    }
}

pub(super) fn validate(law: &Decision) -> Verdict<()> {
    verify(law, law, false, law.verify, Schedule::Current).map(|_| ())
}
pub(super) fn prove(base: &Decision, candidate: &Decision) -> Verdict<(Report, Vec<u8>)> {
    bounded(base, candidate, base.verify, Schedule::Current)
}
pub(super) fn bounded(
    base: &Decision,
    candidate: &Decision,
    limit: usize,
    schedule: Schedule,
) -> Verdict<(Report, Vec<u8>)> {
    verify(base, candidate, true, limit.min(base.verify), schedule)
}
fn verify(
    base: &Decision,
    candidate: &Decision,
    compare: bool,
    limit: usize,
    schedule: Schedule,
) -> Verdict<(Report, Vec<u8>)> {
    let mut report = Report::new(
        0,
        "All decisions agree and each recipient's outputs factor through its authorized views.",
    );
    report.before = Some(base.cost());
    report.after = Some(candidate.cost());
    report.improves = Some(base.objective.accepts(base.cost(), candidate.cost()));
    report.verify_limit = Some(base.verify);
    report.witness_suffix = parser::unit_suffix(base.unit()).to_owned();
    let problem = Problem {
        scalar: base.scalar,
        width: base.width,
        views: base
            .domains
            .iter()
            .map(|d| d.views.iter().map(|e| e.normalize(base.width)).collect())
            .collect(),
        slots: base
            .slots
            .iter()
            .zip(&candidate.slots)
            .map(|(a, b)| {
                (
                    a.domain,
                    a.law.normalize(base.width),
                    b.expr.normalize(base.width),
                )
            })
            .collect(),
    };
    let bytes = problem.check(&mut report, limit, compare, schedule)?;
    Ok((report, bytes))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pruned_search_matches_exhaustive_values_and_witnesses() {
        // Generate 8..12 correlated atoms, varying which subexpressions are
        // granted. Compare the same obligation under both cost schedules.
        for count in 8..=12 {
            let hits: Vec<_> = (0..count)
                .map(|i| {
                    Term::Hit(Atom {
                        threshold: 1 + i / 3,
                        needed: 1 + (i % 3) as u16,
                    })
                })
                .collect();
            for mix in 0u32..32 {
                let mut formula = vec![hits[0]];
                for (i, hit) in hits.iter().enumerate().skip(1) {
                    formula.push(*hit);
                    if mix & (1 << ((i + 2) % 5)) != 0 {
                        formula.push(Term::Not);
                    }
                    formula.push(if mix & (1 << (i % 5)) != 0 {
                        Term::And
                    } else {
                        Term::Or
                    });
                }
                let mut equivalent = formula.clone();
                equivalent.extend([Term::Not, Term::Not]);
                let one = vec![hits[mix as usize % hits.len()]];
                for (view, law, plan, compare) in [
                    (&formula, &formula, &formula, true),
                    (&formula, &formula, &equivalent, true),
                    (&formula, &formula, &one, true),
                    (&one, &formula, &formula, false),
                ] {
                    let p = Problem {
                        scalar: Scalar::U16,
                        width: 3,
                        views: vec![vec![view.clone()]],
                        slots: vec![(0, law.clone(), plan.clone())],
                    };
                    let verdict = |schedule| {
                        let mut r = Report::new(0, "test");
                        p.check(&mut r, crate::frontend::MAX_VERIFY, compare, schedule)
                            .err()
                            .map(|e| (e.code, e.slot, e.witness, e.second_witness))
                    };
                    let expected = verdict(Schedule::Legacy);
                    assert!(!matches!(expected, Some((4, ..))));
                    assert_eq!(verdict(Schedule::Current), expected);
                }
            }
        }
    }
}
