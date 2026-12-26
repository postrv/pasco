//! Exact feasibility over threshold buckets, including correlations.
//! A positive atom (t,k) demands at least k values >= t. Give the k
//! largest positions that lower bound. A negative atom is feasible iff
//! none of the positive demands imply it. The pointwise maximum of the
//! demands realizes every such assignment. No raw domain enumeration.
use super::*;
use std::collections::{BTreeMap, BTreeSet};

pub(super) type Verdict<T> = Result<T, Box<Report>>;
type Formula = Vec<Term>;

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

    fn check(&self, report: &mut Report, limit: usize, compare: bool) -> Verdict<Vec<u8>> {
        let bytes = self.encode();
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
        for row in 0..(1u32 << atoms.len()) {
            if let Err(e) = charge(1 + atoms.len(), report) {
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
    verify(law, law, false, law.verify).map(|_| ())
}
pub(super) fn prove(base: &Decision, candidate: &Decision) -> Verdict<(Report, Vec<u8>)> {
    bounded(base, candidate, base.verify)
}
pub(super) fn bounded(
    base: &Decision,
    candidate: &Decision,
    limit: usize,
) -> Verdict<(Report, Vec<u8>)> {
    verify(base, candidate, true, limit.min(base.verify))
}
fn verify(
    base: &Decision,
    candidate: &Decision,
    compare: bool,
    limit: usize,
) -> Verdict<(Report, Vec<u8>)> {
    let mut report = Report::new(
        0,
        "All decisions agree and each recipient's outputs factor through its authorized views.",
    );
    report.before = Some(base.cost());
    report.after = Some(candidate.cost());
    report.improves = Some(base.objective.accepts(base.cost(), candidate.cost()));
    report.verify_limit = Some(base.verify);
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
    let bytes = problem.check(&mut report, limit, compare)?;
    Ok((report, bytes))
}
