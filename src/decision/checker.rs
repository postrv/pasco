//! Exact feasibility over threshold buckets, including correlations.
//! A positive atom (t,k) demands at least k values >= t. Give the k
//! largest positions that lower bound. A negative atom is feasible iff
//! none of the positive demands imply it. The pointwise maximum of the
//! demands realizes every such assignment. No raw domain enumeration.
use super::*;
use std::collections::{BTreeMap, BTreeSet};

pub(super) type Verdict<T> = Result<T, Box<Report>>;
type Formula = Vec<Term>;

const MAX_SEARCH_ATOMS: usize = 16;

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

/// Enumerate implication-closed rows in ascending binary order. Atoms
/// must be sorted by (threshold, needed) and unique. As we move from high
/// to low, every earlier choice has a threshold at least as large. Thus
/// the largest positive count seen so far forces every count ≤ it.
///
/// Start with all bits false. A pending index represents the unexplored
/// true sibling of an unforced false choice. Setting that bit increases
/// the count bound to exactly its own count. The higher bits stay in place,
/// so traversal needs only a single reusable row and one index per level.
/// No machine-word mask or exponential allocation, even for large suites.
pub(super) struct Feasible<'a> {
    atoms: &'a [Atom],
    pending: Vec<usize>,
    row: Vec<bool>,
}

impl<'a> Feasible<'a> {
    pub(super) fn new(atoms: &'a [Atom]) -> Self {
        debug_assert!(atoms.is_sorted());
        let mut pending = Vec::with_capacity(atoms.len() + 1);
        pending.push(atoms.len());
        Self {
            atoms,
            pending,
            row: vec![false; atoms.len()],
        }
    }

    // Lend the row to both callers without allocating a copy per leaf.
    pub(super) fn next(&mut self) -> Option<&[bool]> {
        let depth = self.pending.pop()?;
        let mut bound = 0;
        if let Some(a) = self.atoms.get(depth) {
            *self.row.get_mut(depth)? = true;
            bound = a.needed;
        }
        for (i, (a, bit)) in self
            .atoms
            .iter()
            .zip(&mut self.row)
            .take(depth)
            .enumerate()
            .rev()
        {
            *bit = a.needed <= bound;
            if !*bit {
                self.pending.push(i);
            }
        }
        Some(&self.row)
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
            // Once a seventeenth distinct test selects PDC3, no atom
            // index is needed. Still meter and check every formula.
            for term in formula {
                if atoms.len() > MAX_SEARCH_ATOMS {
                    break;
                }
                if let Term::Hit(a) = term {
                    atoms.insert(*a);
                }
            }
        }
        let k = atoms.len();
        let wide = k > MAX_SEARCH_ATOMS;
        if wide && schedule == Schedule::Legacy {
            return Err(unknown(
                report,
                "PDC1 supports at most 16 distinct count tests.",
            ));
        }
        // Use the existing byte and row charges for small proofs and all
        // old records. With k >= 8 and at most 64 output slots, k² + slots
        // never exceeds 2^k. Even a full PDC2 search therefore costs at
        // most its PDC1 counterpart, including when owner budgets are tight.
        // PDC3 has no search. Its charge depends on the full instruction
        // and domain counts, independent of the truncated atom index.
        let project_first = schedule == Schedule::Current && k >= 8;
        if project_first {
            let Some(version) = bytes.get_mut(3) else {
                return Err(unknown(report, "Missing certificate version."));
            };
            *version = if wide { b'3' } else { b'2' };
            let overhead = if wide { terms } else { k * k };
            charge(overhead + self.slots.len(), report)?;
            if self.slots.iter().all(|(domain, law, plan)| {
                law == plan
                    && self
                        .views
                        .get(*domain)
                        .is_some_and(|views| projected(views, plan))
            }) {
                return Ok(bytes);
            }
            if wide {
                return Err(unknown(
                    report,
                    "PDC3 requires identical normalized formulas and outputs derived from each recipient's authorized views. Search is limited to 16 distinct count tests.",
                ));
            }
        }
        let atoms: Vec<_> = atoms.into_iter().collect();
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
        let mut feasible = Feasible::new(&atoms);
        let mut next_legacy = 0;
        'rows: while !feasible.pending.is_empty() {
            if project_first && let Err(e) = charge(k + terms, report) {
                if difference.is_some() {
                    break;
                }
                return Err(e);
            }
            let Some(bits) = feasible.next() else { break };
            // Search is limited to 16 bits. The wide case generator uses
            // the borrowed row directly and never packs a machine word.
            let row = bits
                .iter()
                .rev()
                .fold(0u32, |m, b| (m << 1) | u32::from(*b));
            if !project_first {
                // PDC1 paid for every mask, including skipped ones. Bill
                // each in its old order so even a partial charge is exact.
                // The last feasible row is always the all-true mask.
                for _ in next_legacy..=row {
                    if let Err(e) = charge(1 + k, report) {
                        if difference.is_some() {
                            break 'rows;
                        }
                        return Err(e);
                    }
                }
                next_legacy = row + 1;
                if let Err(e) = charge(terms, report) {
                    if difference.is_some() {
                        break;
                    }
                    return Err(e);
                }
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
    fn feasible_rows_match_exhaustive_implication_closure_in_mask_order() {
        for k in 0..=12 {
            for counts in [[1, 2, 3], [1, 1, 1], [3, 2, 1]] {
                let mut atoms: Vec<_> = (0..k)
                    .map(|i| Atom {
                        threshold: 1 + (i / 3) as u64,
                        needed: counts[i % 3],
                    })
                    .collect();
                atoms.sort();
                atoms.dedup();
                let mut rows = Feasible::new(&atoms);
                for mask in 0..(1usize << atoms.len()) {
                    let bits: Vec<_> = (0..atoms.len()).map(|i| mask & (1 << i) != 0).collect();
                    let closed = atoms.iter().zip(&bits).all(|(a, &present)| {
                        !present
                            || atoms.iter().zip(&bits).all(|(b, &forced)| {
                                forced || a.threshold < b.threshold || a.needed < b.needed
                            })
                    });
                    if closed {
                        assert_eq!(rows.next(), Some(bits.as_slice()));
                    }
                }
                assert_eq!(rows.next(), None);
            }
        }
    }

    #[test]
    fn large_nested_and_independent_rows_are_lazy() {
        let mut atoms: Vec<_> = (1..=256)
            .map(|threshold| Atom {
                threshold,
                needed: 1,
            })
            .collect();
        let mut rows = Feasible::new(&atoms);
        for n in 0..=atoms.len() {
            let bits = rows.next().unwrap();
            assert_eq!(bits.partition_point(|&b| b), n);
        }
        assert_eq!(rows.next(), None);
        for (i, a) in atoms.iter_mut().enumerate() {
            a.needed = 256 - i as u16;
        }
        let mut rows = Feasible::new(&atoms);
        for n in 0..=256usize {
            let bits = rows.next().unwrap();
            assert!(
                bits.iter()
                    .enumerate()
                    .all(|(i, &bit)| bit == (i < 9 && n & (1 << i) != 0))
            );
        }
    }

    #[test]
    fn pruned_search_matches_legacy_values_and_witnesses() {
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
