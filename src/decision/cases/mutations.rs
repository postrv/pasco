//! Bounded sensitivity analysis on normalized laws. This uses the decision
//! verifier's exact feasible rows but never grants admission to a variant.
use super::{Atom, Builder, Digest, Feasible, Term, evaluate, truth};

pub const MAX_VARIANTS: usize = 256;
/// Separate limits for seeking pairs and refuting changes. One unit per
/// atom and formula term per row, plus the work to materialize a window.
pub const MAX_SEARCH_WORK: usize = 1_000_000;

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Coverage {
    pub variants: Vec<Mutation>,
    pub omitted: usize,
    pub pair_work: usize,
    pub pairs_incomplete: bool,
    pub search_work: usize,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Mutation {
    /// Recipient-local output, then instruction in its normalized formula.
    pub slot: usize,
    pub term: usize,
    pub change: &'static str,
    pub outcome: Outcome,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Outcome {
    Detected(Digest),
    /// A distinguishing window exists but did not fit in the suite.
    Missed,
    /// All feasible rows agreed for this specific normalized change.
    Equivalent,
    /// No conclusion within the diagnostic search budget.
    Unresolved,
}

fn charge(used: &mut usize, cost: usize) -> bool {
    if cost > MAX_SEARCH_WORK - *used {
        return false;
    }
    *used += cost;
    true
}

fn value(formula: &[Term], atoms: &[Atom], bits: &[bool]) -> bool {
    truth(formula, |a| {
        atoms
            .binary_search(&a)
            .ok()
            .and_then(|i| bits.get(i))
            .copied()
            .unwrap_or(false)
    })
}

// Find two assignments differing only in the target atom. Feasibility of
// both follows from the same pairwise implication rule as checker::Feasible.
// Bind the other order statistics as far away from the cutoff as practical,
// so a single misplaced or skipped reading can change the outcome.
fn decisive(
    n: usize,
    law: &[Term],
    target: Atom,
    used: &mut usize,
) -> Result<Option<Vec<u64>>, ()> {
    let atoms = atoms(law.iter().copied().filter(|t| *t != Term::Hit(target)));
    let mut rows = Feasible::new(&atoms);
    while let Some(bits) = rows.next() {
        if !charge(used, atoms.len() + 2 * law.len()) {
            return Err(());
        }
        if atoms.iter().zip(bits).any(|(a, &present)| {
            if present {
                a.threshold >= target.threshold && a.needed >= target.needed
            } else {
                a.threshold <= target.threshold && a.needed <= target.needed
            }
        }) {
            continue;
        }
        let eval = |hit| {
            truth(law, |a| {
                if a == target {
                    hit
                } else {
                    atoms
                        .binary_search(&a)
                        .ok()
                        .and_then(|i| bits.get(i))
                        .copied()
                        .unwrap_or(false)
                }
            })
        };
        if eval(true) == eval(false) {
            continue;
        }
        if !charge(used, n * (atoms.len() + 16)) {
            return Err(());
        }
        let low = atoms
            .first()
            .map_or(0, |a| a.threshold - 1)
            .min(target.threshold - 1);
        let high = atoms
            .last()
            .map_or(0, |a| a.threshold)
            .max(target.threshold);
        let pivot = n - usize::from(target.needed);
        let mut xs = vec![low; n];
        let (left, tail) = xs.split_at_mut(pivot);
        let Some((x, right)) = tail.split_first_mut() else {
            return Err(());
        };
        *x = target.threshold - 1;
        right.fill(high);
        for (a, &present) in atoms.iter().zip(bits) {
            let rank = n - usize::from(a.needed);
            if present {
                for x in left.iter_mut().skip(rank) {
                    *x = (*x).max(a.threshold);
                }
            } else {
                for x in right.iter_mut().take(rank.saturating_sub(pivot)) {
                    *x = (*x).min(a.threshold - 1);
                }
            }
        }
        return Ok(Some(xs));
    }
    Ok(None)
}

fn atoms(terms: impl Iterator<Item = Term>) -> Vec<Atom> {
    let mut atoms: Vec<_> = terms
        .filter_map(|t| match t {
            Term::Hit(a) => Some(a),
            _ => None,
        })
        .collect();
    atoms.sort_unstable();
    atoms.dedup();
    atoms
}

fn variants(
    law: &[Term],
    n: usize,
    max: u64,
    mut visit: impl FnMut(usize, &'static str, Vec<Term>),
) {
    for (i, &term) in law.iter().enumerate() {
        let mut edit = |name, replacement| {
            let mut variant = law.to_vec();
            if let Some(t) = variant.get_mut(i) {
                *t = replacement;
                visit(i, name, variant);
            }
        };
        match term {
            Term::Hit(a) => {
                let adjust = |threshold, needed| Term::Hit(Atom { threshold, needed });
                edit(
                    "threshold-1",
                    if a.threshold == 1 {
                        Term::Const(true)
                    } else {
                        adjust(a.threshold - 1, a.needed)
                    },
                );
                edit(
                    "threshold+1",
                    if a.threshold == max {
                        Term::Const(false)
                    } else {
                        adjust(a.threshold + 1, a.needed)
                    },
                );
                edit(
                    "count-1",
                    if a.needed == 1 {
                        Term::Const(true)
                    } else {
                        adjust(a.threshold, a.needed - 1)
                    },
                );
                edit(
                    "count+1",
                    if usize::from(a.needed) == n {
                        Term::Const(false)
                    } else {
                        adjust(a.threshold, a.needed + 1)
                    },
                );
            }
            Term::Const(b) => edit("flip", Term::Const(!b)),
            Term::Not => {
                let mut variant = law.to_vec();
                variant.remove(i);
                visit(i, "drop-not", variant);
            }
            Term::And | Term::Or => {
                edit(
                    "swap-and-or",
                    if term == Term::And {
                        Term::Or
                    } else {
                        Term::And
                    },
                );
                // In postfix order, walk backwards to the start of each
                // operand by accounting for outstanding child expressions.
                let start = |end| {
                    let mut need = 1;
                    for (index, op) in law.iter().take(end).enumerate().rev() {
                        match op {
                            Term::Not => (),
                            Term::And | Term::Or => need += 1,
                            _ => need -= 1,
                        }
                        if need == 0 {
                            return index;
                        }
                    }
                    0
                };
                let right = start(i);
                let left = start(right);
                for (name, range) in [("drop-left", left..right), ("drop-right", right..i)] {
                    let mut variant = law.to_vec();
                    variant.remove(i);
                    variant.drain(range);
                    visit(i, name, variant);
                }
            }
        }
    }
}

impl Builder<'_> {
    fn pairs(&mut self, n: usize) {
        for law in self.laws {
            for a in atoms(law.iter().copied()) {
                let xs = match decisive(n, law, a, &mut self.suite.coverage.pair_work) {
                    Ok(Some(xs)) => xs,
                    Ok(None) => continue,
                    Err(()) => {
                        self.suite.coverage.pairs_incomplete = true;
                        return;
                    }
                };
                let pivot = n - usize::from(a.needed);
                // Sweep small windows completely. Large windows get the
                // original rank, the endpoints and the lower middle.
                let positions: Vec<_> = if n <= 8 {
                    (0..n).collect()
                } else {
                    vec![pivot, 0, (n - 1) / 2, n - 1]
                };
                for index in positions {
                    let mut input = xs.clone();
                    input.swap(pivot, index);
                    for score in [a.threshold - 1, a.threshold] {
                        if let Some(x) = input.get_mut(index) {
                            *x = score;
                        }
                        let reason = format!(
                            "decisive reading {} at {score}, cutoff {} of {}",
                            index + 1,
                            a.needed,
                            a.threshold
                        );
                        if !self.push(input.clone(), reason) {
                            return;
                        }
                    }
                }
            }
        }
    }

    fn detect(&self, slot: usize, variant: &[Term]) -> Option<Digest> {
        self.sorted
            .iter()
            .zip(&self.suite.cases)
            .find_map(|(xs, c)| {
                let expected = *c.expected.get(slot)?;
                (evaluate(variant, xs) != expected).then_some(c.id)
            })
    }

    fn distinguish(&mut self, n: usize, law: &[Term], variant: &[Term], reason: String) -> Outcome {
        let atoms = atoms(law.iter().chain(variant).copied());
        let mut rows = Feasible::new(&atoms);
        while let Some(bits) = rows.next() {
            if !charge(
                &mut self.suite.coverage.search_work,
                atoms.len() + law.len() + variant.len(),
            ) {
                return Outcome::Unresolved;
            }
            if value(law, &atoms, bits) == value(variant, &atoms, bits) {
                continue;
            }
            if self.suite.cases.len() == self.limit {
                self.suite.truncated = true;
                return Outcome::Missed;
            }
            if !charge(&mut self.suite.coverage.search_work, n * (atoms.len() + 1)) {
                return Outcome::Unresolved;
            }
            let mut xs = vec![atoms.first().map_or(0, |a| a.threshold - 1); n];
            for (a, &present) in atoms.iter().zip(bits) {
                if present {
                    for x in xs.iter_mut().rev().take(usize::from(a.needed)) {
                        *x = (*x).max(a.threshold);
                    }
                }
            }
            if self.push(xs, reason)
                && let Some(c) = self.suite.cases.last()
            {
                return Outcome::Detected(c.id);
            }
            return Outcome::Missed;
        }
        Outcome::Equivalent
    }

    pub(super) fn enhance(&mut self, n: usize, max: u64) {
        if !self.suite.truncated {
            self.pairs(n);
        }
        let mut retry = Vec::new();
        for (slot, law) in self.laws.iter().enumerate() {
            variants(law, n, max, |term, change, variant| {
                if self.suite.coverage.variants.len() >= MAX_VARIANTS {
                    self.suite.coverage.omitted += 1;
                    return;
                }
                let outcome = if let Some(id) = self.detect(slot, &variant) {
                    Outcome::Detected(id)
                } else {
                    self.distinguish(
                        n,
                        law,
                        &variant,
                        format!("output {slot} term {term} {change}"),
                    )
                };
                if outcome == Outcome::Unresolved {
                    retry.push((self.suite.coverage.variants.len(), slot, variant));
                }
                self.suite.coverage.variants.push(Mutation {
                    slot,
                    term,
                    change,
                    outcome,
                });
            })
        }
        // A later, cheaper search can also expose an earlier variant.
        for (i, slot, variant) in retry {
            if let Some(id) = self.detect(slot, &variant)
                && let Some(record) = self.suite.coverage.variants.get_mut(i)
            {
                record.outcome = Outcome::Detected(id);
            }
        }
        self.suite.coverage.pairs_incomplete |= self.suite.truncated;
    }
}
