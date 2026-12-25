//! Bounded proofs over variable-width programs. The host picks the width,
//! observation and budget. A proposer supplies only data.

use std::marker::PhantomData;

use crate::evolution::Cost;
use crate::memory::{Arena, Scratch};
use crate::tags::{
    Contract, Flock, MinSheepAny, MinSheepCanonical, MinSheepIndependent, MinWeight, RuntimeFlock,
    Sheep, Tag,
};
use crate::{Fuel, OutOfFuel};

mod replay;
pub use replay::CertifiedLemma;
pub mod spread;
pub mod wire;

pub const MAX_WIDTH: usize = 4096;
pub const MAX_STEPS: usize = 16_384;
pub const MAX_REWRITES: usize = 65_535;

// Prefer the left operand on ties. The optimisation barrier is best effort,
// with no guarantee of constant timing from the compiler or hardware.
fn left_mask(a: u16, b: u16) -> u16 {
    std::hint::black_box(0u16.wrapping_sub(u16::from(a <= b)))
}

/// Execution failure is distinct from an invalid proposal. No guest can
/// supply an allocator or access scratch storage.
#[derive(Debug, PartialEq, Eq)]
pub enum RunError {
    Fuel(OutOfFuel),
    AllocationFailed,
    InvalidProgram,
}

impl From<OutOfFuel> for RunError {
    fn from(value: OutOfFuel) -> Self {
        Self::Fuel(value)
    }
}

#[cfg(test)]
mod differential;
#[cfg(test)]
mod spread_tests;

#[derive(Debug, PartialEq, Eq)]
pub enum ProofError {
    Exhausted,
    SizeOverflow,
    AllocationFailed,
    InvalidWidth,
    TooLarge,
    InvalidFrame,
    WrongContract,
    StaleRevision,
    InvalidWire,
    IncompleteReduction,
    NonCanonical,
    ForbiddenCommute,
    BadCertificate,
    UnknownLemma,
    MissingExtrema,
    VariableWork,
}

/// Verification has its own balance. Preflight happens before copying or
/// traversing a proposal. Invalid proofs still pay for the reserved work.
#[derive(Debug)]
pub struct VerifyFuel(usize);

impl VerifyFuel {
    pub fn new(units: usize) -> Self {
        Self(units)
    }

    pub fn remaining(&self) -> usize {
        self.0
    }

    pub(crate) fn reserve(&mut self, charges: &[usize]) -> Result<(), ProofError> {
        let units = charges
            .iter()
            .copied()
            .try_fold(0usize, usize::checked_add)
            .ok_or(ProofError::SizeOverflow)?;
        self.0 = self.0.checked_sub(units).ok_or(ProofError::Exhausted)?;
        Ok(())
    }
}

// Only allocate checker scratch space after the size and budget checks.
pub(crate) fn reserved<T>(len: usize) -> Result<Vec<T>, ProofError> {
    let mut items = Vec::new();
    items
        .try_reserve_exact(len)
        .map_err(|_| ProofError::AllocationFailed)?;
    Ok(items)
}

/// Merge two live subtrees. The left operand wins ties, regardless of index.
/// The result occupies the lower index. Retire the other wire, if distinct.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Merge(pub usize, pub usize);

/// Slots keep their original numbers. A two-step rule uses the next live
/// slot, skipping deleted instructions without renumbering later edits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rewrite {
    AssocRight(usize),
    AssocLeft(usize),
    Idempotent(usize),
    CommuteDisjoint(usize),
    Commute(usize),
    /// Instantiate a lemma from this service's typed, append-only table.
    /// The starting slot and uniform offset of the wires are independent.
    ApplyLemma {
        id: u16,
        slot: usize,
        offset: usize,
    },
}

/// These are the only four sealed observations of a reduction.
pub trait SelectionContract: Contract {
    /// Stable wire identity. Never derive this from a type name or memory layout.
    const OBSERVATION: u16;
    const COMMUTES: bool = false;
    const CANONICAL: bool = false;
}
impl SelectionContract for MinWeight {
    const OBSERVATION: u16 = 1;
    const COMMUTES: bool = true;
}
impl SelectionContract for MinSheepCanonical {
    const OBSERVATION: u16 = 2;
    const CANONICAL: bool = true;
}
impl SelectionContract for MinSheepIndependent {
    const OBSERVATION: u16 = 3;
}
impl SelectionContract for MinSheepAny {
    const OBSERVATION: u16 = 4;
}

// The verifier recognizes ordered trees whose left subtree always has smaller
// tags than its right subtree (so unsigned min of packed (weight, tag) keys
// implements every left-biased merge), as well as commutative MinWeight
// contracts whose output ignores ties altogether.
#[derive(Clone, Copy, Debug)]
enum Shape {
    Fold,
    Balanced,
    Ordered,
    Other,
}

#[inline(always)]
fn key(sheep: &Sheep) -> u32 {
    u32::from(sheep.kg) << 16 | u32::from(sheep.tag.0)
}

// Unsigned minimum over packed (weight, tag) keys is associative and
// commutative, so both Fold and Balanced share the same vectorized reducer.
#[inline(always)]
fn ordered_min(wires: &[Sheep]) -> Option<u32> {
    let pair = |a: &Sheep, b: &Sheep| key(a).min(key(b));
    let four = |[a, b, c, d]: &[Sheep; 4]| pair(a, b).min(pair(c, d));
    let eight = |[a, b, c, d, e, f, g, h]: &[Sheep; 8]| {
        pair(a, b).min(pair(c, d)).min(pair(e, f).min(pair(g, h)))
    };
    if let ([left, right], []) = wires.as_chunks::<8>() {
        return Some(eight(left).min(eight(right)));
    }
    match wires {
        [] => None,
        [a] => Some(key(a)),
        [a, b] => Some(pair(a, b)),
        [a, b, c] => Some(pair(a, b).min(key(c))),
        _ => {
            if let ([chunk], []) = wires.as_chunks::<4>() {
                return Some(four(chunk));
            }
            if let ([chunk], []) = wires.as_chunks::<8>() {
                return Some(eight(chunk));
            }
            Some(ordered_min_wide(wires))
        }
    }
}

#[inline(never)]
fn ordered_min_wide(wires: &[Sheep]) -> u32 {
    let (blocks, rem) = wires.as_chunks::<16>();
    let mut acc = [u32::MAX; 16];
    for block in blocks {
        for (a, s) in acc.iter_mut().zip(block) {
            *a = (*a).min(key(s));
        }
    }
    let mut best = u32::MAX;
    for a in acc {
        best = best.min(a);
    }
    let (quads, tail) = rem.as_chunks::<4>();
    for [w0, w1, w2, w3] in quads {
        best = best.min(key(w0).min(key(w1)).min(key(w2).min(key(w3))));
    }
    for s in tail {
        best = best.min(key(s));
    }
    best
}

#[cold]
#[inline(never)]
fn interpret_guarded(
    program: &[Merge],
    input: &[Sheep],
    arena: Option<&mut Arena>,
) -> Result<Sheep, RunError> {
    match arena {
        Some(buf) => interpret(program, &mut buf.borrow_sheep(input)?),
        None => interpret(program, &mut Scratch::copy_from(input)?),
    }
}

fn interpret(program: &[Merge], wires: &mut [Sheep]) -> Result<Sheep, RunError> {
    for &Merge(a, b) in program {
        let left = *wires.get(a).ok_or(RunError::InvalidProgram)?;
        let right = *wires.get(b).ok_or(RunError::InvalidProgram)?;
        // Both reads and the destination are independent of the winner.
        let mask = left_mask(left.kg, right.kg);
        let out = wires.get_mut(a.min(b)).ok_or(RunError::InvalidProgram)?;
        out.kg = left.kg.min(right.kg);
        out.tag.0 = (left.tag.0 & mask) | (right.tag.0 & !mask);
    }
    wires.first().copied().ok_or(RunError::InvalidProgram)
}

#[derive(Debug)]
pub struct Selection<C, const N: usize> {
    width: usize,
    program: Vec<Merge>,
    depth: usize,
    shape: Shape,
    contract: PhantomData<C>,
}

impl<C: SelectionContract, const N: usize> Selection<C, N> {
    /// First deployment or owner migration. Each live wire represents a
    /// disjoint set of leaves. One final wire proves complete coverage.
    pub fn verify(program: &[Merge], fuel: &mut VerifyFuel) -> Result<Self, ProofError> {
        Self::verify_width(N, program, fuel)
    }

    /// The const marker zero accepts a runtime width. Every other marker
    /// must match the supplied width exactly. Wire counts are always positive.
    pub fn verify_width(
        width: usize,
        program: &[Merge],
        fuel: &mut VerifyFuel,
    ) -> Result<Self, ProofError> {
        spread::check_width::<N>(width)?;
        if program.len() > MAX_STEPS {
            return Err(ProofError::TooLarge);
        }
        fuel.reserve(&[width, program.len()])?;
        Self::validate(width, program)
    }

    fn validate(width: usize, program: &[Merge]) -> Result<Self, ProofError> {
        // Store (greatest tag rank, depth). The least rank is the live index.
        let mut live = reserved(width)?;
        live.extend((0..width).map(|rank| Some((rank, 0usize))));
        let mut roots = width;
        // Every complete reduction has width - 1 distinct merges. Any extra
        // instructions are self-merges and keep the full interpreter path
        // for tag-observing contracts.
        let mut fold = program.len() + 1 == width;
        let mut balanced = fold;
        let mut ordered = fold || C::COMMUTES;
        for &Merge(a, b) in program {
            let (Some(&Some((last_a, da))), Some(&Some((last_b, db)))) = (live.get(a), live.get(b))
            else {
                return Err(ProofError::InvalidWire);
            };
            if a != b {
                // Inductively the operands are adjacent rank intervals. The
                // fold appends one leaf. The tree joins at the upper midpoint.
                let adjacent = last_a + 1 == b;
                fold &= adjacent && a == 0 && last_b == b;
                balanced &= adjacent && b == (a + last_b + 1).div_ceil(2);
                if last_a >= b {
                    if C::CANONICAL {
                        return Err(ProofError::NonCanonical);
                    }
                    if !C::COMMUTES {
                        ordered = false;
                    }
                }
                *live.get_mut(a.max(b)).ok_or(ProofError::InvalidWire)? = None;
                roots -= 1;
            }
            *live.get_mut(a.min(b)).ok_or(ProofError::InvalidWire)? =
                Some((last_a.max(last_b), 1 + da.max(db)));
        }
        if roots != 1 {
            return Err(ProofError::IncompleteReduction);
        }
        let mut checked = reserved(program.len())?;
        checked.extend_from_slice(program);
        Ok(Self {
            width,
            program: checked,
            shape: if fold {
                Shape::Fold
            } else if balanced {
                Shape::Balanced
            } else if ordered {
                Shape::Ordered
            } else {
                Shape::Other
            },
            depth: live
                .first()
                .copied()
                .flatten()
                .ok_or(ProofError::IncompleteReduction)?
                .1,
            contract: PhantomData,
        })
    }

    pub fn cost(&self) -> Cost {
        Cost {
            work: self.program.len(),
            depth: self.depth,
        }
    }

    /// One unit per input record plus one per merge. Both terms are capped
    /// at verification, so the total fits in usize.
    pub fn execution_fuel(&self) -> usize {
        self.width + self.program.len()
    }

    pub fn width(&self) -> usize {
        self.width
    }

    pub fn program(&self) -> &[Merge] {
        &self.program
    }

    #[inline]
    pub fn run(&self, input: &Flock<N>, fuel: &mut Fuel) -> Result<C::Output, RunError> {
        self.run_sorted(input.by_tag(), None, fuel)
    }

    /// Execute using a reusable host-owned arena without touching the global
    /// allocator. An undersized arena fails before spending execution fuel.
    #[inline]
    pub fn run_in(
        &self,
        input: &Flock<N>,
        arena: &mut Arena,
        fuel: &mut Fuel,
    ) -> Result<C::Output, RunError> {
        self.run_sorted(input.by_tag(), Some(arena), fuel)
    }

    #[inline]
    fn run_sorted(
        &self,
        input: &[Sheep],
        arena: Option<&mut Arena>,
        fuel: &mut Fuel,
    ) -> Result<C::Output, RunError> {
        if input.len() != self.width {
            return Err(RunError::InvalidProgram);
        }
        if arena
            .as_ref()
            .is_some_and(|buf| buf.capacity() < self.width)
        {
            return Err(RunError::AllocationFailed);
        }
        fuel.reserve(self.execution_fuel())?;
        // Both ordered shapes can reduce immutable input directly. Only
        // arbitrary priority orders need the guarded mutable wire copy.
        let winner = match self.shape {
            Shape::Fold | Shape::Balanced | Shape::Ordered => ordered_min(input),
            Shape::Other => {
                return Ok(C::observe(interpret_guarded(&self.program, input, arena)?));
            }
        }
        .ok_or(RunError::InvalidProgram)?;
        Ok(C::observe(Sheep {
            tag: Tag(winner as u16),
            kg: (winner >> 16) as u16,
        }))
    }

    /// Replay against this exact incumbent. Certificate steps cannot choose
    /// the source, the observation, or which program will actually execute.
    pub fn check_upgrade(
        &self,
        candidate: &[Merge],
        proof: &[Rewrite],
        fuel: &mut VerifyFuel,
    ) -> Result<Self, ProofError> {
        self.check_with(candidate, proof, &[], fuel)
    }

    pub(crate) fn check_with(
        &self,
        candidate: &[Merge],
        proof: &[Rewrite],
        lemmas: &[CertifiedLemma<C>],
        fuel: &mut VerifyFuel,
    ) -> Result<Self, ProofError> {
        if candidate.len() > MAX_STEPS || proof.len() > MAX_REWRITES {
            return Err(ProofError::TooLarge);
        }
        fuel.reserve(&[self.width, self.program.len(), candidate.len(), proof.len()])?;
        replay::check(self.width, &self.program, candidate, proof, lemmas, fuel)?;
        Self::validate(self.width, candidate)
    }
}

impl<C: SelectionContract> Selection<C, 0> {
    #[inline]
    pub fn run_runtime(
        &self,
        input: &RuntimeFlock,
        fuel: &mut Fuel,
    ) -> Result<C::Output, RunError> {
        self.run_sorted(input.by_tag(), None, fuel)
    }

    #[inline]
    pub fn run_runtime_in(
        &self,
        input: &RuntimeFlock,
        arena: &mut Arena,
        fuel: &mut Fuel,
    ) -> Result<C::Output, RunError> {
        self.run_sorted(input.by_tag(), Some(arena), fuel)
    }
}

#[cfg(test)]
mod selection_tests {
    use super::*;

    fn balanced(start: usize, n: usize, program: &mut Vec<Merge>) {
        if n > 1 {
            let mid = n.div_ceil(2);
            balanced(start, mid, program);
            balanced(start + mid, n - mid, program);
            program.push(Merge(start, start + mid));
        }
    }

    #[test]
    fn ordered_reductions_match_the_interpreter_at_odd_and_even_widths() {
        for width in (1..=65).chain([127, 256, MAX_WIDTH]) {
            let mut tree = Vec::new();
            balanced(0, width, &mut tree);
            let fold = (1..width).map(|i| Merge(0, i)).collect::<Vec<_>>();
            let mut arena = Arena::try_new(width).unwrap();
            for program in [&fold, &tree] {
                let cost = 2 * width - 1;
                let plan = Selection::<MinSheepIndependent, 0>::verify_width(
                    width,
                    program,
                    &mut VerifyFuel::new(cost),
                )
                .unwrap();
                assert!(!matches!(plan.shape, Shape::Other));
                for minimum in [0, width / 2, width - 1, width, width + 1] {
                    let mut sheep: Vec<_> = (0..width)
                        .map(|i| Sheep {
                            tag: Tag(u16::MAX - i as u16),
                            kg: if i == minimum || i + 1 == minimum {
                                0
                            } else {
                                u16::MAX
                            },
                        })
                        .collect();
                    let flock = RuntimeFlock::try_from(sheep.as_slice()).unwrap();
                    sheep.reverse();
                    let winner = interpret(program, &mut sheep).unwrap();
                    let mut fuel = Fuel::new(cost);
                    assert_eq!(
                        plan.run_runtime_in(&flock, &mut arena, &mut fuel),
                        Ok(winner.tag)
                    );
                    assert_eq!(fuel.remaining(), 0);
                    assert_eq!(
                        plan.run_runtime(&flock, &mut Fuel::new(cost)),
                        Ok(winner.tag)
                    );
                }
            }
        }
    }

    #[test]
    fn a_single_swapped_subtree_changes_tie_priority() {
        let mut program = Vec::new();
        balanced(0, 16, &mut program);
        let plan = |p: &[Merge]| {
            Selection::<MinSheepIndependent, 16>::verify(p, &mut VerifyFuel::new(64)).unwrap()
        };
        assert!(matches!(plan(&program).shape, Shape::Balanced));
        program.push(Merge(0, 0));
        assert!(matches!(plan(&program).shape, Shape::Other));
        program.pop();
        let Merge(a, b) = program.pop().unwrap();
        program.push(Merge(b, a));
        let swapped = plan(&program);
        assert!(matches!(swapped.shape, Shape::Other));
        let records = std::array::from_fn(|i| Sheep {
            tag: Tag(i as u16),
            kg: 42,
        });
        let flock = Flock::try_from(records).unwrap();
        assert_eq!(swapped.run(&flock, &mut Fuel::new(31)), Ok(Tag(8)));
        assert!(matches!(
            Selection::<MinSheepCanonical, 16>::verify(&program, &mut VerifyFuel::new(64)),
            Err(ProofError::NonCanonical)
        ));
    }

    #[test]
    fn generalized_ordered_and_commutative_shapes_match_interpreter() {
        // Non-balanced, non-fold canonical tree (split at 3 + 13 instead of 8 + 8)
        // must classify as Shape::Ordered and match interpret on every tie pattern.
        let mut skewed = Vec::new();
        balanced(0, 3, &mut skewed);
        balanced(3, 13, &mut skewed);
        skewed.push(Merge(0, 3));
        let ordered_plan =
            Selection::<MinSheepCanonical, 16>::verify(&skewed, &mut VerifyFuel::new(64)).unwrap();
        assert!(matches!(ordered_plan.shape, Shape::Ordered));

        // Adding a self-merge keeps MinSheepCanonical sound (falls back to Other)
        // while commutative MinWeight still uses Shape::Ordered.
        let mut with_self = skewed.clone();
        with_self.push(Merge(0, 0));
        let canonical_self =
            Selection::<MinSheepCanonical, 16>::verify(&with_self, &mut VerifyFuel::new(64))
                .unwrap();
        assert!(matches!(canonical_self.shape, Shape::Other));

        let mut swapped_weight = skewed.clone();
        let Merge(a, b) = swapped_weight.pop().unwrap();
        swapped_weight.push(Merge(b, a));
        swapped_weight.push(Merge(0, 0));
        let weight_plan =
            Selection::<MinWeight, 16>::verify(&swapped_weight, &mut VerifyFuel::new(64)).unwrap();
        assert!(matches!(weight_plan.shape, Shape::Ordered));

        let mut arena = Arena::try_new(257).unwrap();
        for tie in [0usize, 2, 3, 9, 15] {
            let mut records: [Sheep; 16] = std::array::from_fn(|i| Sheep {
                tag: Tag(100 + i as u16),
                kg: if i == tie || i == (tie + 5) % 16 {
                    17
                } else {
                    100 + i as u16
                },
            });
            let flock = Flock::try_from(records).unwrap();
            let expected = interpret(&skewed, &mut records).unwrap();
            assert_eq!(
                ordered_plan.run_in(&flock, &mut arena, &mut Fuel::new(31)),
                Ok(expected.tag)
            );
            assert_eq!(
                canonical_self.run_in(&flock, &mut arena, &mut Fuel::new(32)),
                Ok(expected.tag)
            );
            assert_eq!(
                weight_plan.run_in(&flock, &mut arena, &mut Fuel::new(32)),
                Ok(expected.kg)
            );
        }

        // Wide ordered_min_wide path across non-multiple-of-16 width (257).
        let width = 257;
        let mut wide_prog = Vec::new();
        balanced(0, width, &mut wide_prog);
        let wide_plan = Selection::<MinSheepCanonical, 0>::verify_width(
            width,
            &wide_prog,
            &mut VerifyFuel::new(2 * width),
        )
        .unwrap();
        let mut sheep: Vec<Sheep> = (0..width)
            .map(|i| Sheep {
                tag: Tag(1000 + i as u16),
                kg: if i == 17 || i == 256 {
                    5
                } else {
                    ((i as u16).wrapping_mul(73) % 500) + 10
                },
            })
            .collect();
        let flock = RuntimeFlock::try_from(sheep.as_slice()).unwrap();
        let expected = interpret(&wide_prog, &mut sheep).unwrap();
        assert_eq!(
            wide_plan.run_runtime_in(&flock, &mut arena, &mut Fuel::new(2 * width - 1)),
            Ok(expected.tag)
        );
    }
}
