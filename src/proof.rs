//! Bounded proofs over variable-width programs. The host picks the width,
//! observation and budget. A proposer supplies only data.

use std::marker::PhantomData;

use crate::evolution::Cost;
use crate::memory::{Arena, Scratch};
use crate::tags::{
    Contract, Flock, MinSheepAny, MinSheepCanonical, MinSheepIndependent, MinWeight, RuntimeFlock,
    Sheep,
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

#[derive(Debug)]
pub struct Selection<C, const N: usize> {
    width: usize,
    program: Vec<Merge>,
    depth: usize,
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
        for &Merge(a, b) in program {
            let (Some(&Some((last_a, da))), Some(&Some((last_b, db)))) = (live.get(a), live.get(b))
            else {
                return Err(ProofError::InvalidWire);
            };
            if a != b {
                if C::CANONICAL && last_a >= b {
                    return Err(ProofError::NonCanonical);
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

    /// One unit per copied record plus one per merge. Both terms are capped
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

    pub fn run(&self, input: &Flock<N>, fuel: &mut Fuel) -> Result<C::Output, RunError> {
        self.run_sorted(input.by_tag(), None, fuel)
    }

    /// Execute using a reusable host-owned arena without touching the global
    /// allocator. An undersized arena fails before spending execution fuel.
    pub fn run_in(
        &self,
        input: &Flock<N>,
        arena: &mut Arena,
        fuel: &mut Fuel,
    ) -> Result<C::Output, RunError> {
        self.run_sorted(input.by_tag(), Some(arena), fuel)
    }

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
        match arena {
            Some(buf) => self.execute_on(&mut buf.borrow_sheep(input)?),
            None => self.execute_on(&mut Scratch::copy_from(input)?),
        }
    }

    fn execute_on(&self, wires: &mut [Sheep]) -> Result<C::Output, RunError> {
        for &Merge(a, b) in &self.program {
            let left = *wires.get(a).ok_or(RunError::InvalidProgram)?;
            let right = *wires.get(b).ok_or(RunError::InvalidProgram)?;
            // Read both records and write the same wire for either outcome.
            let mask = left_mask(left.kg, right.kg);
            let out = wires.get_mut(a.min(b)).ok_or(RunError::InvalidProgram)?;
            out.kg = (left.kg & mask) | (right.kg & !mask);
            out.tag.0 = (left.tag.0 & mask) | (right.tag.0 & !mask);
        }
        Ok(C::observe(*wires.first().ok_or(RunError::InvalidProgram)?))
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
    pub fn run_runtime(
        &self,
        input: &RuntimeFlock,
        fuel: &mut Fuel,
    ) -> Result<C::Output, RunError> {
        self.run_sorted(input.by_tag(), None, fuel)
    }

    pub fn run_runtime_in(
        &self,
        input: &RuntimeFlock,
        arena: &mut Arena,
        fuel: &mut Fuel,
    ) -> Result<C::Output, RunError> {
        self.run_sorted(input.by_tag(), Some(arena), fuel)
    }
}
