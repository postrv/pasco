//! Bounded proofs over variable-width programs. The host picks the width,
//! observation and budget. A proposer supplies only data.

#![cfg_attr(
    not(test),
    deny(
        clippy::indexing_slicing,
        clippy::unwrap_used,
        clippy::expect_used,
        clippy::panic
    )
)]

use std::marker::PhantomData;

use crate::evolution::Cost;
use crate::tags::{
    Contract, Flock, MinSheepAny, MinSheepCanonical, MinSheepIndependent, MinWeight,
};
use crate::{Fuel, OutOfFuel};

pub mod spread;
pub mod wire;

pub const MAX_WIDTH: usize = 4096;
pub const MAX_STEPS: usize = 16_384;
pub const MAX_REWRITES: usize = 65_535;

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

/// Indices refer to fixed slots in the incumbent schedule. An idempotence
/// step leaves a hole. Compact holes only when matching the final candidate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rewrite {
    AssocRight(usize),
    AssocLeft(usize),
    Idempotent(usize),
    CommuteDisjoint(usize),
    Commute(usize),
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
    program: Vec<Merge>,
    depth: usize,
    contract: PhantomData<C>,
}

impl<C: SelectionContract, const N: usize> Selection<C, N> {
    /// First deployment or owner migration. Each live wire represents a
    /// disjoint set of leaves. One final wire proves complete coverage.
    pub fn verify(program: &[Merge], fuel: &mut VerifyFuel) -> Result<Self, ProofError> {
        if !(1..=MAX_WIDTH).contains(&N) {
            return Err(ProofError::InvalidWidth);
        }
        if program.len() > MAX_STEPS {
            return Err(ProofError::TooLarge);
        }
        fuel.reserve(&[N, program.len()])?;
        Self::validate(program)
    }

    fn validate(program: &[Merge]) -> Result<Self, ProofError> {
        // Store (greatest tag rank, depth). The least rank is the live index.
        let mut live = reserved(N)?;
        live.extend((0..N).map(|rank| Some((rank, 0usize))));
        let mut roots = N;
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

    pub(crate) fn program(&self) -> &[Merge] {
        &self.program
    }

    pub fn run(&self, input: &Flock<N>, fuel: &mut Fuel) -> Result<C::Output, RunError> {
        fuel.reserve(self.program.len())?;
        let mut wires = reserved(N).map_err(|_| RunError::AllocationFailed)?;
        wires.extend_from_slice(input.by_tag());
        for &Merge(a, b) in &self.program {
            let left = *wires.get(a).ok_or(RunError::InvalidProgram)?;
            let right = *wires.get(b).ok_or(RunError::InvalidProgram)?;
            // Read both records and write the same wire for either outcome.
            let mask = 0u16.wrapping_sub(u16::from(left.kg <= right.kg));
            let out = wires.get_mut(a.min(b)).ok_or(RunError::InvalidProgram)?;
            out.kg = left.kg.min(right.kg);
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
        if candidate.len() > MAX_STEPS || proof.len() > MAX_REWRITES {
            return Err(ProofError::TooLarge);
        }
        fuel.reserve(&[N, self.program.len(), candidate.len(), proof.len()])?;
        let mut slots = reserved(self.program.len())?;
        slots.extend(self.program.iter().copied().map(Some));
        for &rule in proof {
            apply::<C>(&mut slots, rule)?;
        }
        if !slots.into_iter().flatten().eq(candidate.iter().copied()) {
            return Err(ProofError::BadCertificate);
        }
        Self::validate(candidate)
    }
}

fn apply<C: SelectionContract>(
    slots: &mut [Option<Merge>],
    rule: Rewrite,
) -> Result<(), ProofError> {
    use ProofError::BadCertificate;
    use Rewrite::*;

    let index = match rule {
        Idempotent(i) | Commute(i) => {
            let slot = slots.get_mut(i).ok_or(BadCertificate)?;
            let Merge(a, b) = slot.ok_or(BadCertificate)?;
            *slot = match rule {
                Idempotent(_) if a == b => None,
                Commute(_) if C::COMMUTES => Some(Merge(b, a)),
                Commute(_) => return Err(ProofError::ForbiddenCommute),
                _ => return Err(BadCertificate),
            };
            return Ok(());
        }
        AssocRight(i) | AssocLeft(i) | CommuteDisjoint(i) => i,
    };
    let Some([left, right, ..]) = slots.get_mut(index..) else {
        return Err(BadCertificate);
    };
    let (Some(Merge(a, b)), Some(Merge(c, d))) = (*left, *right) else {
        return Err(BadCertificate);
    };
    match rule {
        // ((a b) d) -> (a (b d)). Distinct leaves prevent aliasing.
        AssocRight(_) if c == a.min(b) && a != b && d != a && d != b => {
            *left = Some(Merge(b, d));
            *right = Some(Merge(a, b.min(d)));
        }
        // (c (a b)) -> ((c a) b).
        AssocLeft(_) if d == a.min(b) && a != b && c != a && c != b => {
            *left = Some(Merge(c, a));
            *right = Some(Merge(c.min(a), b));
        }
        CommuteDisjoint(_) if a != c && a != d && b != c && b != d => {
            std::mem::swap(left, right);
        }
        _ => return Err(BadCertificate),
    }
    Ok(())
}
