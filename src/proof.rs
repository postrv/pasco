//! Bounded proofs over variable-width programs. The host picks the width,
//! observation and budget. A proposer supplies only data.

use std::marker::PhantomData;

use crate::evolution::Cost;
use crate::tags::{
    Contract, Flock, MinSheepAny, MinSheepCanonical, MinSheepIndependent, MinWeight,
};
use crate::{Fuel, OutOfFuel};

pub mod spread;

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

    fn reserve(&mut self, charges: &[usize]) -> Result<(), ProofError> {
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
fn reserved<T>(len: usize) -> Result<Vec<T>, ProofError> {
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
    const COMMUTES: bool = false;
    const CANONICAL: bool = false;
}
impl SelectionContract for MinWeight {
    const COMMUTES: bool = true;
}
impl SelectionContract for MinSheepCanonical {
    const CANONICAL: bool = true;
}
impl SelectionContract for MinSheepIndependent {}
impl SelectionContract for MinSheepAny {}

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
        fuel.reserve(&[N, program.len()])?;
        Self::validate(program)
    }

    fn validate(program: &[Merge]) -> Result<Self, ProofError> {
        if N == 0 || N > usize::from(u16::MAX) + 1 {
            return Err(ProofError::InvalidWidth);
        }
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
                live[a.max(b)] = None;
                roots -= 1;
            }
            live[a.min(b)] = Some((last_a.max(last_b), 1 + da.max(db)));
        }
        if roots != 1 {
            return Err(ProofError::IncompleteReduction);
        }
        let mut checked = reserved(program.len())?;
        checked.extend_from_slice(program);
        Ok(Self {
            program: checked,
            depth: live[0].expect("wire zero survives every merge").1,
            contract: PhantomData,
        })
    }

    pub fn cost(&self) -> Cost {
        Cost {
            work: self.program.len(),
            depth: self.depth,
        }
    }

    pub fn run(&self, input: &Flock<N>, fuel: &mut Fuel) -> Result<C::Output, OutOfFuel> {
        fuel.reserve(self.program.len())?;
        let mut wires = input.by_tag().to_vec();
        for &Merge(a, b) in &self.program {
            let winner = if wires[a].kg <= wires[b].kg { a } else { b };
            wires[a.min(b)] = wires[winner];
        }
        Ok(C::observe(wires[0]))
    }

    /// Replay against this exact incumbent. Certificate steps cannot choose
    /// the source, the observation, or which program will actually execute.
    pub fn check_upgrade(
        &self,
        candidate: &[Merge],
        proof: &[Rewrite],
        fuel: &mut VerifyFuel,
    ) -> Result<Self, ProofError> {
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
