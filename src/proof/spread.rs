//! A symbolic proof that a program decides max(input) - min(input) >= K.
//! First try to prove that the outer wires hold both extrema. Otherwise,
//! follow the possible positions of both extrema through comparisons and probes.

use std::marker::PhantomData;

use super::{MAX_STEPS, MAX_WIDTH, ProofError, RunError, VerifyFuel, left_mask, reserved};
use crate::{
    Fuel,
    memory::{Arena, Scratch},
    spread::sealed::Mode,
};

/// Both operations require i < j < N. A successful probe returns true immediately.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    Compare(usize, usize),
    Probe(usize, usize),
}

impl Step {
    fn pair<T>(self, wires: &mut [T]) -> Option<[&mut T; 2]> {
        let (Self::Compare(i, j) | Self::Probe(i, j)) = self;
        if i >= j {
            return None;
        }
        wires.get_disjoint_mut([i, j]).ok()
    }

    fn execute(self, wires: &mut [u16], threshold: u16) -> Result<bool, RunError> {
        let [a, b] = self.pair(wires).ok_or(RunError::InvalidProgram)?;
        match self {
            Step::Compare(..) => {
                let swap = (*a ^ *b) & !left_mask(*a, *b);
                *a ^= swap;
                *b ^= swap;
                Ok(false)
            }
            Step::Probe(..) => Ok(a.abs_diff(*b) >= threshold),
        }
    }
}

/// After a comparison, how many original sources are covered by the low
/// wire's minimum and the high wire's maximum? A probe claims (0, 0).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Claim {
    pub min: usize,
    pub max: usize,
}

fn check_size(width: usize, steps: usize) -> Result<(), ProofError> {
    if !(1..=MAX_WIDTH).contains(&width) {
        return Err(ProofError::InvalidWidth);
    }
    if steps > MAX_STEPS {
        return Err(ProofError::TooLarge);
    }
    Ok(())
}

fn initial(width: usize) -> Result<Vec<Claim>, ProofError> {
    let mut wires = reserved(width)?;
    wires.resize(width, Claim { min: 1, max: 1 });
    Ok(wires)
}

// Each original source has one minimum token and one maximum token. If it
// holds a global minimum, its minimum token always follows a minimum value.
// The dual invariant holds for maxima. Merging never copies tokens, so each
// family still sums to N and neither addition can overflow.
fn advance(wires: &mut [Claim], step: Step) -> Result<Claim, ProofError> {
    let [low, high] = step.pair(wires).ok_or(ProofError::InvalidWire)?;
    if matches!(step, Step::Probe(..)) {
        return Ok(Claim { min: 0, max: 0 });
    }
    let min = low.min + high.min;
    let max = low.max + high.max;
    *low = Claim { min, max: 0 };
    *high = Claim { min: 0, max };
    Ok(Claim { min, max })
}

// For positive K, an input reaching the threshold has distinct minimum and
// maximum sources. Fix one minimum source per pass. Track every possible
// maximum position whose pair with that minimum has not been probed yet.
// On ties we only need to follow an extremal value, not the original record.
fn cover_pairs(width: usize, program: &[Step], fuel: &mut VerifyFuel) -> Result<(), ProofError> {
    // Each row initializes and scans N entries, replaying the program once
    // with one additional probe for the implicit final test.
    let work = width
        .checked_mul(2)
        .and_then(|n| n.checked_add(program.len()))
        .and_then(|n| n.checked_add(1))
        .and_then(|n| n.checked_mul(width))
        .ok_or(ProofError::SizeOverflow)?;
    fuel.reserve(&[work])?;
    let last = width.checked_sub(1).ok_or(ProofError::InvalidWidth)?;
    let mut maxima = reserved(width)?;
    for source in 0..width {
        let mut low = source;
        maxima.clear();
        maxima.extend((0..width).map(|i| i != source));
        for step in program.iter().copied().chain([Step::Probe(0, last)]) {
            let [a, b] = step.pair(&mut maxima).ok_or(ProofError::InvalidWire)?;
            match step {
                Step::Compare(i, j) => {
                    if low == j {
                        low = i;
                    }
                    *b |= *a;
                    *a = false;
                }
                Step::Probe(i, j) => {
                    if low == i {
                        *b = false;
                    } else if low == j {
                        *a = false;
                    }
                }
            }
        }
        if maxima.contains(&true) {
            return Err(ProofError::MissingExtrema);
        }
    }
    Ok(())
}

/// Unmetered helper for the proposer. Only verification can turn this
/// trace and the corresponding program into an executable plan.
pub fn propose<const N: usize>(program: &[Step]) -> Result<Vec<Claim>, ProofError> {
    check_size(N, program.len())?;
    let mut wires = initial(N)?;
    let mut claims = reserved(program.len())?;
    for &step in program {
        claims.push(advance(&mut wires, step)?);
    }
    Ok(claims)
}

#[derive(Debug)]
pub struct Checked<const N: usize, const K: u16, M> {
    program: Vec<Step>,
    min: usize,
    max: usize,
    mode: PhantomData<M>,
}

/// Check one local claim per instruction. Each probe examines two values
/// from the input permutation, so its gap cannot exceed the full spread.
/// Verification costs N + steps, plus N × (2N + steps + 1) when pair
/// coverage is needed. This rule is sufficient and can be conservative at K=1.
pub fn verify<const N: usize, const K: u16, M: Mode>(
    program: &[Step],
    certificate: &[Claim],
    fuel: &mut VerifyFuel,
) -> Result<Checked<N, K, M>, ProofError> {
    check_size(N, program.len().max(certificate.len()))?;
    fuel.reserve(&[N, program.len()])?;
    if program.len() != certificate.len() {
        return Err(ProofError::BadCertificate);
    }
    let mut wires = initial(N)?;
    let mut min = program.len();
    for (index, (&step, &claim)) in program.iter().zip(certificate).enumerate() {
        if advance(&mut wires, step)? != claim {
            return Err(ProofError::BadCertificate);
        }
        if matches!(step, Step::Probe(..)) {
            min = min.min(index + 1);
        }
    }
    let first = wires.first().ok_or(ProofError::InvalidWidth)?;
    let last = wires.last().ok_or(ProofError::InvalidWidth)?;
    if K != 0 && (first.min != N || last.max != N) {
        cover_pairs(N, program, fuel)?;
    }
    // Sorted input with a jump from 0 to K at the first probe's right wire
    // hits that probe. For K > 0 all-equal inputs reach the end. For K = 0
    // the first probe always succeeds, including on all-equal inputs.
    let max = if K == 0 { min } else { program.len() };
    if M::FIXED && min != max {
        return Err(ProofError::VariableWork);
    }
    let mut steps = reserved(program.len())?;
    steps.extend_from_slice(program);
    Ok(Checked {
        program: steps,
        min,
        max,
        mode: PhantomData,
    })
}

impl<const N: usize, const K: u16, M: Mode> Checked<N, K, M> {
    pub fn min_work(&self) -> usize {
        self.min
    }

    pub fn max_work(&self) -> usize {
        self.max
    }

    /// The shortest execution, including the initial copy of all N readings.
    pub fn min_fuel(&self) -> usize {
        N + self.min
    }

    /// Enough for any input. Width and step counts are bounded at verification.
    pub fn max_fuel(&self) -> usize {
        N + self.max
    }

    /// Oblivious programs reserve the entire charge and visit a public prefix.
    /// This fixes the guest trace without promising constant CPU timing.
    /// Adaptive programs charge N up front and each subsequent step as it
    /// executes. They require public inputs.
    pub fn run(&self, input: &[u16; N], fuel: &mut Fuel) -> Result<bool, RunError> {
        fuel.reserve(if M::FIXED { self.max_fuel() } else { N })?;
        let mut wires = Scratch::copy_from(input)?;
        self.execute_on(&mut wires, fuel)
    }

    /// Execute using a reusable host-owned arena without touching the global
    /// allocator. An undersized arena fails before spending execution fuel.
    pub fn run_in(
        &self,
        input: &[u16; N],
        arena: &mut Arena,
        fuel: &mut Fuel,
    ) -> Result<bool, RunError> {
        if arena.capacity() < N {
            return Err(RunError::AllocationFailed);
        }
        fuel.reserve(if M::FIXED { self.max_fuel() } else { N })?;
        let mut wires = arena.borrow_u16(input)?;
        self.execute_on(&mut wires, fuel)
    }

    fn execute_on(&self, wires: &mut [u16], fuel: &mut Fuel) -> Result<bool, RunError> {
        let prefix = self
            .program
            .get(..self.max)
            .ok_or(RunError::InvalidProgram)?;
        let mut hit = false;
        if M::FIXED {
            for &step in prefix {
                hit |= step.execute(wires, K)?;
            }
        } else {
            for &step in prefix {
                fuel.reserve(1)?;
                if step.execute(wires, K)? {
                    return Ok(true);
                }
            }
        }
        let first = wires.first().ok_or(RunError::InvalidProgram)?;
        let last = wires.last().ok_or(RunError::InvalidProgram)?;
        Ok(hit | (first.abs_diff(*last) >= K))
    }
}
