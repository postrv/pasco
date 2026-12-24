//! A symbolic proof that a program decides max(input) - min(input) >= K.
//! This sufficient rule requires both extrema on the outer wires at fallthrough.

use std::marker::PhantomData;

use super::{ProofError, VerifyFuel, reserved};
use crate::{Fuel, OutOfFuel, spread::sealed::Mode};

/// Both operations require i < j < N. A successful probe returns true immediately.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    Compare(usize, usize),
    Probe(usize, usize),
}

/// After a comparison, how many original sources are covered by the low
/// wire's minimum and the high wire's maximum? A probe claims (0, 0).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Claim {
    pub min: usize,
    pub max: usize,
}

fn initial(width: usize) -> Result<Vec<Claim>, ProofError> {
    if width == 0 {
        return Err(ProofError::InvalidWidth);
    }
    let mut wires = reserved(width)?;
    wires.resize(width, Claim { min: 1, max: 1 });
    Ok(wires)
}

// Each original source has one minimum token and one maximum token. If it
// holds a global minimum, its minimum token always follows a minimum value.
// The dual invariant holds for maxima. Merging never copies tokens, so each
// family still sums to N and neither addition can overflow.
fn advance(wires: &mut [Claim], step: Step) -> Result<Claim, ProofError> {
    let (Step::Compare(i, j) | Step::Probe(i, j)) = step;
    if i >= j || j >= wires.len() {
        return Err(ProofError::InvalidWire);
    }
    if matches!(step, Step::Probe(..)) {
        return Ok(Claim { min: 0, max: 0 });
    }
    let min = wires[i].min + wires[j].min;
    let max = wires[i].max + wires[j].max;
    wires[i] = Claim { min, max: 0 };
    wires[j] = Claim { min: 0, max };
    Ok(Claim { min, max })
}

/// Unmetered helper for the proposer. Only verification can turn this
/// trace and the corresponding program into an executable plan.
pub fn propose<const N: usize>(program: &[Step]) -> Result<Vec<Claim>, ProofError> {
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
pub fn verify<const N: usize, const K: u16, M: Mode>(
    program: &[Step],
    certificate: &[Claim],
    fuel: &mut VerifyFuel,
) -> Result<Checked<N, K, M>, ProofError> {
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
    if wires[0].min != N || wires[N - 1].max != N {
        return Err(ProofError::MissingExtrema);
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

    /// Oblivious programs reserve the entire charge before processing input.
    /// Adaptive programs charge the actual prefix and require public inputs.
    pub fn run(&self, mut wires: [u16; N], fuel: &mut Fuel) -> Result<bool, OutOfFuel> {
        if M::FIXED {
            fuel.reserve(self.max)?;
        }
        for &step in &self.program {
            if !M::FIXED {
                fuel.reserve(1)?;
            }
            match step {
                Step::Compare(i, j) if wires[i] > wires[j] => wires.swap(i, j),
                Step::Probe(i, j) if wires[i].abs_diff(wires[j]) >= K => return Ok(true),
                _ => {}
            }
        }
        Ok(wires[0].abs_diff(wires[N - 1]) >= K)
    }
}
