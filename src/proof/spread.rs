//! Symbolic proofs of endpoint values and spread flags. Both check coverage
//! of the outer wires. A flag can additionally be proved by following the
//! possible positions of both extrema through comparisons and probes.

use std::marker::PhantomData;

use super::{MAX_STEPS, MAX_WIDTH, ProofError, RunError, VerifyFuel, left_mask, reserved};
use crate::{
    Fuel,
    contract::CostMode,
    memory::{Arena, Scratch},
    spread::sealed::Mode,
};

/// Both operations require i < j < N. Only flag programs may probe.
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

    fn execute(self, wires: &mut [u16], threshold: Option<u16>) -> Result<bool, RunError> {
        let [a, b] = self.pair(wires).ok_or(RunError::InvalidProgram)?;
        match self {
            Step::Compare(..) => {
                let swap = (*a ^ *b) & !left_mask(*a, *b);
                *a ^= swap;
                *b ^= swap;
                Ok(false)
            }
            Step::Probe(..) => Ok(a.abs_diff(*b) >= threshold.ok_or(RunError::InvalidProgram)?),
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

struct Coverage {
    endpoints: bool,
    first_probe: Option<usize>,
}

// Recompute every claim, including any suffix after an unconditional probe.
fn check_claims(
    width: usize,
    program: &[Step],
    certificate: &[Claim],
    fuel: &mut VerifyFuel,
) -> Result<Coverage, ProofError> {
    check_size(width, program.len().max(certificate.len()))?;
    fuel.reserve(&[width, program.len()])?;
    if program.len() != certificate.len() {
        return Err(ProofError::BadCertificate);
    }
    let mut wires = initial(width)?;
    let mut first_probe = None;
    for (index, (&step, &claim)) in program.iter().zip(certificate).enumerate() {
        if advance(&mut wires, step)? != claim {
            return Err(ProofError::BadCertificate);
        }
        if matches!(step, Step::Probe(..)) {
            first_probe.get_or_insert(index + 1);
        }
    }
    let first = wires.first().ok_or(ProofError::InvalidWidth)?;
    let last = wires.last().ok_or(ProofError::InvalidWidth)?;
    Ok(Coverage {
        endpoints: first.min == width && last.max == width,
        first_probe,
    })
}

/// A comparison-only network returning the exact minimum and maximum.
/// Its fixed schedule has no early exits or final threshold test.
#[derive(Debug)]
pub struct Endpoints<const N: usize> {
    program: Vec<Step>,
    depth: usize,
}

impl<const N: usize> Endpoints<N> {
    /// Charge N + comparisons. Both outer wires must cover all sources.
    /// Pair coverage alone establishes only a flag.
    pub fn verify(
        program: &[Step],
        certificate: &[Claim],
        fuel: &mut VerifyFuel,
    ) -> Result<Self, ProofError> {
        let coverage = check_claims(N, program, certificate, fuel)?;
        if coverage.first_probe.is_some() {
            return Err(ProofError::BadCertificate);
        }
        if !coverage.endpoints {
            return Err(ProofError::MissingExtrema);
        }
        let depth = comparison_depth(N, program, false)?;
        let mut steps = reserved(program.len())?;
        steps.extend_from_slice(program);
        Ok(Self {
            program: steps,
            depth,
        })
    }

    pub fn depth(&self) -> usize {
        self.depth
    }

    pub fn max_fuel(&self) -> usize {
        N + self.program.len()
    }

    pub fn program(&self) -> &[Step] {
        &self.program
    }

    pub fn run(&self, input: &[u16; N], fuel: &mut Fuel) -> Result<(u16, u16), RunError> {
        fuel.reserve(self.max_fuel())?;
        let mut wires = Scratch::copy_from(input)?;
        self.execute_on(&mut wires)
    }

    pub fn run_in(
        &self,
        input: &[u16; N],
        arena: &mut Arena,
        fuel: &mut Fuel,
    ) -> Result<(u16, u16), RunError> {
        if arena.capacity() < N {
            return Err(RunError::AllocationFailed);
        }
        fuel.reserve(self.max_fuel())?;
        let mut wires = arena.borrow_u16(input)?;
        self.execute_on(&mut wires)
    }

    fn execute_on(&self, wires: &mut [u16]) -> Result<(u16, u16), RunError> {
        for &step in &self.program {
            step.execute(wires, None)?;
        }
        let first = wires.first().ok_or(RunError::InvalidProgram)?;
        let last = wires.last().ok_or(RunError::InvalidProgram)?;
        Ok((*first, *last))
    }
}

#[derive(Debug)]
pub struct Checked<const N: usize, const K: u16, M> {
    checked: Dynamic<N>,
    mode: PhantomData<M>,
}

/// The threshold and cost mode travel with the exact program they checked.
/// Graph nodes can use a runtime threshold without inventing a new executor.
#[derive(Debug)]
pub(crate) struct Dynamic<const N: usize> {
    threshold: u16,
    mode: CostMode,
    program: Vec<Step>,
    min: usize,
    max: usize,
    depth: usize,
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
    let mode = if M::FIXED {
        CostMode::Oblivious
    } else {
        CostMode::Adaptive
    };
    Ok(Checked {
        checked: verify_dynamic(K, mode, program, certificate, fuel)?,
        mode: PhantomData,
    })
}

pub(super) fn verify_dynamic<const N: usize>(
    threshold: u16,
    mode: CostMode,
    program: &[Step],
    certificate: &[Claim],
    fuel: &mut VerifyFuel,
) -> Result<Dynamic<N>, ProofError> {
    let Coverage {
        endpoints,
        first_probe,
    } = check_claims(N, program, certificate, fuel)?;
    if threshold != 0 && !endpoints {
        cover_pairs(N, program, fuel)?;
    }
    // Sorted input with a jump from 0 to K at the first probe's right wire
    // hits that probe. For K > 0 all-equal inputs reach the end. For K = 0
    // the first probe always succeeds, including on all-equal inputs.
    let min = first_probe.unwrap_or(program.len());
    let max = if threshold == 0 { min } else { program.len() };
    if mode == CostMode::Oblivious && min != max {
        return Err(ProofError::VariableWork);
    }
    let depth = if first_probe.is_some() {
        // The longest prefix is charged serially, plus the final flag test.
        max.checked_add(1).ok_or(ProofError::SizeOverflow)?
    } else {
        comparison_depth(N, program, true)?
    };
    let mut steps = reserved(program.len())?;
    steps.extend_from_slice(program);
    Ok(Dynamic {
        threshold,
        mode,
        program: steps,
        min,
        max,
        depth,
    })
}

// Only comparison networks reach this path. Independent wire pairs can
// share a level. A final flag test reads just the two endpoint wires.
fn comparison_depth(
    width: usize,
    comparisons: &[Step],
    final_test: bool,
) -> Result<usize, ProofError> {
    let mut levels = reserved(width)?;
    levels.resize(width, 0usize);
    let mut deepest = 0;
    for &step in comparisons {
        let [a, b] = step.pair(&mut levels).ok_or(ProofError::InvalidWire)?;
        let next = (*a)
            .max(*b)
            .checked_add(1)
            .ok_or(ProofError::SizeOverflow)?;
        *a = next;
        *b = next;
        deepest = deepest.max(next);
    }
    if !final_test {
        return Ok(deepest);
    }
    let first = levels.first().ok_or(ProofError::InvalidWidth)?;
    let last = levels.last().ok_or(ProofError::InvalidWidth)?;
    let test = first
        .max(last)
        .checked_add(1)
        .ok_or(ProofError::SizeOverflow)?;
    Ok(deepest.max(test))
}

impl<const N: usize, const K: u16, M: Mode> Checked<N, K, M> {
    pub(crate) fn into_dynamic(self) -> Dynamic<N> {
        self.checked
    }

    pub fn min_work(&self) -> usize {
        self.checked.min
    }

    pub fn max_work(&self) -> usize {
        self.checked.max
    }

    /// The shortest execution, including the initial copy of all N readings.
    pub fn min_fuel(&self) -> usize {
        N + self.min_work()
    }

    /// Enough for any input. Width and step counts are bounded at verification.
    pub fn max_fuel(&self) -> usize {
        self.checked.max_fuel()
    }

    /// Oblivious programs reserve the entire charge and visit a public prefix.
    /// This fixes the guest trace without promising constant CPU timing.
    /// Adaptive programs charge N up front and each subsequent step as it
    /// executes. They require public inputs.
    pub fn run(&self, input: &[u16; N], fuel: &mut Fuel) -> Result<bool, RunError> {
        self.checked.run(input, fuel)
    }

    /// Execute using a reusable host-owned arena without touching the global
    /// allocator. An undersized arena fails before spending execution fuel.
    pub fn run_in(
        &self,
        input: &[u16; N],
        arena: &mut Arena,
        fuel: &mut Fuel,
    ) -> Result<bool, RunError> {
        self.checked.run_in(input, arena, fuel)
    }
}

impl<const N: usize> Dynamic<N> {
    pub(crate) fn threshold(&self) -> u16 {
        self.threshold
    }

    pub(crate) fn mode(&self) -> CostMode {
        self.mode
    }

    pub(crate) fn max_fuel(&self) -> usize {
        N + self.max
    }

    pub(crate) fn program(&self) -> &[Step] {
        &self.program
    }

    pub(crate) fn depth(&self) -> usize {
        self.depth
    }

    fn upfront(&self) -> usize {
        match self.mode {
            CostMode::Oblivious => self.max_fuel(),
            CostMode::Adaptive => N,
        }
    }

    pub(crate) fn run(&self, input: &[u16; N], fuel: &mut Fuel) -> Result<bool, RunError> {
        fuel.reserve(self.upfront())?;
        let mut wires = Scratch::copy_from(input)?;
        self.execute_on(&mut wires, fuel)
    }

    pub(crate) fn run_in(
        &self,
        input: &[u16; N],
        arena: &mut Arena,
        fuel: &mut Fuel,
    ) -> Result<bool, RunError> {
        if arena.capacity() < N {
            return Err(RunError::AllocationFailed);
        }
        fuel.reserve(self.upfront())?;
        let mut wires = arena.borrow_u16(input)?;
        self.execute_on(&mut wires, fuel)
    }

    fn execute_on(&self, wires: &mut [u16], fuel: &mut Fuel) -> Result<bool, RunError> {
        let prefix = self
            .program
            .get(..self.max)
            .ok_or(RunError::InvalidProgram)?;
        let mut hit = false;
        if self.mode == CostMode::Oblivious {
            for &step in prefix {
                hit |= step.execute(wires, Some(self.threshold))?;
            }
        } else {
            for &step in prefix {
                fuel.reserve(1)?;
                if step.execute(wires, Some(self.threshold))? {
                    return Ok(true);
                }
            }
        }
        let first = wires.first().ok_or(RunError::InvalidProgram)?;
        let last = wires.last().ok_or(RunError::InvalidProgram)?;
        Ok(hit | (first.abs_diff(*last) >= self.threshold))
    }
}

#[cfg(test)]
mod tests {
    use super::{
        Step::{Compare, Probe},
        *,
    };

    #[test]
    fn singleton_endpoints_pay_for_the_input_without_comparisons() {
        let mut budget = VerifyFuel::new(1);
        assert_eq!(
            Endpoints::<0>::verify(&[], &[], &mut budget).unwrap_err(),
            ProofError::InvalidWidth
        );
        let checked = Endpoints::<1>::verify(&[], &[], &mut budget).unwrap();
        assert_eq!(budget.remaining(), 0);
        assert_eq!((checked.max_fuel(), checked.depth()), (1, 0));
        assert_eq!(checked.run(&[42], &mut Fuel::new(1)), Ok((42, 42)));
    }

    #[test]
    fn a_flag_proof_or_just_one_covered_endpoint_is_insufficient() {
        // The implicit flag test covers both orders on two wires. The
        // endpoint contract additionally requires the minimum at wire zero.
        let mut budget = VerifyFuel::new(2);
        assert_eq!(
            Endpoints::<2>::verify(&[], &[], &mut budget).unwrap_err(),
            ProofError::MissingExtrema
        );
        assert_eq!(budget.remaining(), 0);
        for steps in [
            [Compare(0, 1), Compare(0, 2)],
            [Compare(1, 2), Compare(0, 2)],
        ] {
            let claims = propose::<3>(&steps).unwrap();
            let mut budget = VerifyFuel::new(5);
            assert_eq!(
                Endpoints::<3>::verify(&steps, &claims, &mut budget).unwrap_err(),
                ProofError::MissingExtrema
            );
            assert_eq!(budget.remaining(), 0);
        }
    }

    #[test]
    fn probes_and_incorrect_claims_cannot_certify_endpoints() {
        for steps in [[Probe(0, 1), Compare(0, 1)], [Compare(0, 1), Probe(0, 1)]] {
            let claims = propose::<2>(&steps).unwrap();
            let mut budget = VerifyFuel::new(4);
            assert_eq!(
                Endpoints::<2>::verify(&steps, &claims, &mut budget).unwrap_err(),
                ProofError::BadCertificate
            );
            assert_eq!(budget.remaining(), 0);
        }
        let forged = [Claim { min: 2, max: 1 }];
        let mut budget = VerifyFuel::new(9);
        for bad in [&forged[..], &[]] {
            assert_eq!(
                Endpoints::<2>::verify(&[Compare(0, 1)], bad, &mut budget).unwrap_err(),
                ProofError::BadCertificate
            );
        }
        assert_eq!(
            Endpoints::<2>::verify(&[Compare(0, 2)], &forged, &mut budget).unwrap_err(),
            ProofError::InvalidWire
        );
        assert_eq!(budget.remaining(), 0);
    }

    #[test]
    fn endpoint_depth_excludes_the_flag_test_and_fuel_is_reserved_once() {
        let steps = [Compare(0, 1), Compare(2, 3), Compare(0, 2), Compare(1, 3)];
        let claims = propose::<4>(&steps).unwrap();
        let mut budget = VerifyFuel::new(7);
        assert_eq!(
            Endpoints::<4>::verify(&steps, &claims, &mut budget).unwrap_err(),
            ProofError::Exhausted
        );
        assert_eq!(budget.remaining(), 7);
        let mut budget = VerifyFuel::new(8);
        let checked = Endpoints::<4>::verify(&steps, &claims, &mut budget).unwrap();
        assert_eq!(budget.remaining(), 0);
        assert_eq!(checked.program(), steps);
        assert_eq!((checked.max_fuel(), checked.depth()), (8, 2));

        let input = [u16::MAX, 43, 0, 43];
        let mut short = Fuel::new(7);
        assert!(matches!(
            checked.run(&input, &mut short),
            Err(RunError::Fuel(_))
        ));
        assert_eq!(short.remaining(), 7);
        let mut fuel = Fuel::new(16);
        let mut small = Arena::try_new(3).unwrap();
        assert_eq!(
            checked.run_in(&input, &mut small, &mut fuel),
            Err(RunError::AllocationFailed)
        );
        assert_eq!(fuel.remaining(), 16);
        let mut arena = Arena::try_new(4).unwrap();
        assert_eq!(
            checked.run_in(&input, &mut arena, &mut fuel),
            Ok((0, u16::MAX))
        );
        assert_eq!(checked.run(&[23; 4], &mut fuel), Ok((23, 23)));
        assert_eq!(fuel.remaining(), 0);
    }
}
