//! A bounded early-exit language for the proposition "spread is at least 10 kg".
//! The verifier checks both the returned bit and the number of executed steps.

use std::{convert::Infallible, hint::black_box, marker::PhantomData, str::FromStr};

use crate::{
    Fuel, OutOfFuel, Values,
    orders::weak_orders,
    plan::{Gate, parse_gate},
};

pub(crate) const THRESHOLD: u16 = 10;

pub(crate) fn at_least_ten(a: u16, b: u16) -> bool {
    a.abs_diff(b) >= THRESHOLD
}

#[derive(Clone, Copy, Debug)]
enum Step {
    Compare(Gate),
    ReturnIfSpread(Gate),
}

/// `ij` orders the two current wires. `?ij` returns true immediately if
/// their gap reaches 10 kg. Falling through tests the final outer wires.
#[derive(Clone, Debug)]
pub struct Program(Vec<Step>);

impl FromStr for Program {
    type Err = &'static str;

    fn from_str(source: &str) -> Result<Self, Self::Err> {
        if source.len() > 64 {
            return Err("a spread program can contain at most 64 bytes");
        }
        let mut steps = Vec::new();
        for token in source.split_ascii_whitespace() {
            if steps.len() == 8 {
                return Err("a spread program can contain at most eight steps");
            }
            steps.push(if let Some(pair) = token.strip_prefix('?') {
                Step::ReturnIfSpread(parse_gate(pair)?)
            } else {
                Step::Compare(parse_gate(token)?)
            });
        }
        Ok(Self(steps))
    }
}

impl Program {
    // The checker counts every visited step. Public execution instead charges
    // the caller before each step, so it can also stop on insufficient fuel.
    fn execute<E>(
        &self,
        mut wires: Values,
        mut charge: impl FnMut() -> Result<(), E>,
    ) -> Result<bool, E> {
        for &step in &self.0 {
            charge()?;
            match step {
                Step::Compare(gate) => {
                    let [a, b] = gate.pair(wires.each_mut());
                    if *a > *b {
                        std::mem::swap(a, b);
                    }
                }
                Step::ReturnIfSpread(gate) => {
                    let [a, b] = gate.pair(wires);
                    if at_least_ten(a, b) {
                        return Ok(true);
                    }
                }
            }
        }
        // As with Extrema4, the host's final predicate costs no guest fuel.
        Ok(at_least_ten(wires[0], wires[3]))
    }

    // The public program fixes every step and wire access. A successful probe
    // makes the answer true whatever later comparisons do, so we can keep going.
    fn execute_fixed(&self, mut wires: Values) -> bool {
        let mut found = false;
        for &step in &self.0 {
            match step {
                Step::Compare(gate) => {
                    let [a, b] = gate.pair(wires.each_mut());
                    (*a, *b) = ((*a).min(*b), (*a).max(*b));
                }
                Step::ReturnIfSpread(gate) => {
                    let [a, b] = gate.pair(wires);
                    found |= black_box(at_least_ten(a, b));
                }
            }
        }
        let result = found | black_box(at_least_ten(wires[0], wires[3]));
        crate::memory::clear(&mut wires);
        result
    }
}

pub(crate) mod sealed {
    pub trait Mode: Send + Sync {
        const FIXED: bool;
    }
}

/// May spend a different number of units on each public input.
#[derive(Debug)]
pub struct Adaptive;
impl sealed::Mode for Adaptive {
    const FIXED: bool = false;
}

/// Every input takes the same number of guest steps. The fixed schedule is
/// a source-level property and makes no guarantee about machine timing.
#[derive(Debug)]
pub struct Oblivious;
impl sealed::Mode for Oblivious {
    const FIXED: bool = true;
}

/// A host declaration that both readings and frequencies are public.
/// Sealed batches cannot feed the optimiser. The host remains responsible
/// for the provenance of any raw values it supplies.
///
/// ```compile_fail,E0308
/// use newlang::{farm::{Disclosure, WeighIn}, spread::PublicWorkload};
/// let batch = WeighIn::new([55; 4], Disclosure::Private);
/// let _ = PublicWorkload::new(&[(batch, 1)]);
/// ```
#[derive(Clone, Copy)]
pub struct PublicWorkload<'a>(&'a [(Values, usize)]);

impl<'a> PublicWorkload<'a> {
    pub fn new(frequencies: &'a [(Values, usize)]) -> Self {
        Self(frequencies)
    }

    pub fn frequencies(self) -> &'a [(Values, usize)] {
        self.0
    }
}

/// A synthetic execution, never taken from a private batch.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Trace {
    pub input: Values,
    pub work: usize,
    pub result: bool,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Violation {
    WrongFlag(Trace),
    VariableWork { shortest: Trace, longest: Trace },
}

#[derive(Debug)]
pub struct Checked<M> {
    program: Program,
    min: usize,
    max: usize,
    mode: PhantomData<M>,
}

impl<M> Checked<M> {
    pub fn min_work(&self) -> usize {
        self.min
    }

    pub fn max_work(&self) -> usize {
        self.max
    }
}

impl Checked<Adaptive> {
    /// Public inputs only. A refusal retains the cost of the prefix executed.
    pub fn run(&self, public: Values, fuel: &mut Fuel) -> Result<bool, OutOfFuel> {
        self.program.execute(public, || fuel.reserve(1))
    }
}

impl Checked<Oblivious> {
    /// Admit or refuse the whole run independently of all four weights.
    pub fn run(&self, input: Values, fuel: &mut Fuel) -> Result<bool, OutOfFuel> {
        // Equal inputs reach the end, so the maximum is the full program length.
        fuel.reserve(self.max)?;
        Ok(self.program.execute_fixed(input))
    }
}

// Translate the minimum to 0. Clip each positive adjacent gap to 10.
// All order comparisons and every pairwise threshold decision are preserved.
pub(crate) fn representatives() -> impl Iterator<Item = Values> {
    weak_orders().flat_map(|ranks| {
        let gaps = ranks.into_iter().fold(0, u16::max);
        (0..THRESHOLD.pow(u32::from(gaps))).map(move |code| {
            // A reading of rank r is the sum of the first r gaps.
            ranks.map(|rank| {
                let mut digits = code;
                let mut value = 0;
                for _ in 0..rank {
                    value += 1 + digits % THRESHOLD;
                    digits /= THRESHOLD;
                }
                value
            })
        })
    })
}

/// Check the flag on all representative inputs. The additional two-run law
/// for private data is equivalent to equality of minimum and maximum work.
pub fn verify<M: sealed::Mode>(program: &Program) -> Result<Checked<M>, Violation> {
    // All-equal inputs miss every probe, so the full length is attainable.
    let longest = Trace {
        input: [0; 4],
        result: false,
        work: program.0.len(),
    };
    let mut shortest = longest;
    for input in representatives() {
        let mut work = 0;
        let Ok(result) = program.execute(input, || {
            work += 1;
            Ok::<(), Infallible>(())
        });
        let trace = Trace {
            input,
            result,
            work,
        };
        let lo = input.into_iter().fold(u16::MAX, u16::min);
        let hi = input.into_iter().fold(0, u16::max);
        if result != (hi - lo >= THRESHOLD) {
            return Err(Violation::WrongFlag(trace));
        }
        if M::FIXED {
            let fixed = program.execute_fixed(input);
            if fixed != result {
                return Err(Violation::WrongFlag(Trace {
                    input,
                    result: fixed,
                    work: program.0.len(),
                }));
            }
        }
        if work < shortest.work {
            shortest = trace;
        }
    }
    if M::FIXED && shortest.work != longest.work {
        return Err(Violation::VariableWork { shortest, longest });
    }
    Ok(Checked {
        program: program.clone(),
        min: shortest.work,
        max: longest.work,
        mode: PhantomData,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fixed_schedule_preserves_every_probe_and_the_final_test() {
        // The probes cover pairs missed by the final 03 check. Although the
        // flag agrees, the original variable-work program stays inadmissible.
        let program: Program = "01 23 ?01 ?23 ?12".parse().unwrap();
        for input in representatives() {
            let mut fuel = Fuel::new(5);
            let reference = program.execute(input, || fuel.reserve(1)).unwrap();
            assert_eq!(program.execute_fixed(input), reference, "{input:?}");
        }
        assert!(matches!(
            verify::<Oblivious>(&program),
            Err(Violation::VariableWork { .. })
        ));
    }

    #[test]
    fn gap_classes_are_distinct_and_cover_all_orderings() {
        let cases: std::collections::BTreeSet<_> = representatives().collect();
        assert_eq!(cases.len(), 1 + 14 * 10 + 36 * 100 + 24 * 1000);
        assert!(cases.contains(&[0, 9, 10, 20]));
        assert!(cases.contains(&[30, 20, 10, 0]));
    }
}
