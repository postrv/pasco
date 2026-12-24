use std::marker::PhantomData;

use crate::{Plan, Values};

// Only admit theories for which the binary-input reduction is sound.
mod sealed {
    pub trait Sealed {}
}

pub trait Theory: sealed::Sealed {
    type Output;
    fn holds(input: Values, output: Values) -> bool;
    fn observe(output: Values) -> Self::Output;
}

/// A nondecreasing permutation. Every gate already preserves multiplicities.
#[derive(Debug)]
pub struct Sort4;
impl sealed::Sealed for Sort4 {}

impl Theory for Sort4 {
    type Output = Values;

    fn holds(input: Values, output: Values) -> bool {
        output.is_sorted()
            && input.iter().all(|x| {
                input.iter().filter(|v| *v == x).count()
                    == output.iter().filter(|v| *v == x).count()
            })
    }

    fn observe(output: Values) -> Values {
        output
    }
}

/// The two endpoints. Clients cannot depend on any order of the middle wires.
#[derive(Debug)]
pub struct Extrema4;
impl sealed::Sealed for Extrema4 {}

impl Theory for Extrema4 {
    type Output = (u16, u16);

    fn holds(input: Values, output: Values) -> bool {
        let (lo, hi) = Self::observe(output);
        input.contains(&lo) && input.contains(&hi) && input.iter().all(|&x| lo <= x && x <= hi)
    }

    fn observe(output: Values) -> Self::Output {
        (output[0], output[3])
    }
}

#[derive(Debug, PartialEq, Eq)]
pub struct Counterexample {
    pub input: Values,
    pub output: Values,
}

/// Evidence is attached to the exact immutable plan that was checked.
/// There is no public constructor or unchecked deserializer.
#[derive(Debug)]
pub struct Verified<T: Theory> {
    plan: Plan,
    theory: PhantomData<T>,
}

/// A sorted permutation has the right endpoints. This trusted implication
/// lets a client request less information without rechecking the plan.
/// The converse is false.
///
/// ```compile_fail
/// use newlang::{Extrema4, Sort4, Verified};
/// fn strengthen(p: Verified<Extrema4>) -> Verified<Sort4> {
///     p.into()
/// }
/// ```
impl From<Verified<Sort4>> for Verified<Extrema4> {
    fn from(sorted: Verified<Sort4>) -> Self {
        Self {
            plan: sorted.plan,
            theory: PhantomData,
        }
    }
}

/// Thresholding commutes with every comparator. Any inversion or wrong
/// endpoint on u16 values therefore has a witness among these 16 inputs.
pub fn verify<T: Theory>(plan: &Plan) -> Result<Verified<T>, Counterexample> {
    for mask in 0..16u16 {
        let input = std::array::from_fn(|i| (mask >> (3 - i)) & 1);
        let output = plan.evaluate(input);
        if !T::holds(input, output) {
            return Err(Counterexample { input, output });
        }
    }
    Ok(Verified {
        plan: plan.clone(),
        theory: PhantomData,
    })
}

/// A host-owned balance. Variable-width proofs charge one unit per input
/// wire for scratch and one per guest step. Fixed four-wire plans use
/// inline arrays and charge only guest steps.
#[derive(Debug)]
pub struct Fuel(usize);

impl Fuel {
    pub fn new(units: usize) -> Self {
        Self(units)
    }

    pub fn remaining(&self) -> usize {
        self.0
    }

    pub(crate) fn reserve(&mut self, needed: usize) -> Result<(), OutOfFuel> {
        self.0 = self.0.checked_sub(needed).ok_or(OutOfFuel {
            needed,
            available: self.0,
        })?;
        Ok(())
    }
}

#[derive(Debug, PartialEq, Eq)]
pub struct OutOfFuel {
    pub needed: usize,
    pub available: usize,
}

impl<T: Theory> Verified<T> {
    pub fn plan(&self) -> &Plan {
        &self.plan
    }

    /// The whole cost is known before execution, regardless of the input.
    pub fn run(&self, input: Values, fuel: &mut Fuel) -> Result<T::Output, OutOfFuel> {
        fuel.reserve(self.plan.cost())?;
        Ok(T::observe(self.plan.evaluate(input)))
    }
}
