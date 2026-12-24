//! Four tagged sheep. Verification here uses weak orders, never the binary
//! reduction for untagged networks. See DESIGN.md for the coverage argument.

use std::{marker::PhantomData, str::FromStr};

use crate::{Fuel, OutOfFuel, Plan, Values, plan::parse_gate};

/// A tag cannot accidentally stand in for a weight in a caller's code.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Tag(pub u16);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Sheep {
    pub tag: Tag,
    pub kg: u16,
}

/// The host normalizes public identities before the guest sees any wires.
pub struct Flock([Sheep; 4]);

impl TryFrom<[Sheep; 4]> for Flock {
    type Error = &'static str;

    fn try_from(mut sheep: [Sheep; 4]) -> Result<Self, Self::Error> {
        sheep.sort_unstable_by_key(|s| s.tag);
        if sheep.windows(2).any(|pair| pair[0].tag == pair[1].tag) {
            return Err("each sheep must have a unique ear tag");
        }
        Ok(Self(sheep))
    }
}

/// A network or `ij ? network : network`. The test compares original weights.
/// Both networks compute a proposed winner on wire zero.
#[derive(Clone, Debug)]
pub struct Selector {
    first: Plan,
    choice: Option<Choice>,
}

#[derive(Clone, Debug)]
struct Choice {
    pair: (usize, usize),
    second: Plan,
}

impl FromStr for Selector {
    type Err = &'static str;

    fn from_str(source: &str) -> Result<Self, Self::Err> {
        if source.len() > 140 {
            return Err("a selector can contain at most 140 bytes");
        }
        let Some((guard, arms)) = source.split_once('?') else {
            return Ok(Self {
                first: source.parse()?,
                choice: None,
            });
        };
        let (first, second) = arms.split_once(':').ok_or("expected a second network")?;
        Ok(Self {
            first: first.trim().parse()?,
            choice: Some(Choice {
                pair: parse_gate(guard.trim())?,
                second: second.trim().parse()?,
            }),
        })
    }
}

impl Selector {
    pub fn cost(&self) -> usize {
        self.first.cost() + self.choice.as_ref().map_or(0, |c| 1 + c.second.cost())
    }

    /// The guard and both arms can run in parallel, followed by one selection.
    pub fn depth(&self) -> usize {
        let first = self.first.depth();
        match &self.choice {
            None => first,
            Some(choice) => 1 + first.max(choice.second.depth()).max(1),
        }
    }

    fn winner(&self, flock: &Flock) -> Sheep {
        let select = |plan: &Plan| plan.evaluate_by(flock.0, |s| s.kg)[0];
        let first = select(&self.first);
        let Some(choice) = &self.choice else {
            return first;
        };
        let second = select(&choice.second);
        let (i, j) = choice.pair;
        if flock.0[i].kg < flock.0[j].kg {
            first
        } else {
            second
        }
    }

    // Rank witnesses use tag i on wire i. The guest cannot inspect tag values.
    fn witness(&self, weights: Values) -> Witness {
        let flock = Flock(std::array::from_fn(|i| Sheep {
            tag: Tag(i as u16),
            kg: weights[i],
        }));
        Witness {
            weights,
            winner: self.winner(&flock).tag.0 as usize,
        }
    }
}

/// A synthetic counterexample uses tag ranks 0..3 and weight ranks starting
/// at zero. No actual farm data enters verification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Witness {
    pub weights: Values,
    pub winner: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Violation {
    NotMinimum(Witness),
    NotLowestTag(Witness),
    DifferentWinners { first: Witness, second: Witness },
}

fn same_winner(first: Witness, second: Witness) -> Result<(), Violation> {
    if first.winner == second.winner {
        Ok(())
    } else {
        Err(Violation::DifferentWinners { first, second })
    }
}

mod sealed {
    pub enum Comparison {
        Unique,
        MinimumSets,
        WeakOrders,
    }

    pub trait Sealed {
        const COMPARISON: Comparison;
    }
}

use sealed::Comparison;

/// The common law checks that the selected record has minimum weight.
/// A contract may impose additional constraints on one run or a pair.
pub trait Contract: sealed::Sealed {
    type Output;
    fn observe(sheep: Sheep) -> Self::Output;

    fn check(_first: Witness, _current: Witness) -> Result<(), Violation> {
        Ok(())
    }
}

/// Only the lightest weight is observable.
#[derive(Debug)]
pub struct MinWeight;
impl sealed::Sealed for MinWeight {
    const COMPARISON: Comparison = Comparison::Unique;
}
impl Contract for MinWeight {
    type Output = u16;

    fn observe(sheep: Sheep) -> u16 {
        sheep.kg
    }
}

/// Any lightest tag is allowed. This alone gives no relational guarantee.
#[derive(Debug)]
pub struct MinSheepAny;
impl sealed::Sealed for MinSheepAny {
    const COMPARISON: Comparison = Comparison::WeakOrders;
}
impl Contract for MinSheepAny {
    type Output = Tag;

    fn observe(sheep: Sheep) -> Tag {
        sheep.tag
    }
}

/// For fixed tags, the set of minima determines the winner.
#[derive(Debug)]
pub struct MinSheepIndependent;
impl sealed::Sealed for MinSheepIndependent {
    const COMPARISON: Comparison = Comparison::MinimumSets;
}
impl Contract for MinSheepIndependent {
    type Output = Tag;

    fn observe(sheep: Sheep) -> Tag {
        sheep.tag
    }

    fn check(first: Witness, current: Witness) -> Result<(), Violation> {
        same_winner(first, current)
    }
}

/// All implementations must pick the lowest tag among the minima.
#[derive(Debug)]
pub struct MinSheepCanonical;
impl sealed::Sealed for MinSheepCanonical {
    const COMPARISON: Comparison = Comparison::Unique;
}
impl Contract for MinSheepCanonical {
    type Output = Tag;

    fn observe(sheep: Sheep) -> Tag {
        sheep.tag
    }

    fn check(_: Witness, current: Witness) -> Result<(), Violation> {
        if current.weights.iter().position(|&w| w == 0) != Some(current.winner) {
            return Err(Violation::NotLowestTag(current));
        }
        Ok(())
    }
}

/// Evidence comes from the checker or a proven implication between contracts.
#[derive(Debug)]
pub struct Checked<C: Contract> {
    selector: Selector,
    contract: PhantomData<C>,
}

impl<C: Contract> Checked<C> {
    pub fn run(&self, flock: &Flock, fuel: &mut Fuel) -> Result<C::Output, OutOfFuel> {
        fuel.reserve(self.selector.cost())?;
        Ok(C::observe(self.selector.winner(flock)))
    }

    pub fn selector(&self) -> &Selector {
        &self.selector
    }

    /// Compare successful outputs. Admission and fuel use are separate concerns.
    /// A unique output follows from the contract alone. Independent selectors
    /// need one case per minimum set, while arbitrary ties need every weak order.
    pub fn check_replacement(&self, other: &Self) -> Result<(), Violation> {
        let compare = |weights| {
            same_winner(
                self.selector.witness(weights),
                other.selector.witness(weights),
            )
        };
        match C::COMPARISON {
            Comparison::Unique => Ok(()),
            Comparison::MinimumSets => (1..16)
                .map(|mask| std::array::from_fn(|i| u16::from(mask & (1 << i) == 0)))
                .try_for_each(compare),
            Comparison::WeakOrders => weak_orders().try_for_each(compare),
        }
    }
}

impl From<Checked<MinSheepCanonical>> for Checked<MinSheepIndependent> {
    fn from(checked: Checked<MinSheepCanonical>) -> Self {
        Self {
            selector: checked.selector,
            contract: PhantomData,
        }
    }
}

impl From<Checked<MinSheepIndependent>> for Checked<MinSheepAny> {
    fn from(checked: Checked<MinSheepIndependent>) -> Self {
        Self {
            selector: checked.selector,
            contract: PhantomData,
        }
    }
}

/// Keep the verified selector but observe the winning record's weight.
impl From<Checked<MinSheepAny>> for Checked<MinWeight> {
    fn from(checked: Checked<MinSheepAny>) -> Self {
        Self {
            selector: checked.selector,
            contract: PhantomData,
        }
    }
}

// Replace the smallest distinct weight by 0, the next by 1, and so on.
// Every comparison (including equality) is preserved by this relabeling.
fn weak_orders() -> impl Iterator<Item = Values> {
    (0..256u16)
        .map(|n| std::array::from_fn(|i| (n >> (2 * (3 - i))) & 3))
        .filter(|ranks: &Values| {
            let max = *ranks.iter().max().unwrap();
            (0..=max).all(|r| ranks.contains(&r))
        })
}

pub fn verify<C: Contract>(selector: &Selector) -> Result<Checked<C>, Violation> {
    // One representative per minimum set suffices by transitivity of equality.
    let mut groups = [None; 16];
    for weights in weak_orders() {
        let case = selector.witness(weights);
        if weights[case.winner] != 0 {
            return Err(Violation::NotMinimum(case));
        }
        let mask = weights
            .iter()
            .fold(0usize, |m, &w| 2 * m + usize::from(w == 0));
        let first = *groups[mask].get_or_insert(case);
        C::check(first, case)?;
    }
    Ok(Checked {
        selector: selector.clone(),
        contract: PhantomData,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_guard_can_make_all_binary_cases_pass_and_still_miss_the_minimum() {
        // If wire 0 is lighter than 3 on binary inputs it must weigh zero.
        // With three weight levels, wire 2 can be lighter still.
        let selector: Selector = "03 ? 01 : 01 02 03".parse().unwrap();
        for mask in 0..16u16 {
            let input = std::array::from_fn(|i| (mask >> i) & 1);
            let winner = selector.witness(input).winner;
            assert_eq!(input[winner], *input.iter().min().unwrap());
        }
        let Violation::NotMinimum(case) = verify::<MinWeight>(&selector).unwrap_err() else {
            panic!("expected a counterexample with at least three weight levels");
        };
        assert!(case.weights.contains(&2));
        assert_ne!(case.weights[case.winner], 0);
    }

    #[test]
    fn every_order_and_tie_has_exactly_one_representative() {
        let orders: std::collections::BTreeSet<_> = weak_orders().collect();
        assert_eq!(orders.len(), 75);
        for n in 0..256u16 {
            let weights: Values = std::array::from_fn(|i| (n >> (2 * i)) & 3);
            let mut levels = weights.to_vec();
            levels.sort();
            levels.dedup();
            let ranks = weights.map(|w| levels.binary_search(&w).unwrap() as u16);
            assert!(orders.contains(&ranks));
        }
    }
}
