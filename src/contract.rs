//! Single-parent contract derivation. A spec describes what a client wants.
//! Only a checked derivation constructs an executable child.

mod projection;

pub use projection::{Observation, Projection, Scalar, Value};

use std::sync::Arc;

use crate::Fuel;
use crate::farm::BoardId;
use crate::proof::{MAX_WIDTH, RunError, spread::Checked};
use crate::spread::{THRESHOLD, sealed::Mode};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CostMode {
    Oblivious,
    Adaptive,
}

impl CostMode {
    pub(crate) fn admits(self, child: Self) -> bool {
        self == Self::Adaptive || child == Self::Oblivious
    }
}

/// NoEffect removes the permission altogether. A permitted post spends
/// the same batch quota regardless of the answer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Effects {
    NoEffect,
    ObliviousPost { board: BoardId, quota: usize },
    ConditionalPost { board: BoardId, quota: usize },
}

impl Effects {
    fn admits(&self, child: &Self, obs: Observation) -> bool {
        match (self, child) {
            (_, Self::NoEffect) => true,
            (
                Self::ObliviousPost { board, quota },
                Self::ObliviousPost {
                    board: target,
                    quota: requested,
                },
            ) => {
                board == target
                    && *requested == 1
                    && requested <= quota
                    && matches!(
                        obs,
                        Observation::Extrema | Observation::SpreadFlag(THRESHOLD)
                    )
            }
            _ => false,
        }
    }
}

/// A description confers no right to access a batch or its noticeboard.
/// The work ceiling includes all per-input setup charges.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContractSpec {
    pub obs: Observation,
    pub cost_mode: CostMode,
    pub effects: Effects,
    pub work_limit: usize,
}

#[derive(Debug, PartialEq, Eq)]
pub enum DeriveError {
    Width,
    Projection,
    CostMode,
    WorkLimit,
    Effect,
    TooManyProjections,
    NoImprovement,
    WrongOwner,
    Execution(RunError),
}

impl From<RunError> for DeriveError {
    fn from(error: RunError) -> Self {
        Self::Execution(error)
    }
}

/// Check the requested observation against a *specific* parent. In
/// particular, two Boolean observations can answer different questions.
pub fn derive(
    parent: &ContractSpec,
    projection: Projection,
    child: &ContractSpec,
) -> Result<(), DeriveError> {
    if projection.output(parent.obs) != Some(child.obs) {
        return Err(DeriveError::Projection);
    }
    if !parent.cost_mode.admits(child.cost_mode) {
        return Err(DeriveError::CostMode);
    }
    if child.work_limit > parent.work_limit {
        return Err(DeriveError::WorkLimit);
    }
    if !parent.effects.admits(&child.effects, child.obs) {
        return Err(DeriveError::Effect);
    }
    Ok(())
}

// A sealed adapter erases the const threshold only after matching it to
// the exact requested observation. There is no API to insert a callback.
trait Executor<const N: usize>: Send + Sync {
    fn run(&self, input: &[u16; N], fuel: &mut Fuel) -> Result<Value, RunError>;
    fn max_fuel(&self) -> usize;
    fn mode(&self) -> CostMode;
}

pub(crate) fn extrema_fuel(width: usize) -> usize {
    // One visit per wire and two comparisons per additional wire.
    width + 2 * width.saturating_sub(1)
}

#[inline]
pub(crate) fn run_extrema(input: &[u16], fuel: &mut Fuel) -> Result<(u16, u16), RunError> {
    fuel.reserve(extrema_fuel(input.len()))?;
    let (&first, rest) = input.split_first().ok_or(RunError::InvalidProgram)?;
    let (lo, hi) = rest
        .iter()
        .fold((first, first), |(lo, hi), &x| (lo.min(x), hi.max(x)));
    Ok((lo, hi))
}

struct Extrema;

impl<const N: usize> Executor<N> for Extrema {
    fn run(&self, input: &[u16; N], fuel: &mut Fuel) -> Result<Value, RunError> {
        run_extrema(input, fuel).map(|(lo, hi)| Value::Extrema(lo, hi))
    }

    fn max_fuel(&self) -> usize {
        extrema_fuel(N)
    }

    fn mode(&self) -> CostMode {
        CostMode::Oblivious
    }
}

impl<const N: usize, const K: u16, M: Mode> Executor<N> for Checked<N, K, M> {
    fn run(&self, input: &[u16; N], fuel: &mut Fuel) -> Result<Value, RunError> {
        Checked::run(self, input, fuel).map(Value::Flag)
    }

    fn max_fuel(&self) -> usize {
        Checked::max_fuel(self)
    }

    fn mode(&self) -> CostMode {
        if M::FIXED {
            CostMode::Oblivious
        } else {
            CostMode::Adaptive
        }
    }
}

/// Projections are bounded host observations, like the final endpoint test
/// in a spread network. No loops or recursive guest expressions are accepted.
pub const MAX_PROJECTIONS: usize = 8;

pub struct Contract<const N: usize> {
    spec: ContractSpec,
    executor: Arc<dyn Executor<N>>,
    path: [Option<(Observation, Projection)>; MAX_PROJECTIONS],
}

impl<const N: usize> Contract<N> {
    /// Root for raw public values. An owner must explicitly authorize a
    /// private root through the matching WeighIn and OwnerKey.
    pub fn public_extrema(mode: CostMode, work_limit: usize) -> Result<Self, DeriveError> {
        Self::root(mode, Effects::NoEffect, work_limit)
    }

    pub(crate) fn for_batch(effects: Effects, work_limit: usize) -> Result<Self, DeriveError> {
        Self::root(CostMode::Oblivious, effects, work_limit)
    }

    fn root(cost_mode: CostMode, effects: Effects, work_limit: usize) -> Result<Self, DeriveError> {
        if !(1..=MAX_WIDTH).contains(&N) {
            return Err(DeriveError::Width);
        }
        let executor: Arc<dyn Executor<N>> = Arc::new(Extrema);
        if executor.max_fuel() > work_limit {
            return Err(DeriveError::WorkLimit);
        }
        Ok(Self {
            spec: ContractSpec {
                obs: Observation::Extrema,
                cost_mode,
                effects,
                work_limit,
            },
            executor,
            path: [None; MAX_PROJECTIONS],
        })
    }

    pub fn spec(&self) -> &ContractSpec {
        &self.spec
    }

    pub fn max_fuel(&self) -> usize {
        self.executor.max_fuel()
    }

    /// Inherit the actual parent implementation. A child needing a stricter
    /// trace or a tighter budget must already have a suitable baseline.
    pub fn derive(
        &self,
        projection: Projection,
        requested: ContractSpec,
    ) -> Result<Self, DeriveError> {
        derive(&self.spec, projection, &requested)?;
        Self::check_execution(&*self.executor, &requested)?;
        let mut path = self.path;
        if projection != Projection::Identity {
            let slot = path
                .iter_mut()
                .find(|slot| slot.is_none())
                .ok_or(DeriveError::TooManyProjections)?;
            *slot = Some((self.spec.obs, projection));
        }
        Ok(Self {
            spec: requested,
            executor: Arc::clone(&self.executor),
            path,
        })
    }

    fn check_execution(executor: &dyn Executor<N>, spec: &ContractSpec) -> Result<(), DeriveError> {
        if !spec.cost_mode.admits(executor.mode()) {
            return Err(DeriveError::CostMode);
        }
        if executor.max_fuel() > spec.work_limit {
            return Err(DeriveError::WorkLimit);
        }
        Ok(())
    }

    pub fn run(&self, input: &[u16; N], fuel: &mut Fuel) -> Result<Value, RunError> {
        let mut value = self.executor.run(input, fuel)?;
        for &(parent, projection) in self.path.iter().flatten() {
            value = projection
                .apply(parent, value)
                .ok_or(RunError::InvalidProgram)?;
        }
        Ok(value)
    }

    /// A checked direct implementation replaces the whole projection chain.
    /// The service keeps exactly the child spec and any batch binding.
    pub fn install<const K: u16, M: Mode + 'static>(
        &mut self,
        program: Checked<N, K, M>,
    ) -> Result<(), DeriveError> {
        if self.spec.obs != Observation::SpreadFlag(K) {
            return Err(DeriveError::Projection);
        }
        Self::check_execution(&program, &self.spec)?;
        if program.max_fuel() >= self.max_fuel() {
            return Err(DeriveError::NoImprovement);
        }
        self.executor = Arc::new(program);
        self.path = [None; MAX_PROJECTIONS];
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::proof::{
        VerifyFuel,
        spread::{Step::Compare, propose, verify},
    };
    use crate::spread::{Oblivious, representatives};

    #[test]
    fn parent_projection_and_fusion_agree_on_every_four_wire_gap_class() {
        let root = Contract::<4>::public_extrema(CostMode::Oblivious, 10).unwrap();
        let request = ContractSpec {
            obs: Observation::SpreadFlag(10),
            ..root.spec().clone()
        };
        let baseline = root
            .derive(Projection::Threshold(10), request.clone())
            .unwrap();
        let mut direct = root.derive(Projection::Threshold(10), request).unwrap();
        let steps = [Compare(0, 1), Compare(2, 3), Compare(0, 2), Compare(1, 3)];
        let claims = propose::<4>(&steps).unwrap();
        direct
            .install(verify::<4, 10, Oblivious>(&steps, &claims, &mut VerifyFuel::new(8)).unwrap())
            .unwrap();
        for input in representatives() {
            let expected = baseline.run(&input, &mut Fuel::new(10)).unwrap();
            let mut fuel = Fuel::new(8);
            assert_eq!(direct.run(&input, &mut fuel), Ok(expected));
            assert_eq!(fuel.remaining(), 0);
        }
    }
}
