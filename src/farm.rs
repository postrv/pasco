//! A trusted host for a private weigh-in. The guest language has no I/O.

use std::fmt;
use std::sync::{
    Arc,
    atomic::{AtomicBool, Ordering},
};

use crate::contract::{
    Contract, ContractSpec, DeriveError, Effects, Observation, Projection, Value,
};
use crate::evolution::ProofService;
use crate::memory::Arena;
use crate::proof::{
    MAX_WIDTH, ProofError, RunError, SelectionContract, reserved, spread::Checked as Certified,
};
use crate::spread::{Checked, Oblivious, THRESHOLD, at_least_ten, sealed::Mode};
use crate::tags::Flock;
use crate::{Extrema4, Fuel, OutOfFuel, Verified};

/// An opaque destination issued by a particular noticeboard.
#[derive(Clone)]
pub struct BoardId(Arc<()>);

impl PartialEq for BoardId {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for BoardId {}

impl fmt::Debug for BoardId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("BoardId(<opaque>)")
    }
}

#[derive(Clone)]
pub enum Disclosure {
    Private,
    /// May release one flag to this board, across all evaluations of this batch.
    ReviewFlag(BoardId),
}

struct Batch {
    disclosure: Disclosure,
    released: AtomicBool,
}

impl Batch {
    fn new(disclosure: Disclosure) -> Arc<Self> {
        Arc::new(Self {
            disclosure,
            released: AtomicBool::new(false),
        })
    }
}

/// The owner attaches a disclosure rule when supplying the readings.
pub struct WeighIn<const N: usize = 4> {
    kg: Box<[u16; N]>,
    batch: Arc<Batch>,
}

impl<const N: usize> Drop for WeighIn<N> {
    fn drop(&mut self) {
        crate::memory::clear(self.kg.as_mut_slice());
    }
}

/// The verified range. Only the batch owner can inspect its endpoints.
pub struct Finding {
    range: (u16, u16),
    batch: Arc<Batch>,
}

/// A certified threshold result carrying the original disclosure rule.
pub struct Review {
    flag: bool,
    batch: Arc<Batch>,
}

/// Read access to one batch. Allocation identity distinguishes even identical inputs.
pub struct OwnerKey(Arc<Batch>);

impl OwnerKey {
    pub fn read(&self, finding: &Finding) -> Option<(u16, u16)> {
        Arc::ptr_eq(&self.0, &finding.batch).then_some(finding.range)
    }

    pub fn read_review(&self, review: &Review) -> Option<bool> {
        Arc::ptr_eq(&self.0, &review.batch).then_some(review.flag)
    }

    pub fn read_selection<T: Copy>(&self, selected: &Selected<T>) -> Option<T> {
        Arc::ptr_eq(&self.0, &selected.batch).then_some(selected.value)
    }
}

/// A normalized flock sealed for owner-only selection.
pub struct PrivateFlock<const N: usize = 4> {
    flock: Flock<N>,
    batch: Arc<Batch>,
}

/// Only the corresponding owner key may reveal this result.
///
/// ```compile_fail,E0308
/// use newlang::{farm::{Noticeboard, Selected}, tags::Tag};
/// fn publish(board: &mut Noticeboard, winner: &Selected<Tag>) {
///     let _ = board.permit().post_review(winner);
/// }
/// ```
pub struct Selected<T> {
    value: T,
    batch: Arc<Batch>,
}

impl<const N: usize> PrivateFlock<N> {
    pub fn owned(flock: Flock<N>) -> (Self, OwnerKey) {
        let batch = Batch::new(Disclosure::Private);
        let key = OwnerKey(Arc::clone(&batch));
        (Self { flock, batch }, key)
    }

    pub fn select<C: SelectionContract>(
        &self,
        service: &ProofService<C, N>,
        fuel: &mut Fuel,
    ) -> Result<Selected<C::Output>, RunError> {
        Ok(Selected {
            value: service.run(&self.flock, fuel)?,
            batch: Arc::clone(&self.batch),
        })
    }

    pub fn select_in<C: SelectionContract>(
        &self,
        service: &ProofService<C, N>,
        arena: &mut Arena,
        fuel: &mut Fuel,
    ) -> Result<Selected<C::Output>, RunError> {
        Ok(Selected {
            value: service.run_in(&self.flock, arena, fuel)?,
            batch: Arc::clone(&self.batch),
        })
    }
}

/// An owner-authorized contract bound to one sealed set of readings.
/// Derivations retain the same batch and its shared release quota.
pub struct PrivateContract<'a, const N: usize> {
    input: &'a WeighIn<N>,
    contract: Contract<N>,
}

impl<const N: usize> PrivateContract<'_, N> {
    pub fn spec(&self) -> &ContractSpec {
        self.contract.spec()
    }

    pub fn derive(
        &self,
        projection: Projection,
        requested: ContractSpec,
    ) -> Result<Self, DeriveError> {
        Ok(Self {
            input: self.input,
            contract: self.contract.derive(projection, requested)?,
        })
    }

    pub fn max_fuel(&self) -> usize {
        self.contract.max_fuel()
    }

    pub fn install<const K: u16, M: Mode + 'static>(
        &mut self,
        program: Certified<N, K, M>,
    ) -> Result<(), DeriveError> {
        self.contract.install(program)
    }

    /// Only this batch's owner can open the returned value.
    pub fn run(&self, fuel: &mut Fuel) -> Result<Selected<Value>, RunError> {
        Ok(Selected {
            value: self.contract.run(&self.input.kg, fuel)?,
            batch: Arc::clone(&self.input.batch),
        })
    }

    /// Only the farm's original ten-kilogram flag may reach a board permit.
    /// Check both the derived policy and the owner's original grant first.
    pub fn review(&self, fuel: &mut Fuel) -> Result<Review, DeriveError> {
        let spec = self.spec();
        if !matches!(spec.obs, Observation::SpreadFlag(THRESHOLD)) {
            return Err(DeriveError::Projection);
        }
        if !matches!(
            (&spec.effects, &self.input.batch.disclosure),
            (Effects::ObliviousPost { board, quota: 1 }, Disclosure::ReviewFlag(target))
                if board == target
        ) {
            return Err(DeriveError::Effect);
        }
        let Selected { value, batch } = self.run(fuel)?;
        let Value::Flag(flag) = value else {
            return Err(DeriveError::Projection);
        };
        Ok(Review { flag, batch })
    }
}

impl<const N: usize> WeighIn<N> {
    pub fn try_new(kg: &[u16; N], disclosure: Disclosure) -> Result<Self, ProofError> {
        if !(1..=MAX_WIDTH).contains(&N) {
            return Err(ProofError::InvalidWidth);
        }
        let mut copy = reserved(N)?;
        copy.extend_from_slice(kg);
        let kg = copy
            .into_boxed_slice()
            .try_into()
            .map_err(|_| ProofError::InvalidWidth)?;
        Ok(Self {
            kg,
            batch: Batch::new(disclosure),
        })
    }

    pub fn try_owned(
        kg: &[u16; N],
        disclosure: Disclosure,
    ) -> Result<(Self, OwnerKey), ProofError> {
        Ok(Self::try_new(kg, disclosure)?.with_key())
    }

    fn with_key(self) -> (Self, OwnerKey) {
        let key = OwnerKey(Arc::clone(&self.batch));
        (self, key)
    }

    /// Bind the root effects to this owner's actual disclosure grant.
    pub fn extrema_contract(
        &self,
        owner: &OwnerKey,
        work_limit: usize,
    ) -> Result<PrivateContract<'_, N>, DeriveError> {
        if !Arc::ptr_eq(&self.batch, &owner.0) {
            return Err(DeriveError::WrongOwner);
        }
        let effects = match &self.batch.disclosure {
            Disclosure::Private => Effects::NoEffect,
            Disclosure::ReviewFlag(board) => Effects::ObliviousPost {
                board: board.clone(),
                quota: 1,
            },
        };
        Ok(PrivateContract {
            input: self,
            contract: Contract::for_batch(effects, work_limit)?,
        })
    }

    /// The farm fixes both the disclosure predicate and the cost policy.
    ///
    /// ```compile_fail,E0308
    /// use newlang::{Fuel, farm::WeighIn, proof::spread::Checked, spread::Adaptive};
    /// fn adaptive(batch: &WeighIn<16>, program: &Checked<16, 10, Adaptive>, fuel: &mut Fuel) {
    ///     let _ = batch.review_certified(program, fuel);
    /// }
    /// ```
    ///
    /// ```compile_fail,E0308
    /// use newlang::{Fuel, farm::WeighIn, proof::spread::Checked, spread::Oblivious};
    /// fn change_flag(batch: &WeighIn<16>, program: &Checked<16, 100, Oblivious>, fuel: &mut Fuel) {
    ///     let _ = batch.review_certified(program, fuel);
    /// }
    /// ```
    pub fn review_certified(
        &self,
        program: &Certified<N, THRESHOLD, Oblivious>,
        fuel: &mut Fuel,
    ) -> Result<Review, RunError> {
        Ok(Review {
            flag: program.run(&self.kg, fuel)?,
            batch: Arc::clone(&self.batch),
        })
    }

    pub fn review_certified_in(
        &self,
        program: &Certified<N, THRESHOLD, Oblivious>,
        arena: &mut Arena,
        fuel: &mut Fuel,
    ) -> Result<Review, RunError> {
        Ok(Review {
            flag: program.run_in(&self.kg, arena, fuel)?,
            batch: Arc::clone(&self.batch),
        })
    }
}

impl WeighIn<4> {
    pub fn new(kg: [u16; 4], disclosure: Disclosure) -> Self {
        Self {
            kg: Box::new(kg),
            batch: Batch::new(disclosure),
        }
    }

    pub fn owned(kg: [u16; 4], disclosure: Disclosure) -> (Self, OwnerKey) {
        Self::new(kg, disclosure).with_key()
    }

    pub fn assess(
        &self,
        program: &Verified<Extrema4>,
        fuel: &mut Fuel,
    ) -> Result<Finding, OutOfFuel> {
        Ok(Finding {
            range: program.run(*self.kg, fuel)?,
            batch: Arc::clone(&self.batch),
        })
    }

    /// Even a releasable flag must keep private readings out of the fuel trace.
    ///
    /// ```compile_fail,E0308
    /// use newlang::{Fuel, farm::WeighIn, spread::{Adaptive, Checked}};
    /// fn adaptive(input: &WeighIn, program: &Checked<Adaptive>, fuel: &mut Fuel) {
    ///     let _ = input.review(program, fuel);
    /// }
    /// ```
    pub fn review(
        &self,
        program: &Checked<Oblivious>,
        fuel: &mut Fuel,
    ) -> Result<Review, OutOfFuel> {
        Ok(Review {
            flag: program.run(*self.kg, fuel)?,
            batch: Arc::clone(&self.batch),
        })
    }
}

/// One in-memory slot. Issuing a permit requires exclusive access to this board.
pub struct Noticeboard {
    identity: BoardId,
    posted: Option<bool>,
}

impl Default for Noticeboard {
    fn default() -> Self {
        Self {
            identity: BoardId(Arc::new(())),
            posted: None,
        }
    }
}

impl Noticeboard {
    pub fn id(&self) -> BoardId {
        self.identity.clone()
    }

    /// Let an owner name this destination when creating a batch.
    pub fn disclosure(&self) -> Disclosure {
        Disclosure::ReviewFlag(self.id())
    }

    pub fn permit(&mut self) -> Permit<'_> {
        Permit(self)
    }

    pub fn posted(&self) -> Option<bool> {
        self.posted
    }
}

/// Authority to attempt one post to a specific destination.
///
/// ```compile_fail
/// use newlang::farm::{Finding, Noticeboard};
/// fn reuse(board: &mut Noticeboard, finding: &Finding) {
///     let permit = board.permit();
///     let _ = permit.post(finding);
///     let _ = permit.post(finding); // moved on the first attempt
/// }
/// ```
pub struct Permit<'a>(&'a mut Noticeboard);

#[derive(Debug, PartialEq, Eq)]
pub enum Denied {
    Private,
    WrongBoard,
    AlreadyReleased,
    AlreadyPosted,
}

impl Permit<'_> {
    pub fn post(self, finding: &Finding) -> Result<(), Denied> {
        // Extrema4 guarantees lo <= hi.
        let (lo, hi) = finding.range;
        self.commit(&finding.batch, at_least_ten(lo, hi))
    }

    pub fn post_review(self, review: &Review) -> Result<(), Denied> {
        self.commit(&review.batch, review.flag)
    }

    /// The only public release point. Both true and false take one slot.
    fn commit(self, batch: &Batch, flag: bool) -> Result<(), Denied> {
        let Disclosure::ReviewFlag(destination) = &batch.disclosure else {
            return Err(Denied::Private);
        };
        let board = self.0;
        if &board.identity != destination {
            return Err(Denied::WrongBoard);
        }
        // A full board must not consume a new batch's release.
        if board.posted.is_some() {
            return Err(if batch.released.load(Ordering::Acquire) {
                Denied::AlreadyReleased
            } else {
                Denied::AlreadyPosted
            });
        }
        batch
            .released
            .compare_exchange(false, true, Ordering::AcqRel, Ordering::Acquire)
            .map_err(|_| Denied::AlreadyReleased)?;
        board.posted = Some(flag);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn board_ids_preserve_identity_without_printing_it() {
        let board = Noticeboard::default();
        let id = board.id();
        assert_eq!(id, board.id());
        let other = Noticeboard::default().id();
        assert_ne!(id, other);
        assert_eq!(format!("{id:?}"), format!("{other:?}"));
    }
}
