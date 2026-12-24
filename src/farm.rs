//! A trusted host for a private weigh-in. The guest language has no I/O.

use std::sync::{
    Arc,
    atomic::{AtomicBool, Ordering},
};

use crate::evolution::ProofService;
use crate::proof::{
    MAX_WIDTH, ProofError, RunError, SelectionContract, reserved, spread::Checked as Certified,
};
use crate::spread::{Checked, Oblivious, THRESHOLD, at_least_ten};
use crate::tags::Flock;
use crate::{Extrema4, Fuel, OutOfFuel, Verified};

/// An opaque destination issued by a particular noticeboard.
#[derive(Clone)]
pub struct BoardId(Arc<()>);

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
#[derive(Default)]
pub struct Noticeboard {
    identity: Arc<()>,
    posted: Option<bool>,
}

impl Noticeboard {
    /// Let an owner name this destination when creating a batch.
    pub fn disclosure(&self) -> Disclosure {
        Disclosure::ReviewFlag(BoardId(Arc::clone(&self.identity)))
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
        if !Arc::ptr_eq(&board.identity, &destination.0) {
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
