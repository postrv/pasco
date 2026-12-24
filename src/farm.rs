//! A trusted host for a private weigh-in. The guest language has no I/O.

use std::sync::Arc;

use crate::proof::spread::Checked as Certified;
use crate::spread::{Checked, Oblivious, THRESHOLD, at_least_ten};
use crate::{Extrema4, Fuel, OutOfFuel, Verified};

#[derive(Clone, Copy)]
pub enum Disclosure {
    Private,
    /// May reveal whether the heaviest and lightest differ by at least 10 kg.
    ReviewFlag,
}

/// The owner attaches a disclosure rule when supplying the readings.
pub struct WeighIn<const N: usize = 4> {
    kg: [u16; N],
    batch: Arc<Disclosure>,
}

/// The verified range. Only the batch owner can inspect its endpoints.
pub struct Finding {
    range: (u16, u16),
    batch: Arc<Disclosure>,
}

/// A certified threshold result carrying the original disclosure rule.
pub struct Review {
    flag: bool,
    batch: Arc<Disclosure>,
}

/// Read access to one batch. Allocation identity distinguishes even identical inputs.
pub struct OwnerKey(Arc<Disclosure>);

impl OwnerKey {
    pub fn read(&self, finding: &Finding) -> Option<(u16, u16)> {
        Arc::ptr_eq(&self.0, &finding.batch).then_some(finding.range)
    }

    pub fn read_review(&self, review: &Review) -> Option<bool> {
        Arc::ptr_eq(&self.0, &review.batch).then_some(review.flag)
    }
}

impl<const N: usize> WeighIn<N> {
    pub fn new(kg: [u16; N], disclosure: Disclosure) -> Self {
        Self {
            kg,
            batch: Arc::new(disclosure),
        }
    }

    pub fn owned(kg: [u16; N], disclosure: Disclosure) -> (Self, OwnerKey) {
        let input = Self::new(kg, disclosure);
        let key = OwnerKey(Arc::clone(&input.batch));
        (input, key)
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
    ) -> Result<Review, OutOfFuel> {
        Ok(Review {
            flag: program.run(self.kg, fuel)?,
            batch: Arc::clone(&self.batch),
        })
    }
}

impl WeighIn<4> {
    pub fn assess(
        &self,
        program: &Verified<Extrema4>,
        fuel: &mut Fuel,
    ) -> Result<Finding, OutOfFuel> {
        Ok(Finding {
            range: program.run(self.kg, fuel)?,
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
            flag: program.run(self.kg, fuel)?,
            batch: Arc::clone(&self.batch),
        })
    }
}

/// One in-memory slot. Issuing a permit requires exclusive access to this board.
#[derive(Default)]
pub struct Noticeboard(Option<bool>);

impl Noticeboard {
    pub fn permit(&mut self) -> Permit<'_> {
        Permit(self)
    }

    pub fn posted(&self) -> Option<bool> {
        self.0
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
    AlreadyPosted,
}

impl Permit<'_> {
    pub fn post(self, finding: &Finding) -> Result<(), Denied> {
        // Extrema4 guarantees lo <= hi.
        let (lo, hi) = finding.range;
        self.commit(*finding.batch, at_least_ten(lo, hi))
    }

    pub fn post_review(self, review: &Review) -> Result<(), Denied> {
        self.commit(*review.batch, review.flag)
    }

    /// The only public release point. Both true and false take one slot.
    fn commit(self, disclosure: Disclosure, flag: bool) -> Result<(), Denied> {
        if matches!(disclosure, Disclosure::Private) {
            return Err(Denied::Private);
        }
        let board = self.0;
        if board.0.is_some() {
            return Err(Denied::AlreadyPosted);
        }
        board.0 = Some(flag);
        Ok(())
    }
}
