//! A trusted host for a private weigh-in. The guest language has no I/O.

use crate::{Extrema4, Fuel, OutOfFuel, Values, Verified};

#[derive(Clone, Copy)]
pub enum Disclosure {
    Private,
    /// May reveal whether the heaviest and lightest differ by at least 10 kg.
    ReviewFlag,
}

/// The owner attaches a disclosure rule when supplying the readings.
pub struct WeighIn {
    kg: Values,
    disclosure: Disclosure,
}

/// No public fields, formatter or conversion back to the measurements.
pub struct Finding {
    range: (u16, u16),
    disclosure: Disclosure,
}

impl WeighIn {
    pub fn new(kg: Values, disclosure: Disclosure) -> Self {
        Self { kg, disclosure }
    }

    pub fn assess(
        &self,
        program: &Verified<Extrema4>,
        fuel: &mut Fuel,
    ) -> Result<Finding, OutOfFuel> {
        Ok(Finding {
            range: program.run(self.kg, fuel)?,
            disclosure: self.disclosure,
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
    /// The only declassification point. Both true and false take one slot.
    pub fn post(self, finding: &Finding) -> Result<(), Denied> {
        if matches!(finding.disclosure, Disclosure::Private) {
            return Err(Denied::Private);
        }
        let board = self.0;
        if board.0.is_some() {
            return Err(Denied::AlreadyPosted);
        }
        let (lo, hi) = finding.range;
        board.0 = Some(hi - lo >= 10);
        Ok(())
    }
}
