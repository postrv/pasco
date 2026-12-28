//! Prepared decisions for a trusted collector. An owner pins a checked contract,
//! one logical recipient and one physical sink. Each delivery consumes a permit
//! and a claim on that sink's release ledger. The ledger sees public scheduling
//! data only. For a durable ledger the claim is synced before returning bits.
//!
//! The host owns the sample offsets, the clock and the actual delivery. Keep one
//! ledger per sink across restarts and implementation changes. A local claim
//! gives at-most-once release. The transport still needs its own deduplication.

pub(crate) mod ledger;

pub use ledger::{FileLedger, MemoryLedger, ReleaseClaim, ReleaseLedger};

use super::{
    Decision, WindowPolicy,
    expr::{Expr, Reading},
};
use crate::digest::{Digest, Hasher};
use crate::{Fuel, OutOfFuel};
use std::{fmt, io, marker::PhantomData};

/// An independent host approval. Use the ID of the reviewed law, even when
/// preparing an optimized implementation. The sink names a physical trust
/// domain in the host. Its ID and ledger must stay stable across restarts.
#[derive(Debug, Clone)]
pub struct WindowGrant {
    pub contract_id: Digest,
    pub recipient: String,
    pub sink_id: u64,
    pub epoch: u64,
    /// First expected clock tick for fixed cadence. Otherwise a lower bound.
    pub first_tick: u64,
    /// Maximum number of releases, including false results, in this epoch.
    pub max_windows: u64,
    pub max_fuel: usize,
    pub max_verify: usize,
}

/// Public metadata supplied by a trusted collector. `start` indexes the first
/// reading in the stream. It keeps increasing across epochs. `tick` is the
/// collector's observation of the clock at the scheduled release.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct WindowId {
    pub epoch: u64,
    pub start: u64,
    pub tick: u64,
}

/// Owner-side failures. No error carries a private value, slot or input index.
#[derive(Debug, Eq, PartialEq)]
pub enum WindowError {
    Contract,
    Recipient,
    Policy,
    WrongService,
    WrongSink,
    Epoch,
    Overlap,
    Cadence,
    Exhausted,
    Overflow,
    Width,
    Scalar,
    Fuel(OutOfFuel),
    CorruptLedger,
    Storage(io::ErrorKind),
}

impl fmt::Display for WindowError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let message = match self {
            Self::Contract => "decision does not match the approved contract",
            Self::Recipient => "recipient is unknown or has no approved external outputs",
            Self::Policy => "grant conflicts with the host limits or active epoch",
            Self::WrongService => "permit belongs to another prepared service",
            Self::WrongSink => "destination differs from the approved sink",
            Self::Epoch => "window epoch is stale or differs from the grant",
            Self::Overlap => "window overlaps or precedes an earlier release",
            Self::Cadence => "window is outside the authorized schedule",
            Self::Exhausted => "epoch release budget exhausted",
            Self::Overflow => "window metadata exceeds the supported range",
            Self::Width => "window width differs from the contract",
            Self::Scalar => "window contains an out-of-range reading",
            Self::Fuel(_) => "insufficient execution fuel",
            Self::CorruptLedger => "invalid release ledger",
            Self::Storage(_) => "release ledger unavailable",
        };
        f.write_str(message)
    }
}

impl std::error::Error for WindowError {}

/// A checked, immutable plan. Preparation may allocate. The borrowed-window
/// path with a [`MemoryLedger`] performs no allocations or atomic operations.
pub struct PreparedService {
    window: WindowPolicy,
    width: usize,
    maximum: u64,
    outputs: Vec<Expr>,
    grant: WindowGrant,
    work: usize,
    scope: Digest,
    allowance: u64,
}

impl PreparedService {
    // A host with a tighter policy must refuse the contract before
    // spending verifier work on the implementation.
    pub(super) fn check_grant(decision: &Decision, grant: &WindowGrant) -> Result<(), WindowError> {
        if decision.contract_id() != grant.contract_id {
            return Err(WindowError::Contract);
        }
        if decision.fuel > grant.max_fuel || decision.verify > grant.max_verify {
            return Err(WindowError::Policy);
        }
        Ok(())
    }

    /// Bind one recipient. Quota zero is private, even for a single Boolean.
    /// Slot order and multiplicity follow the approved emit statements.
    pub fn new(decision: Decision, grant: WindowGrant) -> Result<Self, WindowError> {
        Self::check_grant(&decision, &grant)?;
        let work = decision.cost().work;
        if work > decision.fuel {
            return Err(WindowError::Policy);
        }
        let (domain, recipient) = decision
            .domains
            .iter()
            .enumerate()
            .find(|(_, d)| d.name == grant.recipient)
            .ok_or(WindowError::Recipient)?;
        // Lower only this sink's final predicates. Drop all other domains,
        // intermediate definitions and launch-time evidence before execution.
        let outputs: Vec<_> = decision
            .slots
            .into_iter()
            .filter(|slot| slot.domain == domain)
            .map(|slot| slot.expr)
            .collect();
        if outputs.is_empty() || outputs.len() > recipient.quota || outputs.len() > 64 {
            return Err(WindowError::Recipient);
        }
        let allowance = decision
            .window
            .budget
            .unwrap_or(u64::MAX)
            .min(grant.max_windows);
        // The ledger stays pinned to this grant across equivalent rewrites.
        // Never include an implementation ID or a proof history head here.
        let mut hash = Hasher::new();
        hash.update(b"Pasco window grant v1\0");
        hash.update(grant.contract_id.as_bytes());
        hash.update(&grant.sink_id.to_le_bytes());
        hash.update(&grant.epoch.to_le_bytes());
        hash.update(&grant.first_tick.to_le_bytes());
        hash.update(&allowance.to_le_bytes());
        hash.update(grant.recipient.as_bytes());
        let scope = hash.finalize();
        Ok(Self {
            window: decision.window,
            width: decision.width,
            maximum: decision.scalar.max(),
            outputs,
            grant,
            work,
            scope,
            allowance,
        })
    }

    /// Full checked plan charge, independent of the private readings.
    pub fn work(&self) -> usize {
        self.work
    }

    /// Issue a one-use permit, bound to this exact service and ledger.
    /// No release has occurred yet. The ledger enforces the transition
    /// atomically during [`run_window`](Self::run_window).
    #[inline]
    pub fn permit<'a>(
        &'a self,
        ledger: &'a mut dyn ReleaseLedger,
        sink_id: u64,
        id: WindowId,
    ) -> Result<WindowPermit<'a>, WindowError> {
        if sink_id != self.grant.sink_id {
            return Err(WindowError::WrongSink);
        }
        if id.epoch != self.grant.epoch {
            return Err(WindowError::Epoch);
        }
        if id.tick < self.grant.first_tick {
            return Err(WindowError::Cadence);
        }
        let end = id
            .start
            .checked_add(self.width as u64)
            .ok_or(WindowError::Overflow)?;
        Ok(WindowPermit {
            service: self,
            ledger,
            id,
            end,
        })
    }

    // Validate the public shape before reserving the full cost. Range
    // validation reads the private window, so it runs only after reservation.
    fn validate<T: Reading>(&self, input: &[T], fuel: &mut Fuel) -> Result<(), WindowError> {
        if input.len() != self.width {
            return Err(WindowError::Width);
        }
        fuel.reserve(self.work).map_err(WindowError::Fuel)?;
        let max = self.maximum;
        // Machine maxima are contiguous low bits. One OR reduction catches
        // every out-of-range high bit and visits the full public width.
        if max < T::MAXIMUM && input.iter().fold(0u64, |mask, &x| mask | x.into()) > max {
            return Err(WindowError::Scalar);
        }
        Ok(())
    }

    fn evaluate<T: Reading>(&self, input: &[T]) -> u64 {
        // Only this recipient's final predicates can escape. Intermediate
        // operands and results for other recipients never enter the payload.
        self.outputs.iter().enumerate().fold(0, |bits, (i, expr)| {
            bits | (u64::from(expr.eval(input)) << i)
        })
    }

    /// Reserve execution fuel, validate the window and claim the release
    /// before returning a result. Invalid readings and ledger failures can
    /// consume fuel. They never grant access to a computed bit.
    #[inline]
    pub fn run_window(
        &self,
        input: &[u64],
        fuel: &mut Fuel,
        permit: WindowPermit<'_>,
    ) -> Result<ReleasedWindow, WindowError> {
        self.run(input, fuel, permit)
    }

    /// Like [`run_window`](Self::run_window), borrowing native 16-bit readings.
    #[inline]
    pub fn run_window_u16(
        &self,
        input: &[u16],
        fuel: &mut Fuel,
        permit: WindowPermit<'_>,
    ) -> Result<ReleasedWindow, WindowError> {
        self.run(input, fuel, permit)
    }

    /// Like [`run_window`](Self::run_window), borrowing native 32-bit readings.
    /// A 16-bit contract still rejects out-of-range values.
    #[inline]
    pub fn run_window_u32(
        &self,
        input: &[u32],
        fuel: &mut Fuel,
        permit: WindowPermit<'_>,
    ) -> Result<ReleasedWindow, WindowError> {
        self.run(input, fuel, permit)
    }

    #[inline]
    fn run<T: Reading>(
        &self,
        input: &[T],
        fuel: &mut Fuel,
        permit: WindowPermit<'_>,
    ) -> Result<ReleasedWindow, WindowError> {
        if !std::ptr::eq(self, permit.service) {
            return Err(WindowError::WrongService);
        }
        self.validate(input, fuel)?;
        permit.ledger.claim(ReleaseClaim {
            service: self,
            id: permit.id,
            end: permit.end,
        })?;
        Ok(ReleasedWindow {
            id: permit.id,
            sink_id: self.grant.sink_id,
            len: self.outputs.len(),
            bits: self.evaluate(input),
        })
    }
}

/// Neither cloneable nor reusable. Dropping an unused permit releases the
/// ledger borrow without recording a delivery.
///
/// ```compile_fail
/// use pasco::decision::runtime::{PreparedService, WindowPermit};
/// use pasco::Fuel;
/// fn reuse(s: &PreparedService, p: WindowPermit<'_>, xs: &[u64], f: &mut Fuel) {
///     let _ = s.run_window(xs, f, p);
///     let _ = s.run_window(xs, f, p); // moved into the first attempt
/// }
/// ```
#[must_use]
pub struct WindowPermit<'a> {
    service: &'a PreparedService,
    ledger: &'a mut dyn ReleaseLedger,
    id: WindowId,
    end: u64,
}

/// The entire authorized message for one sink, in source order. The payload
/// deliberately has no Debug representation or access to the raw window.
#[must_use]
pub struct ReleasedWindow {
    id: WindowId,
    sink_id: u64,
    len: usize,
    bits: u64,
}

impl ReleasedWindow {
    pub fn id(&self) -> WindowId {
        self.id
    }

    pub fn sink_id(&self) -> u64 {
        self.sink_id
    }

    pub fn values(&self) -> impl ExactSizeIterator<Item = bool> + '_ {
        (0..self.len).map(|i| (self.bits >> i) & 1 != 0)
    }
}

/// Owner-only migration aid for a recipient with a single decision. The
/// legacy function is trusted host code. It sees the original readings.
/// No sink or ledger is accessible through this gate.
pub struct ShadowGate<'a, F, T = u64> {
    service: &'a PreparedService,
    legacy: F,
    input: PhantomData<fn(&[T])>,
    observed: u64,
    disagreements: u64,
}

impl<'a, F: FnMut(&[u64]) -> bool> ShadowGate<'a, F> {
    /// Compare the prepared predicate with a legacy 64-bit collector.
    pub fn new(service: &'a PreparedService, legacy: F) -> Result<Self, WindowError> {
        Self::attach(service, legacy)
    }
}

impl<'a, F: FnMut(&[u16]) -> bool> ShadowGate<'a, F, u16> {
    /// Compare directly on the collector's original 16-bit slice.
    pub fn new_u16(service: &'a PreparedService, legacy: F) -> Result<Self, WindowError> {
        Self::attach(service, legacy)
    }
}

impl<'a, F: FnMut(&[u32]) -> bool> ShadowGate<'a, F, u32> {
    /// Compare directly on the collector's original 32-bit slice.
    pub fn new_u32(service: &'a PreparedService, legacy: F) -> Result<Self, WindowError> {
        Self::attach(service, legacy)
    }
}

impl<'a, T: Reading, F: FnMut(&[T]) -> bool> ShadowGate<'a, F, T> {
    fn attach(service: &'a PreparedService, legacy: F) -> Result<Self, WindowError> {
        if service.outputs.len() != 1 {
            return Err(WindowError::Recipient);
        }
        Ok(Self {
            service,
            legacy,
            input: PhantomData,
            observed: 0,
            disagreements: 0,
        })
    }

    /// Collect aggregate evidence only. A successful call makes no statement
    /// about whether the two decisions agreed on this particular window.
    pub fn observe(&mut self, input: &[T], fuel: &mut Fuel) -> Result<(), WindowError> {
        let next = self.observed.checked_add(1).ok_or(WindowError::Overflow)?;
        self.service.validate(input, fuel)?;
        let decision = self.service.evaluate(input) != 0;
        self.disagreements += u64::from(decision != (self.legacy)(input));
        self.observed = next;
        Ok(())
    }

    pub fn observed(&self) -> u64 {
        self.observed
    }

    pub fn disagreements(&self) -> u64 {
        self.disagreements
    }
}
