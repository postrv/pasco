//! Single-use effects on a local rollout register. The sender's terminal
//! decision and receiver's effect have distinct durable commit points.
//! [Permit] and [Receipt] tie each operation to the same private session.
//! Keep one protected directory for a sink. Never restore an earlier copy,
//! provision a second root, or drive an external effect from a snapshot.
mod register;

use super::stage::Fixed;
use super::{
    Action, Binding, Controller, PendingDelivery, Selector, Signal, Stage, StageError, Status,
    TemporalLedger, TemporalMonitor,
};
use crate::Fuel;
use crate::decision::{WindowError, WindowGrant, WindowId};
use crate::digest::{Digest, Hasher, sha256};
use register::Register;
use std::{fmt, fs, io, path::Path};

#[derive(Debug, Eq, PartialEq)]
pub enum DeliveryError {
    /// Invalid or mismatched owner approval.
    Grant,
    /// The separate host approval would widen the composition's authority.
    Effects,
    /// Missing, conflicting or inconsistent durable records.
    Conflict,
    /// A committed terminal decision outside the authority envelope.
    Withheld,
    /// No pending intent, or another worker has completed this one.
    NotPending,
    Stage(StageError),
}

impl From<StageError> for DeliveryError {
    fn from(e: StageError) -> Self {
        Self::Stage(e)
    }
}
impl From<WindowError> for DeliveryError {
    fn from(e: WindowError) -> Self {
        Self::Stage(e.into())
    }
}
impl fmt::Display for DeliveryError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Grant => "expected the approved effect grant for this stage and schedule",
            Self::Effects => "effect grant exceeds the composition's permitted actions",
            Self::Conflict => "rollout register and outbox do not agree",
            Self::Withheld => "terminal decision outside the approved effects or ticks",
            Self::NotPending => "expected a pending terminal decision",
            Self::Stage(e) => return e.fmt(f),
        })
    }
}
impl std::error::Error for DeliveryError {}

/// Trusted owner configuration. This does not itself authorize a write.
/// The approved scope includes the monitor, declaration of the physical
/// sink, deployment, stage, epoch, offsets and all window limits.
#[derive(Debug)]
pub struct Grant {
    stage_scope: Digest,
    earliest: u64,
    latest: u64,
    mask: u8,
    initial_bps: u16,
}

impl Grant {
    /// Independently authorized terminal actions in canonical order.
    pub fn actions(&self) -> impl Iterator<Item = Action> {
        Action::ALL.into_iter().filter(|a| a.bit() & self.mask != 0)
    }

    /// Inclusive range of original decision ticks.
    pub fn decision_ticks(&self) -> std::ops::RangeInclusive<u64> {
        self.earliest..=self.latest
    }

    pub fn initial_bps(&self) -> u16 {
        self.initial_bps
    }

    /// Use the independently reviewed [Stage::scope_id]. Only scheduled
    /// terminal decisions in the closed tick interval may take effect.
    pub fn new(
        stage_scope: Digest,
        earliest: u64,
        latest: u64,
        actions: &[Action],
        initial_bps: u16,
    ) -> Result<Self, DeliveryError> {
        if !(1..10_000).contains(&initial_bps)
            || earliest > latest
            || !(1..=3).contains(&actions.len())
        {
            return Err(DeliveryError::Grant);
        }
        let mut mask = 0;
        for &a in actions {
            if a == Action::Hold || mask & a.bit() != 0 {
                return Err(DeliveryError::Grant);
            }
            mask |= a.bit();
        }
        Ok(Self {
            stage_scope,
            earliest,
            latest,
            mask,
            initial_bps,
        })
    }

    /// Load one bounded, independently pinned owner document. Reject
    /// unknown directives, duplicates, trailing fields and omitted bounds.
    pub fn prepare<'m>(
        monitor: &'m TemporalMonitor,
        plan: &[u8],
        plan_pin: Digest,
        text: &str,
        expected: Digest,
    ) -> Result<(Stage<'m>, Self), DeliveryError> {
        let bad = || DeliveryError::Grant;
        if text.len() > 1024 || sha256(text.as_bytes()) != expected {
            return Err(bad());
        }
        let mut words = text.split_ascii_whitespace();
        let mut next = |name| {
            if words.next() != Some(name) {
                return Err(bad());
            }
            words.next().ok_or_else(bad)
        };
        if next("effects")? != "v1" {
            return Err(bad());
        }
        let monitor_id = next("monitor")?.parse().map_err(|_| bad())?;
        let number = |s: &str| {
            if !s.bytes().all(|c| c.is_ascii_digit()) {
                return Err(bad());
            }
            s.parse::<u64>().map_err(|_| bad())
        };
        let deployment = number(next("deployment")?)?;
        let stage = number(next("stage")?)?;
        let sink_id = number(next("sink")?)?;
        let epoch = number(next("epoch")?)?;
        let first_start = number(next("first_start")?)?;
        let first_tick = number(next("first_tick")?)?;
        let earliest = number(next("earliest")?)?;
        let latest = number(next("latest")?)?;
        let initial = u16::try_from(number(next("initial_bps")?)?).map_err(|_| bad())?;
        if words.next() != Some("allow") {
            return Err(bad());
        }
        let mut actions = Vec::with_capacity(3);
        for name in words {
            if actions.len() == 3 {
                return Err(bad());
            }
            actions.push(match name {
                "advance" => Action::Advance,
                "rollback" => Action::Rollback,
                "pause" => Action::Pause,
                _ => return Err(bad()),
            });
        }
        let sensor = monitor.sensor();
        let binding = Binding {
            monitor_id,
            deployment,
            stage,
            first_start,
            grant: WindowGrant {
                contract_id: sensor.contract_id(),
                recipient: monitor.recipient().to_owned(),
                sink_id,
                epoch,
                first_tick,
                max_windows: u64::from(monitor.holds()) + 1,
                max_fuel: sensor.fuel_limit(),
                max_verify: sensor.verify_limit(),
            },
        };
        let stage = Stage::prepare(monitor, plan, plan_pin, binding)?;
        let grant = Self::new(stage.scope_id(), earliest, latest, &actions, initial)?;
        grant.check(&stage)?;
        Ok((stage, grant))
    }

    fn check(&self, stage: &Stage<'_>) -> Result<(), DeliveryError> {
        if !stage.covers_effects(self.mask) {
            return Err(DeliveryError::Effects);
        }
        if stage.scope_id() != self.stage_scope
            || !stage.scheduled(self.earliest)
            || !stage.scheduled(self.latest)
        {
            return Err(DeliveryError::Grant);
        }
        Ok(())
    }

    fn bind(&self, stage: &mut Stage<'_>) -> Result<(), DeliveryError> {
        self.check(stage)?;
        // Never allow the manual Stage::acknowledge API to open this outbox.
        let mut h = Hasher::new();
        h.update(b"Pasco terminal authority v1\0");
        h.update(self.stage_scope.as_bytes());
        h.update(&self.earliest.to_le_bytes());
        h.update(&self.latest.to_le_bytes());
        h.update(&[self.mask]);
        h.update(&self.initial_bps.to_le_bytes());
        stage.bind_effect(h.finalize());
        Ok(())
    }

    // Called only on an exact, re-derived intent from this bound stage.
    fn permits(&self, i: PendingDelivery) -> bool {
        (self.earliest..=self.latest).contains(&i.tick) && self.mask & i.action.bit() != 0
    }
}

/// Durable local state. A basis point is 0.01% of the total.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rollout {
    pub candidate_bps: u16,
    pub frozen: bool,
    pub applied: Option<PendingDelivery>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Phase {
    Open {
        ticks: u16,
        remaining: u8,
    },
    /// Final and inert. A denied decision cannot be reevaluated.
    Withheld(PendingDelivery),
    /// Authorized, awaiting a receiver commit.
    Pending(PendingDelivery),
    /// The register committed. A lost receipt can be obtained by retry.
    Applied(PendingDelivery),
    /// The sender has durably acknowledged the effect.
    Done(PendingDelivery),
}

/// Informational only. Neither a snapshot nor an intent can stand in for
/// a permit or a receipt.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Snapshot {
    pub phase: Phase,
    pub rollout: Rollout,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Disposition {
    Applied,
    Replayed,
}

/// The tick committed. Applying its possible terminal intent is separate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Decision {
    pub signal: Signal,
    pub action: Action,
    pub controller_id: Digest,
    pub phase: Phase,
    pub rollout: Rollout,
}

/// A protected, durable sender and receiver for one owner-approved stage.
/// Handles may be reopened by different processes. Locks are taken in the
/// order outbox, then receiver. No file lock outlives a method call.
pub struct Delivery<'m> {
    stage: Stage<'m>,
    grant: Grant,
    outbox: TemporalLedger,
    receiver: Register,
}

fn reserved(path: &Path) -> Result<bool, DeliveryError> {
    match fs::symlink_metadata(path) {
        Ok(_) => Ok(true),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(false),
        Err(e) => Err(WindowError::from(e).into()),
    }
}

impl<'m> Delivery<'m> {
    /// Reserve the sink and epoch once, before accepting ticks. The
    /// directory must exist. Never recreate either file on recovery.
    pub fn create(
        root: impl AsRef<Path>,
        stage: Stage<'m>,
        grant: Grant,
    ) -> Result<Self, DeliveryError> {
        Self::connect(root.as_ref(), stage, grant, true)
    }

    /// Resume both journals, checking the exact grant, current intent and
    /// receiver image before returning a usable handle.
    pub fn open(
        root: impl AsRef<Path>,
        stage: Stage<'m>,
        grant: Grant,
    ) -> Result<Self, DeliveryError> {
        Self::connect(root.as_ref(), stage, grant, false)
    }

    fn connect(
        root: &Path,
        mut stage: Stage<'m>,
        grant: Grant,
        create: bool,
    ) -> Result<Self, DeliveryError> {
        grant.bind(&mut stage)?;
        let sink = &stage.binding().grant;
        let name = format!("sink-{}-epoch-{}", sink.sink_id, sink.epoch);
        let sender = root.join(format!("{name}.outbox"));
        let dest = root.join(format!("{name}.rollout"));
        let scope = stage.scope_id();
        let (outbox, receiver) = if create {
            // Check both before creating either. The common first file is
            // reserved with create_new, so concurrent creators cannot split
            // the pair. Partial initialization blocks automatic reprovision.
            if reserved(&sender)? || reserved(&dest)? {
                return Err(DeliveryError::Conflict);
            }
            (
                stage.create(sender)?,
                Register::create(&dest, scope, grant.initial_bps)?,
            )
        } else {
            (
                stage.open(sender)?,
                Register::open(&dest, scope, grant.initial_bps)?,
            )
        };
        let mut delivery = Self {
            stage,
            grant,
            outbox,
            receiver,
        };
        delivery.status()?;
        Ok(delivery)
    }

    pub fn window_id(&self, index: u8) -> Result<WindowId, StageError> {
        self.stage.window_id(index)
    }

    /// Read a consistent pair. Never infer a receipt from a sender's
    /// intent alone, even if its acknowledgement bit is set.
    pub fn status(&mut self) -> Result<Snapshot, DeliveryError> {
        self.stage.delivery_transaction(&mut self.outbox, |status| {
            let expected = match status {
                Status::Pending(i) | Status::Done(i) if self.grant.permits(i) => Some(i),
                _ => None,
            };
            let rollout = self.receiver.inspect(expected)?;
            let phase = match status {
                Status::Open { ticks, remaining } => Phase::Open { ticks, remaining },
                Status::Pending(i) if expected.is_none() => Phase::Withheld(i),
                Status::Pending(i) if rollout.applied.is_some() => Phase::Applied(i),
                Status::Pending(i) => Phase::Pending(i),
                Status::Done(i) if rollout.applied == Some(i) => Phase::Done(i),
                Status::Done(_) => return Err(DeliveryError::Conflict),
            };
            Ok((None, Snapshot { phase, rollout }))
        })
    }

    /// Commit a decision, including any withheld action, in the same
    /// transaction as the sensor claim. An open snapshot is not a
    /// reservation. Stage checks the exact schedule again under lock.
    pub fn tick(
        &mut self,
        controller: &Controller,
        id: WindowId,
        sample: Option<&[u64]>,
        fuel: &mut Fuel,
    ) -> Result<Decision, DeliveryError> {
        self.tick_selected(&Fixed(controller), id, sample, fuel)
    }

    /// As in [Stage::tick_selected], the trusted selector only receives
    /// prior authorized observations. It cannot change the grant.
    pub fn tick_selected(
        &mut self,
        selector: &dyn Selector,
        id: WindowId,
        sample: Option<&[u64]>,
        fuel: &mut Fuel,
    ) -> Result<Decision, DeliveryError> {
        let before = self.status()?;
        if !matches!(before.phase, Phase::Open { .. }) {
            return Err(StageError::Terminal.into());
        }
        let result = self
            .stage
            .tick_selected(&mut self.outbox, selector, id, sample, fuel)?;
        let phase = match result.status {
            Status::Open { ticks, remaining } => Phase::Open { ticks, remaining },
            Status::Pending(i) if self.grant.permits(i) => Phase::Pending(i),
            Status::Pending(i) => Phase::Withheld(i),
            Status::Done(_) => return Err(DeliveryError::Conflict),
        };
        Ok(Decision {
            signal: result.signal,
            action: result.action,
            controller_id: result.controller_id,
            phase,
            rollout: before.rollout,
        })
    }

    /// Issue an attempt for the sole committed intent. Dropping the
    /// attempt does not cancel the obligation or create another effect.
    pub fn permit(&mut self) -> Result<Permit<'_, 'm>, DeliveryError> {
        let intent = match self.status()?.phase {
            Phase::Pending(i) | Phase::Applied(i) => i,
            Phase::Withheld(_) => return Err(DeliveryError::Withheld),
            Phase::Open { .. } | Phase::Done(_) => return Err(DeliveryError::NotPending),
        };
        Ok(Permit {
            session: self,
            intent,
        })
    }

    /// Complete one pending delivery, including a lost-receipt retry.
    /// This method does no polling, sleeping, or controller evaluation.
    /// On ambiguous storage failure reopen and inspect both journals.
    pub fn deliver(&mut self) -> Result<Disposition, DeliveryError> {
        let receipt = self.permit()?.apply()?;
        let disposition = receipt.disposition();
        receipt.acknowledge()?;
        Ok(disposition)
    }
}

/// One move-only attempt, with no public constructor. Even a stale
/// attempt from a second process must pass the durable checks at use.
///
/// ```compile_fail
/// use pasco::decision::temporal::delivery::Permit;
/// fn duplicate(permit: Permit<'_, '_>) {
///     let _ = permit.apply();
///     let _ = permit.apply();
/// }
/// ```
#[must_use = "dropping an attempt leaves delivery pending"]
pub struct Permit<'a, 'm> {
    session: &'a mut Delivery<'m>,
    intent: PendingDelivery,
}

impl<'a, 'm> Permit<'a, 'm> {
    pub fn intent(&self) -> PendingDelivery {
        self.intent
    }

    /// Commit the effect and exact deduplication record atomically.
    /// The receipt becomes available only after the receiver syncs.
    pub fn apply(self) -> Result<Receipt<'a, 'm>, DeliveryError> {
        let Self { session, intent } = self;
        let (rollout, disposition) =
            session
                .stage
                .delivery_transaction(&mut session.outbox, |status| {
                    if status != Status::Pending(intent) {
                        return Err(DeliveryError::NotPending);
                    }
                    if !session.grant.permits(intent) {
                        return Err(DeliveryError::Withheld);
                    }
                    Ok((None, session.receiver.apply(intent)?))
                })?;
        Ok(Receipt {
            session,
            intent,
            rollout,
            disposition,
        })
    }
}

/// Receiver-confirmed effect. A lost receipt is recoverable by requesting
/// a fresh attempt for the same pending intent.
///
/// ```compile_fail
/// use pasco::decision::temporal::delivery::Receipt;
/// fn duplicate(receipt: Receipt<'_, '_>) {
///     let _ = receipt.acknowledge();
///     let _ = receipt.acknowledge();
/// }
/// ```
#[must_use = "dropping the receipt leaves the sender awaiting acknowledgement"]
pub struct Receipt<'a, 'm> {
    session: &'a mut Delivery<'m>,
    intent: PendingDelivery,
    rollout: Rollout,
    disposition: Disposition,
}

impl Receipt<'_, '_> {
    pub fn disposition(&self) -> Disposition {
        self.disposition
    }
    pub fn intent(&self) -> PendingDelivery {
        self.intent
    }
    pub fn rollout(&self) -> Rollout {
        self.rollout
    }

    /// Reconcile the exact receiver image before advancing the sender.
    pub fn acknowledge(self) -> Result<(), DeliveryError> {
        let Self {
            session,
            intent,
            rollout,
            ..
        } = self;
        session
            .stage
            .delivery_transaction(&mut session.outbox, |status| {
                if status != Status::Pending(intent) {
                    return Err(DeliveryError::NotPending);
                }
                if !session.grant.permits(intent)
                    || session.receiver.inspect(Some(intent))? != rollout
                    || rollout.applied != Some(intent)
                {
                    return Err(DeliveryError::Conflict);
                }
                Ok((Some(intent), ()))
            })
    }
}
