//! One scope, one transaction and one physical destination. The high-water
//! mark, released observation history and any terminal intent commit together.
use super::{
    Action, Controller, Signal, TemporalMonitor,
    journal::{CAPACITY, Journal},
};
use crate::Fuel;
use crate::decision::{
    MemoryLedger, PreparedService, WindowError, WindowGrant, WindowId,
    runtime::ledger::CHECKPOINT_SIZE,
};
use crate::digest::{Digest, Hasher};
use std::{fmt, io::Write, path::Path};

type Payload = [u8; CAPACITY];

/// Host approval. Keep this independent of the supplier of a candidate.
/// Use a unique sink and epoch for this single stage's release stream.
#[derive(Clone, Debug)]
pub struct Binding {
    pub monitor_id: Digest,
    pub deployment: u64,
    pub stage: u64,
    pub first_start: u64,
    pub grant: WindowGrant,
}

/// The only feedback supplied by the host to a selector. One decision bit
/// per observed window. This carries neither raw readings nor plan metadata.
#[derive(Clone, Copy, Eq, PartialEq)]
pub struct ReleasedBits(bool);

impl ReleasedBits {
    pub fn value(self) -> bool {
        self.0
    }
}

/// A trusted, fixed selection policy. Prior observations are most recent
/// first. The caller must isolate selection from ambient private inputs.
/// No arbitrary callback is accepted as an action-generating controller.
pub trait Selector {
    fn select(&self, prior: &[Option<ReleasedBits>]) -> &Controller;
}

pub(super) struct Fixed<'a>(pub(super) &'a Controller);
impl Selector for Fixed<'_> {
    fn select(&self, _: &[Option<ReleasedBits>]) -> &Controller {
        self.0
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum StageError {
    Window(WindowError),
    Binding,
    Plan(String),
    Schedule,
    Controller,
    Terminal,
    Acknowledgement,
}
impl fmt::Display for StageError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Window(w) => return w.fmt(f),
            Self::Binding => "stage does not match the approved monitor, grant or ledger",
            Self::Plan(s) => s,
            Self::Schedule => "expected the next scheduled window for this stage",
            Self::Controller => "controller does not match the active monitor",
            Self::Terminal => "stage already has a terminal decision",
            Self::Acknowledgement => "expected the exact pending delivery key",
        })
    }
}
impl std::error::Error for StageError {}
impl From<WindowError> for StageError {
    fn from(e: WindowError) -> Self {
        Self::Window(e)
    }
}
fn corrupt() -> StageError {
    WindowError::CorruptLedger.into()
}

/// A durable logical intent, not a capability to change traffic. Offers
/// may repeat. Receivers must deduplicate by key across lost replies.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PendingDelivery {
    pub deployment: u64,
    pub stage: u64,
    pub sink_id: u64,
    pub epoch: u64,
    pub tick: u64,
    pub action: Action,
    pub key: Digest,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Status {
    Open { ticks: u16, remaining: u8 },
    Pending(PendingDelivery),
    Done(PendingDelivery),
}

/// Committed observation and action for the bound recipient. This output
/// and the ledger require the same confidentiality as the released bit.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Outcome {
    pub signal: Signal,
    pub action: Action,
    pub controller_id: Digest,
    pub status: Status,
}

enum Store {
    Memory(Box<Payload>),
    File(Journal),
}

/// State for one host-designated sink. Use exactly one ledger throughout
/// the stage, including across controller and PDP1 replacements.
pub struct TemporalLedger {
    scope: Digest,
    store: Store,
}

pub struct Stage<'m> {
    monitor: &'m TemporalMonitor,
    service: PreparedService,
    work_total: u64,
    binding: Binding,
    scope: Digest,
    cadence: u64,
    initial: Payload,
}

#[derive(Default)]
struct Record {
    windows: MemoryLedger,
    history: Vec<Option<ReleasedBits>>,
    // None means all ticks held. Otherwise the terminal tick is the last
    // entry and no additional signal may be consumed.
    terminal: Option<(PendingDelivery, bool)>,
}

impl Record {
    fn encode(&self) -> Result<Payload, StageError> {
        let mut out = [0; CAPACITY];
        let mut dst = &mut out[..];
        let mut put = |b: &[u8]| dst.write_all(b).map_err(|_| corrupt());
        put(&self.windows.encode()?)?;
        put(&(self.history.len() as u16).to_le_bytes())?;
        for sample in &self.history {
            put(&[match sample {
                None => 0,
                Some(bit) => 1 + u8::from(bit.value()),
            }])?;
        }
        if let Some((intent, done)) = self.terminal {
            put(&[intent.action as u8, u8::from(done)])?;
            put(&intent.tick.to_le_bytes())?;
            put(intent.key.as_bytes())?;
        }
        Ok(out)
    }
}

impl<'m> Stage<'m> {
    /// Load and reverify the pinned physical sensor, then bind the monitor.
    /// An equivalent implementation can be prepared under the same scope.
    pub fn prepare(
        monitor: &'m TemporalMonitor,
        plan: &[u8],
        pin: Digest,
        binding: Binding,
    ) -> Result<Self, StageError> {
        let grant = &binding.grant;
        if binding.monitor_id != monitor.id
            || grant.recipient != monitor.recipient()
            || grant.max_windows <= u64::from(monitor.holds())
        {
            return Err(StageError::Binding);
        }
        let cadence = monitor
            .sensor
            .window_policy()
            .cadence
            .ok_or(StageError::Binding)?;
        let service = PreparedService::from_plan(monitor.sensor(), plan, pin, grant.clone())
            .map_err(StageError::Plan)?;
        let work_total = u64::try_from(service.work())
            .ok()
            .and_then(|work| work.checked_mul(u64::from(monitor.ticks())))
            .ok_or(WindowError::Overflow)?;
        if let Some(recipe) = monitor.composition() {
            // Reserve the full horizon at the actual admitted price. Each
            // replacement must fit the same rate, even on the last tick.
            if work_total > recipe.work_limit() {
                return Err(StageError::Plan(format!(
                    "sensor requires {work_total} work over {} ticks, composition permits {}",
                    monitor.ticks(),
                    recipe.work_limit()
                )));
            }
        }
        let mut hash = Hasher::new();
        hash.update(b"Pasco temporal stage v1\0");
        hash.update(monitor.id.as_bytes());
        for value in [
            binding.deployment,
            binding.stage,
            binding.first_start,
            grant.sink_id,
            grant.epoch,
            grant.first_tick,
            grant.max_windows,
            grant.max_fuel as u64,
            grant.max_verify as u64,
        ] {
            hash.update(&value.to_le_bytes());
        }
        let stage = Self {
            monitor,
            service,
            work_total,
            binding,
            scope: hash.finalize(),
            cadence,
            initial: Record::default().encode()?,
        };
        // No stage may be created whose deadline is unrepresentable.
        stage.window_id(monitor.holds())?;
        Ok(stage)
    }

    /// Identity of the approved monitor, deployment, stage, grant and clock.
    /// Independent of the physical plan and controller implementation.
    pub fn scope_id(&self) -> Digest {
        self.scope
    }

    /// Admitted physical sensor work on a present window.
    pub fn work_per_tick(&self) -> usize {
        self.service.work()
    }

    /// Work if the currently prepared sensor executes on every tick.
    pub fn work_total(&self) -> u64 {
        self.work_total
    }

    pub(super) fn covers_effects(&self, mask: u8) -> bool {
        self.monitor
            .composition()
            .is_none_or(|spec| spec.covers(mask))
    }

    pub(super) fn binding(&self) -> &Binding {
        &self.binding
    }

    pub(super) fn bind_effect(&mut self, scope: Digest) {
        self.scope = scope;
    }

    pub(super) fn scheduled(&self, tick: u64) -> bool {
        (0..=self.monitor.holds())
            .any(|index| self.window_id(index).is_ok_and(|id| id.tick == tick))
    }

    /// Exact public offsets and clock tick. The collector must report an
    /// absent window explicitly instead of skipping ahead or resetting.
    pub fn window_id(&self, index: u8) -> Result<WindowId, StageError> {
        if index > self.monitor.holds() {
            return Err(StageError::Schedule);
        }
        let at = |first: u64, stride: u64| {
            stride
                .checked_mul(u64::from(index))
                .and_then(|n| first.checked_add(n))
                .ok_or(WindowError::Overflow)
        };
        let width = self.monitor.sensor.width() as u64;
        let start = at(self.binding.first_start, width)?;
        start.checked_add(width).ok_or(WindowError::Overflow)?;
        Ok(WindowId {
            epoch: self.binding.grant.epoch,
            start,
            tick: at(self.binding.grant.first_tick, self.cadence)?,
        })
    }

    fn intent(&self, tick: u64, action: Action) -> PendingDelivery {
        let mut hash = Hasher::new();
        hash.update(b"Pasco terminal intent v1\0");
        hash.update(self.scope.as_bytes());
        hash.update(&tick.to_le_bytes());
        hash.update(&[action as u8]);
        PendingDelivery {
            deployment: self.binding.deployment,
            stage: self.binding.stage,
            sink_id: self.binding.grant.sink_id,
            epoch: self.binding.grant.epoch,
            tick,
            action,
            key: hash.finalize(),
        }
    }

    /// Volatile replay only. Never replace a lost durable ledger with this.
    pub fn memory(&self) -> TemporalLedger {
        TemporalLedger {
            scope: self.scope,
            store: Store::Memory(Box::new(self.initial)),
        }
    }

    pub fn create(&self, path: impl AsRef<Path>) -> Result<TemporalLedger, StageError> {
        let file = Journal::create(path.as_ref(), self.scope, &self.initial)?;
        Ok(TemporalLedger {
            scope: self.scope,
            store: Store::File(file),
        })
    }

    pub fn open(&self, path: impl AsRef<Path>) -> Result<TemporalLedger, StageError> {
        let file = Journal::open(path.as_ref(), self.scope)?;
        let mut ledger = TemporalLedger {
            scope: self.scope,
            store: Store::File(file),
        };
        self.status(&mut ledger)?;
        Ok(ledger)
    }

    // Re-derive the node and remaining deadline from at most 256 committed
    // public-to-recipient observations. Never rerun a replacement strategy.
    fn restore(&self, bytes: &Payload) -> Result<(Record, u8, Status), StageError> {
        let (progress, rest) = bytes
            .split_first_chunk::<CHECKPOINT_SIZE>()
            .ok_or_else(corrupt)?;
        let windows = MemoryLedger::decode(progress)?;
        let (count, rest) = rest.split_first_chunk::<2>().ok_or_else(corrupt)?;
        let ticks = u16::from_le_bytes(*count);
        if ticks > u16::from(self.monitor.holds()) + 1 {
            return Err(corrupt());
        }
        let (raw, tail) = rest
            .split_at_checked(usize::from(ticks))
            .ok_or_else(corrupt)?;
        let code = *tail.first().ok_or_else(corrupt)?;
        let mut record = Record {
            windows,
            history: Vec::with_capacity(raw.len() + 1),
            terminal: None,
        };
        let mut node = self.monitor.spec.initial;
        let mut remaining = self.monitor.holds();
        let mut last = None;
        let mut spent = 0;
        for (index, tag) in raw.iter().enumerate() {
            let id = self.window_id(index as u8)?;
            let sample = match tag {
                0 => None,
                1 | 2 => {
                    last = Some(id);
                    spent += 1;
                    Some(ReleasedBits(*tag == 2))
                }
                _ => return Err(corrupt()),
            };
            record.history.push(sample);
            let rule = self
                .monitor
                .rule(node, self.monitor.signal(sample))
                .ok_or_else(corrupt)?;
            let action = if index + 1 == raw.len() {
                Action::ALL
                    .get(usize::from(code))
                    .copied()
                    .ok_or_else(corrupt)?
            } else {
                Action::Hold
            };
            if rule.allowed(remaining) & action.bit() == 0 {
                return Err(corrupt());
            }
            if action == Action::Hold {
                node = rule.next.ok_or_else(corrupt)?;
                remaining = remaining.checked_sub(1).ok_or_else(corrupt)?;
            } else {
                record.terminal = Some((self.intent(id.tick, action), tail.get(1) == Some(&1)));
            }
        }
        // Includes padding, tick, key, acknowledgement and PWL1 checksum.
        if !record.windows.agrees(&self.service, last, spent) || record.encode()? != *bytes {
            return Err(corrupt());
        }
        let status = match record.terminal {
            None => Status::Open { ticks, remaining },
            Some((intent, false)) => Status::Pending(intent),
            Some((intent, true)) => Status::Done(intent),
        };
        Ok((record, node, status))
    }

    fn transact<T, E: From<StageError> + From<WindowError>>(
        &self,
        ledger: &mut TemporalLedger,
        change: impl FnOnce(&mut Record, u8, Status) -> Result<(bool, T), E>,
    ) -> Result<T, E> {
        if ledger.scope != self.scope {
            return Err(StageError::Binding.into());
        }
        let update = |generation: Option<u64>, bytes: &Payload| -> Result<_, E> {
            let (mut record, node, status) = self.restore(bytes)?;
            // Exactly one generation per tick, plus one for the terminal
            // acknowledgement. Mirror repairs never change the generation.
            let expected =
                record.history.len() as u64 + u64::from(matches!(status, Status::Done(_)));
            if generation.is_some_and(|g| g != expected) {
                return Err(corrupt().into());
            }
            let (write, value) = change(&mut record, node, status)?;
            Ok((if write { Some(record.encode()?) } else { None }, value))
        };
        match &mut ledger.store {
            Store::File(file) => file.transact_versioned(|g, bytes| update(Some(g), bytes)),
            Store::Memory(bytes) => {
                let (next, value) = update(None, bytes)?;
                if let Some(payload) = next {
                    **bytes = payload;
                }
                Ok(value)
            }
        }
    }

    // Hold the outbox lock first, then inspect or commit the local
    // destination. Only a verified receipt requests an acknowledgement.
    pub(super) fn delivery_transaction<T, E: From<StageError> + From<WindowError>>(
        &self,
        ledger: &mut TemporalLedger,
        change: impl FnOnce(Status) -> Result<(Option<PendingDelivery>, T), E>,
    ) -> Result<T, E> {
        if !matches!(ledger.store, Store::File(_)) {
            return Err(StageError::Binding.into());
        }
        self.transact(ledger, |record, _, status| {
            let (ack, value) = change(status)?;
            if let Some(intent) = ack {
                if status != Status::Pending(intent) {
                    return Err(StageError::Acknowledgement.into());
                }
                record.terminal = Some((intent, true));
            }
            Ok((ack.is_some(), value))
        })
    }

    /// Re-offer the same pending intent on restart or a lost response.
    pub fn status(&self, ledger: &mut TemporalLedger) -> Result<Status, StageError> {
        self.transact(ledger, |_, _, status| Ok((false, status)))
    }

    /// Mark the exact pending intent complete after independent confirmation.
    pub fn acknowledge(&self, ledger: &mut TemporalLedger, key: Digest) -> Result<(), StageError> {
        self.transact(ledger, |record, _, status| {
            let Status::Pending(intent) = status else {
                return Err(StageError::Acknowledgement);
            };
            if key != intent.key {
                return Err(StageError::Acknowledgement);
            }
            record.terminal = Some((intent, true));
            Ok((true, ()))
        })
    }

    pub fn tick(
        &self,
        ledger: &mut TemporalLedger,
        controller: &Controller,
        id: WindowId,
        sample: Option<&[u64]>,
        fuel: &mut Fuel,
    ) -> Result<Outcome, StageError> {
        self.tick_selected(ledger, &Fixed(controller), id, sample, fuel)
    }

    /// The selector runs under the stage lock, before examining this
    /// window. A rejected tick cannot mutate a committed checkpoint.
    pub fn tick_selected(
        &self,
        ledger: &mut TemporalLedger,
        selector: &dyn Selector,
        id: WindowId,
        sample: Option<&[u64]>,
        fuel: &mut Fuel,
    ) -> Result<Outcome, StageError> {
        self.transact(ledger, |record, node, status| {
            let Status::Open { ticks, remaining } = status else {
                return Err(StageError::Terminal);
            };
            if id != self.window_id(u8::try_from(ticks).map_err(|_| corrupt())?)? {
                return Err(StageError::Schedule);
            }
            record.history.reverse();
            let controller = selector.select(&record.history);
            record.history.reverse();
            if controller.monitor != self.monitor.id {
                return Err(StageError::Controller);
            }
            let reading = if let Some(values) = sample {
                let permit =
                    self.service
                        .permit(&mut record.windows, self.binding.grant.sink_id, id)?;
                let result = self.service.run_window(values, fuel, permit)?;
                let bit = result.values().next().ok_or_else(corrupt)?;
                Some(ReleasedBits(bit))
            } else {
                None
            };
            let signal = self.monitor.signal(reading);
            let rule = self.monitor.rule(node, signal).ok_or_else(corrupt)?;
            let action = controller
                .choose(node, remaining, signal)
                .ok_or(StageError::Controller)?;
            if rule.allowed(remaining) & action.bit() == 0 {
                return Err(StageError::Controller);
            }
            record.history.push(reading);
            let status = if action == Action::Hold {
                Status::Open {
                    ticks: ticks + 1,
                    remaining: remaining.checked_sub(1).ok_or_else(corrupt)?,
                }
            } else {
                let intent = self.intent(id.tick, action);
                record.terminal = Some((intent, false));
                Status::Pending(intent)
            };
            Ok((
                true,
                Outcome {
                    signal,
                    action,
                    controller_id: controller.id(),
                    status,
                },
            ))
        })
    }
}
