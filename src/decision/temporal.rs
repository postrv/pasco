//! A finite owner monitor over one admitted decision output. Controller
//! replacement is opt-in. Every open state and its deadline belong to the
//! host, including states that a particular candidate would never visit.
mod admission;
pub mod delivery;
pub mod evidence;
mod journal;
pub mod repair;
pub mod signalbook;
mod stage;
pub mod trial;

pub use admission::{AdmissionError, Controller, Limits, Usage, Violation};
pub use stage::{
    Binding, Outcome, PendingDelivery, ReleasedBits, Selector, Stage, StageError, Status,
    TemporalLedger,
};

use super::Decision;
use crate::digest::{Digest, Hasher};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum Signal {
    Healthy,
    Failed,
    Inconclusive,
}

impl Signal {
    pub const ALL: [Self; 3] = [Self::Healthy, Self::Failed, Self::Inconclusive];

    pub fn name(self) -> &'static str {
        match self {
            Self::Healthy => "healthy",
            Self::Failed => "failed",
            Self::Inconclusive => "inconclusive",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum Action {
    Hold = 0,
    Advance = 1,
    Rollback = 2,
    Pause = 3,
}

impl Action {
    pub const ALL: [Self; 4] = [Self::Hold, Self::Advance, Self::Rollback, Self::Pause];

    pub fn name(self) -> &'static str {
        match self {
            Self::Hold => "hold",
            Self::Advance => "advance",
            Self::Rollback => "rollback",
            Self::Pause => "pause",
        }
    }

    pub(super) fn bit(self) -> u8 {
        1 << self as u8
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Rule {
    pub mask: u8,
    pub next: Option<u8>,
}

impl Rule {
    fn allowed(self, remaining: u8) -> u8 {
        if remaining == 0 && self.mask & Action::Hold.bit() != 0 {
            (self.mask & !Action::Hold.bit()) | Action::Pause.bit()
        } else {
            self.mask
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Choice {
    pub regular: Action,
    pub deadline: Action,
}

#[derive(Debug)]
pub(super) struct Node {
    pub name: String,
    pub rules: [Rule; 3],
}

#[derive(Debug)]
pub(super) struct Spec {
    pub name: String,
    pub recipient: String,
    pub output: String,
    pub failed_when: bool,
    pub holds: u8,
    pub initial: u8,
    pub nodes: Vec<Node>,
    pub composition: Option<signalbook::Composition>,
}

/// Compiled, immutable owner contract. The monitor ID also commits to the
/// typed decision and signal polarity. Approve it independently of the plan.
#[derive(Debug)]
pub struct TemporalMonitor {
    sensor: Decision,
    spec: Spec,
    id: Digest,
}

pub(super) fn bind(sensor: &Decision, spec: &Spec) -> Result<Digest, String> {
    if !sensor
        .outputs()
        .eq([(spec.recipient.as_str(), spec.output.as_str())])
        || spec.recipient == "owner"
    {
        return Err("expected a single external sensor output matching the monitor".into());
    }
    let window = sensor.window_policy();
    if !window.disjoint
        || window.cadence.is_none()
        || window
            .budget
            .is_none_or(|limit| limit <= u64::from(spec.holds))
    {
        return Err("monitor requires disjoint fixed-cadence windows and a budget for every tick including the deadline".into());
    }
    // Both explicit and generated nodes use lexicographic name order.
    // Keep the existing v1 pins for every explicit table.
    let mut hash = Hasher::new();
    if let Some(recipe) = &spec.composition {
        hash.update(b"Pasco Signalbook composition v1\0");
        recipe.bind(&mut hash);
    } else {
        hash.update(b"Pasco temporal monitor v1\0");
    }
    hash.update(sensor.contract_id().as_bytes());
    for s in [&spec.name, &spec.recipient, &spec.output] {
        hash.update(&[s.len() as u8]);
        hash.update(s.as_bytes());
    }
    hash.update(&[
        u8::from(spec.failed_when),
        spec.holds,
        spec.initial,
        spec.nodes.len() as u8,
    ]);
    for node in &spec.nodes {
        hash.update(&[node.name.len() as u8]);
        hash.update(node.name.as_bytes());
        for rule in node.rules {
            hash.update(&[rule.mask, rule.next.unwrap_or(u8::MAX)]);
        }
    }
    Ok(hash.finalize())
}

impl TemporalMonitor {
    pub fn compile(source: &str) -> Result<Self, String> {
        let (sensor, monitor) = Decision::checked_sensor(source).map_err(|e| e.message)?;
        let (spec, id) = monitor.ok_or("expected monitor after sensor service")?;
        Ok(Self { sensor, spec, id })
    }

    pub fn monitor_id(&self) -> Digest {
        self.id
    }
    pub fn sensor(&self) -> &Decision {
        &self.sensor
    }
    pub fn recipient(&self) -> &str {
        &self.spec.recipient
    }
    pub fn holds(&self) -> u8 {
        self.spec.holds
    }

    fn rule(&self, node: u8, signal: Signal) -> Option<Rule> {
        self.spec
            .nodes
            .get(usize::from(node))?
            .rules
            .get(signal as usize)
            .copied()
    }

    fn signal(&self, reading: Option<ReleasedBits>) -> Signal {
        match reading {
            None => Signal::Inconclusive,
            Some(bit) if bit.value() == self.spec.failed_when => Signal::Failed,
            Some(_) => Signal::Healthy,
        }
    }
}
