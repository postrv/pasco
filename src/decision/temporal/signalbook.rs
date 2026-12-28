//! Signalbook composition. A declared output feeds a bounded streak and
//! deadline. Stage checks the physical price on every preparation. The
//! independent receiver grant can narrow the owner's terminal actions.
//!
//! See `proofs/Streak.lean` for the history rule and `proofs/Signalbook.lean`
//! for the typed contract across plan changes and controller swaps.
use super::{Action, Choice, Node, Rule, TemporalMonitor};
use crate::digest::Hasher;
use std::collections::BTreeMap;

/// Validated recipe from a `compose` declaration. Counts are consecutive,
/// including the current window. The work ceiling covers all sensor windows
/// of a stage, including the final tick.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Composition {
    minimum: u8,
    maximum: u8,
    failures: u8,
    work: u64,
    mask: u8,
}

// A node can have at most one nonzero counter. Every hold changes that
// counter or starts the opposite streak at one. Neither terminal threshold
// needs a node, since the stage cannot hold on reaching it.
#[derive(Clone, Copy)]
struct Counts {
    healthy: u8,
    failed: u8,
}

impl Composition {
    pub(in crate::decision) fn new(
        minimum: u8,
        maximum: u8,
        failures: u8,
        work: u64,
        effects: &[Action],
    ) -> Result<Self, &'static str> {
        if minimum == 0 || minimum > maximum || failures == 0 {
            return Err("expected positive streaks and minimum <= maximum");
        }
        if u16::from(maximum) + u16::from(failures) > 65 {
            return Err("streak requires more than 64 states");
        }
        if effects.is_empty() {
            return Err("expected a terminal action");
        }
        let mut mask = 0;
        for action in effects {
            if *action == Action::Hold || action.bit() & mask != 0 {
                return Err("expected distinct terminal actions");
            }
            mask |= action.bit();
        }
        Ok(Self {
            minimum,
            maximum,
            failures,
            work,
            mask,
        })
    }

    pub fn minimum(&self) -> u8 {
        self.minimum
    }
    pub fn maximum(&self) -> u8 {
        self.maximum
    }
    pub fn failures(&self) -> u8 {
        self.failures
    }
    pub fn work_limit(&self) -> u64 {
        self.work
    }

    /// Canonical order. A permitted controller action can still be withheld
    /// when it is absent from the independent grant or this ceiling.
    pub fn effects(&self) -> impl Iterator<Item = Action> {
        Action::ALL.into_iter().filter(|a| a.bit() & self.mask != 0)
    }

    pub(super) fn covers(&self, mask: u8) -> bool {
        mask & !self.mask == 0
    }

    pub(super) fn bind(&self, hash: &mut Hasher) {
        hash.update(&[self.minimum, self.maximum, self.failures, self.mask]);
        hash.update(&self.work.to_le_bytes());
    }

    // PTQ1 numbers all nodes in bytewise name order. Use that same
    // order for explicit tables, generated rules and threshold proposals.
    fn counts(&self) -> BTreeMap<String, Counts> {
        let mut rows = BTreeMap::new();
        rows.insert(
            "fresh".into(),
            Counts {
                healthy: 0,
                failed: 0,
            },
        );
        for healthy in 1..self.maximum {
            rows.insert(format!("healthy{healthy}"), Counts { healthy, failed: 0 });
        }
        for failed in 1..self.failures {
            rows.insert(format!("failed{failed}"), Counts { healthy: 0, failed });
        }
        rows
    }

    pub(in crate::decision) fn nodes(&self) -> Result<(u8, Vec<Node>), &'static str> {
        let rows = self.counts();
        let ids: BTreeMap<_, _> = rows
            .keys()
            .enumerate()
            .map(|(index, name)| (name.as_str(), index as u8))
            .collect();
        let id = |name: &str| {
            ids.get(name)
                .copied()
                .ok_or("missing generated streak node")
        };
        let terminal = |a: Action| Rule {
            mask: a.bit(),
            next: None,
        };
        let mut nodes = Vec::with_capacity(rows.len());
        for (name, s) in &rows {
            let healthy = s.healthy + 1;
            let failed = s.failed + 1;
            let pass = if healthy >= self.maximum {
                terminal(Action::Advance)
            } else {
                let mut mask = Action::Hold.bit();
                if healthy >= self.minimum {
                    mask |= Action::Advance.bit();
                }
                Rule {
                    mask,
                    next: Some(id(&format!("healthy{healthy}"))?),
                }
            };
            let fail = if failed >= self.failures {
                terminal(Action::Rollback)
            } else {
                Rule {
                    mask: Action::Hold.bit(),
                    next: Some(id(&format!("failed{failed}"))?),
                }
            };
            nodes.push(Node {
                name: name.clone(),
                rules: [pass, fail, terminal(Action::Pause)],
            });
        }
        Ok((id("fresh")?, nodes))
    }

    // Expand the convenience syntax to an ordinary proposed table. The
    // independent closure check still runs, even for generated controllers.
    pub(in crate::decision) fn choices(
        &self,
        threshold: u8,
    ) -> Result<Vec<[Choice; 3]>, &'static str> {
        if !(self.minimum..=self.maximum).contains(&threshold) {
            return Err("advance threshold outside the declared healthy streak interval");
        }
        let fixed = |a| Choice {
            regular: a,
            deadline: a,
        };
        let wait = Choice {
            regular: Action::Hold,
            deadline: Action::Pause,
        };
        Ok(self
            .counts()
            .into_values()
            .map(|s| {
                [
                    if s.healthy + 1 >= threshold {
                        fixed(Action::Advance)
                    } else {
                        wait
                    },
                    if s.failed + 1 >= self.failures {
                        fixed(Action::Rollback)
                    } else {
                        wait
                    },
                    fixed(Action::Pause),
                ]
            })
            .collect())
    }
}

impl TemporalMonitor {
    /// Explicit monitor tables have no composition declaration.
    pub fn composition(&self) -> Option<&Composition> {
        self.spec.composition.as_ref()
    }

    pub fn output(&self) -> &str {
        &self.spec.output
    }
    pub fn failed_when(&self) -> bool {
        self.spec.failed_when
    }
    pub fn ticks(&self) -> u16 {
        u16::from(self.spec.holds) + 1
    }
}

/// Exact physical artifacts and their independently approved SHA-256 pins.
/// The effect approval includes the expected composed monitor identity.
pub struct Artifacts<'a> {
    pub plan: &'a [u8],
    pub plan_pin: crate::digest::Digest,
    pub effects: &'a str,
    pub effects_pin: crate::digest::Digest,
}

/// A successful preflight carries the very plan and table that passed.
/// No files, samples or delivery permits are acquired by composition.
pub struct Linked<'m> {
    stage: super::Stage<'m>,
    grant: super::delivery::Grant,
    controller: super::Controller,
}

impl<'m> Linked<'m> {
    pub fn stage(&self) -> &super::Stage<'m> {
        &self.stage
    }
    pub fn grant(&self) -> &super::delivery::Grant {
        &self.grant
    }
    pub fn controller(&self) -> &super::Controller {
        &self.controller
    }
    pub fn binding(&self) -> &super::Binding {
        self.stage.binding()
    }

    /// Move the admitted values directly into a trusted delivery host.
    pub fn into_parts(self) -> (super::Stage<'m>, super::delivery::Grant, super::Controller) {
        (self.stage, self.grant, self.controller)
    }
}

#[derive(Debug)]
pub enum LinkError {
    MissingComposition,
    Artifacts(super::delivery::DeliveryError),
    Controller(super::AdmissionError),
}

impl std::fmt::Display for LinkError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::MissingComposition => {
                f.write_str("expected a compose declaration after the service")
            }
            Self::Artifacts(e) => e.fmt(f),
            Self::Controller(e) => e.fmt(f),
        }
    }
}
impl std::error::Error for LinkError {}

impl TemporalMonitor {
    /// Check an entire composition before opening any durable state. Host
    /// approvals are checked before a controller receives a diagnostic.
    pub fn compose(
        &self,
        strategy: &str,
        artifacts: Artifacts<'_>,
        limits: super::Limits,
    ) -> Result<Linked<'_>, LinkError> {
        self.composition().ok_or(LinkError::MissingComposition)?;
        let (stage, grant) = super::delivery::Grant::prepare(
            self,
            artifacts.plan,
            artifacts.plan_pin,
            artifacts.effects,
            artifacts.effects_pin,
        )
        .map_err(LinkError::Artifacts)?;
        let controller = self
            .admit(strategy, limits)
            .map_err(LinkError::Controller)?;
        Ok(Linked {
            stage,
            grant,
            controller,
        })
    }
}
