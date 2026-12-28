//! Owner-controlled comparisons. Search ends before a holdout is
//! supplied. Only the best eligible training entry survives a round.
use super::evidence::{Metrics, Objective, Rules, Suite};
use super::{AdmissionError, Controller, Limits, TemporalMonitor, Usage, Violation, repair};
use crate::digest::{Digest, sha256};
use crate::frontend::MAX_SOURCE;
use std::fmt;

pub const MAX_ATTEMPTS: usize = 512;
const MAX_EDGES: usize = MAX_ATTEMPTS * 64 * 256 * 3;

/// Pin the owner file separately from any challenger submission.
#[derive(Debug, Clone, Copy)]
pub struct Policy {
    pub monitor: Digest,
    pub baseline: Digest,
    pub training: Digest,
    pub holdout: Digest,
    pub rules: Rules,
    pub attempts: usize,
    pub edges: usize,
}

fn pinned(text: &str, digest: Digest, what: &str) -> Result<(), String> {
    if text.len() > MAX_SOURCE || sha256(text.as_bytes()) != digest {
        return Err(format!("expected pinned {what} within 64 KiB"));
    }
    Ok(())
}

impl Policy {
    /// Fixed field order with no implicit defaults.
    pub fn parse(text: &str, pin: Digest) -> Result<Self, String> {
        pinned(text, pin, "trial")?;
        let mut words = text.split_ascii_whitespace();
        let mut field = |key: &str| {
            if words.next() != Some(key) {
                return Err(format!("expected trial field {key}"));
            }
            words
                .next()
                .ok_or_else(|| format!("missing value for {key}"))
        };
        if field("trial")? != "v1" {
            return Err("expected trial v1".into());
        }
        let monitor = field("monitor")?.parse()?;
        let baseline = field("baseline")?.parse()?;
        let training = field("training")?.parse()?;
        let holdout = field("holdout")?.parse()?;
        if training == holdout {
            return Err("training and holdout must be distinct".into());
        }
        let objective = match field("objective")? {
            "safe_delay" => Objective::SafeDelay,
            "unsafe_exposure" => Objective::UnsafeExposure,
            "pauses" => Objective::Pauses,
            _ => return Err("unknown trial objective".into()),
        };
        let mut number = |name| {
            let value = field(name)?;
            value
                .bytes()
                .all(|b| b.is_ascii_digit())
                .then(|| value.parse::<u32>().ok())
                .flatten()
                .ok_or_else(|| format!("expected u32 for {name}"))
        };
        let rules = Rules {
            objective,
            min_gain: number("min_gain")?,
            min_safe: number("min_safe")?,
            min_unsafe: number("min_unsafe")?,
            max_unsafe_advances: number("max_unsafe_advances")?,
            max_unsafe_exposure: number("max_unsafe_exposure")?,
            max_aborts: number("max_aborts")?,
            max_pauses: number("max_pauses")?,
            max_open: number("max_open")?,
        };
        if rules.min_safe == 0 || rules.min_unsafe == 0 || rules.min_gain == 0 {
            return Err("min_safe, min_unsafe and min_gain must be positive".into());
        }
        let attempts = number("attempts")? as usize;
        let edges = number("edges")? as usize;
        if !(1..=MAX_ATTEMPTS).contains(&attempts) || !(1..=MAX_EDGES).contains(&edges) {
            return Err(format!(
                "expected 1..={MAX_ATTEMPTS} attempts and 1..={MAX_EDGES} edges"
            ));
        }
        if words.next().is_some() {
            return Err("unexpected trailing trial fields".into());
        }
        Ok(Self {
            monitor,
            baseline,
            training,
            holdout,
            rules,
            attempts,
            edges,
        })
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum TrialError {
    Invalid(String),
    Exhausted(&'static str),
}
impl fmt::Display for TrialError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Invalid(s) => f.write_str(s),
            Self::Exhausted(resource) => write!(f, "unknown, exhausted trial {resource}"),
        }
    }
}
impl std::error::Error for TrialError {}
impl From<String> for TrialError {
    fn from(s: String) -> Self {
        Self::Invalid(s)
    }
}

/// An unsafe table gets a witness and no score. An admitted table may
/// still fail one or more adoption criteria.
#[derive(Debug)]
pub enum Submission {
    Unsafe {
        witness: Violation,
        used: Usage,
    },
    Admitted {
        id: Digest,
        used: Usage,
        metrics: Metrics,
        failures: Vec<&'static str>,
    },
}

struct Leader {
    controller: Controller,
    attempt: usize,
    metrics: Metrics,
}

/// Holdout results for the sole training finalist. Attempts are one-based.
#[derive(Debug)]
pub struct Evaluation {
    pub attempt: usize,
    pub id: Digest,
    pub baseline: Metrics,
    pub candidate: Metrics,
    pub failures: Vec<&'static str>,
}

/// Read-only evidence for owner review. No deployment or delivery handle.
#[derive(Debug)]
pub struct Review {
    pub evaluation: Option<Evaluation>,
    recommendation: Option<String>,
}
impl Review {
    /// A freshly rendered strategy, with no untrusted comments or names.
    pub fn recommended_source(&self) -> Option<&str> {
        self.recommendation.as_deref()
    }
}

/// The bounded training phase. Keep its inputs and reports private to the
/// owner. Only a disputed public action mask goes back to a guest.
pub struct Trial<'a> {
    monitor: &'a TemporalMonitor,
    policy: Policy,
    baseline: Controller,
    training: Suite,
    reference: Metrics,
    attempts: usize,
    edges: usize,
    leader: Option<Leader>,
    failed: bool,
}

impl<'a> Trial<'a> {
    pub fn start(
        monitor: &'a TemporalMonitor,
        baseline: &str,
        policy: &str,
        pin: Digest,
        training: &str,
    ) -> Result<Self, TrialError> {
        let policy = Policy::parse(policy, pin)?;
        if policy.monitor != monitor.monitor_id() {
            return Err(TrialError::Invalid(
                "monitor differs from approved trial".into(),
            ));
        }
        let baseline = monitor
            .admit(baseline, Limits::default())
            .map_err(|e| format!("invalid baseline: {e}"))?;
        if baseline.id() != policy.baseline {
            return Err(TrialError::Invalid(
                "baseline differs from approved trial".into(),
            ));
        }
        pinned(training, policy.training, "training data")?;
        let training = Suite::parse(monitor, training)?;
        let reference = training.measure(monitor, &baseline)?;
        Ok(Self {
            monitor,
            policy,
            baseline,
            training,
            reference,
            attempts: 0,
            edges: 0,
            leader: None,
            failed: false,
        })
    }

    pub fn policy(&self) -> Policy {
        self.policy
    }
    pub fn baseline_metrics(&self) -> Metrics {
        self.reference
    }
    pub fn attempts(&self) -> usize {
        self.attempts
    }
    pub fn edges(&self) -> usize {
        self.edges
    }

    /// Charge every challenger, including each unsuccessful repair.
    /// An invalid or incomplete check permanently invalidates this run.
    pub fn submit(&mut self, source: &str) -> Result<Submission, TrialError> {
        self.ensure_valid()?;
        self.failed = true;
        if self.attempts == self.policy.attempts {
            return Err(TrialError::Exhausted("attempts"));
        }
        self.attempts += 1;
        let limits = Limits {
            edges: self.policy.edges - self.edges,
            ..Limits::default()
        };
        let controller = match self.monitor.admit(source, limits) {
            Err(AdmissionError::Invalid(e)) => return Err(TrialError::Invalid(e)),
            Err(AdmissionError::Unknown { resource, used }) => {
                self.edges += used.edges;
                return Err(TrialError::Exhausted(resource));
            }
            Err(AdmissionError::Unsafe { witness, used }) => {
                self.edges += used.edges;
                self.failed = false;
                return Ok(Submission::Unsafe { witness, used });
            }
            Ok(c) => c,
        };
        let used = controller.usage();
        let id = controller.id();
        self.edges += used.edges;
        let metrics = self.training.measure(self.monitor, &controller)?;
        let rules = self.policy.rules;
        let failures = rules.failures(self.reference, metrics);
        let cost = |m| rules.objective.cost(m);
        if failures.is_empty()
            && self
                .leader
                .as_ref()
                .is_none_or(|l| cost(metrics) < cost(l.metrics))
        {
            self.leader = Some(Leader {
                controller,
                attempt: self.attempts,
                metrics,
            });
        }
        self.failed = false;
        Ok(Submission::Admitted {
            id,
            used,
            metrics,
            failures,
        })
    }

    fn ensure_valid(&self) -> Result<(), TrialError> {
        if self.failed {
            return Err(TrialError::Invalid(
                "trial invalidated by previous error".into(),
            ));
        }
        Ok(())
    }

    /// Consume the search before examining a pinned, disjoint holdout.
    /// No fallback to a different controller is possible after a veto.
    pub fn finish(self, holdout: &str) -> Result<Review, TrialError> {
        self.ensure_valid()?;
        pinned(holdout, self.policy.holdout, "holdout")?;
        let test = Suite::parse(self.monitor, holdout)?;
        if !test.disjoint(&self.training) {
            return Err(TrialError::Invalid(
                "case ID appears in training and holdout".into(),
            ));
        }
        let Some(Leader {
            controller,
            attempt,
            ..
        }) = self.leader
        else {
            return Ok(Review {
                evaluation: None,
                recommendation: None,
            });
        };
        let baseline = test.measure(self.monitor, &self.baseline)?;
        let candidate = test.measure(self.monitor, &controller)?;
        let failures = self.policy.rules.failures(baseline, candidate);
        let recommendation = if failures.is_empty() {
            let actions = controller
                .choices
                .iter()
                .flatten()
                .flat_map(|choice| [choice.regular, choice.deadline]);
            Some(repair::render(self.monitor, actions)?)
        } else {
            None
        };
        Ok(Review {
            evaluation: Some(Evaluation {
                attempt,
                id: controller.id(),
                baseline,
                candidate,
                failures,
            }),
            recommendation,
        })
    }
}
