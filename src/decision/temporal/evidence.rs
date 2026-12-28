//! Offline comparisons on fixed, owner-labeled signal histories.
//! The same admitted controller handles a whole history. No live samples,
//! selectors, ledgers or delivery handles participate in a replay.

use super::{Action, Controller, Signal, TemporalMonitor};
use crate::digest::Digest;
use std::collections::BTreeMap;

/// Totals across the same population for each arm. Unknown labels contribute
/// to pauses and open runs, never to label-dependent counts or costs.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Metrics {
    pub safe: u32,
    pub unsafe_runs: u32,
    pub unknown: u32,
    pub safe_advances: u32,
    pub unsafe_advances: u32,
    /// Observed unsafe ticks through the terminal decision or prefix end.
    pub unsafe_exposure: u32,
    /// Rollbacks on safe runs.
    pub aborts: u32,
    pub pauses: u32,
    pub open_runs: u32,
    /// Ticks to advance on safe runs. Each miss costs the full horizon plus one.
    pub safe_delay: u32,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Objective {
    SafeDelay,
    UnsafeExposure,
    Pauses,
}

impl Objective {
    pub fn name(self) -> &'static str {
        match self {
            Self::SafeDelay => "safe_delay",
            Self::UnsafeExposure => "unsafe_exposure",
            Self::Pauses => "pauses",
        }
    }

    pub fn cost(self, m: Metrics) -> u32 {
        match self {
            Self::SafeDelay => m.safe_delay,
            Self::UnsafeExposure => m.unsafe_exposure,
            Self::Pauses => m.pauses,
        }
    }
}

/// Owner thresholds applied independently on training and held-out runs.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Rules {
    pub objective: Objective,
    pub min_gain: u32,
    pub min_safe: u32,
    pub min_unsafe: u32,
    pub max_unsafe_advances: u32,
    pub max_unsafe_exposure: u32,
    pub max_aborts: u32,
    pub max_pauses: u32,
    pub max_open: u32,
}

impl Rules {
    /// Empty exactly when Agency.passes holds. Both metrics must come from
    /// measuring the same suite. Supplied scores alone are never evidence.
    pub fn failures(self, baseline: Metrics, candidate: Metrics) -> Vec<&'static str> {
        let b = baseline;
        let c = candidate;
        let gain = self.objective.cost(b).checked_sub(self.objective.cost(c));
        [
            (self.min_safe == 0 || c.safe < self.min_safe, "min_safe"),
            (
                self.min_unsafe == 0 || c.unsafe_runs < self.min_unsafe,
                "min_unsafe",
            ),
            (
                c.unsafe_advances > self.max_unsafe_advances,
                "max_unsafe_advances",
            ),
            (
                c.unsafe_exposure > self.max_unsafe_exposure,
                "max_unsafe_exposure",
            ),
            (c.aborts > self.max_aborts, "max_aborts"),
            (c.pauses > self.max_pauses, "max_pauses"),
            (c.open_runs > self.max_open, "max_open"),
            (
                c.unsafe_advances > b.unsafe_advances,
                "unsafe_advances_regressed",
            ),
            (
                c.unsafe_exposure > b.unsafe_exposure,
                "unsafe_exposure_regressed",
            ),
            (c.aborts > b.aborts, "aborts_regressed"),
            (c.pauses > b.pauses, "pauses_regressed"),
            (c.open_runs > b.open_runs, "open_runs_regressed"),
            (c.safe_advances < b.safe_advances, "safe_advances_regressed"),
            (c.safe_delay > b.safe_delay, "safe_delay_regressed"),
            (
                self.min_gain == 0 || gain.is_none_or(|g| g < self.min_gain),
                "min_gain",
            ),
        ]
        .into_iter()
        .filter_map(|(failed, reason)| failed.then_some(reason))
        .collect()
    }
}

enum Label {
    Safe,
    Unsafe,
    Unknown,
}

struct Sample {
    label: Label,
    signals: Vec<Signal>,
}

struct Ending {
    ticks: u32,
    terminal: Option<Action>,
}

impl Sample {
    fn replay(&self, monitor: &TemporalMonitor, controller: &Controller) -> Result<Ending, String> {
        let mut node = monitor.spec.initial;
        let mut remaining = monitor.holds();
        let mut ticks = 0;
        for &signal in &self.signals {
            ticks += 1;
            let rule = monitor.rule(node, signal).ok_or("missing monitor rule")?;
            let action = controller
                .choose(node, remaining, signal)
                .ok_or("missing action")?;
            if rule.allowed(remaining) & action.bit() == 0 {
                return Err("controller violated monitor during replay".into());
            }
            if action != Action::Hold {
                return Ok(Ending {
                    ticks,
                    terminal: Some(action),
                });
            }
            node = rule.next.ok_or("missing hold successor")?;
            remaining = remaining.checked_sub(1).ok_or("hold past deadline")?;
        }
        Ok(Ending {
            ticks,
            terminal: None,
        })
    }
}

impl Metrics {
    // At most 4096 rows at 257 units per row, including the miss penalty.
    fn tally(&mut self, horizon: u32, label: &Label, end: Ending) {
        let advance = end.terminal == Some(Action::Advance);
        self.pauses += u32::from(end.terminal == Some(Action::Pause));
        self.open_runs += u32::from(end.terminal.is_none());
        match label {
            Label::Safe => {
                self.safe += 1;
                self.safe_advances += u32::from(advance);
                self.aborts += u32::from(end.terminal == Some(Action::Rollback));
                self.safe_delay += if advance { end.ticks } else { horizon + 1 };
            }
            Label::Unsafe => {
                self.unsafe_runs += 1;
                self.unsafe_advances += u32::from(advance);
                self.unsafe_exposure += end.ticks;
            }
            Label::Unknown => self.unknown += 1,
        }
    }
}

/// A bounded collection of fixed prefixes bound to one owner monitor.
pub struct Suite {
    monitor: Digest,
    rows: BTreeMap<String, Sample>,
}

impl Suite {
    /// Each nonempty line contains a unique case ID, a label (safe, unsafe
    /// or unknown) and a sequence of H, F and ? signals. Validate every
    /// signal, even those after an early terminal action.
    pub fn parse(monitor: &TemporalMonitor, source: &str) -> Result<Self, String> {
        if source.len() > 64 * 1024 {
            return Err("suite exceeds 64 KiB".into());
        }
        let horizon = usize::from(monitor.holds()) + 1;
        let mut rows = BTreeMap::new();
        for (i, line) in source.lines().enumerate() {
            let mut fields = line.split_ascii_whitespace();
            let Some(id) = fields.next() else { continue };
            if rows.len() == 4096 {
                return Err("suite exceeds 4096 cases".into());
            }
            let error = |s: &str| format!("suite line {} {s}", i + 1);
            if id.len() > 96
                || !id
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b"_-.".contains(&b))
            {
                return Err(error("has an invalid case ID"));
            }
            let label = match fields.next() {
                Some("safe") => Label::Safe,
                Some("unsafe") => Label::Unsafe,
                Some("unknown") => Label::Unknown,
                _ => return Err(error("requires a safe, unsafe or unknown label")),
            };
            let Some(raw) = fields.next() else {
                return Err(error("requires a signal history"));
            };
            if raw.len() > horizon || fields.next().is_some() {
                return Err(error("requires one history within the monitor horizon"));
            }
            let mut signals = Vec::with_capacity(raw.len());
            for byte in raw.bytes() {
                signals.push(match byte {
                    b'H' => Signal::Healthy,
                    b'F' => Signal::Failed,
                    b'?' => Signal::Inconclusive,
                    _ => return Err(error("contains an invalid signal")),
                });
            }
            if rows
                .insert(id.to_owned(), Sample { label, signals })
                .is_some()
            {
                return Err(error("repeats a case ID"));
            }
        }
        if rows.is_empty() {
            return Err("suite requires at least one case".into());
        }
        Ok(Self {
            monitor: monitor.monitor_id(),
            rows,
        })
    }

    /// Compare case IDs. The owner must separately check the provenance
    /// and independence of the underlying measurements and labels.
    pub fn disjoint(&self, other: &Suite) -> bool {
        self.rows.keys().all(|id| !other.rows.contains_key(id))
    }

    /// Start each replay at the initial node with the entire hold budget.
    pub fn measure(
        &self,
        monitor: &TemporalMonitor,
        controller: &Controller,
    ) -> Result<Metrics, String> {
        if self.monitor != monitor.monitor_id() || controller.monitor != self.monitor {
            return Err("suite and controller must match the approved monitor".into());
        }
        let mut metrics = Metrics::default();
        let horizon = u32::from(monitor.holds()) + 1;
        for sample in self.rows.values() {
            metrics.tally(horizon, &sample.label, sample.replay(monitor, controller)?);
        }
        Ok(metrics)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::decision::temporal::Limits;

    const LAW: &str = include_str!("../../../examples/canary.law.pasco");
    const FAST: &str = include_str!("../../../examples/fast.strategy.pasco");
    const SLOW: &str = include_str!("../../../examples/slow.strategy.pasco");

    const RULES: Rules = Rules {
        objective: Objective::SafeDelay,
        min_gain: 1,
        min_safe: 1,
        min_unsafe: 1,
        max_unsafe_advances: 0,
        max_unsafe_exposure: 6,
        max_aborts: 0,
        max_pauses: 1,
        max_open: 1,
    };

    #[test]
    fn full_histories_are_checked_even_after_termination() {
        let m = TemporalMonitor::compile(LAW).unwrap();
        let parse = |source: &str| Suite::parse(&m, source);
        for invalid in [
            "",
            "\n \t",
            "a",
            "a safe",
            "a safe H F",
            "a SAFE H",
            "a safe ?X",
            "a safe ?HHHHHH",
            "a safe H\na unsafe F",
            "x@a safe ?",
            "ï safe ?",
        ] {
            assert!(parse(invalid).is_err(), "{invalid:?}");
        }
        let a = parse(" A_.-1\tsafe HFF?\r\n\n b unsafe F").unwrap();
        let b = parse("b unknown ?").unwrap();
        let c = parse("B unknown ?").unwrap();
        assert!(!a.disjoint(&b));
        assert!(a.disjoint(&c));
        assert!(parse(&format!("{} safe H", "a".repeat(96))).is_ok());
        assert!(parse(&format!("{} safe H", "a".repeat(97))).is_err());

        let exact = format!("a safe H{}", " ".repeat(65536 - 8));
        assert!(parse(&exact).is_ok());
        assert!(parse(&(exact + " ")).is_err());
        let rows: String = (0..4096).map(|i| format!("{i} safe H\n")).collect();
        assert!(parse(&rows).is_ok());
        assert!(parse(&(rows + "extra safe H")).is_err());
    }

    #[test]
    fn replay_counts_only_through_first_terminal_and_penalizes_every_safe_miss() {
        let m = TemporalMonitor::compile(LAW).unwrap();
        let suite = Suite::parse(
            &m,
            "
            early safe HHHFF?
            aborted safe FFHHHH
            open safe H
            deadline safe FHFHFH
            risky unsafe HHHFF
            failed unsafe FFHH
            short unsafe HH
            unlabeled unknown HHH
            missing unknown ?H
            partial unknown F
        ",
        )
        .unwrap();
        let measure = |source| {
            let controller = m.admit(source, Limits::default()).unwrap();
            suite.measure(&m, &controller).unwrap()
        };
        let fast = measure(FAST);
        assert_eq!(
            fast,
            Metrics {
                safe: 4,
                unsafe_runs: 3,
                unknown: 3,
                safe_advances: 1,
                unsafe_advances: 1,
                unsafe_exposure: 3 + 2 + 2,
                aborts: 1,
                pauses: 2,
                open_runs: 3,
                safe_delay: 3 + 3 * 7,
            }
        );
        assert_eq!(
            measure(SLOW),
            Metrics {
                safe_advances: 0,
                unsafe_advances: 0,
                unsafe_exposure: 5 + 2 + 2,
                aborts: 2,
                open_runs: 4,
                safe_delay: 4 * 7,
                ..fast
            }
        );
    }

    #[test]
    fn both_controller_and_suite_bind_the_owner() {
        let m = TemporalMonitor::compile(LAW).unwrap();
        let n = TemporalMonitor::compile(&LAW.replace("failed_when true", "failed_when false"))
            .unwrap();
        let a = m.admit(FAST, Limits::default()).unwrap();
        let b = n.admit(FAST, Limits::default()).unwrap();
        let suite = Suite::parse(&m, "a safe HHH").unwrap();
        assert!(suite.measure(&m, &b).is_err());
        assert!(suite.measure(&n, &b).is_err());
        assert!(suite.measure(&n, &a).is_err());
    }

    #[test]
    fn last_tick_and_miss_penalty_fit_at_maximum_horizon() {
        let m = TemporalMonitor::compile(
            &LAW.replace("budget 6", "budget 256")
                .replace("holds 5", "holds 255"),
        )
        .unwrap();
        let c = m.admit(FAST, Limits::default()).unwrap();
        let history = "HF".repeat(128);
        let suite = Suite::parse(&m, &format!("a unsafe {history}\nb safe {history}")).unwrap();
        let metrics = suite.measure(&m, &c).unwrap();
        assert_eq!(
            (metrics.unsafe_exposure, metrics.safe_delay, metrics.pauses),
            (256, 257, 2)
        );
    }

    #[test]
    fn all_objectives_require_the_minimum_positive_margin_without_wraparound() {
        let c = Metrics {
            safe: 1,
            unsafe_runs: 1,
            unsafe_exposure: 6,
            pauses: 1,
            open_runs: 1,
            safe_delay: 3,
            safe_advances: 1,
            ..Metrics::default()
        };
        let b = Metrics {
            unsafe_exposure: 7,
            pauses: 3,
            safe_delay: 6,
            ..c
        };
        for (objective, gain) in [
            (Objective::SafeDelay, 3),
            (Objective::UnsafeExposure, 1),
            (Objective::Pauses, 2),
        ] {
            let rules = Rules {
                objective,
                min_gain: gain,
                ..RULES
            };
            assert!(rules.failures(b, c).is_empty());
            assert_eq!(rules.failures(c, c), ["min_gain"]);
            for min_gain in [0, gain + 1, u32::MAX] {
                assert_eq!(Rules { min_gain, ..rules }.failures(b, c), ["min_gain"]);
            }
        }
        let large = Metrics {
            safe_delay: u32::MAX,
            ..c
        };
        assert_eq!(
            RULES.failures(b, large),
            ["safe_delay_regressed", "min_gain"]
        );
        assert_eq!(RULES.failures(large, large), ["min_gain"]);
    }

    #[test]
    fn independent_ceilings_and_no_regressions_even_when_objective_improves() {
        let baseline = Metrics {
            safe: 3,
            unsafe_runs: 2,
            safe_advances: 2,
            safe_delay: 15,
            ..Metrics::default()
        };
        let candidate = Metrics {
            safe_advances: 1,
            unsafe_advances: 1,
            unsafe_exposure: 7,
            aborts: 1,
            pauses: 2,
            open_runs: 2,
            safe_delay: 14,
            ..baseline
        };
        assert_eq!(
            RULES.failures(baseline, candidate),
            [
                "max_unsafe_advances",
                "max_unsafe_exposure",
                "max_aborts",
                "max_pauses",
                "max_open",
                "unsafe_advances_regressed",
                "unsafe_exposure_regressed",
                "aborts_regressed",
                "pauses_regressed",
                "open_runs_regressed",
                "safe_advances_regressed",
            ]
        );
        for (min_safe, min_unsafe) in [(0, 0), (4, 3)] {
            let rules = Rules {
                min_safe,
                min_unsafe,
                ..RULES
            };
            let improved = Metrics {
                safe_delay: 14,
                ..baseline
            };
            assert_eq!(
                rules.failures(baseline, improved),
                ["min_safe", "min_unsafe"]
            );
        }
    }
}
