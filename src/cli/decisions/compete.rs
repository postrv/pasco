//! A local, read-only strategy tournament. Every input is a bounded
//! snapshot. Guest processes exit before the held-out suite is opened.
use super::{Storage, plan_file::text};
use crate::cli::transport::Transport;
use pasco::decision::temporal::{
    TemporalMonitor,
    evidence::Metrics,
    repair::{MAX_REPLY, Repair},
    trial::{MAX_ATTEMPTS, Policy, Review, Submission, Trial, TrialError},
};
use pasco::diff::quote;
use pasco::digest::Digest;
use std::{
    collections::BTreeMap,
    fmt::Write as _,
    io::{self, Write},
    path::Path,
    process::ExitCode,
    time::{Duration, Instant},
};

enum Entry<'a> {
    Source(&'a str),
    Sandbox(&'a str),
}

struct Options<'a> {
    law: &'a str,
    baseline: &'a str,
    policy: &'a str,
    pin: Digest,
    train: &'a str,
    holdout: &'a str,
    output: Option<&'a str>,
    entries: Vec<Entry<'a>>,
}

impl<'a> Options<'a> {
    fn parse(args: &'a [String]) -> Result<Self, String> {
        let mut fields = BTreeMap::new();
        let mut entries = vec![];
        let (pairs, rest) = args.as_chunks::<2>();
        if !rest.is_empty() {
            return Err("expected flag and value pairs followed by optional --json".into());
        }
        for [flag, value] in pairs {
            let value = value.as_str();
            match flag.as_str() {
                "--strategy" => entries.push(Entry::Source(value)),
                "--sandbox" => entries.push(Entry::Sandbox(value)),
                "--law" | "--baseline" | "--trial" | "--expect-trial" | "--train" | "--holdout"
                | "--out" => {
                    if fields.insert(flag.as_str(), value).is_some() {
                        return Err(format!("duplicate {flag}"));
                    }
                }
                _ => return Err(format!("unknown trial option {flag}")),
            }
            if entries.len() > MAX_ATTEMPTS {
                return Err("too many entrants".into());
            }
        }
        if entries.is_empty() {
            return Err("expected --strategy FILE or --sandbox MODULE.wasm".into());
        }
        let get = |name| {
            fields
                .get(name)
                .copied()
                .ok_or_else(|| format!("expected {name}"))
        };
        Ok(Self {
            law: get("--law")?,
            baseline: get("--baseline")?,
            policy: get("--trial")?,
            pin: get("--expect-trial")?.parse()?,
            train: get("--train")?,
            holdout: get("--holdout")?,
            output: fields.get("--out").copied(),
            entries,
        })
    }
}

struct Report {
    pin: Digest,
    policy: Policy,
    baseline: Metrics,
    entries: Vec<(usize, Submission)>,
    edges: usize,
    review: Review,
}

fn run(args: &[String]) -> Result<Report, TrialError> {
    let opts = Options::parse(args)?;
    let monitor = TemporalMonitor::compile(&text(opts.law)?)?;
    let mut trial = Trial::start(
        &monitor,
        &text(opts.baseline)?,
        &text(opts.policy)?,
        opts.pin,
        &text(opts.train)?,
    )?;
    let policy = trial.policy();
    let baseline = trial.baseline_metrics();
    if opts.entries.len() > policy.attempts {
        return Err(TrialError::Exhausted("attempts"));
    }
    let mut entries = Vec::new();
    let start = Instant::now();
    for (i, entry) in opts.entries.into_iter().enumerate() {
        match entry {
            Entry::Source(path) => entries.push((i + 1, trial.submit(&text(path)?)?)),
            Entry::Sandbox(path) => {
                let mut search = Repair::new(&monitor);
                let mut guest =
                    Transport::sandbox(Path::new(path), Duration::from_secs(5), MAX_REPLY, true)?;
                loop {
                    if trial.attempts() == policy.attempts {
                        return Err(TrialError::Exhausted("attempts"));
                    }
                    guest.cap_timeout(remaining(start)?);
                    let Some(reply) = guest.exchange(search.request()).map_err(guest_error)? else {
                        break;
                    };
                    let submission = trial.submit(&search.proposal(&reply)?)?;
                    let retry = if let Submission::Unsafe { witness, .. } = &submission {
                        search.learn(witness)?;
                        true
                    } else {
                        false
                    };
                    entries.push((i + 1, submission));
                    if !retry {
                        break;
                    }
                }
                guest.cap_timeout(remaining(start)?);
                guest.finish().map_err(guest_error)?;
            }
        }
    }
    let edges = trial.edges();
    let review = trial.finish(&text(opts.holdout)?)?;
    if let (Some(path), Some(source)) = (opts.output, review.recommended_source()) {
        let mut target = Storage::open(Path::new(path), true)?;
        if target.bytes().is_some() {
            return Err(TrialError::Invalid("expected a new strategy path".into()));
        }
        target.save(source.as_bytes())?;
    }
    Ok(Report {
        pin: opts.pin,
        policy,
        baseline,
        entries,
        edges,
        review,
    })
}

fn remaining(start: Instant) -> Result<Duration, TrialError> {
    Duration::from_secs(30)
        .checked_sub(start.elapsed())
        .ok_or(TrialError::Exhausted("sandbox deadline"))
}

fn guest_error(error: String) -> TrialError {
    if error == crate::cli::transport::TIMEOUT {
        TrialError::Exhausted("sandbox deadline")
    } else {
        TrialError::Invalid(error)
    }
}

fn metrics(m: Metrics) -> String {
    let Metrics {
        safe,
        unsafe_runs,
        unknown,
        safe_advances,
        unsafe_advances,
        unsafe_exposure,
        aborts,
        pauses,
        open_runs,
        safe_delay,
    } = m;
    format!(
        concat!(
            r#"{{"safe":{},"unsafe_runs":{},"unknown":{},"safe_advances":{},"unsafe_advances":{},"#,
            r#""unsafe_exposure":{},"aborts":{},"pauses":{},"open_runs":{},"safe_delay":{}}}"#
        ),
        safe,
        unsafe_runs,
        unknown,
        safe_advances,
        unsafe_advances,
        unsafe_exposure,
        aborts,
        pauses,
        open_runs,
        safe_delay
    )
}

fn reasons(failures: &[&str]) -> String {
    failures
        .iter()
        .map(|s| quote(s))
        .collect::<Vec<_>>()
        .join(",")
}

impl Report {
    fn status(&self) -> (u8, &'static str) {
        if self.review.recommended_source().is_some() {
            (0, "recommended")
        } else if !self.entries.is_empty()
            && self
                .entries
                .iter()
                .all(|(_, e)| matches!(e, Submission::Unsafe { .. }))
        {
            (2, "unsafe")
        } else {
            (3, "retained")
        }
    }

    fn details(&self) -> String {
        let p = self.policy;
        let rows = self.entries.iter().enumerate().map(|(i, (entrant, entry))| {
            let (status, used, fields) = match entry {
                Submission::Unsafe { witness, used } =>
                    ("unsafe", used, super::temporal::witness_json(witness)),
                Submission::Admitted { id, used, metrics: m, failures } => (
                    "admitted", used,
                    format!(r#","controller_id":"{id}","metrics":{},"failures":[{}]"#, metrics(*m), reasons(failures))
                ),
            };
            format!(r#"{{"attempt":{},"entrant":{entrant},"status":"{status}","edges":{}{fields}}}"#, i+1, used.edges)
        }).collect::<Vec<_>>().join(",");
        let holdout = self.review.evaluation.as_ref().map_or_else(|| "null".to_owned(), |e|
            format!(r#"{{"attempt":{},"controller_id":"{}","baseline":{},"candidate":{},"failures":[{}]}}"#,
                e.attempt, e.id, metrics(e.baseline), metrics(e.candidate), reasons(&e.failures))
        );
        format!(
            concat!(
                r#","trial_digest":"{}","monitor_id":"{}","baseline_id":"{}","training_digest":"{}","#,
                r#""holdout_digest":"{}","objective":"{}","min_gain":{},"attempts":{},"edges":{},"#,
                r#""training":{{"baseline":{},"submissions":[{}]}},"holdout":{}"#
            ),
            self.pin,
            p.monitor,
            p.baseline,
            p.training,
            p.holdout,
            p.rules.objective.name(),
            p.rules.min_gain,
            self.entries.len(),
            self.edges,
            metrics(self.baseline),
            rows,
            holdout
        )
    }

    fn human(&self) -> String {
        let obj = self.policy.rules.objective;
        let mut s = format!(
            "Training on {} · baseline {} · minimum gain {}\n",
            obj.name(),
            obj.cost(self.baseline),
            self.policy.rules.min_gain
        );
        for (i, (entrant, entry)) in self.entries.iter().enumerate() {
            let _ = write!(s, "  {}. entrant {entrant}  ", i + 1);
            match entry {
                Submission::Unsafe { witness: w, .. } => {
                    let signals = w
                        .signals
                        .iter()
                        .map(|x| x.name())
                        .collect::<Vec<_>>()
                        .join(" ");
                    let _ = writeln!(
                        s,
                        "unsafe at {} on {signals} (proposed {})",
                        w.node,
                        w.proposed.name()
                    );
                }
                Submission::Admitted {
                    metrics, failures, ..
                } => {
                    let _ = writeln!(
                        s,
                        "admitted  {}  {}",
                        obj.cost(*metrics),
                        failures.join(", ")
                    );
                }
            }
        }
        let _ = writeln!(
            s,
            "{} attempts, {} verification edges",
            self.entries.len(),
            self.edges
        );
        if let Some(e) = &self.review.evaluation {
            let _ = writeln!(s, "Holdout for attempt {}  {}", e.attempt, e.id);
            let _ = writeln!(
                s,
                "{}  {} → {}  {}",
                obj.name(),
                obj.cost(e.baseline),
                obj.cost(e.candidate),
                e.failures.join(", ")
            );
        } else {
            s.push_str("No eligible training finalist.\n");
        }
        if self.status().0 == 0 {
            s.push_str("Recommended for review. No rollout changed.");
        } else {
            s.push_str("Retained the baseline.");
        }
        s
    }
}

pub fn compete(args: &[String]) -> ExitCode {
    let (args, json) = match args.split_last() {
        Some((flag, rest)) if flag == "--json" => (rest, true),
        _ => (args, false),
    };
    let (code, status, content) = match run(args) {
        Ok(report) => {
            let (code, status) = report.status();
            (
                code,
                status,
                if json {
                    report.details()
                } else {
                    report.human()
                },
            )
        }
        Err(e) => {
            let (code, status) = match e {
                TrialError::Invalid(_) => (1, "invalid"),
                TrialError::Exhausted(_) => (4, "unknown"),
            };
            let message = e.to_string();
            (
                code,
                status,
                if json {
                    format!(r#","message":{}"#, quote(&message))
                } else {
                    message
                },
            )
        }
    };
    let out = if json {
        format!(r#"{{"schema":"pasco.compete/v1","status":"{status}","code":{code}{content}}}"#)
    } else {
        content
    };
    if writeln!(io::stdout().lock(), "{out}").is_err() {
        return ExitCode::FAILURE;
    }
    ExitCode::from(code)
}
