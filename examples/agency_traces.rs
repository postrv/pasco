//! Rust side of `python3 -I tools/check_agency.py`. Exercise the owner
//! parser, admission, suite parser, replay and both directions of the gate.
use pasco::decision::temporal::evidence::{Metrics, Objective, Rules, Suite};
use pasco::decision::temporal::{Limits, TemporalMonitor};
use std::error::Error;
use std::io::{self, BufWriter, Write};

// See proofs/CheckAgency.lean. Add a different eighth case to every suite.
const MIXED: &str = "a safe HHH?
b unsafe HHHHH
c safe FF
d unknown ?
e unknown H
f safe HHHHH
g unsafe FF
";

fn rules() -> [Rules; 20] {
    let r = Rules {
        objective: Objective::SafeDelay,
        min_gain: 1,
        min_safe: 1,
        min_unsafe: 1,
        max_unsafe_advances: 8,
        max_unsafe_exposure: 48,
        max_aborts: 8,
        max_pauses: 8,
        max_open: 8,
    };
    let exposure = Rules {
        objective: Objective::UnsafeExposure,
        ..r
    };
    let pauses = Rules {
        objective: Objective::Pauses,
        ..r
    };
    [
        r,
        Rules { min_gain: 6, ..r },
        Rules { min_gain: 7, ..r },
        Rules { min_gain: 10, ..r },
        exposure,
        Rules {
            min_gain: 3,
            ..exposure
        },
        Rules {
            min_gain: 4,
            ..exposure
        },
        pauses,
        Rules {
            min_gain: 2,
            ..pauses
        },
        Rules { min_safe: 4, ..r },
        Rules { min_unsafe: 3, ..r },
        Rules {
            max_unsafe_advances: 1,
            ..r
        },
        Rules {
            max_unsafe_exposure: 6,
            ..r
        },
        Rules { max_aborts: 1, ..r },
        Rules { max_pauses: 1, ..r },
        Rules { max_open: 1, ..r },
        Rules { min_gain: 0, ..r },
        Rules { min_safe: 0, ..r },
        Rules { min_unsafe: 0, ..r },
        Rules {
            min_gain: u32::MAX,
            ..r
        },
    ]
}

fn decisions(baseline: Metrics, candidate: Metrics) -> String {
    rules()
        .into_iter()
        .map(|rule| {
            if rule.failures(baseline, candidate).is_empty() {
                '1'
            } else {
                '0'
            }
        })
        .collect()
}

fn main() -> Result<(), Box<dyn Error>> {
    let monitor = TemporalMonitor::compile(include_str!("canary.law.pasco"))?;
    let slow = monitor.admit(include_str!("slow.strategy.pasco"), Limits::default())?;
    let fast = monitor.admit(include_str!("fast.strategy.pasco"), Limits::default())?;
    let mut out = BufWriter::new(io::stdout().lock());
    for width in 1..=6 {
        for n in 0..3u32.pow(width) {
            let signals: String = (0..width)
                .rev()
                .map(|power| match n / 3u32.pow(power) % 3 {
                    0 => 'H',
                    1 => 'F',
                    _ => '?',
                })
                .collect();
            for label in ["safe", "unsafe", "unknown"] {
                let row = format!("h {label} {signals}");
                let single = Suite::parse(&monitor, &row)?;
                let mixed = Suite::parse(&monitor, &format!("{MIXED}{row}"))?;
                let before = mixed.measure(&monitor, &slow)?;
                let after = mixed.measure(&monitor, &fast)?;
                for m in [
                    single.measure(&monitor, &slow)?,
                    single.measure(&monitor, &fast)?,
                    before,
                    after,
                ] {
                    write!(
                        out,
                        "{},{},{},{},{},{},{},{},{},{} ",
                        m.safe,
                        m.unsafe_runs,
                        m.unknown,
                        m.safe_advances,
                        m.unsafe_advances,
                        m.unsafe_exposure,
                        m.aborts,
                        m.pauses,
                        m.open_runs,
                        m.safe_delay
                    )?;
                }
                writeln!(
                    out,
                    "{} {}",
                    decisions(before, after),
                    decisions(after, before)
                )?;
            }
        }
    }
    out.flush()?;
    Ok(())
}
