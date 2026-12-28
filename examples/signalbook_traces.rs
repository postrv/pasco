//! Rust side of `python3 -I tools/check_signalbook.py`. Compile each family
//! once. Every schedule starts a fresh stage ledger and uses real windows.
use pasco::Fuel;
use pasco::decision::WindowGrant;
use pasco::decision::temporal::{
    Action, Binding, Limits, Signal, Stage, StageError, Status, TemporalMonitor,
};
use pasco::digest::sha256;
use std::error::Error;
use std::io::{self, BufRead, BufWriter, Write};

fn main() -> Result<(), Box<dyn Error>> {
    let (service, _) = include_str!("canary.law.pasco")
        .split_once("monitor Canary {")
        .ok_or("missing original canary monitor")?;
    let mut lines = io::stdin().lock().lines();
    let mut out = BufWriter::new(io::stdout().lock());
    while let Some(header) = lines.next().transpose()? {
        let [lo, hi, failures, ticks, polarity, first, second, count]: [usize; 8] = header
            .split_whitespace()
            .map(str::parse)
            .collect::<Result<Vec<_>, _>>()?
            .try_into()
            .map_err(|_| "bad family header")?;
        let source = format!(
            "{}compose Pilot {{
                sensor release breach failed_when {}
                streak healthy {lo} to {hi} failed {failures}
                deadline {ticks} ticks
                work <= {}
                effects release {{ advance, rollback, pause }}
            }}",
            service.replace("budget 6", &format!("budget {ticks}")),
            polarity == 1,
            160 * ticks,
        );
        let monitor = TemporalMonitor::compile(&source)?;
        assert_eq!(usize::from(monitor.holds()) + 1, ticks);
        let admit = |threshold| {
            monitor.admit(
                &format!("strategy Agent {{ advance after {threshold} }}"),
                Limits::default(),
            )
        };
        let one = admit(first)?;
        let two = admit(second)?;
        let sensor = monitor.sensor();
        let plan = sensor
            .with_impl(include_str!("canary.impl.pasco"))
            .map_err(|r| r.message)?
            .plan_bytes()?;
        let binding = Binding {
            monitor_id: monitor.monitor_id(),
            deployment: 7,
            stage: 2,
            first_start: 0,
            grant: WindowGrant {
                contract_id: sensor.contract_id(),
                recipient: monitor.recipient().to_owned(),
                sink_id: 11,
                epoch: 3,
                first_tick: 600,
                max_windows: ticks as u64,
                max_fuel: 160,
                max_verify: 2000,
            },
        };
        let stage = Stage::prepare(&monitor, &plan, sha256(&plan), binding)?;
        for _ in 0..count {
            let schedule = lines.next().ok_or("missing schedule")??;
            if schedule.len() != ticks || !schedule.bytes().all(|d| (b'0'..=b'5').contains(&d)) {
                return Err("bad schedule".into());
            }
            let mut ledger = stage.memory();
            let mut pending = None;
            for (index, digit) in schedule.bytes().enumerate() {
                let controller = if digit < b'3' { &one } else { &two };
                let sample: Option<&[u64]> = match (digit - b'0') % 3 {
                    0 => Some(&[200, 201, 200, 200]),
                    1 => Some(&[200, 201, 200, 201]),
                    _ => None,
                };
                let id = stage.window_id(u8::try_from(index)?)?;
                let mut fuel = Fuel::new(160);
                let result = stage.tick(&mut ledger, controller, id, sample, &mut fuel);
                // Actually submit every suffix tick, including controller swaps.
                if let Some(intent) = pending {
                    assert!(matches!(result, Err(StageError::Terminal)));
                    assert_eq!(fuel.remaining(), 160);
                    assert_eq!(stage.status(&mut ledger)?, Status::Pending(intent));
                    out.write_all(b"--")?;
                    continue;
                }
                let step = result?;
                assert_eq!(step.controller_id, controller.id());
                match step.status {
                    Status::Open {
                        ticks: seen,
                        remaining,
                    } => {
                        assert_eq!(step.action, Action::Hold);
                        assert_eq!(usize::from(seen), index + 1);
                        assert_eq!(usize::from(remaining), ticks - index - 2);
                    }
                    Status::Pending(intent) => {
                        assert_ne!(step.action, Action::Hold);
                        assert_eq!(intent.tick, 600 + 60 * index as u64);
                        assert_eq!(intent.action, step.action);
                        pending = Some(intent);
                    }
                    Status::Done(_) => return Err("unexpected acknowledgement".into()),
                }
                let observation = match step.signal {
                    Signal::Healthy => b'h',
                    Signal::Failed => b'f',
                    Signal::Inconclusive => b'?',
                };
                let action = match step.action {
                    Action::Hold => b'H',
                    Action::Advance => b'A',
                    Action::Rollback => b'R',
                    Action::Pause => b'P',
                };
                out.write_all(&[observation, action])?;
            }
            assert_eq!(
                stage.status(&mut ledger)?,
                Status::Pending(pending.ok_or("no decision")?)
            );
            out.write_all(b"\n")?;
        }
    }
    out.flush()?;
    Ok(())
}
