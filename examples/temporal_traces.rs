//! Rust side of `python3 -I tools/check_temporal.py`. Each synthetic history
//! gets an isolated shadow ledger. No plan, permit or key leaves the process.
use pasco::Fuel;
use pasco::decision::WindowGrant;
use pasco::decision::temporal::{Action, Binding, Limits, Stage, TemporalMonitor};
use pasco::digest::sha256;
use std::error::Error;
use std::io::{self, BufWriter, Write};

fn main() -> Result<(), Box<dyn Error>> {
    let monitor = TemporalMonitor::compile(include_str!("canary.law.pasco"))?;
    let fast = monitor.admit(include_str!("fast.strategy.pasco"), Limits::default())?;
    let slow = monitor.admit(include_str!("slow.strategy.pasco"), Limits::default())?;
    let sensor = monitor.sensor();
    let plan = sensor
        .with_impl(include_str!("canary.impl.pasco"))
        .map_err(|r| r.message)?
        .plan_bytes()?;
    let binding = Binding {
        monitor_id: monitor.monitor_id(),
        deployment: 1,
        stage: 1,
        first_start: 0,
        grant: WindowGrant {
            contract_id: sensor.contract_id(),
            recipient: monitor.recipient().to_owned(),
            sink_id: 1,
            epoch: 1,
            first_tick: 0,
            max_windows: 6,
            max_fuel: 160,
            max_verify: 2000,
        },
    };
    let stage = Stage::prepare(&monitor, &plan, sha256(&plan), binding)?;
    let mut out = BufWriter::new(io::stdout().lock());
    // Six base-six digits in the same order as proofs/CheckTemporal.lean.
    // Exercise the threshold on both sides via physical sensor execution.
    for n in 0..6u32.pow(6) {
        let mut ledger = stage.memory();
        let mut trace = [b'-'; 6];
        for (index, symbol) in trace.iter_mut().enumerate() {
            let digit = n / 6u32.pow(5 - index as u32) % 6;
            let controller = if digit < 3 { &fast } else { &slow };
            let sample: Option<&[u64]> = match digit % 3 {
                0 => Some(&[200, 201, 200, 200]),
                1 => Some(&[200, 201, 200, 201]),
                _ => None,
            };
            let step = stage.tick(
                &mut ledger,
                controller,
                stage.window_id(index as u8)?,
                sample,
                &mut Fuel::new(160),
            )?;
            *symbol = match step.action {
                Action::Hold => b'H',
                Action::Advance => b'A',
                Action::Rollback => b'R',
                Action::Pause => b'P',
            };
            if step.action != Action::Hold {
                break;
            }
        }
        out.write_all(&trace)?;
        out.write_all(b"\n")?;
    }
    out.flush()?;
    Ok(())
}
