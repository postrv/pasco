//! Disk side of tools/check_delivery.py. Use a distinct sink epoch for
//! every schedule in its temporary directory. No rollout traffic is sent.
use pasco::Fuel;
use pasco::decision::WindowGrant;
use pasco::decision::temporal::delivery::{
    Delivery, DeliveryError, Disposition, Grant, Phase, Snapshot,
};
use pasco::decision::temporal::{Action, Binding, Limits, PendingDelivery, Stage, TemporalMonitor};
use pasco::digest::sha256;
use std::error::Error;
use std::io::{self, BufWriter, Write};
use std::path::PathBuf;

type Result<T> = std::result::Result<T, Box<dyn Error>>;

const HEALTHY: Option<&[u64]> = Some(&[200, 201, 200, 200]);
const FAILED: Option<&[u64]> = Some(&[200, 201, 200, 201]);

// See proofs/CheckDelivery.lean. These windows force an advance at 720,
// rollback at 660 or pause at 600 under the admitted Fast controller.
fn windows(action: Action) -> &'static [Option<&'static [u64]>] {
    match action {
        Action::Advance => &[HEALTHY, HEALTHY, HEALTHY],
        Action::Rollback => &[FAILED, FAILED],
        Action::Pause => &[None],
        Action::Hold => unreachable!(),
    }
}

fn frame(s: &Snapshot, intent: PendingDelivery, effects: u8, reply: char) -> Result<String> {
    let (phase, current, applied) = match s.phase {
        Phase::Withheld(i) => ('W', i, None),
        Phase::Pending(i) => ('P', i, None),
        Phase::Applied(i) => ('A', i, Some(i)),
        Phase::Done(i) => ('D', i, Some(i)),
        Phase::Open { .. } => return Err("reopened a terminal decision".into()),
    };
    if current != intent || s.rollout.applied != applied {
        return Err("intent or receiver identity changed".into());
    }
    Ok(format!(
        "{phase}:{}:{}:{effects}:{reply}",
        s.rollout.candidate_bps,
        u8::from(s.rollout.frozen)
    ))
}

// Dropping the local permit models a lost request. Dropping a receipt
// models a lost response. Both paths are followed by reopening both files.
fn attempt(d: &mut Delivery<'_>, before: &Snapshot, event: u32) -> Result<char> {
    let permit = match d.permit() {
        Err(DeliveryError::Withheld) if matches!(before.phase, Phase::Withheld(_)) => {
            return Ok('-');
        }
        Err(DeliveryError::NotPending) if matches!(before.phase, Phase::Done(_)) => return Ok('-'),
        result => result?,
    };
    let (Phase::Pending(i) | Phase::Applied(i)) = before.phase else {
        return Err("unexpected authority after denial or acknowledgement".into());
    };
    if permit.intent() != i {
        return Err("attempt differs from committed intent".into());
    }
    if event == 0 {
        return Ok('-');
    }
    let receipt = permit.apply()?;
    if receipt.intent() != i || receipt.rollout().applied != Some(i) {
        return Err("receipt differs from committed intent".into());
    }
    let reply = match receipt.disposition() {
        Disposition::Applied => 'F',
        Disposition::Replayed => 'R',
    };
    if event == 2 {
        receipt.acknowledge()?;
    }
    Ok(reply)
}

fn main() -> Result<()> {
    use Action::{Advance, Pause, Rollback};
    let dir = PathBuf::from(
        std::env::args_os()
            .nth(1)
            .ok_or("expected a scratch directory")?,
    );
    if dir.read_dir()?.next().is_some() {
        return Err("expected an empty scratch directory".into());
    }
    let monitor = TemporalMonitor::compile(include_str!("canary.law.pasco"))?;
    let controller = monitor.admit(include_str!("fast.strategy.pasco"), Limits::default())?;
    let plan = monitor
        .sensor()
        .with_impl(include_str!("canary.impl.pasco"))
        .map_err(|e| e.message)?
        .plan_bytes()?;
    let mut out = BufWriter::new(io::stdout().lock());
    let mut epoch = 0;
    for (action, earliest, latest, allowed) in [
        (Advance, 600, 720, Advance),
        (Rollback, 660, 900, Rollback),
        (Pause, 600, 900, Pause),
        (Advance, 600, 660, Advance),
        (Rollback, 600, 900, Advance),
        (Pause, 660, 900, Pause),
    ] {
        for n in 0..27 {
            epoch += 1;
            let prepare = || -> Result<_> {
                let binding = Binding {
                    monitor_id: monitor.monitor_id(),
                    deployment: 7,
                    stage: 2,
                    first_start: 0,
                    grant: WindowGrant {
                        contract_id: monitor.sensor().contract_id(),
                        recipient: monitor.recipient().into(),
                        sink_id: 11,
                        epoch,
                        first_tick: 600,
                        max_windows: 6,
                        max_fuel: 160,
                        max_verify: 2000,
                    },
                };
                let stage = Stage::prepare(&monitor, &plan, sha256(&plan), binding)?;
                let grant = Grant::new(stage.scope_id(), earliest, latest, &[allowed], 500)?;
                Ok((stage, grant))
            };
            let (stage, grant) = prepare()?;
            let mut d = Delivery::create(&dir, stage, grant)?;
            let data = windows(action);
            for (index, sample) in data.iter().enumerate() {
                d.tick(
                    &controller,
                    d.window_id(index as u8)?,
                    *sample,
                    &mut Fuel::new(160),
                )?;
            }
            let mut state = d.status()?;
            let intent = match state.phase {
                Phase::Pending(i) | Phase::Withheld(i) => i,
                _ => return Err("expected a terminal decision with no effect yet".into()),
            };
            if intent.action != action
                || intent.tick != 600 + (data.len() as u64 - 1) * 60
                || (
                    intent.deployment,
                    intent.stage,
                    intent.sink_id,
                    intent.epoch,
                ) != (7, 2, 11, epoch)
            {
                return Err("incorrect terminal decision or scope".into());
            }
            let mut effects = 0;
            write!(out, "{}", frame(&state, intent, effects, '-')?)?;
            // Three base-three digits followed by a final successful transport.
            for event in [n / 9, n / 3 % 3, n % 3, 2] {
                let reply = attempt(&mut d, &state, event)?;
                effects += u8::from(reply == 'F');
                drop(d);
                let (stage, grant) = prepare()?;
                d = Delivery::open(&dir, stage, grant)?;
                state = d.status()?;
                write!(out, " {}", frame(&state, intent, effects, reply)?)?;
            }
            writeln!(out)?;
        }
    }
    out.flush()?;
    Ok(())
}
