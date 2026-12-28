//! Each invocation opens the owner-pinned sender and local register.
//! The only ways to finish are an actual register commit or an exact replay.
use super::{plan_file, temporal};
use pasco::Fuel;
use pasco::decision::temporal::TemporalMonitor;
use pasco::decision::temporal::delivery::{
    Decision, Delivery, DeliveryError, Disposition, Grant, Phase, Snapshot,
};
use pasco::decision::{Decision as Sensor, WindowId};
use pasco::diff::quote;
use pasco::digest::Digest;
use std::io::{self, Read, Write};
use std::path::Path;
use std::process::ExitCode;

const USAGE: &str = "expected delivery init|tick|status|apply|deliver --law LAW --plan PLAN --expect-plan HEX --effects FILE --expect-effects HEX --root DIR [--strategy FILE [--expect-controller HEX] [monitor limits]] --json";

struct Failure(u8, String);
impl From<String> for Failure {
    fn from(s: String) -> Self {
        Self(1, s)
    }
}
impl From<&str> for Failure {
    fn from(s: &str) -> Self {
        Self(1, s.into())
    }
}
impl From<DeliveryError> for Failure {
    fn from(e: DeliveryError) -> Self {
        let code = match e {
            DeliveryError::Withheld => 2,
            DeliveryError::NotPending => 3,
            _ => 1,
        };
        Self(code, e.to_string())
    }
}

fn sample(sensor: &Sensor) -> Result<(WindowId, Option<Vec<u64>>), Failure> {
    // Even 4,096 maximal decimal u64s plus the clock fields fit.
    const LIMIT: usize = 96 * 1024;
    let mut input = String::new();
    io::stdin()
        .lock()
        .take(LIMIT as u64 + 1)
        .read_to_string(&mut input)
        .map_err(|_| "cannot read window")?;
    if input.len() > LIMIT || input.lines().count() != 1 {
        return Err("expected one window within 96 KiB".into());
    }
    let mut fields = input.split_ascii_whitespace();
    let mut number = || {
        fields
            .next()
            .and_then(|s| s.parse().ok())
            .ok_or("expected EPOCH START TICK followed by readings or missing")
    };
    let id = WindowId {
        epoch: number()?,
        start: number()?,
        tick: number()?,
    };
    Ok((id, temporal::window(sensor, fields)?))
}

struct Report {
    snapshot: Snapshot,
    disposition: Option<Disposition>,
    decision: Option<Decision>,
}

impl Report {
    fn encode(self, scope: Digest, pin: Digest, effects: Digest) -> String {
        let Snapshot { phase, rollout } = self.snapshot;
        let (name, intent) = match phase {
            Phase::Open { .. } => ("open", None),
            Phase::Pending(i) => ("pending", Some(i)),
            Phase::Withheld(i) => ("withheld", Some(i)),
            Phase::Applied(i) => ("applied", Some(i)),
            Phase::Done(i) => ("done", Some(i)),
        };
        let action = self
            .decision
            .map(|d| d.action)
            .or_else(|| intent.map(|i| i.action));
        let disposition = match self.disposition {
            None => "null",
            Some(Disposition::Applied) => r#""applied""#,
            Some(Disposition::Replayed) => r#""replayed""#,
        };
        let mut s = format!(
            r#"{{"schema":"pasco.delivery/v1","code":0,"phase":"{name}","stage_scope":"{scope}","plan_digest":"{pin}","effects_digest":"{effects}","candidate_bps":{},"frozen":{},"disposition":{disposition},"intent_key":{},"action":{}"#,
            rollout.candidate_bps,
            rollout.frozen,
            intent.map_or_else(|| "null".to_owned(), |i| quote(&i.key.to_string())),
            action.map_or_else(|| "null".to_owned(), |a| quote(a.name()))
        );
        if let Some(i) = intent {
            s.push_str(&format!(
                r#","deployment":{},"stage":{},"sink":{},"epoch":{},"tick":{}"#,
                i.deployment, i.stage, i.sink_id, i.epoch, i.tick
            ));
        }
        if let Phase::Open { ticks, remaining } = phase {
            s.push_str(&format!(r#","ticks":{ticks},"remaining":{remaining}"#));
        }
        if let Some(d) = self.decision {
            s.push_str(&format!(
                r#","controller_id":"{}","signal":"{}""#,
                d.controller_id,
                d.signal.name()
            ));
        }
        s.push('}');
        s
    }
}

fn run(args: &[String]) -> Result<String, Failure> {
    let [
        op,
        l,
        law,
        p,
        plan,
        e,
        hash,
        a,
        approval,
        x,
        expected,
        r,
        root,
        rest @ ..,
        json,
    ] = args
    else {
        return Err(USAGE.into());
    };
    if l != "--law"
        || p != "--plan"
        || e != "--expect-plan"
        || a != "--effects"
        || x != "--expect-effects"
        || r != "--root"
        || json != "--json"
    {
        return Err(USAGE.into());
    }
    let strategy = match (op.as_str(), rest) {
        ("init" | "status" | "apply" | "deliver", []) => None,
        ("tick", [s, path, options @ ..]) if s == "--strategy" => Some((path, options)),
        _ => return Err(USAGE.into()),
    };
    let monitor = TemporalMonitor::compile(&plan_file::text(law)?)?;
    let pin = hash.parse()?;
    let effects = expected.parse()?;
    let bytes = plan_file::read(Path::new(plan)).map_err(|e| format!("cannot load plan: {e}"))?;
    let (stage, grant) =
        Grant::prepare(&monitor, &bytes, pin, &plan_file::text(approval)?, effects)?;
    // Check the submitted snapshot before touching the ledger or reading
    // the sample. A public host schedule can select a new pin on each tick.
    let controller = if let Some((path, options)) = strategy {
        let (controller_pin, bounds) = match options {
            [flag, pin, rest @ ..] if flag == "--expect-controller" => {
                (Some(pin.parse::<Digest>()?), rest)
            }
            _ => (None, options),
        };
        let limits = temporal::limits(bounds).map_err(|e| e.to_string())?;
        let c = monitor
            .admit(&plan_file::text(path)?, limits)
            .map_err(|e| e.to_string())?;
        if controller_pin.is_some_and(|expected| expected != c.id()) {
            return Err("controller differs from the reviewed strategy".into());
        }
        Some(c)
    } else {
        None
    };
    let scope = stage.scope_id();
    let mut delivery = if op == "init" {
        Delivery::create(root, stage, grant)?
    } else {
        Delivery::open(root, stage, grant)?
    };
    let report = if let Some(controller) = controller {
        let sensor = monitor.sensor();
        let (id, values) = sample(sensor)?;
        let decision = delivery.tick(
            &controller,
            id,
            values.as_deref(),
            &mut Fuel::new(sensor.fuel_limit()),
        )?;
        Report {
            snapshot: Snapshot {
                phase: decision.phase,
                rollout: decision.rollout,
            },
            decision: Some(decision),
            disposition: None,
        }
    } else if op == "apply" || op == "deliver" {
        let receipt = delivery.permit()?.apply()?;
        let disposition = Some(receipt.disposition());
        let rollout = receipt.rollout();
        let intent = receipt.intent();
        let phase = if op == "deliver" {
            receipt.acknowledge()?;
            Phase::Done(intent)
        } else {
            // Intentionally stop at the receiver's durable commit.
            Phase::Applied(intent)
        };
        Report {
            snapshot: Snapshot { phase, rollout },
            disposition,
            decision: None,
        }
    } else {
        Report {
            snapshot: delivery.status()?,
            disposition: None,
            decision: None,
        }
    };
    Ok(report.encode(scope, pin, effects))
}

pub fn delivery(args: &[String]) -> ExitCode {
    let (code, line) = match run(args) {
        Ok(line) => (0, line),
        Err(Failure(code, message)) => (
            code,
            format!(
                r#"{{"schema":"pasco.delivery/v1","code":{code},"message":{}}}"#,
                quote(&message)
            ),
        ),
    };
    if writeln!(io::stdout().lock(), "{line}").is_err() {
        return ExitCode::FAILURE;
    }
    ExitCode::from(code)
}
