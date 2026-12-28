//! Offline admission and shadow replay. No transport or deployment handles.
use super::{plan_file, read_source};
use pasco::Fuel;
use pasco::decision::WindowGrant;
use pasco::decision::temporal::{
    Action, AdmissionError, Binding, Controller, Limits, Stage, TemporalMonitor, Usage,
};
use pasco::diff::quote;
use pasco::digest::Digest;
use std::{
    fmt::Write as _,
    io::{self, Read, Write},
    path::Path,
    process::ExitCode,
};

fn load(args: &[String]) -> Result<(TemporalMonitor, Controller), AdmissionError> {
    let [law_flag, law, strategy_flag, strategy, mut_options @ ..] = args else {
        return Err(AdmissionError::Invalid(
            "expected --law LAW --strategy FILE".into(),
        ));
    };
    if law_flag != "--law" || strategy_flag != "--strategy" {
        return Err(AdmissionError::Invalid(
            "expected --law LAW --strategy FILE".into(),
        ));
    }
    let limits = limits(mut_options)?;
    let source = read_source(law).map_err(AdmissionError::Invalid)?;
    let m = TemporalMonitor::compile(&source).map_err(AdmissionError::Invalid)?;
    let controller = m.admit(
        &read_source(strategy).map_err(AdmissionError::Invalid)?,
        limits,
    )?;
    Ok((m, controller))
}

pub(super) fn limits(mut options: &[String]) -> Result<Limits, AdmissionError> {
    let mut limits = Limits::default();
    let mut seen = Vec::new();
    while let [flag, value, rest @ ..] = options {
        if seen.contains(&flag) {
            return Err(AdmissionError::Invalid(format!("duplicate option {flag}")));
        }
        seen.push(flag);
        let field = match flag.as_str() {
            "--max-states" => &mut limits.states,
            "--max-edges" => &mut limits.edges,
            "--max-bytes" => &mut limits.scratch_bytes,
            "--max-witness" => &mut limits.witness_ticks,
            _ => return Err(AdmissionError::Invalid(format!("unknown option {flag}"))),
        };
        *field = value.parse().map_err(|_| {
            AdmissionError::Invalid(format!("expected nonnegative limit for {flag}"))
        })?;
        options = rest;
    }
    if !options.is_empty() {
        return Err(AdmissionError::Invalid("expected a limit value".into()));
    }
    Ok(limits)
}

pub(super) fn witness_json(w: &pasco::decision::temporal::Violation) -> String {
    let signals = w
        .signals
        .iter()
        .map(|s| quote(s.name()))
        .collect::<Vec<_>>()
        .join(",");
    let allowed = w
        .allowed()
        .map(|a| quote(a.name()))
        .collect::<Vec<_>>()
        .join(",");
    format!(
        r#","signals":[{signals}],"node":{},"remaining":{},"proposed":"{}","allowed":[{allowed}]"#,
        quote(&w.node),
        w.remaining,
        w.proposed.name()
    )
}

pub fn monitor(args: &[String]) -> ExitCode {
    let json = args.last().is_some_and(|s| s == "--json");
    let args = if json {
        args.split_last().map_or(args, |(_, rest)| rest)
    } else {
        args
    };
    let (code, status, msg, used, details) = match load(args) {
        Ok((m, c)) => {
            let msg = format!(
                "Admitted controller {} for monitor {}",
                c.id(),
                m.monitor_id()
            );
            let details = format!(
                r#","contract_id":"{}","recipient":{},"monitor_id":"{}","controller_id":"{}""#,
                m.sensor().contract_id(),
                quote(m.recipient()),
                m.monitor_id(),
                c.id()
            );
            (0, "admitted", msg, c.usage(), details)
        }
        Err(e) => {
            let msg = e.to_string();
            match e {
                AdmissionError::Invalid(_) => (1, "invalid", msg, Usage::default(), String::new()),
                AdmissionError::Unknown { used, .. } => (4, "unknown", msg, used, String::new()),
                AdmissionError::Unsafe { witness: w, used } => {
                    (2, "unsafe", msg, used, witness_json(&w))
                }
            }
        }
    };
    let Usage {
        states,
        edges,
        scratch_bytes,
        witness_ticks,
    } = used;
    if json {
        println!(
            r#"{{"schema":"pasco.monitor/v1","scope":"controller","status":"{status}","code":{code},"message":{},"states":{states},"edges":{edges},"scratch_bytes":{scratch_bytes},"witness_ticks":{witness_ticks}{details}}}"#,
            quote(&msg)
        );
    } else {
        println!(
            "{msg}\n{states} states, {edges} edges, {scratch_bytes} scratch bytes, {witness_ticks} witness ticks"
        );
    }
    ExitCode::from(code)
}

pub(super) fn window<'a>(
    sensor: &pasco::decision::Decision,
    fields: impl Iterator<Item = &'a str> + Clone,
) -> Result<Option<Vec<u64>>, String> {
    let missing = fields.clone().next() == Some("missing");
    let values = if missing {
        if fields.count() != 1 {
            return Err("unexpected fields after missing".into());
        }
        None
    } else {
        let mut samples = Vec::with_capacity(sensor.width());
        for value in fields {
            if samples.len() >= sensor.width() {
                return Err("too many readings".into());
            }
            samples.push(
                value
                    .parse::<u64>()
                    .ok()
                    .filter(|&x| x <= sensor.scalar().max())
                    .ok_or("invalid reading")?,
            );
        }
        if samples.len() != sensor.width() {
            return Err("incorrect window width".into());
        }
        Some(samples)
    };
    Ok(values)
}

const HELP: &str = "expected shadow --law LAW --strategy FILE --plan PLAN --expect-plan HEX --expect-monitor HEX [--swap INDEX FILE]... --jsonl";

pub fn shadow(args: &[String]) -> Result<(), String> {
    let [
        l,
        law,
        s,
        strategy,
        p,
        plan,
        e,
        digest,
        m,
        owner,
        swaps @ ..,
        json,
    ] = args
    else {
        return Err(HELP.into());
    };
    if l != "--law"
        || s != "--strategy"
        || p != "--plan"
        || e != "--expect-plan"
        || m != "--expect-monitor"
        || json != "--jsonl"
    {
        return Err(HELP.into());
    }
    let monitor = TemporalMonitor::compile(&read_source(law)?)?;
    let pin: Digest = digest.parse()?;
    let monitor_id: Digest = owner.parse()?;
    if monitor_id != monitor.monitor_id() {
        return Err("monitor differs from trusted pin".into());
    }
    let admit = |file: &str| {
        monitor
            .admit(&read_source(file)?, Limits::default())
            .map_err(|e| e.to_string())
    };
    let mut controllers = vec![(0, admit(strategy)?)];
    let mut changes = swaps;
    while let [flag, n, file, rest @ ..] = changes {
        let index = n.parse::<u8>().map_err(|_| HELP)?;
        if flag != "--swap"
            || index > monitor.holds()
            || controllers.last().is_some_and(|(at, _)| index <= *at)
        {
            return Err(
                "swaps require strictly increasing positive tick indices within the stage".into(),
            );
        }
        controllers.push((index, admit(file)?));
        changes = rest;
    }
    if !changes.is_empty() {
        return Err(HELP.into());
    }
    let bytes = plan_file::read(Path::new(plan)).map_err(|e| format!("{plan}: {e}"))?;
    let sensor = monitor.sensor();
    let binding = Binding {
        monitor_id,
        deployment: 0,
        stage: 0,
        first_start: 0,
        grant: WindowGrant {
            contract_id: sensor.contract_id(),
            recipient: monitor.recipient().into(),
            sink_id: 0,
            epoch: 0,
            first_tick: 0,
            max_windows: u64::from(monitor.holds()) + 1,
            max_fuel: sensor.fuel_limit(),
            max_verify: sensor.verify_limit(),
        },
    };
    let stage = Stage::prepare(&monitor, &bytes, pin, binding).map_err(|e| e.to_string())?;
    let mut ledger = stage.memory();

    // Buffer the bounded output until every input line has been checked.
    // Silence after a terminal action consumes no more sensor permits.
    const MAX: usize = 4 * 1024 * 1024;
    let mut input = String::new();
    io::stdin()
        .lock()
        .take(MAX as u64 + 1)
        .read_to_string(&mut input)
        .map_err(|_| "expected UTF-8 shadow input")?;
    if input.is_empty() || input.len() > MAX {
        return Err("expected 1 byte through 4 MiB of shadow input".into());
    }
    let mut output = String::new();
    let mut terminal = false;
    let mut schedule = controllers.iter().peekable();
    let mut controller = schedule.next().ok_or(HELP)?;
    for (n, line) in input.lines().enumerate() {
        let index = u8::try_from(n).map_err(|_| "too many ticks")?;
        let id = stage.window_id(index).map_err(|e| e.to_string())?;
        if schedule.peek().is_some_and(|(i, _)| *i == index) {
            controller = schedule.next().ok_or(HELP)?;
        }
        let mut fields = line.split_ascii_whitespace();
        if fields.next().and_then(|s| s.parse::<u64>().ok()) != Some(id.tick) {
            return Err(format!("expected tick {} at index {index}", id.tick));
        }
        let values = window(sensor, fields)?;
        let missing = values.is_none();
        let (signal, action) = if terminal {
            ("null".to_owned(), "null".to_owned())
        } else {
            let result = stage
                .tick(
                    &mut ledger,
                    &controller.1,
                    id,
                    values.as_deref(),
                    &mut Fuel::new(sensor.fuel_limit()),
                )
                .map_err(|e| e.to_string())?;
            terminal = result.action != Action::Hold;
            (quote(result.signal.name()), quote(result.action.name()))
        };
        writeln!(output,r#"{{"schema":"pasco.shadow/v1","index":{index},"tick":{},"monitor_id":"{monitor_id}","plan_digest":"{pin}","controller_id":"{}","missing":{missing},"signal":{signal},"action":{action}}}"#,id.tick,controller.1.id()).map_err(|_|"shadow output failed")?;
    }
    io::stdout()
        .lock()
        .write_all(output.as_bytes())
        .map_err(|e| e.to_string())
}
