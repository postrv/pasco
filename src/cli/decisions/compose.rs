//! Read-only Signalbook review. No ledger path, live data or permit.
use super::{plan_file, temporal};
use pasco::decision::temporal::signalbook::{Artifacts, LinkError};
use pasco::decision::temporal::{Action, AdmissionError, TemporalMonitor, Usage};
use pasco::diff::quote;
use std::io::{self, Write};
use std::path::Path;
use std::process::ExitCode;

const USAGE: &str = "expected compose --law LAW --strategy FILE --plan FILE --expect-plan HEX --effects FILE --expect-effects HEX [monitor limits] --json";

fn actions(iter: impl Iterator<Item = Action>) -> String {
    iter.map(|a| quote(a.name())).collect::<Vec<_>>().join(",")
}

fn review(args: &[String]) -> Result<(Usage, String), AdmissionError> {
    let invalid = AdmissionError::Invalid;
    let [
        l,
        law,
        s,
        strategy,
        p,
        plan,
        e,
        hash,
        a,
        approval,
        x,
        expected,
        bounds @ ..,
        json,
    ] = args
    else {
        return Err(invalid(USAGE.into()));
    };
    if l != "--law"
        || s != "--strategy"
        || p != "--plan"
        || e != "--expect-plan"
        || a != "--effects"
        || x != "--expect-effects"
        || json != "--json"
    {
        return Err(invalid(USAGE.into()));
    }
    let limits = temporal::limits(bounds)?;
    let plan_pin = hash.parse().map_err(|msg: &str| invalid(msg.into()))?;
    let effects_pin = expected.parse().map_err(|msg: &str| invalid(msg.into()))?;
    let monitor =
        TemporalMonitor::compile(&plan_file::text(law).map_err(invalid)?).map_err(invalid)?;
    let plan =
        plan_file::read(Path::new(plan)).map_err(|e| invalid(format!("cannot load plan: {e}")))?;
    let effects = plan_file::text(approval).map_err(invalid)?;
    let strategy = plan_file::text(strategy).map_err(invalid)?;
    let linked = monitor
        .compose(
            &strategy,
            Artifacts {
                plan: &plan,
                plan_pin,
                effects: &effects,
                effects_pin,
            },
            limits,
        )
        .map_err(|e| match e {
            LinkError::Controller(e) => e,
            other => invalid(other.to_string()),
        })?;
    let recipe = monitor
        .composition()
        .ok_or_else(|| invalid("missing composition".into()))?;
    let stage = linked.stage();
    let binding = linked.binding();
    let grant = linked.grant();
    let interval = grant.decision_ticks();
    let cadence = monitor
        .sensor()
        .window_policy()
        .cadence
        .ok_or_else(|| invalid("missing cadence".into()))?;
    let fields = format!(
        concat!(
            r#","contract_id":"{}","monitor_id":"{}","controller_id":"{}","stage_scope":"{}""#,
            r#","plan_digest":"{}","effects_digest":"{}","recipient":{},"output":{},"failed_when":{}"#,
            r#","healthy_min":{},"healthy_max":{},"failures":{},"ticks":{},"cadence":{}"#,
            r#","work_per_tick":{},"work_total":{},"work_limit":{},"effects":[{}],"granted":[{}]"#,
            r#","deployment":{},"stage":{},"sink":{},"epoch":{},"first_start":{},"first_tick":{}"#,
            r#","earliest":{},"latest":{},"initial_bps":{}"#
        ),
        monitor.sensor().contract_id(),
        monitor.monitor_id(),
        linked.controller().id(),
        stage.scope_id(),
        plan_pin,
        effects_pin,
        quote(monitor.recipient()),
        quote(monitor.output()),
        monitor.failed_when(),
        recipe.minimum(),
        recipe.maximum(),
        recipe.failures(),
        monitor.ticks(),
        cadence,
        stage.work_per_tick(),
        stage.work_total(),
        recipe.work_limit(),
        actions(recipe.effects()),
        actions(grant.actions()),
        binding.deployment,
        binding.stage,
        binding.grant.sink_id,
        binding.grant.epoch,
        binding.first_start,
        binding.grant.first_tick,
        interval.start(),
        interval.end(),
        grant.initial_bps()
    );
    Ok((linked.controller().usage(), fields))
}

pub fn compose(args: &[String]) -> ExitCode {
    let (code, status, used, message, fields) = match review(args) {
        Ok((used, fields)) => (
            0,
            "admitted",
            used,
            "composition admitted".to_owned(),
            fields,
        ),
        Err(e) => {
            let message = e.to_string();
            match e {
                AdmissionError::Invalid(_) => {
                    (1, "invalid", Usage::default(), message, String::new())
                }
                AdmissionError::Unsafe { witness, used } => {
                    (2, "unsafe", used, message, temporal::witness_json(&witness))
                }
                AdmissionError::Unknown { used, .. } => {
                    (4, "unknown", used, message, String::new())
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
    if writeln!(io::stdout().lock(),
        r#"{{"schema":"pasco.compose/v1","scope":"composition","code":{code},"status":"{status}","message":{},"states":{states},"edges":{edges},"scratch_bytes":{scratch_bytes},"witness_ticks":{witness_ticks}{fields}}}"#,
        quote(&message)
    ).is_err() {
        return ExitCode::FAILURE;
    }
    ExitCode::from(code)
}
