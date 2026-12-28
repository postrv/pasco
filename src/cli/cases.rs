//! Write only versioned records on stdout. A reader can detect interruption
//! by checking the number and sequence of records against case_count.
use super::read_source;
use pasco::decision::{
    Decision,
    cases::{CaseSuite, MAX_CASES, MAX_SEARCH_WORK, MAX_VARIANTS, Outcome},
};
use pasco::diff::quote;
use std::io::{self, Write};

fn array<T: ToString>(values: &[T]) -> String {
    values
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join(",")
}

pub fn cases(args: &[String]) -> Result<(), String> {
    const USAGE: &str = "Expected cases LAW [--sensor] [--recipient NAME] [--impl FILE] [--limit N] (--jsonl | --mutations)";
    let Some((file, args)) = args.split_first() else {
        return Err(USAGE.into());
    };
    let mut args = args.iter();
    let mut mutations = false;
    let mut sensor = false;
    let (mut recipient, mut limit, mut proposal, mut jsonl) = (None, None, None, false);
    while let Some(flag) = args.next() {
        match flag.as_str() {
            "--sensor" if !sensor => sensor = true,
            "--mutations" if !mutations => mutations = true,
            "--jsonl" if !jsonl => jsonl = true,
            "--recipient" if recipient.is_none() => {
                recipient = Some(args.next().ok_or(USAGE)?.as_str())
            }
            "--impl" if proposal.is_none() => proposal = Some(args.next().ok_or(USAGE)?),
            "--limit" if limit.is_none() => {
                limit = Some(
                    args.next()
                        .ok_or(USAGE)?
                        .parse::<usize>()
                        .map_err(|_| format!("expected a case limit in 1..={MAX_CASES}"))?,
                );
            }
            _ => return Err(USAGE.into()),
        }
    }
    if jsonl == mutations {
        return Err(USAGE.into());
    }
    let (law, monitor) =
        Decision::compile_sensor(&read_source(file)?).map_err(|e| format!("{file}: {e}"))?;
    if monitor.is_some() && !sensor {
        return Err("This law includes a controller policy. Use --sensor for sensor cases only. Review the controller separately with monitor or compose.".into());
    }
    let monitor = monitor.map_or_else(|| "null".to_string(), |id| quote(&id.to_string()));
    let text = proposal.map(|p| read_source(p)).transpose()?;
    let suite = law.cases(recipient, limit.unwrap_or(MAX_CASES), text.as_deref())?;
    if mutations {
        return report(&suite, &monitor);
    }
    let names = suite
        .outputs
        .iter()
        .map(|n| quote(n))
        .collect::<Vec<_>>()
        .join(",");
    let mut out = io::BufWriter::new(io::stdout().lock());
    for (i, c) in suite.cases.iter().enumerate() {
        writeln!(
            out,
            concat!(
                r#"{{"schema":"pasco.case/v1","id":"{}","contract_id":"{}","recipient":{},"#,
                r#""scope":"sensor","monitor_id":{},"unit":{},"scalar":"u{}","outputs":[{}],"input":[{}],"expected":[{}],"#,
                r#""reason":{},"index":{},"case_count":{},"truncated":{}}}"#
            ),
            c.id,
            suite.contract_id,
            quote(&suite.recipient),
            monitor,
            quote(law.unit()),
            law.scalar().bits(),
            names,
            array(&c.input),
            array(&c.expected),
            quote(&c.reason),
            i,
            suite.cases.len(),
            suite.truncated
        )
        .map_err(|e| format!("writing cases failed: {e}"))?;
    }
    out.flush()
        .map_err(|e| format!("writing cases failed: {e}"))?;
    if suite.truncated {
        eprintln!(
            "Case suite truncated after {} distinct windows (case or reading limit).",
            suite.cases.len()
        );
    }
    Ok(())
}

fn report(suite: &CaseSuite, monitor: &str) -> Result<(), String> {
    let coverage = &suite.coverage;
    let (mut detected, mut missed, mut equivalent, mut unresolved) = (0, 0, 0, 0);
    let variants = coverage
        .variants
        .iter()
        .map(|v| {
            let (status, id) = match v.outcome {
                Outcome::Detected(id) => {
                    detected += 1;
                    ("detected", quote(&id.to_string()))
                }
                Outcome::Missed => {
                    missed += 1;
                    ("missed", "null".into())
                }
                Outcome::Equivalent => {
                    equivalent += 1;
                    ("equivalent", "null".into())
                }
                Outcome::Unresolved => {
                    unresolved += 1;
                    ("unresolved", "null".into())
                }
            };
            format!(
                r#"{{"slot":{},"term":{},"change":{},"status":"{status}","case_id":{id}}}"#,
                v.slot,
                v.term,
                quote(v.change)
            )
        })
        .collect::<Vec<_>>()
        .join(",");
    let report = format!(
        concat!(
            r#"{{"schema":"pasco.mutations/v1","contract_id":"{}","recipient":{},"case_count":{},"truncated":{},"#,
            r#""scope":"sensor","monitor_id":{},"variant_limit":{},"omitted":{},"pairs_incomplete":{},"pair_work":{},"search_work":{},"work_limit_each":{},"#,
            r#""detected":{},"missed":{},"equivalent":{},"unresolved":{},"variants":[{}]}}"#
        ),
        suite.contract_id,
        quote(&suite.recipient),
        suite.cases.len(),
        suite.truncated,
        monitor,
        MAX_VARIANTS,
        coverage.omitted,
        coverage.pairs_incomplete,
        coverage.pair_work,
        coverage.search_work,
        MAX_SEARCH_WORK,
        detected,
        missed,
        equivalent,
        unresolved,
        variants
    );
    writeln!(io::stdout().lock(), "{report}")
        .map_err(|e| format!("writing mutation report failed: {e}"))
}
