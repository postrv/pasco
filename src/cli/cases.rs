//! Write only versioned records on stdout. A reader can detect interruption
//! by checking the number and sequence of records against case_count.
use super::read_source;
use pasco::decision::{Decision, cases::MAX_CASES};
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
    const USAGE: &str = "Expected cases LAW [--recipient NAME] [--impl FILE] [--limit N] --jsonl";
    let Some((file, args)) = args.split_first() else {
        return Err(USAGE.into());
    };
    let mut args = args.iter();
    let (mut recipient, mut limit, mut proposal, mut jsonl) = (None, None, None, false);
    while let Some(flag) = args.next() {
        match flag.as_str() {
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
    if !jsonl {
        return Err(USAGE.into());
    }
    let law = Decision::compile(&read_source(file)?).map_err(|e| format!("{file}: {e}"))?;
    let text = proposal.map(|p| read_source(p)).transpose()?;
    let suite = law.cases(recipient, limit.unwrap_or(MAX_CASES), text.as_deref())?;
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
                r#""unit":{},"scalar":"u{}","outputs":[{}],"input":[{}],"expected":[{}],"#,
                r#""reason":{},"index":{},"case_count":{},"truncated":{}}}"#
            ),
            c.id,
            suite.contract_id,
            quote(&suite.recipient),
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
