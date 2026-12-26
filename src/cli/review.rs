//! Read-only review. No input batches, providers or live capabilities.
use super::read_source;
use pasco::diff::{Report, compare};
use std::process::ExitCode;

const HELP: &str = "Usage: pasco diff [--against] BASE.pasco CANDIDATE.pasco [--json] or pasco diff --law LAW --impl IMPL [--json]";

fn run(args: &[&str]) -> Result<Report, String> {
    let (base, candidate) = match args {
        ["--law", law, "--impl", proposal] | ["--impl", proposal, "--law", law]
            if !law.starts_with('-') && !proposal.starts_with('-') =>
        {
            return Ok(pasco::decision::review(
                &read_source(law)?,
                &read_source(proposal)?,
            ));
        }
        [base, candidate] | ["--against", base, candidate]
            if !base.starts_with('-') && !candidate.starts_with('-') =>
        {
            (*base, *candidate)
        }
        _ => return Err(HELP.into()),
    };
    let base = read_source(base)?;
    let candidate = read_source(candidate)?;
    Ok(compare(&base, &candidate))
}

pub fn review(args: &[String]) -> ExitCode {
    let mut json = false;
    let args = args
        .iter()
        .map(String::as_str)
        .filter(|arg| *arg != "--json" || std::mem::replace(&mut json, true))
        .collect::<Vec<_>>();
    let report = run(&args).unwrap_or_else(Report::invalid);
    println!("{}", if json { report.json() } else { report.human() });
    ExitCode::from(report.code)
}
