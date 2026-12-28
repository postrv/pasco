//! Read-only review. No input batches, providers or live capabilities.
use super::read_source;
use pasco::decision::{SensorReview, review_sensor};
use pasco::diff::{Report, compare};
use std::io::{self, Write};
use std::process::ExitCode;

const HELP: &str = "Usage: pasco diff [--against] BASE.pasco CANDIDATE.pasco [--json] or pasco diff --law LAW --impl IMPL [--sensor] [--json]";

fn run(args: &[&str], sensor: bool, json: bool) -> Result<(u8, String), String> {
    match args {
        ["--law", law, "--impl", proposal] | ["--impl", proposal, "--law", law]
            if !law.starts_with('-') && !proposal.starts_with('-') =>
        {
            let review = review_sensor(&read_source(law)?, &read_source(proposal)?);
            Ok(render_sensor(review, json))
        }
        [base, candidate] | ["--against", base, candidate]
            if !sensor && !base.starts_with('-') && !candidate.starts_with('-') =>
        {
            Ok(render(
                compare(&read_source(base)?, &read_source(candidate)?),
                json,
            ))
        }
        _ => Err(HELP.into()),
    }
}

fn render(report: Report, json: bool) -> (u8, String) {
    (
        report.code,
        if json { report.json() } else { report.human() },
    )
}

fn render_sensor(review: SensorReview, json: bool) -> (u8, String) {
    let output = if json {
        review.json()
    } else {
        format!(
            "{}\n  Sensor only. Controller and effects require separate review.",
            review.report.human()
        )
    };
    (review.report.code, output)
}

pub fn review(args: &[String]) -> ExitCode {
    let mut json = false;
    let mut sensor = false;
    let args = args
        .iter()
        .map(String::as_str)
        .filter(|arg| match *arg {
            "--json" => std::mem::replace(&mut json, true),
            "--sensor" => std::mem::replace(&mut sensor, true),
            _ => true,
        })
        .collect::<Vec<_>>();
    // Split reviews select the sensor even without --sensor. Preserve that
    // scope if argument parsing or I/O fails before an owner can be checked.
    let sensor = sensor || args.contains(&"--law") || args.contains(&"--impl");
    let (code, output) = run(&args, sensor, json).unwrap_or_else(|msg| {
        let report = Report::invalid(msg);
        if sensor {
            render_sensor(
                SensorReview {
                    report,
                    contract_id: None,
                    monitor_id: None,
                    recipients: Vec::new(),
                },
                json,
            )
        } else {
            render(report, json)
        }
    });
    if writeln!(io::stdout().lock(), "{output}").is_err() {
        return ExitCode::FAILURE;
    }
    ExitCode::from(code)
}
