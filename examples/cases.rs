//! Use the decision law as a source of fixtures for an existing Rust function.
use pasco::decision::{Decision, cases::MAX_CASES};

fn breach(batch: &[u64]) -> bool {
    batch.iter().filter(|&&ms| ms > 200).count() >= 6
}

fn main() -> Result<(), String> {
    let law = Decision::compile(include_str!("latency.law.pasco"))?;
    let suite = law.cases(Some("release"), MAX_CASES, None)?;
    if suite.outputs != ["breach"] || suite.truncated {
        return Err("check the approved outputs and case limits".into());
    }
    for case in &suite.cases {
        if case.expected != [breach(&case.input)] {
            return Err(format!("{} failed ({})", case.id, case.reason));
        }
    }
    println!("{} synthetic windows agreed", suite.cases.len());
    Ok(())
}

#[test]
fn legacy_agrees_on_generated_cases() {
    main().unwrap();
}
