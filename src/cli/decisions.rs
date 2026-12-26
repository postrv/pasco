//! Owner-side utilities. Printing the result of an owner run never posts it.
use super::{Storage, read_source};
use pasco::Fuel;
use pasco::decision::Decision;
use std::io::{self, Read};
use std::path::Path;

pub fn check(source: &str) -> Result<(), String> {
    let d = Decision::compile(source)?;
    println!(
        "Checked {}<{}> {:?} {}  work {}/{}  depth {}  verify <= {}",
        d.name(),
        d.width(),
        d.scalar(),
        d.unit(),
        d.cost().work,
        d.fuel_limit(),
        d.cost().depth,
        d.verify_limit()
    );
    println!("contract_id {}\nimpl_id {}", d.contract_id(), d.impl_id());
    for (slot, (domain, law)) in d.outputs().enumerate() {
        println!("  [{slot}] {domain} <- {law}");
    }
    Ok(())
}

fn readings(args: &[String], width: usize) -> Result<Vec<u64>, String> {
    const CAP: usize = 96 * 1024;
    let text = if matches!(args,[s] if s=="-") {
        let mut text = String::new();
        io::stdin()
            .lock()
            .take((CAP + 1) as u64)
            .read_to_string(&mut text)
            .map_err(|_| "cannot read window")?;
        text
    } else {
        if args
            .iter()
            .map(String::len)
            .try_fold(args.len(), usize::checked_add)
            .is_none_or(|n| n > CAP)
        {
            return Err("window exceeds 96 KiB".into());
        }
        args.join(" ")
    };
    if text.len() > CAP {
        return Err("window exceeds 96 KiB".into());
    }
    let mut values = Vec::with_capacity(width);
    for word in text.split_whitespace() {
        if values.len() >= width {
            return Err(format!("expected {width} readings"));
        }
        values.push(
            word.parse()
                .map_err(|_| "expected unsigned integer readings")?,
        );
    }
    if values.len() != width {
        return Err(format!("expected {width} readings"));
    }
    Ok(values)
}

fn implementation(law: &Decision, path: &str) -> Result<Decision, String> {
    law.with_impl(&read_source(path)?).map_err(|e| e.human())
}

pub fn run(source: &str, args: &[String]) -> Result<(), String> {
    let law = Decision::compile(source)?;
    let (plan, input) = match args {
        [flag, imp, batch, tail @ ..] if flag == "--impl" && batch == "--batch" => {
            (implementation(&law, imp)?, tail)
        }
        [batch, tail @ ..] if batch == "--batch" => (law, tail),
        _ => return Err("Expected [--impl FILE] --batch READINGS... or --batch -".into()),
    };
    let mut fuel = Fuel::new(plan.fuel_limit());
    let values = plan.evaluate(&readings(input, plan.width())?, &mut fuel)?;
    println!(
        "{}  owner preview  fuel used {}  depth {}",
        plan.name(),
        plan.fuel_limit() - fuel.remaining(),
        plan.cost().depth
    );
    for ((recipient, name), value) in plan.outputs().zip(values) {
        println!("  {recipient}  {name} = {value}");
    }
    Ok(())
}

fn export(path: &str, bytes: &[u8]) -> Result<(), String> {
    let mut target = Storage::open(Path::new(path), true)?;
    if target.bytes().is_some() {
        return Err("Expected a new certificate path.".into());
    }
    target.save(bytes)?;
    println!("Wrote {} certificate bytes to {path}", bytes.len());
    Ok(())
}

pub fn certify(args: &[String]) -> Result<(), String> {
    match args {
        [a, source, b, imp, c, out] if a == "--law" && b == "--impl" && c == "--out" => {
            let law = Decision::compile(&read_source(source)?)?;
            let plan = implementation(&law, imp)?;
            export(out, &plan.certificate().map_err(|e| e.human())?)
        }
        _ => Err("Expected --law LAW --impl IMPL --out NEW.pdc".into()),
    }
}
