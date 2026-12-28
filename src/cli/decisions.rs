//! Owner-side utilities. Printing the result of an owner run never posts it.
use super::{Storage, read_source};
use pasco::Fuel;
use pasco::decision::plan::MAX_OWNER_BYTES;
use pasco::decision::{Decision, DecisionHistory};
use pasco::digest::sha256;
use std::io::{self, Read};
use std::path::Path;

mod delivery;
pub use delivery::delivery;
mod compose;
pub use compose::compose;
mod compete;
pub use compete::compete;
mod plan_file;
mod temporal;
pub use temporal::{monitor, shadow};

fn sensor(source: &str) -> Result<Decision, String> {
    let (decision, monitor) = Decision::compile_sensor(source)?;
    if let Some(id) = monitor {
        println!("monitor_id {id}");
    }
    Ok(decision)
}

pub fn check(source: &str) -> Result<(), String> {
    let d = sensor(source)?;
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
    let (plan, input) = match args {
        [flag, path, pin, hash, batch, tail @ ..]
            if flag == "--plan" && pin == "--expect-plan" && batch == "--batch" =>
        {
            (open_plan(source, path, hash)?, tail)
        }
        [book, path, batch, tail @ ..] if book == "--logbook" && batch == "--batch" => {
            (replay(source, path, None)?.active().clone(), tail)
        }
        [book, path, pin, head, batch, tail @ ..]
            if book == "--logbook" && pin == "--expect-head" && batch == "--batch" =>
        {
            (replay(source, path, Some(head))?.active().clone(), tail)
        }
        [flag, imp, batch, tail @ ..] if flag == "--impl" && batch == "--batch" => {
            (implementation(&Decision::compile(source)?, imp)?, tail)
        }
        [batch, tail @ ..] if batch == "--batch" => (Decision::compile(source)?, tail),
        _ => {
            return Err(
                "Expected [--impl FILE | --plan FILE --expect-plan HEX | --logbook FILE [--expect-head HEX]] --batch READINGS... or --batch -".into(),
            );
        }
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

pub fn owner(args: &[String]) -> Result<(), String> {
    let [source, out, path] = args else {
        return Err("Expected owner LAW --out NEW.pdo".into());
    };
    if out != "--out" {
        return Err("Expected owner LAW --out NEW.pdo".into());
    }
    let law = sensor(&read_source(source)?)?;
    let bytes = law.owner_bytes();
    if bytes.len() > MAX_OWNER_BYTES {
        return Err("owner exceeds 384 KiB".into());
    }
    export(path, &bytes)?;
    println!("contract_id {}", law.contract_id());
    Ok(())
}

pub fn plan(args: &[String]) -> Result<(), String> {
    match args {
        [a, source, b, imp, c, out] if a == "--law" && b == "--impl" && c == "--out" => {
            let law = sensor(&read_source(source)?)?;
            let next = implementation(&law, imp)?;
            let bytes = next.plan_bytes()?;
            export(out, &bytes)?;
            println!(
                "contract_id {}\nimpl_id {}\nplan_digest {}",
                law.contract_id(),
                next.impl_id(),
                sha256(&bytes)
            );
            Ok(())
        }
        _ => Err("Expected plan --law LAW --impl IMPL --out NEW.pdp".into()),
    }
}

fn open_plan(source: &str, path: &str, pin: &str) -> Result<Decision, String> {
    let expected = pin.parse()?;
    let law = Decision::compile_sensor(source)?.0;
    let bytes = plan_file::read(Path::new(path)).map_err(|e| format!("{path}: {e}"))?;
    law.load_plan(&bytes, expected)
}

pub fn verify_plan(args: &[String]) -> Result<(), String> {
    match args {
        [a, source, b, path, c, pin] if a == "--law" && b == "--plan" && c == "--expect-plan" => {
            let plan = open_plan(&read_source(source)?, path, pin)?;
            println!(
                "Verified PDP1  work {}/{}  depth {}",
                plan.cost().work,
                plan.fuel_limit(),
                plan.cost().depth
            );
            println!(
                "contract_id {}\nimpl_id {}\nplan_digest {}",
                plan.contract_id(),
                plan.impl_id(),
                pin
            );
            Ok(())
        }
        _ => Err("Expected verify-plan --law LAW --plan PLAN.pdp --expect-plan HEX".into()),
    }
}

pub fn certify(args: &[String]) -> Result<(), String> {
    match args {
        [a, source, b, imp, c, out] if a == "--law" && b == "--impl" && c == "--out" => {
            let law = sensor(&read_source(source)?)?;
            let plan = implementation(&law, imp)?;
            export(out, &plan.certificate().map_err(|e| e.human())?)
        }
        _ => Err("Expected --law LAW --impl IMPL --out NEW.pdc".into()),
    }
}

pub fn theories(args: &[String]) -> Result<(), String> {
    let (file, request) = match args {
        [law] => (law, None),
        [law, cert, name, flag, out] if cert == "--cert" && flag == "--out" => {
            (law, Some((name, out)))
        }
        _ => return Err("Expected theories LAW [--cert NAME --out NEW.pdc]".into()),
    };
    let decision = Decision::compile(&read_source(file)?)?;
    let reviews = decision.theory_reviews().map_err(|e| e.human())?;
    if let Some((name, out)) = request {
        let review = reviews
            .iter()
            .find(|r| &r.name == name)
            .ok_or("Unknown theory.")?;
        return export(out, &review.certificate);
    }
    println!("{} checked theories", reviews.len());
    for review in reviews {
        println!(
            "{}  work {} -> {}  depth {} -> {}  verify {}",
            review.name,
            review.reference.work,
            review.implementation.work,
            review.reference.depth,
            review.implementation.depth,
            review.verify_used
        );
    }
    Ok(())
}

pub(super) fn summary(history: &DecisionHistory) {
    let plan = history.active();
    println!(
        "revision {}  work {}  depth {}\ncontract_id {}\nimpl_id {}\nhead_digest {}",
        history.revision(),
        plan.cost().work,
        plan.cost().depth,
        history.contract_id(),
        plan.impl_id(),
        history.head_digest()
    );
}

fn replay(source: &str, path: &str, pin: Option<&str>) -> Result<DecisionHistory, String> {
    let store = Storage::open(Path::new(path), false)?;
    open_history(source, &store, pin)
}

pub(super) fn open_history(
    source: &str,
    store: &Storage,
    pin: Option<&str>,
) -> Result<DecisionHistory, String> {
    let book = DecisionHistory::open(source, store.bytes().ok_or("Missing history.")?, None)?;
    if pin.is_some_and(|s| s != book.head_digest().to_string()) {
        return Err("Trusted head mismatch.".into());
    }
    Ok(book)
}

pub(super) fn audit_source(
    source: &str,
    path: &str,
    rollback: bool,
    args: &[String],
) -> Result<(), String> {
    let (pin, out) = match args {
        [] => (None, None),
        [flag, s] if flag == "--expect-head" => (Some(s.as_str()), None),
        [flag, s] if !rollback && flag == "--out" => (None, Some(s)),
        [a, p, b, d] if !rollback && a == "--expect-head" && b == "--out" => {
            (Some(p.as_str()), Some(d))
        }
        _ if rollback => return Err("Expected [--expect-head HEX]".into()),
        _ => return Err("Expected [--expect-head HEX] [--out NEW.pdc]".into()),
    };
    let mut store = Storage::open(Path::new(path), false)?;
    let mut history = open_history(source, &store, pin)?;
    if rollback {
        history.rollback()?;
        store.save(&history.encode())?;
    }
    if let Some(dest) = out {
        export(
            dest,
            &history.active().certificate().map_err(|r| r.human())?,
        )?;
    }
    summary(&history);
    println!("Verified {} decision records", history.revision());
    Ok(())
}
