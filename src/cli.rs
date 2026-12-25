//! The local CLI acts as the batch owner. Its noticeboard lasts for one invocation.
mod evolve;
mod storage;
mod transport;
pub use evolve::evolve;
use pasco::contract::Value;
use pasco::farm::{Disclosure, Noticeboard, RuntimeBatch};
use pasco::frontend::{CompiledService, HostGrant, MAX_SOURCE, Role, compile};
use pasco::logbook::Session;
use pasco::{Arena, Fuel};
use std::fs::File;
use std::io::{self, Read};
use std::path::Path;
use storage::Storage;

pub fn load(path: &str) -> Result<CompiledService, String> {
    let mut source = String::new();
    File::open(path)
        .and_then(|file| file.take(MAX_SOURCE as u64 + 1).read_to_string(&mut source))
        .map_err(|e| format!("{path}: {e}"))?;
    compile(&source).map_err(|errors| {
        errors
            .iter()
            .map(|d| d.render(path, &source))
            .collect::<Vec<_>>()
            .join("\n")
    })
}

pub fn check(path: &str) -> Result<(), String> {
    let source = load(path)?;
    println!(
        "Checked {}<{}>  {} nodes, {} outputs",
        source.name(),
        source.width(),
        source.nodes().len(),
        source.outputs().len()
    );
    println!(
        "  oblivious  fuel {}/{}  depth {}",
        source.cost().work,
        source.fuel_limit(),
        source.cost().depth
    );
    println!(
        "  exact_output  {:?}  verify <= {}",
        source.policy().objective,
        source.policy().max_verify
    );
    for (i, out) in source.outputs().iter().enumerate() {
        println!("  [{i}] {} <- {:?}", role_name(out.role), out.observation);
    }
    Ok(())
}

fn role_name(role: Role) -> &'static str {
    match role {
        Role::Owner => "owner",
        Role::Yard => "yard",
    }
}

fn batch(args: &[String], width: usize) -> Result<Vec<u16>, String> {
    let mut text = String::new();
    if matches!(args,[arg] if arg=="-") {
        io::stdin()
            .lock()
            .take(MAX_SOURCE as u64 + 1)
            .read_to_string(&mut text)
            .map_err(|_| "Could not read batch from standard input.")?;
    } else {
        text = args.join(" ");
    }
    if text.len() > MAX_SOURCE {
        return Err("Batch text exceeds 64 KiB.".into());
    }
    let mut values = Vec::with_capacity(width);
    for group in text.split(',') {
        if group.trim().is_empty() {
            return Err("Expected a batch of unsigned 16-bit weights.".into());
        }
        for token in group.split_whitespace() {
            if values.len() == width {
                return Err(format!("Expected exactly {width} weights."));
            }
            values.push(
                token
                    .parse::<u16>()
                    .map_err(|_| format!("Weight {} must be in 0..=65535.", values.len() + 1))?,
            );
        }
    }
    if values.len() != width {
        return Err(format!(
            "Expected exactly {width} weights, received {}.",
            values.len()
        ));
    }
    Ok(values)
}

fn display(value: Value) -> String {
    match value {
        Value::Weight(w) | Value::Difference(w) => format!("{w} kg"),
        Value::Bucket(n) => n.to_string(),
        Value::Flag(b) => b.to_string(),
        Value::Extrema(a, b) | Value::Pair(a, b) => format!("({a}, {b})"),
    }
}

pub fn run(path: &str, args: &[String]) -> Result<(), String> {
    // Finish static checks before reading any batch, including stdin.
    let source = load(path)?;
    let (storage, values) = match args {
        [flag, path, batch, values @ ..] if flag == "--logbook" && batch == "--batch" => {
            (Some(Storage::open(Path::new(path), false)?), values)
        }
        [batch, values @ .., flag, path] if batch == "--batch" && flag == "--logbook" => {
            (Some(Storage::open(Path::new(path), false)?), values)
        }
        [batch, values @ ..] if batch == "--batch" => (None, values),
        _ => return Err("Expected [--logbook FILE] --batch WEIGHTS...".into()),
    };
    preflight(&source, storage.as_ref().and_then(Storage::bytes))?;
    let weights = batch(values, source.width())?;
    with_service(
        &source,
        weights,
        storage.as_ref().and_then(Storage::bytes),
        |session, owner, yard| execute(&source, session.service(), owner, yard),
    )
}

pub fn audit(path: &str, book: &str, rollback: bool) -> Result<(), String> {
    let source = load(path)?;
    let mut store = Storage::open(Path::new(book), false)?;
    let bytes = with_service(
        &source,
        vec![0; source.width()],
        store.bytes(),
        |session, _, _| {
            if rollback {
                session.rollback()?;
            }
            evolve::revision(session.service(), 0);
            println!("Verified {} records", session.service().history().len());
            Ok(session.encode()?)
        },
    )?;
    if rollback {
        store.save(&bytes)?;
    }
    Ok(())
}

// Reject an untrusted archive before asking for a private batch. Replay it
// again under the real owner's bindings before any execution or release.
fn preflight(source: &CompiledService, saved: Option<&[u8]>) -> Result<(), String> {
    if saved.is_some() {
        with_service(source, vec![0; source.width()], saved, |_, _, _| Ok(()))?;
    }
    Ok(())
}

fn with_service<T>(
    source: &CompiledService,
    weights: Vec<u16>,
    saved: Option<&[u8]>,
    f: impl FnOnce(&mut Session<'_>, &pasco::farm::OwnerKey, &mut Noticeboard) -> Result<T, String>,
) -> Result<T, String> {
    let mut yard = Noticeboard::default();
    let board = source.yard().map(|_| yard.id());
    let disclosure = board
        .as_ref()
        .map_or(Disclosure::Private, |_| yard.disclosure());
    let (input, owner) =
        RuntimeBatch::owned(weights, disclosure).map_err(|e| format!("Batch rejected: {e:?}"))?;
    let mut service = Session::open(
        source,
        &input,
        HostGrant {
            owner: &owner,
            board: board.as_ref(),
            max_fuel: source.fuel_limit(),
            max_verify: source.policy().max_verify,
        },
        saved,
    )?;
    f(&mut service, &owner, &mut yard)
}

fn execute(
    source: &CompiledService,
    service: &pasco::frontend::RuntimeService<'_>,
    owner: &pasco::farm::OwnerKey,
    yard: &mut Noticeboard,
) -> Result<(), String> {
    let mut arena = Arena::try_new(source.width()).map_err(|_| "Cannot allocate scratch space.")?;
    let mut fuel = Fuel::new(source.fuel_limit());
    let results = service
        .execute_in(&mut arena, &mut fuel)
        .map_err(|e| format!("Run refused: {e:?}"))?;
    println!(
        "{}<{}>  fuel used {}  depth {}",
        source.name(),
        source.width(),
        source.fuel_limit() - fuel.remaining(),
        service.cost().depth
    );
    for (i, out) in source.outputs().iter().enumerate() {
        let slot = service.slot(i).ok_or("Missing output slot.")?;
        let value = match out.role {
            Role::Owner => {
                let sealed = results
                    .owner_output(&slot)
                    .ok_or("Missing private result.")?;
                owner.read_selection(&sealed).ok_or("Wrong owner.")?
            }
            Role::Yard => {
                let review = results.review(&slot).ok_or("Missing review.")?;
                yard.permit()
                    .post_review(&review)
                    .map_err(|e| format!("Release denied: {e:?}"))?;
                Value::Flag(yard.posted().ok_or("Missing yard result.")?)
            }
        };
        println!(
            "  {}  {:?} = {}",
            role_name(out.role),
            out.observation,
            display(value)
        );
    }
    Ok(())
}
