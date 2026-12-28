//! The local CLI acts as the batch owner. Its noticeboard lasts for one invocation.
mod cases;
pub use cases::cases;
pub mod decisions;
mod review;
pub use review::review;
mod evolve;
mod kernels;
pub use kernels::kernels;
mod storage;
mod transport;
pub use evolve::evolve;
use pasco::contract::Value;
use pasco::farm::{Disclosure, Noticeboard, RuntimeBatch};
use pasco::frontend::{
    CompiledFlock, CompiledService, Diagnostic, HostGrant, MAX_SOURCE, MAX_VERIFY, Program, Role,
    Span, compile_program,
};
use pasco::logbook::Session;
use pasco::selection::FlockSession;
use pasco::tags::{RuntimeFlock, Sheep, Tag};
use pasco::{Arena, Fuel};
use std::fs::File;
use std::io::{self, Read};
use std::path::Path;
use storage::Storage;

fn read_source(path: &str) -> Result<String, String> {
    let mut bytes = Vec::new();
    File::open(path)
        .and_then(|file| file.take(MAX_SOURCE as u64 + 1).read_to_end(&mut bytes))
        .map_err(|e| format!("{path}: {e}"))?;
    if bytes.len() > MAX_SOURCE {
        // Distinguish an oversized UTF-8 source cut mid-character by `take()`
        // from genuinely invalid UTF-8 earlier in the file.
        let valid_len = match std::str::from_utf8(&bytes) {
            Ok(text) => text.floor_char_boundary(MAX_SOURCE),
            Err(e) if e.error_len().is_none() && e.valid_up_to() + 4 > MAX_SOURCE => {
                e.valid_up_to().min(MAX_SOURCE)
            }
            Err(_) => return Err(format!("{path}: stream did not contain valid UTF-8")),
        };
        let prefix = std::str::from_utf8(bytes.get(..valid_len).unwrap_or_default())
            .map_err(|_| format!("{path}: stream did not contain valid UTF-8"))?;
        let diag = Diagnostic::new(
            Span {
                start: prefix.len(),
                end: prefix.len(),
            },
            "source exceeds 64 KiB",
        );
        return Err(diag.render(path, prefix));
    }
    String::from_utf8(bytes).map_err(|_| format!("{path}: stream did not contain valid UTF-8"))
}

pub fn load(path: &str) -> Result<Program, String> {
    legacy_source(path, &read_source(path)?)
}

fn legacy_source(path: &str, source: &str) -> Result<Program, String> {
    compile_program(source).map_err(|errors| {
        errors
            .iter()
            .map(|d| d.render(path, source))
            .collect::<Vec<_>>()
            .join("\n")
    })
}

pub fn check(path: &str) -> Result<(), String> {
    let text = read_source(path)?;
    if pasco::decision::is_decision(&text) {
        return decisions::check(&text);
    }
    let source = match legacy_source(path, &text)? {
        Program::Graph(source) => source,
        Program::Flock(f) => {
            println!(
                "Checked {}<Flock<{}>>  owner {}  oblivious  fuel {}/{}  depth {}  verify <= {}",
                f.name(),
                f.width(),
                f.observation(),
                2 * f.width() - 1,
                f.fuel_limit(),
                f.width() - 1,
                f.policy().max_verify
            );
            return Ok(());
        }
    };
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

fn batch_text(args: &[String]) -> Result<String, String> {
    if matches!(args, [arg] if arg == "-") {
        let mut bytes = Vec::new();
        io::stdin()
            .lock()
            .take(MAX_SOURCE as u64 + 1)
            .read_to_end(&mut bytes)
            .map_err(|_| "Could not read batch from standard input.")?;
        if bytes.len() > MAX_SOURCE {
            return Err("Batch text exceeds 64 KiB.".into());
        }
        return String::from_utf8(bytes)
            .map_err(|_| "Could not read batch from standard input.".into());
    }
    let total = args
        .iter()
        .map(String::len)
        .try_fold(args.len().saturating_sub(1), usize::checked_add);
    if total.is_none_or(|n| n > MAX_SOURCE) {
        return Err("Batch text exceeds 64 KiB.".into());
    }
    Ok(args.join(" "))
}

fn flock(args: &[String], width: usize) -> Result<RuntimeFlock, String> {
    let text = batch_text(args)?;
    let bad = "Expected one unsigned tag:kg pair per sheep.";
    let mut readings = Vec::with_capacity(width);
    for group in text.split(',') {
        if group.trim().is_empty() {
            return Err(bad.into());
        }
        for pair in group.split_whitespace() {
            let (tag, weight) = pair.split_once(':').ok_or(bad)?;
            if readings.len() == width {
                return Err(bad.into());
            }
            readings.push(Sheep {
                tag: Tag(tag.parse().map_err(|_| bad)?),
                kg: weight.parse().map_err(|_| bad)?,
            });
        }
    }
    if readings.len() != width {
        return Err(bad.into());
    }
    RuntimeFlock::try_from(readings).map_err(String::from)
}

fn select(f: &CompiledFlock, session: &FlockSession, input: &RuntimeFlock) -> Result<(), String> {
    let mut fuel = Fuel::new(f.fuel_limit());
    let mut arena = Arena::try_new(f.width()).map_err(|_| "Cannot allocate scratch space.")?;
    let tag = session
        .run_in(input, &mut arena, &mut fuel)
        .map_err(|e| format!("Selection refused: {e:?}"))?;
    println!(
        "{}<Flock<{}>>  fuel used {}  depth {}\n  owner  {} = tag {}",
        f.name(),
        f.width(),
        f.fuel_limit() - fuel.remaining(),
        session.cost().depth,
        f.observation(),
        tag.0
    );
    Ok(())
}

fn batch(args: &[String], width: usize) -> Result<Vec<u16>, String> {
    let text = batch_text(args)?;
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
        Value::Weight(w) | Value::Sum(w) | Value::Difference(w) => format!("{w} kg"),
        Value::Bucket(n) | Value::Count(n) => n.to_string(),
        Value::Flag(b) => b.to_string(),
        Value::Extrema(a, b) | Value::Pair(a, b) => format!("({a}, {b})"),
    }
}

pub fn run(path: &str, args: &[String]) -> Result<(), String> {
    // Finish static checks before reading any batch, including stdin.
    let text = read_source(path)?;
    if pasco::decision::is_decision(&text) {
        return decisions::run(&text, args);
    }
    let source = legacy_source(path, &text)?;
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
    let saved = storage.as_ref().and_then(Storage::bytes);
    let source = match source {
        Program::Graph(source) => source,
        Program::Flock(f) => {
            let session = FlockSession::open(&f, saved)?;
            return select(&f, &session, &flock(values, f.width())?);
        }
    };
    preflight(&source, saved)?;
    let weights = batch(values, source.width())?;
    with_service(
        &source,
        weights,
        storage.as_ref().and_then(Storage::bytes),
        |session, owner, yard| execute(&source, session.service(), owner, yard),
    )
}

pub fn audit(path: &str, book: &str, rollback: bool, args: &[String]) -> Result<(), String> {
    let text = read_source(path)?;
    if pasco::decision::is_decision(&text) {
        return decisions::audit_source(&text, book, rollback, args);
    }
    if !args.is_empty() {
        return Err("Expected --logbook FILE.".into());
    }
    let source = legacy_source(path, &text)?;
    let mut store = Storage::open(Path::new(book), false)?;
    let source = match source {
        Program::Graph(source) => source,
        Program::Flock(f) => {
            let mut session = FlockSession::open(&f, store.bytes())?;
            if rollback {
                session.rollback()?;
                store.save(&session.encode()?)?;
            }
            evolve::revision(session.history(), 0)?;
            println!("Verified {} records", session.history().len());
            return Ok(());
        }
    };
    let bytes = with_service(
        &source,
        vec![0; source.width()],
        store.bytes(),
        |session, _, _| {
            if rollback {
                session.rollback()?;
            }
            evolve::revision(session.service().history(), 0)?;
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
            max_verify: source.policy().max_verify.min(MAX_VERIFY),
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
