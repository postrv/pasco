//! Host-only code generation and measurement. Never benchmark private input.
use super::{Storage, load, with_service};
use pasco::contract::Value;
use pasco::farm::OwnerKey;
use pasco::frontend::{CompiledFlock, CompiledService, Program, Role, RuntimeService};
use pasco::selection::FlockSession;
use pasco::tags::{RuntimeFlock, Sheep, Tag};
use pasco::wasm::{emit, emit_scalar};
use pasco::{Arena, Fuel};
use std::fs::OpenOptions;
use std::hint::black_box;
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::Instant;

pub fn kernels(cmd: &str, path: &str, mut args: &[String]) -> Result<(), String> {
    let source = load(path)?;
    let mut book = None;
    let mut output = None;
    let mut wasm = false;
    let mut scalar = false;
    let mut iterations = None;
    while let Some((arg, tail)) = args.split_first() {
        if arg == "--scalar" || (cmd == "bench" && arg == "--wasm") {
            let flag = if arg == "--scalar" {
                &mut scalar
            } else {
                &mut wasm
            };
            if *flag {
                return Err(format!("Duplicate {cmd} option {arg}."));
            }
            *flag = true;
            args = tail;
            continue;
        }
        let (value, rest) = tail
            .split_first()
            .filter(|(value, _)| !value.starts_with("--"))
            .ok_or_else(|| format!("Missing value for {arg}."))?;
        match arg.as_str() {
            "--logbook" if book.is_none() => book = Some(Storage::open(Path::new(value), false)?),
            "--wasm" if cmd == "emit" && output.is_none() => output = Some(value),
            "--iterations" if cmd == "bench" && iterations.is_none() => {
                iterations = Some(
                    value
                        .parse::<usize>()
                        .ok()
                        .filter(|n| (1..=10_000_000).contains(n))
                        .ok_or("Expected 1 to 10000000 iterations.")?,
                );
            }
            _ => return Err(format!("Unknown or duplicate {cmd} option {arg}.")),
        }
        args = rest;
    }
    let saved = book.as_ref().and_then(Storage::bytes);
    if scalar && !wasm && output.is_none() {
        return Err("--scalar requires --wasm.".into());
    }
    let emit_module = if scalar { emit_scalar } else { emit };
    let source = match source {
        Program::Graph(source) => source,
        Program::Flock(flock) if cmd == "bench" && !wasm => {
            return tagged_bench(&flock, saved.ok_or(NEED_BOOK)?, iterations);
        }
        Program::Flock(_) => return Err("Wasm requires a weight graph.".into()),
    };
    if cmd == "emit" {
        let dest = output.ok_or("Expected --wasm FILE.")?;
        return with_service(&source, vec![0; source.width()], saved, |s, _, _| {
            let module = emit_module(s)?;
            let mut file = OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(dest)
                .map_err(|e| format!("Cannot create {dest}: {e}"))?;
            file.write_all(&module)
                .and_then(|_| file.sync_all())
                .map_err(|e| format!("Cannot write Wasm: {e}"))?;
            println!(
                "Emitted revision {} to {dest} ({} bytes)",
                s.service().head().revision,
                module.len()
            );
            Ok(())
        });
    }
    let saved = saved.ok_or(NEED_BOOK)?;
    let input: Vec<u16> = (0..source.width()).map(reading).collect();
    let n = iterations.unwrap_or_else(|| default_count(source.cost().work));
    with_service(&source, input.clone(), None, |base, key, _| {
        with_service(&source, input.clone(), Some(saved), |active, key2, _| {
            let expected = answers(&source, base.service(), key)?;
            if expected != answers(&source, active.service(), key2)? {
                return Err("Benchmark outputs differ.".into());
            }
            let graphs = [base.service(), active.service()];
            println!(
                "{} synthetic readings, {n} batches per sample, median of 7 samples",
                source.width()
            );
            for (label, s) in ["anchor", "active"].into_iter().zip(graphs) {
                println!(
                    "{label}  revision {}  work {}  depth {}",
                    s.head().revision,
                    s.cost().work,
                    s.cost().depth
                );
            }
            if wasm {
                wasm_bench(
                    n,
                    &input,
                    &expected,
                    [emit_module(base)?, emit_module(active)?],
                )
            } else {
                let mut arena =
                    Arena::try_new(source.width()).map_err(|_| "Cannot allocate arena.")?;
                native_bench(n, graphs.map(|g| (g, g.cost().work)), |graph, fuel| {
                    graph.execute_in(&mut arena, fuel)
                })
            }
        })
    })
}

const NEED_BOOK: &str = "Use --logbook FILE to compare a saved revision with the anchor.";

fn reading(i: usize) -> u16 {
    ((i as u32).wrapping_mul(2654435761) >> 16) as u16
}

fn default_count(fuel: usize) -> usize {
    (5_000_000 / fuel.max(1)).clamp(1, 100_000)
}

fn tagged_bench(
    source: &CompiledFlock,
    saved: &[u8],
    iterations: Option<usize>,
) -> Result<(), String> {
    let base = FlockSession::open(source, None)?;
    let active = FlockSession::open(source, Some(saved))?;
    let width = source.width();
    // Normalize once. For width >= 2 the lowest weight is tied across the
    // root of the balanced tree, with the higher tag supplied first.
    let records: Vec<_> = (0..width)
        .map(|i| Sheep {
            tag: Tag((width - i) as u16),
            kg: if i == 0 || i == width / 2 {
                0
            } else {
                reading(i).max(1)
            },
        })
        .collect();
    let input = RuntimeFlock::try_from(records)?;
    let expected = Tag(width.div_ceil(2) as u16);
    let sessions = [&base, &active].map(|s| (s, width + s.cost().work));
    let mut arena = Arena::try_new(width).map_err(|_| "Cannot allocate arena.")?;
    for (session, price) in sessions {
        let mut fuel = Fuel::new(price);
        let tag = session
            .run_in(&input, &mut arena, &mut fuel)
            .map_err(|_| "Cannot validate synthetic flock.")?;
        if tag != expected || fuel.remaining() != 0 {
            return Err("Unexpected benchmark tag or fuel charge.".into());
        }
    }
    let n = iterations.unwrap_or_else(|| default_count(width + base.cost().work));
    println!("{width} synthetic sheep, {n} batches per sample, median of 7 samples");
    for (label, (s, price)) in ["anchor", "active"].into_iter().zip(sessions) {
        println!(
            "{label}  revision {}  work {}  depth {}  fuel {price}",
            s.head().revision,
            s.cost().work,
            s.cost().depth
        );
    }
    native_bench(n, sessions, |session, fuel| {
        session.run_in(black_box(&input), &mut arena, fuel)
    })
}

fn answers(
    source: &CompiledService,
    g: &RuntimeService<'_>,
    owner: &OwnerKey,
) -> Result<Vec<Value>, String> {
    let values = g
        .execute(&mut Fuel::new(g.cost().work))
        .map_err(|_| "Cannot validate synthetic batch.")?;
    source
        .outputs()
        .iter()
        .enumerate()
        .map(|(i, out)| {
            let slot = g.slot(i).ok_or("Missing graph slot.")?;
            match out.role {
                Role::Owner => values
                    .owner_output(&slot)
                    .and_then(|s| owner.read_selection(&s)),
                Role::Yard => values
                    .review(&slot)
                    .and_then(|s| owner.read_review(&s))
                    .map(Value::Flag),
            }
            .ok_or_else(|| "Cannot read benchmark slot.".into())
        })
        .collect()
}

fn native_bench<S: Copy, T, E>(
    n: usize,
    sessions: [(S, usize); 2],
    mut execute: impl FnMut(S, &mut Fuel) -> Result<T, E>,
) -> Result<(), String> {
    let mut measure = |(service, price): (S, usize), count: usize| -> Result<f64, String> {
        let start = Instant::now();
        for _ in 0..count {
            let result = execute(black_box(service), &mut Fuel::new(price))
                .map_err(|_| "Benchmark execution failed.")?;
            black_box(result);
        }
        Ok(start.elapsed().as_nanos().max(1) as f64 / count as f64)
    };
    let [base, active] = sessions;
    for session in sessions {
        measure(session, n.min(1024))?;
    }
    let mut a = [0.0; 7];
    let mut b = [0.0; 7];
    for (round, (x, y)) in a.iter_mut().zip(&mut b).enumerate() {
        if round % 2 == 0 {
            *x = measure(base, n)?;
            *y = measure(active, n)?;
        } else {
            *y = measure(active, n)?;
            *x = measure(base, n)?;
        }
    }
    for (label, mut samples) in [("anchor", a), ("active", b)] {
        samples.sort_unstable_by(f64::total_cmp);
        let ns = samples[3];
        println!(
            "Rust {label}  {ns:.2} ns/batch  {:.3} million batches/s",
            1000.0 / ns
        );
    }
    Ok(())
}

fn wasm_bench(
    n: usize,
    input: &[u16],
    expected: &[Value],
    modules: [Vec<u8>; 2],
) -> Result<(), String> {
    let mut message = Vec::new();
    for module in modules {
        message.extend((module.len() as u32).to_le_bytes());
        message.extend(module);
    }
    for x in input {
        message.extend(x.to_le_bytes());
    }
    for v in expected {
        let pair = match *v {
            Value::Pair(a, b) | Value::Extrema(a, b) => [a, b],
            Value::Flag(b) => [u16::from(b), 0],
            Value::Weight(x)
            | Value::Difference(x)
            | Value::Bucket(x)
            | Value::Count(x)
            | Value::Sum(x) => [x, 0],
        };
        for value in pair {
            message.extend(value.to_le_bytes());
        }
    }
    let mut node = Command::new("node")
        .arg("-e")
        .arg(include_str!("bench.js"))
        .arg(n.to_string())
        .env_remove("NODE_OPTIONS")
        .stdin(Stdio::piped())
        .spawn()
        .map_err(|e| format!("Wasm timing requires Node.js: {e}"))?;
    let written = node
        .stdin
        .take()
        .ok_or("Cannot open Node input.")?
        .write_all(&message);
    let status = node.wait().map_err(|e| e.to_string())?;
    if !status.success() || written.is_err() {
        return Err("Wasm validation or timing failed.".into());
    }
    Ok(())
}
