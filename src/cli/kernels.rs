//! Host-only code generation and measurement. Never benchmark private input.
use super::{Storage, load, with_service};
use pasco::contract::Value;
use pasco::farm::OwnerKey;
use pasco::frontend::{CompiledService, Program, Role, RuntimeService};
use pasco::wasm::emit;
use pasco::{Arena, Fuel};
use std::fs::OpenOptions;
use std::hint::black_box;
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::Instant;

pub fn kernels(cmd: &str, path: &str, mut args: &[String]) -> Result<(), String> {
    let Program::Graph(source) = load(path)? else {
        return Err("Wasm and bench require a weight graph.".into());
    };
    let mut book = None;
    let mut output = None;
    let mut wasm = false;
    let mut iterations = None;
    while let Some((arg, tail)) = args.split_first() {
        if cmd == "bench" && arg == "--wasm" && !wasm {
            wasm = true;
            args = tail;
            continue;
        }
        let (value, rest) = tail
            .split_first()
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
    if cmd == "emit" {
        let dest = output.ok_or("Expected --wasm FILE.")?;
        return with_service(&source, vec![0; source.width()], saved, |s, _, _| {
            let module = emit(s)?;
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
    if saved.is_none() {
        return Err("Use --logbook FILE to compare a saved revision with the anchor.".into());
    }
    let input: Vec<u16> = (0..source.width())
        .map(|i| ((i as u32).wrapping_mul(2654435761) >> 16) as u16)
        .collect();
    let n = iterations.unwrap_or_else(|| (5_000_000 / source.cost().work.max(1)).clamp(1, 100_000));
    with_service(&source, input.clone(), None, |base, key, _| {
        with_service(&source, input.clone(), saved, |active, key2, _| {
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
                wasm_bench(n, &input, &expected, [emit(base)?, emit(active)?])
            } else {
                native_bench(n, source.width(), graphs)
            }
        })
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

fn native_bench(n: usize, width: usize, graphs: [&RuntimeService<'_>; 2]) -> Result<(), String> {
    let mut arena = Arena::try_new(width).map_err(|_| "Cannot allocate arena.")?;
    let mut measure = |service: &RuntimeService<'_>, count: usize| -> Result<f64, String> {
        let work = service.cost().work;
        let start = Instant::now();
        for _ in 0..count {
            let result = black_box(service)
                .execute_in(&mut arena, &mut Fuel::new(work))
                .map_err(|_| "Benchmark execution failed.")?;
            black_box(result);
        }
        Ok(start.elapsed().as_nanos().max(1) as f64 / count as f64)
    };
    let [base, active] = graphs;
    for graph in graphs {
        measure(graph, n.min(1024))?;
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
