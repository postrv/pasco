//! End-to-end checks against the Rust interpreter. Only the independent
//! execution test requires Node. Inputs here are synthetic test vectors.
use pasco::Fuel;
use pasco::contract::Value;
use pasco::farm::{Noticeboard, RuntimeBatch};
use pasco::frontend::{HostGrant, Role, compile};
use pasco::graph::proposer::{Strategy, propose_width};
use pasco::graph::wire::{GraphNode, GraphPlan};
use pasco::logbook::Session;
use pasco::proof::VerifyFuel;
use pasco::proof::spread::{Step::*, propose};
use pasco::proof::wire::encode_spread;
use pasco::wasm::emit;
use std::io::{ErrorKind, Write};
use std::process::{Command, Stdio};

const FARM: &str = include_str!("../examples/farm.pasco");

const NODE: &str = r#"
const assert = require('node:assert/strict');
const data = require('node:fs').readFileSync(0);
let at = 4 + data.readUInt32LE(0);
const code = new WebAssembly.Module(data.subarray(4, at));
assert.deepEqual(WebAssembly.Module.imports(code), []);
const {memory, width, slots, input, output, run, clear} = new WebAssembly.Instance(code).exports;
assert.equal(memory.buffer.byteLength, 65536);
assert.throws(() => memory.grow(1), RangeError);
assert.equal(width.value, Number(process.argv[1]));
assert.equal(slots.value, Number(process.argv[2]));
assert.equal(input.value, 0);
assert.equal(output.value, 8192);
const mem = Buffer.from(memory.buffer);
const n = 2 * width.value, size = 4 * slots.value;
const out = mem.subarray(output.value, output.value + size);
while (at < data.length) {
    out.fill(255);
    data.copy(mem, 0, at, at + n);
    at += n;
    assert.equal(run(), output.value);
    assert.deepEqual(out, data.subarray(at, at + size));
    at += size;
    assert(mem.subarray(0, output.value).every(x => x === 0));
    assert(mem.subarray(output.value + size).every(x => x === 0));
    mem.fill(255, 0, n);
    clear();
    assert(mem.every(x => x === 0));
}
assert.equal(at, data.length);
"#;

fn check(source: &str, batches: &[Vec<u16>], install: impl Fn(&mut Session)) -> Vec<u8> {
    let graph = compile(source).unwrap();
    let mut module = Vec::new();
    let mut cases = Vec::new();
    for weights in batches {
        let board = Noticeboard::default();
        let (input, key) = RuntimeBatch::owned(weights.clone(), board.disclosure()).unwrap();
        let id = board.id();
        let grant = || HostGrant {
            owner: &key,
            board: graph.yard().map(|_| &id),
            max_fuel: graph.fuel_limit(),
            max_verify: graph.policy().max_verify,
        };
        let mut session = Session::open(&graph, &input, grant(), None).unwrap();
        install(&mut session);
        let bytes = emit(&session).unwrap();
        if module.is_empty() {
            let saved = session.encode().unwrap();
            let restored = Session::open(&graph, &input, grant(), Some(&saved)).unwrap();
            assert_eq!(emit(&restored).unwrap(), bytes);
            module = bytes;
        } else {
            assert_eq!(module, bytes, "module must be independent of the batch");
        }
        cases.extend(weights.iter().flat_map(|w| w.to_le_bytes()));
        let service = session.service();
        let run = service.execute(&mut Fuel::new(graph.fuel_limit())).unwrap();
        for (i, binding) in graph.outputs().iter().enumerate() {
            let slot = service.slot(i).unwrap();
            let value = match binding.role {
                Role::Owner => key
                    .read_selection(&run.owner_output(&slot).unwrap())
                    .unwrap(),
                Role::Yard => Value::Flag(key.read_review(&run.review(&slot).unwrap()).unwrap()),
            };
            let lanes = match value {
                Value::Extrema(a, b) | Value::Pair(a, b) => [a, b],
                Value::Flag(flag) => [u16::from(flag), 0],
                Value::Weight(n)
                | Value::Count(n)
                | Value::Sum(n)
                | Value::Difference(n)
                | Value::Bucket(n) => [n, 0],
            };
            cases.extend(lanes.into_iter().flat_map(u16::to_le_bytes));
        }
        assert_eq!(board.posted(), None);
    }
    assert!(module.starts_with(b"\0asm\x01\0\0\0"));
    let mut child = match Command::new("node")
        .args(["-e", NODE])
        .arg(graph.width().to_string())
        .arg(graph.outputs().len().to_string())
        .stdin(Stdio::piped())
        .spawn()
    {
        Ok(child) => child,
        Err(e) if e.kind() == ErrorKind::NotFound => {
            eprintln!("Skipping independent Wasm execution: node is not installed");
            return module;
        }
        Err(e) => panic!("{e}"),
    };
    let mut pipe = child.stdin.take().unwrap();
    pipe.write_all(&(module.len() as u32).to_le_bytes())
        .unwrap();
    pipe.write_all(&module).unwrap();
    pipe.write_all(&cases).unwrap();
    drop(pipe);
    assert!(child.wait().unwrap().success());
    module
}

fn upgrade(session: &mut Session, plan: GraphPlan) {
    let frame = plan
        .encode_width(session.width(), session.service().head())
        .unwrap();
    session
        .try_upgrade(&mut VerifyFuel::new(2000), &frame)
        .unwrap();
}

#[test]
fn scan_and_evolved_endpoints_match_all_five_rust_outputs() {
    let mut batches = vec![vec![
        52, 61, 48, 55, 63, 50, 57, 60, 49, 54, 58, 51, 56, 62, 53, 59,
    ]];
    for gap in [0, 9, 10, 19, 20, u16::MAX] {
        let mut v = vec![u16::MAX; 16];
        v[9] -= gap;
        batches.push(v);
    }
    let initial = check(FARM, &batches, |_| {});
    let evolved = check(FARM, &batches, |session| {
        for strategy in [Strategy::Bypass, Strategy::Endpoints] {
            let plan = session.service().plan().unwrap();
            upgrade(
                session,
                propose_width(16, &plan, strategy).unwrap().unwrap(),
            );
        }
    });
    assert_ne!(initial, evolved);
}

fn example(width: usize, graph: &str) -> String {
    format!(
        "service Test<{width}> {{
        grant {{ fuel <= 1000000 cost oblivious domain owner {{ observe Sorted; quota 0 }} }}
        graph {{ {graph} }}
        evolve {{ preserves exact_output improves work verify <= 2000 }}
    }}"
    )
}

#[test]
fn projections_ranks_and_saturating_aggregates_cover_edges_and_wide_inputs() {
    let source = example(
        5,
        "
        e = Extrema(batch)
        d = Diff(e)
        p = Pair(e, Diff, Max)
        emit owner <- e, Identity(p), First(p), Second(p), Pair(e, Min, Max),
            Bucket(d, 257), Bucket(e, 1), WithinRange(d, 10), Band(e, 1..65535),
            Sorted(batch), CountAtLeast(batch, 65535), SumClamped(batch)",
    );
    check(
        &source,
        &[
            vec![0; 5],
            vec![1, 3, 4, 2, 2],
            vec![65535, 0, 123, 65535, 12],
        ],
        |_| {},
    );
    for n in [1, 4096] {
        let source = example(
            n,
            "emit owner <- Extrema(batch), OrderStatistic(batch, 0),
            CountAtLeast(batch, 0), SumClamped(batch)",
        );
        check(&source, &[vec![65535; n], vec![0; n]], |_| {});
    }
}

#[test]
fn certified_flags_honor_final_probes_and_fixed_zero_threshold_prefixes() {
    for k in [10, 0] {
        let source = example(3, &format!("emit owner <- SpreadFlag(Extrema(batch), {k})"));
        let batches = [
            vec![30, 30, 10],
            vec![30, 30, 30],
            vec![40, 20, 25],
            vec![0, 65535, 0],
        ];
        check(&source, &batches, |session| {
            let program = if k == 10 {
                [Compare(0, 1), Compare(1, 2), Probe(1, 2)]
            } else {
                [Probe(0, 1), Compare(1, 2), Compare(0, 2)]
            };
            let claims = propose::<3>(&program).unwrap();
            let frame = if k == 10 {
                encode_spread::<3, 10>(&program, &claims)
            } else {
                encode_spread::<3, 0>(&program, &claims)
            }
            .unwrap();
            upgrade(
                session,
                GraphPlan {
                    nodes: vec![GraphNode::Flag { frame }],
                    outputs: vec![0],
                },
            );
        });
    }
}
