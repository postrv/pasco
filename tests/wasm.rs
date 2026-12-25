//! End-to-end checks against the Rust interpreter. Only the independent
//! execution test requires Node. Inputs here are synthetic test vectors.
use pasco::Fuel;
use pasco::contract::{Observation, Value};
use pasco::farm::{Noticeboard, RuntimeBatch};
use pasco::frontend::{HostGrant, Role, compile};
use pasco::graph::proposer::{Strategy, propose_width, tournament};
use pasco::graph::wire::{GraphNode, GraphPlan};
use pasco::logbook::Session;
use pasco::proof::VerifyFuel;
use pasco::proof::spread::{Step::*, propose};
use pasco::proof::wire::encode_spread;
use pasco::wasm::{emit, emit_scalar};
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
// Trap accidental wide stores into the gap and the rest of linear memory.
mem.fill(0xa5);
const cleared = Buffer.from(mem);
cleared.fill(0, 0, n);
cleared.fill(0, output.value, output.value + size);
while (at < data.length) {
    out.fill(255);
    data.copy(mem, 0, at, at + n);
    at += n;
    assert.equal(run(), output.value);
    assert.deepEqual(out, data.subarray(at, at + size));
    at += size;
    assert(mem.subarray(0, n).every(x => x === 0));
    assert.deepEqual(mem.subarray(n, output.value), cleared.subarray(n, output.value));
    assert.deepEqual(mem.subarray(output.value + size), cleared.subarray(output.value + size));
    mem.fill(255, 0, n);
    clear();
    assert.deepEqual(mem, cleared);
}
assert.equal(at, data.length);
"#;

fn check(source: &str, batches: &[Vec<u16>], install: impl Fn(&mut Session)) -> Vec<u8> {
    let graph = compile(source).unwrap();
    let mut modules = [Vec::new(), Vec::new()];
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
        let generate = |s: &Session| [emit(s).unwrap(), emit_scalar(s).unwrap()];
        let bytes = generate(&session);
        if modules[0].is_empty() {
            let saved = session.encode().unwrap();
            let restored = Session::open(&graph, &input, grant(), Some(&saved)).unwrap();
            assert_eq!(generate(&restored), bytes);
            modules = bytes;
        } else {
            assert_eq!(modules, bytes, "modules must be independent of the batch");
        }
        cases.extend(weights.iter().flat_map(|w| w.to_le_bytes()));
        let service = session.service();
        let run = service.execute(&mut Fuel::new(graph.fuel_limit())).unwrap();
        // Rust and Wasm share a small sorting network. Verify its outputs
        // independently before using this run as the expected byte string.
        let mut ordered = weights.clone();
        ordered.sort_unstable();
        for (i, binding) in graph.outputs().iter().enumerate() {
            let slot = service.slot(i).unwrap();
            let value = match binding.role {
                Role::Owner => key
                    .read_selection(&run.owner_output(&slot).unwrap())
                    .unwrap(),
                Role::Yard => Value::Flag(key.read_review(&run.review(&slot).unwrap()).unwrap()),
            };
            if let Observation::OrderStatistic(k) = binding.observation {
                assert_eq!(value, Value::Weight(ordered[usize::from(k)]));
            }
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
    let [module, scalar] = modules;
    execute(&module, graph.width(), graph.outputs().len(), &cases);
    if scalar != module {
        execute(&scalar, graph.width(), graph.outputs().len(), &cases);
    }
    module
}

fn execute(module: &[u8], width: usize, slots: usize, cases: &[u8]) {
    assert!(module.starts_with(b"\0asm\x01\0\0\0"));
    let mut child = match Command::new("node")
        .args(["-e", NODE])
        .arg(width.to_string())
        .arg(slots.to_string())
        .stdin(Stdio::piped())
        .spawn()
    {
        Ok(child) => child,
        Err(e) if e.kind() == ErrorKind::NotFound => {
            eprintln!("Skipping independent Wasm execution: node is not installed");
            return;
        }
        Err(e) => panic!("{e}"),
    };
    let mut pipe = child.stdin.take().unwrap();
    pipe.write_all(&(module.len() as u32).to_le_bytes())
        .unwrap();
    pipe.write_all(module).unwrap();
    pipe.write_all(cases).unwrap();
    drop(pipe);
    assert!(child.wait().unwrap().success());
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
fn vector_tails_counts_and_rank_boundaries_match_scalar_execution() {
    for n in [8, 9, 15, 17, 33, 64, 65, 72, 79, 128, 145, 4095, 4096] {
        let source = example(
            n,
            &format!(
                "emit owner <- Extrema(batch), CountAtLeast(batch, 0),
                 CountAtLeast(batch, 32768), CountAtLeast(batch, 65535),
                 SumClamped(batch), OrderStatistic(batch, 0),
                 OrderStatistic(batch, {}), OrderStatistic(batch, {})",
                n / 2,
                n - 1
            ),
        );
        let mut exact = vec![1; n];
        exact[n - 1] = u16::MAX - (n as u16);
        let mut saturated = exact.clone();
        saturated[n - 1] += 2;
        let varying = (0..n).map(|i| ((i * 25601) ^ (i >> 2)) as u16).collect();
        let mut ties = vec![32767; n];
        ties[n - 1] = u16::MAX;
        ties[n / 2] = 32768;
        check(&source, &[exact, saturated, varying, ties], |_| {});
    }
}

#[test]
fn all_sorted_slots_fit_even_with_large_local_indices() {
    for n in [7, 31, 64] {
        let source = example(n, "emit owner <- Sorted(batch)");
        let scrambled = (0..n).map(|i| ((i * 17231) % 65536) as u16).collect();
        check(&source, &[scrambled, vec![65535; n]], |_| {});
    }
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

#[test]
fn tournament_flags_and_ranks_can_reuse_wires() {
    let source = example(
        17,
        "emit owner <- SpreadFlag(Extrema(batch), 10),
         OrderStatistic(batch, 8), OrderStatistic(batch, 16)",
    );
    let mut wide = vec![65535; 17];
    wide[16] -= 10;
    let mut narrow = wide.clone();
    narrow[16] += 1;
    check(&source, &[wide, narrow], |session| {
        let plan = session.service().plan().unwrap();
        upgrade(
            session,
            propose_width(17, &plan, Strategy::Fuse).unwrap().unwrap(),
        );
    });
}

#[test]
fn a_different_valid_schedule_still_executes_its_compare_swaps() {
    let source = example(9, "emit owner <- Extrema(batch)");
    let batch = [vec![51, 60, 65535, 7, 1000, 0, 6, 9, 2]];
    let module = |swap| {
        check(&source, &batch, |session| {
            let mut program = tournament::<9>().unwrap();
            if swap {
                program.swap(0, 1); // independent comparisons
            }
            let claims = propose::<9>(&program).unwrap();
            upgrade(
                session,
                GraphPlan {
                    nodes: vec![GraphNode::Endpoints { program, claims }],
                    outputs: vec![0],
                },
            );
        })
    };
    assert_ne!(module(false), module(true));
}

#[test]
fn simd_sorting_networks_satisfy_zero_one_principle_and_all_width_classes() {
    // Exhaustive 0-1 principle across all 256 binary inputs on width 8.
    let source8 = example(8, "emit owner <- Sorted(batch)");
    let binary8: Vec<Vec<u16>> = (0..256u16)
        .map(|bits| (0..8).map(|i| (bits >> i) & 1).collect())
        .collect();
    check(&source8, &binary8, |_| {});

    // Every width class: 1..=4 (scalar), 5..=8 (1 vec), 9..=16 (2 vecs),
    // 17..=32 (4 vecs + 4x4 transpose), 33..=64 (8 vecs + 8x8 transpose).
    for n in [
        1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 24, 31, 32, 33, 40, 47, 48, 49, 56, 63, 64,
    ] {
        let source = example(n, "emit owner <- Sorted(batch)");
        let asc: Vec<u16> = (0..n).map(|i| (i * 997) as u16).collect();
        let desc: Vec<u16> = asc.iter().rev().copied().collect();
        let alt: Vec<u16> = (0..n)
            .map(|i| if i % 2 == 0 { u16::MAX } else { 0 })
            .collect();
        let scrambled: Vec<u16> = (0..n)
            .map(|i| ((i as u32).wrapping_mul(2654435761) >> 16) as u16)
            .collect();
        let bytes_edge: Vec<u16> = (0..n)
            .map(|i| match i % 7 {
                0 => 0x0000,
                1 => 0x00ff,
                2 => 0x0100,
                3 => 0x7fff,
                4 => 0x8000,
                5 => 0xff00,
                _ => 0xffff,
            })
            .collect();
        check(
            &source,
            &[
                vec![0; n],
                vec![u16::MAX; n],
                asc,
                desc,
                alt,
                scrambled,
                bytes_edge,
            ],
            |_| {},
        );
    }
}

#[test]
fn topk_and_sorted_fused_with_extrema_counts_and_sums_match_rust() {
    for n in [4, 5, 7, 8, 15, 16, 31, 32, 48, 63, 64] {
        let k = n.min(5);
        let source = example(
            n,
            &format!(
                "e = Extrema(batch)
                 emit owner <- TopK(batch, {k}), e, Diff(e),
                 CountAtLeast(batch, 0), CountAtLeast(batch, 32768),
                 CountAtLeast(batch, 65535), SumClamped(batch)"
            ),
        );
        let scrambled: Vec<u16> = (0..n).map(|i| ((i * 19417) ^ 0x55aa) as u16).collect();
        let mut cross_sat = vec![0; n];
        cross_sat[0] = u16::MAX;
        cross_sat[n - 1] = 1;
        check(
            &source,
            &[vec![0; n], vec![u16::MAX; n], scrambled, cross_sat],
            |_| {},
        );
    }
}

#[test]
fn fused_reductions_tail_saturation_and_swar_thresholds_match_rust() {
    // Cover every tail length, SWAR i64 boundaries, and SIMD chain thresholds
    // (1..=7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 136, 256, 4095, 4096).
    for n in [
        1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 136, 256, 4095,
        4096,
    ] {
        let mut cross_sat = vec![0; n];
        cross_sat[0] = u16::MAX;
        cross_sat[n - 1] = 1;
        let mut exact_max = vec![0; n];
        exact_max[0] = u16::MAX - 1;
        exact_max[n - 1] = 1;
        let boundary: Vec<u16> = (0..n)
            .map(|i| match i % 8 {
                0 => 0,
                1 => 1,
                2 => 255,
                3 => 256,
                4 => 32767,
                5 => 32768,
                6 => 32769,
                _ => u16::MAX,
            })
            .collect();
        let batches = [
            vec![0; n],
            vec![u16::MAX; n],
            cross_sat,
            exact_max,
            boundary,
        ];

        // Pure SumClamped + CountAtLeast (triggers SWAR i64 + fused load-erase in scalar & SIMD).
        let swar_src = example(
            n,
            "emit owner <- SumClamped(batch), CountAtLeast(batch, 0),
             CountAtLeast(batch, 1), CountAtLeast(batch, 32767),
             CountAtLeast(batch, 32768), CountAtLeast(batch, 32769),
             CountAtLeast(batch, 65534), CountAtLeast(batch, 65535)",
        );
        check(&swar_src, &batches, |_| {});

        // Combined Extrema + SumClamped + CountAtLeast (fused single-pass + load-erase).
        let fused_src = example(
            n,
            "e = Extrema(batch)
             emit owner <- e, SumClamped(batch), CountAtLeast(batch, 32768),
             Bucket(e, 1), Bucket(e, 2), Bucket(e, 16), Bucket(e, 257),
             Band(e, 0..10), Band(e, 10..20), Band(e, 1..65535)",
        );
        check(&fused_src, &batches, |_| {});
    }
}

#[test]
fn rank_selection_tiers_and_multi_rank_in_place_byte_edges_match_rust() {
    // Exercises:
    // - 5..=64: single-rank SIMD sorting network (including 63, 64)
    // - 65..=128: 2-bit register-resident i8x16 byte-split search (65, 79, 127, 128)
    // - > 128: non-destructive i16x8 + final in-place packed i8x16 + zeroing (129, 145, 256, 4095, 4096)
    // - scalar: SWAR i64 bit-15 peel + 15-bit loop
    for n in [
        7, 17, 33, 63, 64, 65, 79, 127, 128, 129, 145, 256, 4095, 4096,
    ] {
        let single_src = example(
            n,
            &format!("emit owner <- OrderStatistic(batch, {})", n / 2),
        );
        let multi_src = example(
            n,
            &format!(
                "emit owner <- OrderStatistic(batch, 1), OrderStatistic(batch, {}),
                 OrderStatistic(batch, {}), Extrema(batch), SumClamped(batch)",
                n / 2,
                n - 2
            ),
        );
        let mut near_max = vec![u16::MAX; n];
        near_max[0] = u16::MAX - 1;
        near_max[n - 1] = 0xff00;
        let mut near_zero = vec![0; n];
        near_zero[n / 2] = 1;
        near_zero[n - 1] = 0x00ff;
        let all_ff00 = vec![0xff00; n];
        let mut hi_ties = vec![0x8000; n];
        for (i, w) in hi_ties.iter_mut().enumerate() {
            *w = match i % 5 {
                0 => 0x7fff,
                1 => 0x8000,
                2 => 0x8001,
                3 => 0x80ff,
                _ => 0x8100,
            };
        }
        let pseudo_rand: Vec<u16> = (0..n)
            .map(|i| ((i as u32).wrapping_mul(2654435761) >> 16) as u16)
            .collect();
        let batches = [
            vec![0; n],
            vec![u16::MAX; n],
            all_ff00,
            near_max,
            near_zero,
            hi_ties,
            pseudo_rand,
        ];
        check(&single_src, &batches, |_| {});
        check(&multi_src, &batches, |_| {});
    }
}

#[test]
fn explicit_probe_flag_with_sorted_and_wide_scalar_tournament_compactness() {
    // Non-tournament explicit probe flag combined with Sorted verifies
    // explicit wire execution does not clobber sorted wire results.
    let source = example(
        3,
        "emit owner <- SpreadFlag(Extrema(batch), 10), Sorted(batch), Extrema(batch)",
    );
    let batches = [
        vec![30, 30, 10],
        vec![30, 30, 30],
        vec![40, 20, 25],
        vec![0, 65535, 0],
    ];
    check(&source, &batches, |session| {
        let program = [Compare(0, 1), Compare(1, 2), Probe(1, 2)];
        let claims = propose::<3>(&program).unwrap();
        let frame = encode_spread::<3, 10>(&program, &claims).unwrap();
        upgrade(
            session,
            GraphPlan {
                nodes: vec![
                    GraphNode::Flag { frame },
                    GraphNode::OrderStatistic(0),
                    GraphNode::OrderStatistic(1),
                    GraphNode::OrderStatistic(2),
                    GraphNode::Scan,
                ],
                outputs: vec![0, 1, 2, 3, 4],
            },
        );
    });

    // Wide evolved tournament must lower cleanly in scalar mode without
    // unrolling thousands of compare-swaps or declaring dead wire locals.
    let wide_src = example(64, "emit owner <- Extrema(batch)");
    let graph = compile(&wide_src).unwrap();
    let weights: Vec<u16> = (0..64).map(|i| (i * 1009) as u16).collect();
    let board = Noticeboard::default();
    let (input, key) = RuntimeBatch::owned(weights.clone(), board.disclosure()).unwrap();
    let grant = HostGrant {
        owner: &key,
        board: None,
        max_fuel: graph.fuel_limit(),
        max_verify: graph.policy().max_verify,
    };
    let mut session = Session::open(&graph, &input, grant, None).unwrap();
    let plan = session.service().plan().unwrap();
    upgrade(
        &mut session,
        propose_width(64, &plan, Strategy::Endpoints)
            .unwrap()
            .unwrap(),
    );
    let scalar = emit_scalar(&session).unwrap();
    assert!(
        scalar.len() < 2048,
        "wide scalar tournament should lower to a compact reduction, got {} bytes",
        scalar.len()
    );
    check(&wide_src, &[weights, vec![u16::MAX; 64]], |s| {
        let p = s.service().plan().unwrap();
        upgrade(
            s,
            propose_width(64, &p, Strategy::Endpoints).unwrap().unwrap(),
        );
    });

    // Many distinct CountAtLeast thresholds force chains=1 fallback cleanly.
    let thresholds: String = (1..=20)
        .map(|k| format!("CountAtLeast(batch, {})", k * 3000))
        .collect::<Vec<_>>()
        .join(", ");
    let many_src = example(
        256,
        &format!("emit owner <- Extrema(batch), SumClamped(batch), {thresholds}"),
    );
    let ramp: Vec<u16> = (0..256).map(|i| (i * 256) as u16).collect();
    check(
        &many_src,
        &[ramp, vec![u16::MAX; 256], vec![0; 256]],
        |_| {},
    );
}
