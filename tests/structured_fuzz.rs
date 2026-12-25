//! Deterministic structure-aware regression tests. A failing case prints
//! its seed. Replay it with e.g.
//! PASCO_FUZZ_SEED=42 PASCO_FUZZ_ROUNDS=1 cargo test --test structured_fuzz
use pasco::contract::{
    CostMode, Observation, Scalar,
    Value::{self, Bucket, Count, Difference, Extrema, Flag, Pair, Sum, Weight},
};
use pasco::digest::{Hasher, sha256};
use pasco::evolution::{CostImprovement, GraphPolicy, GraphService, ProofLimits, ProofService};
use pasco::farm::{Disclosure, RuntimeBatch};
use pasco::frontend::{HostGrant, compile};
use pasco::graph::proposer::{Strategy, propose_width, tournament};
use pasco::graph::wire::{GraphHead, GraphNode, GraphPlan, decode_snapshot};
use pasco::graph::{ContractGraph, DomainGrant, DomainId, GraphGrant, InfoClass, root_cost};
use pasco::proof::spread::{Claim, Endpoints, Step, Step::*, propose, verify};
use pasco::proof::wire::encode_upgrade_width;
use pasco::proof::{Merge, ProofError, Rewrite::AssocRight, RunError, Selection, VerifyFuel};
use pasco::protocol::Decision;
use pasco::selection_protocol::{Kind, Request as SelectionRequest, decode_reply};
use pasco::spread::{Adaptive, Oblivious};
use pasco::tags::{
    MinSheepAny, MinSheepCanonical, MinSheepIndependent as Tagged, MinWeight, RuntimeFlock, Sheep,
    Tag,
};
use pasco::{Arena, Fuel};
use std::env;

struct Case(u64);

impl Case {
    fn pick(&mut self, bound: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (self.0 >> 32) as usize % bound
    }

    fn weight(&mut self) -> u16 {
        match self.pick(5) {
            0 => 0,
            1 => u16::MAX,
            _ => self.pick(65536) as u16,
        }
    }

    fn shuffle<T>(&mut self, items: &mut [T]) {
        for i in (1..items.len()).rev() {
            items.swap(i, self.pick(i + 1));
        }
    }
}

fn cases(test: impl Fn(&mut Case) + std::panic::RefUnwindSafe) {
    let setting = |name, default| env::var(name).map_or(default, |n| n.parse::<u64>().unwrap());
    let start = setting("PASCO_FUZZ_SEED", 0x50415343);
    let count = setting("PASCO_FUZZ_ROUNDS", 128);
    assert!(count > 0);
    for i in 0..count {
        let seed = start.wrapping_add(i);
        if let Err(cause) = std::panic::catch_unwind(|| test(&mut Case(seed))) {
            eprintln!(
                "Replay with PASCO_FUZZ_SEED={seed} PASCO_FUZZ_ROUNDS=1 cargo test --test structured_fuzz"
            );
            std::panic::resume_unwind(cause);
        }
    }
}

#[test]
fn source_and_graph_rewrites_agree_with_a_sorted_reference() {
    cases(|rng| {
        let n = 1 + rng.pick(39);
        let fuel = 3 * n - 2;
        let k = rng.weight();
        let a = rng.pick(65535);
        let b = a + 1 + rng.pick(65535 - a);
        let text = format!(
            "service Batch<{n}> {{
            grant {{ fuel <= {fuel} cost oblivious domain owner {{ observe Extrema; quota 0 }} }}
            graph {{
                root = Extrema(batch) gap = Diff(root)
                emit owner <- Min(root), Max(root), gap, Band(gap, {a}..{b}), SpreadFlag(gap, {k})
            }}
            evolve {{ preserves exact_output improves depth verify <= 2000 }}
        }}"
        );
        let source = compile(&text).unwrap();
        let reversed = text.replace(&format!("{a}..{b}"), &format!("{b}..{a}"));
        let problem = compile(&reversed).unwrap_err().remove(0);
        assert_eq!(
            &reversed[problem.span.start..problem.span.end],
            b.to_string()
        );

        let input: Vec<_> = (0..n).map(|_| rng.weight()).collect();
        let mut sorted = input.clone();
        sorted.sort_unstable();
        let gap = sorted[n - 1] - sorted[0];
        let expected = [
            Weight(sorted[0]),
            Weight(sorted[n - 1]),
            Difference(gap),
            Flag((a..b).contains(&usize::from(gap))),
            Flag(gap >= k),
        ];
        let (batch, key) = RuntimeBatch::owned(input, Disclosure::Private).unwrap();
        let grant = HostGrant {
            owner: &key,
            board: None,
            max_fuel: fuel,
            max_verify: 2000,
        };
        let mut host = source.deploy_runtime(&batch, grant).unwrap();
        let head = host.head();
        let plan = propose_width(n, &source.plan(), Strategy::Bypass)
            .unwrap()
            .unwrap();
        let frame = plan.encode_width(n, head).unwrap();
        assert_eq!(decode_snapshot(&frame).unwrap(), (n, head, plan.clone()));
        let mut budget = VerifyFuel::new(2000);
        let mut changed = plan;
        changed.outputs.swap(0, 1);
        let swapped = changed.encode_width(n, head).unwrap();
        assert!(
            host.auto_upgrade(&mut budget)
                .try_upgrade(&swapped)
                .is_err()
        );
        assert_eq!(host.head(), head);
        for replaced in [false, true] {
            if replaced {
                host.auto_upgrade(&mut budget).try_upgrade(&frame).unwrap();
            }
            let run = host.execute(&mut Fuel::new(fuel)).unwrap();
            for (slot, value) in expected.iter().enumerate() {
                let sealed = run.owner_output(&host.slot(slot).unwrap()).unwrap();
                assert_eq!(key.read_selection(&sealed), Some(*value));
            }
        }
        // A valid frame becomes malformed by replacing just one output index.
        let mut invalid = frame;
        let slot = invalid.len() - 1 - rng.pick(changed.outputs.len());
        invalid[slot] = changed.nodes.len() as u8;
        assert_eq!(decode_snapshot(&invalid), Err(ProofError::InvalidFrame));
    });
}

#[test]
fn typed_rotations_preserve_the_first_minimum_in_priority_order() {
    cases(|rng| {
        let n = 3 + rng.pick(30);
        let mut order = (0..n).collect::<Vec<_>>();
        rng.shuffle(&mut order);
        let kg: Vec<_> = (0..n).map(|_| rng.pick(4) as u16).collect();
        let winner = *order.iter().min_by_key(|i| kg[**i]).unwrap();
        let mut sheep: Vec<_> = kg
            .iter()
            .enumerate()
            .map(|(i, &kg)| Sheep {
                tag: Tag(i as u16),
                kg,
            })
            .collect();
        rng.shuffle(&mut sheep);
        let flock = RuntimeFlock::try_from(sheep).unwrap();
        let mut root = order[0];
        let mut scan = Vec::new();
        for &next in &order[1..] {
            scan.push(Merge(root, next));
            root = root.min(next);
        }
        let i = rng.pick(n - 2);
        let Merge(a, b) = scan[i];
        let Merge(_, c) = scan[i + 1];
        let mut rotated = scan.clone();
        rotated[i] = Merge(b, c);
        rotated[i + 1] = Merge(a, b.min(c));
        let mut budget = VerifyFuel::new(1000);
        let original = Selection::<Tagged, 0>::verify_width(n, &scan, &mut budget).unwrap();
        let next = original
            .check_upgrade(&rotated, &[AssocRight(i)], &mut budget)
            .unwrap();
        for plan in [&original, &next] {
            assert_eq!(
                plan.run_runtime(&flock, &mut Fuel::new(2 * n - 1)),
                Ok(Tag(winner as u16))
            );
        }
        // Still a valid reduction, but the same proof cannot exchange tie priorities.
        rotated[i] = Merge(c, b);
        Selection::<Tagged, 0>::verify_width(n, &rotated, &mut budget).unwrap();
        assert_eq!(
            original
                .check_upgrade(&rotated, &[AssocRight(i)], &mut budget)
                .unwrap_err(),
            ProofError::BadCertificate
        );
    });
}

fn interpret(steps: &[Step], mut input: [u16; 4]) -> bool {
    for &step in steps {
        match step {
            Compare(i, j) if input[i] > input[j] => input.swap(i, j),
            Probe(i, j) if input[i].abs_diff(input[j]) >= 2 => return true,
            _ => {}
        }
    }
    input[0].abs_diff(input[3]) >= 2
}

#[test]
fn pair_coverage_matches_ternary_oracle_at_threshold_two() {
    cases(|rng| {
        let mut program = Vec::new();
        for _ in 0..rng.pick(5) {
            let i = rng.pick(3);
            program.push(Compare(i, i + 1 + rng.pick(3 - i)));
        }
        let mut pairs = [
            Probe(0, 1),
            Probe(0, 2),
            Probe(1, 2),
            Probe(1, 3),
            Probe(2, 3),
        ];
        rng.shuffle(&mut pairs);
        program.extend(pairs);
        // Every missed ordered pair is witnessed by a 0 and a 2 among 1s.
        // Remove a random suffix of probes while retaining valid wire indices.
        for removed in [0, 1 + rng.pick(pairs.len())] {
            let steps = &program[..program.len() - removed];
            let claimed = propose::<4>(steps).unwrap();
            let checked = verify::<4, 2, Adaptive>(steps, &claimed, &mut VerifyFuel::new(200));
            let mut exact = true;
            for mut code in 0..81 {
                let input = std::array::from_fn(|_| {
                    let x = code % 3;
                    code /= 3;
                    x
                });
                let expected = input.contains(&0) && input.contains(&2);
                exact &= interpret(steps, input) == expected;
                if let Ok(plan) = &checked {
                    assert_eq!(
                        plan.run(&input, &mut Fuel::new(plan.max_fuel())),
                        Ok(expected)
                    );
                }
            }
            if !exact {
                assert!(matches!(checked, Err(ProofError::MissingExtrema)));
            } else {
                assert!(checked.is_ok());
            }
        }
    });
}

#[test]
fn streaming_digest_matches_standard_library_vectors_at_padding_boundaries() {
    // Reference: Python hashlib.sha256(bytes(range(n))).hexdigest().
    let vectors = [
        (
            55,
            "463eb28e72f82e0a96c0a4cc53690c571281131f672aa229e0d45ae59b598b59",
        ),
        (
            56,
            "da2ae4d6b36748f2a318f23e7ab1dfdf45acdc9d049bd80e59de82a60895f562",
        ),
        (
            63,
            "29af2686fd53374a36b0846694cc342177e428d1647515f078784d69cdb9e488",
        ),
        (
            64,
            "fdeab9acf3710362bd2658cdc9a29e8f9c757fcf9811603a8c447cd1d9151108",
        ),
        (
            65,
            "4bfd2c8b6f1eec7a2afeb48b934ee4b2694182027e6d0fc075074f2fabb31781",
        ),
        (
            119,
            "da18797ed7c3a777f0847f429724a2d8cd5138e6ed2895c3fa1a6d39d18f7ec6",
        ),
        (
            120,
            "f52b23db1fbb6ded89ef42a23ce0c8922c45f25c50b568a93bf1c075420bbb7c",
        ),
        (
            128,
            "471fb943aa23c511f6f72f8d1652d9c880cfa392ad80503120547703e56a2be5",
        ),
    ];
    cases(|rng| {
        for (n, expected) in vectors {
            let input: Vec<u8> = (0..n).collect();
            let mut remaining = input.as_slice();
            let mut stream = Hasher::new();
            while !remaining.is_empty() {
                let (part, tail) = remaining.split_at(1 + rng.pick(remaining.len()));
                stream.update(part);
                stream.update(&[]);
                remaining = tail;
            }
            assert_eq!(stream.finalize(), sha256(&input));
            assert_eq!(sha256(&input).to_string(), expected);
        }
    });
}

// Reference step-by-step left-biased merge oracle (independent of packed fast paths).
fn eval_merge_oracle(program: &[Merge], by_tag: &[Sheep]) -> Sheep {
    let mut wires: Vec<Option<Sheep>> = by_tag.iter().copied().map(Some).collect();
    for &Merge(a, b) in program {
        let left = wires[a].expect("live left wire");
        let right = wires[b].expect("live right wire");
        let winner = if left.kg <= right.kg { left } else { right };
        wires[a.max(b)] = None;
        wires[a.min(b)] = Some(winner);
    }
    wires[0].expect("final root")
}

fn adversarial_weights(rng: &mut Case, n: usize) -> Vec<u16> {
    match rng.pick(8) {
        0 => vec![0; n],
        1 => vec![u16::MAX; n],
        2 => (0..n).map(|_| rng.pick(2) as u16).collect(),
        3 => (0..n)
            .map(|_| if rng.pick(2) == 0 { 0 } else { u16::MAX })
            .collect(),
        4 => (0..n).map(|_| rng.pick(4) as u16).collect(),
        5 => {
            let mut v = vec![500; n];
            let pos = rng.pick(n);
            v[pos] = if rng.pick(2) == 0 { 0 } else { u16::MAX };
            v
        }
        6 => (0..n).map(|i| (n - 1 - i) as u16).collect(),
        _ => (0..n).map(|_| rng.weight()).collect(),
    }
}

fn unique_tags(rng: &mut Case, n: usize) -> Vec<u16> {
    // Include 0 and u16::MAX boundaries while remaining strictly unique.
    let mut tags = Vec::with_capacity(n);
    let mut next: u32 = match rng.pick(3) {
        0 => 0,
        1 => 65536 - (n as u32),
        _ => rng.pick(65536 - n) as u32,
    };
    let max_step = ((65536 - next as usize) / n.max(1)).clamp(1, 17);
    for rem in (0..n).rev() {
        tags.push(next as u16);
        let room = (65535usize.saturating_sub(next as usize)).saturating_sub(rem);
        let step = 1 + rng.pick(max_step.min(room + 1));
        next = (next as usize + step).min(65535) as u32;
    }
    tags
}

fn eval_selection_round<C: pasco::proof::SelectionContract>(
    width: usize,
    program: &[Merge],
    flock: &RuntimeFlock,
    expected: C::Output,
) where
    C::Output: Copy + PartialEq + std::fmt::Debug,
{
    let mut vfuel = VerifyFuel::new(width + program.len());
    let checked = Selection::<C, 0>::verify_width(width, program, &mut vfuel).unwrap();
    assert_eq!(vfuel.remaining(), 0);
    let need = checked.execution_fuel();
    let mut exact = Fuel::new(need);
    assert_eq!(checked.run_runtime(flock, &mut exact), Ok(expected));
    assert_eq!(exact.remaining(), 0);

    let mut arena = Arena::try_new(width).unwrap();
    let mut exact = Fuel::new(need);
    assert_eq!(
        checked.run_runtime_in(flock, &mut arena, &mut exact),
        Ok(expected)
    );
    assert_eq!(exact.remaining(), 0);

    let mut short = Fuel::new(need - 1);
    assert!(matches!(
        checked.run_runtime(flock, &mut short),
        Err(RunError::Fuel(_))
    ));
    assert_eq!(short.remaining(), need - 1);

    if width > 1 {
        let mut small = Arena::try_new(width - 1).unwrap();
        let mut intact = Fuel::new(need);
        assert_eq!(
            checked.run_runtime_in(flock, &mut small, &mut intact),
            Err(RunError::AllocationFailed)
        );
        assert_eq!(intact.remaining(), need);
    }
}

#[test]
fn ordered_tagged_selection_fast_paths_and_lemmas_match_oracle() {
    const EDGE_WIDTHS: &[usize] = &[
        1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 96, 128,
    ];
    cases(|rng| {
        let width = if rng.pick(2) == 0 {
            EDGE_WIDTHS[rng.pick(EDGE_WIDTHS.len())]
        } else {
            1 + rng.pick(96)
        };
        let tags = unique_tags(rng, width);
        let weights = adversarial_weights(rng, width);
        let by_tag: Vec<_> = tags
            .iter()
            .zip(&weights)
            .map(|(&tag, &kg)| Sheep { tag: Tag(tag), kg })
            .collect();
        let mut sheep = by_tag.clone();
        rng.shuffle(&mut sheep);
        let flock = RuntimeFlock::try_from(sheep).unwrap();

        // 1) Canonical left-fold (exercises Shape::Fold fast path across all 4 contracts).
        let fold: Vec<_> = (1..width).map(|i| Merge(0, i)).collect();
        let fold_oracle = eval_merge_oracle(&fold, &by_tag);
        eval_selection_round::<MinSheepCanonical>(width, &fold, &flock, fold_oracle.tag);
        eval_selection_round::<Tagged>(width, &fold, &flock, fold_oracle.tag);
        eval_selection_round::<MinSheepAny>(width, &fold, &flock, fold_oracle.tag);
        eval_selection_round::<MinWeight>(width, &fold, &flock, fold_oracle.kg);

        // 2) Self-merge padded fold (forces Shape::Other interpreter on canonical tie order).
        let mut padded = Vec::with_capacity(width);
        padded.push(Merge(0, 0));
        padded.extend_from_slice(&fold);
        eval_selection_round::<MinSheepCanonical>(width, &padded, &flock, fold_oracle.tag);
        eval_selection_round::<Tagged>(width, &padded, &flock, fold_oracle.tag);

        // 3) Arbitrary tie-priority permutation + operand swaps (must NOT be misclassified
        // into the packed (kg, tag) fast path when operand priority differs from tag order).
        if width >= 2 {
            let mut order: Vec<_> = (0..width).collect();
            rng.shuffle(&mut order);
            let mut root = order[0];
            let mut custom = Vec::with_capacity(width - 1);
            for &next in &order[1..] {
                if rng.pick(2) == 0 {
                    custom.push(Merge(root, next));
                } else {
                    custom.push(Merge(next, root));
                }
                root = root.min(next);
            }
            let custom_oracle = eval_merge_oracle(&custom, &by_tag);
            eval_selection_round::<Tagged>(width, &custom, &flock, custom_oracle.tag);
            eval_selection_round::<MinSheepAny>(width, &custom, &flock, custom_oracle.tag);
            eval_selection_round::<MinWeight>(width, &custom, &flock, custom_oracle.kg);
        }

        // 4) Balanced midpoint tree via certified lemma + ApplyLemma + rollback + re-apply
        // (exercises Shape::Balanced fast path and lemma verification).
        if (4..=65).contains(&width) {
            let mut service = ProofService::<Tagged, 0>::deploy_runtime(
                width,
                &fold,
                fold.len(),
                CostImprovement::Pareto,
                ProofLimits::default(),
                &mut VerifyFuel::new(2 * width),
            )
            .unwrap();
            let make_req = |s: &ProofService<Tagged, 0>, prev| SelectionRequest {
                previous: prev,
                objective: CostImprovement::Pareto,
                cost: s.cost(),
                max_verify: 10_000,
                max_bytes: 8_192,
                head: GraphHead {
                    revision: s.revision(),
                    digest: s.head_digest(),
                },
                snapshot: encode_upgrade_width::<Tagged>(width, s.revision(), s.program(), &[])
                    .unwrap(),
                lemmas: s.lemma_digests().collect(),
            };
            let req1 = make_req(&service, Decision::Initial);
            let reply1 = req1.propose().unwrap().unwrap();
            let (kind1, lemma_bytes) = decode_reply(&reply1, req1.head).unwrap();
            assert_eq!(kind1, Kind::Lemma);
            service
                .register_lemma_bytes(lemma_bytes, &mut VerifyFuel::new(10_000))
                .unwrap();

            let req2 = make_req(&service, Decision::Accepted);
            let reply2 = req2.propose().unwrap().unwrap();
            let (kind2, upgrade_bytes) = decode_reply(&reply2, req2.head).unwrap();
            assert_eq!(kind2, Kind::Upgrade);
            service
                .auto_upgrade(&mut VerifyFuel::new(10_000))
                .try_upgrade(upgrade_bytes)
                .unwrap();
            let balanced_oracle = eval_merge_oracle(service.program(), &by_tag);
            assert_eq!(balanced_oracle.tag, fold_oracle.tag);
            assert_eq!(
                service.run_runtime(&flock, &mut Fuel::new(service.execution_fuel())),
                Ok(balanced_oracle.tag)
            );
            let mut arena = Arena::try_new(width).unwrap();
            assert_eq!(
                service.run_runtime_in(
                    &flock,
                    &mut arena,
                    &mut Fuel::new(service.execution_fuel())
                ),
                Ok(balanced_oracle.tag)
            );

            // Rollback restores fold; re-applying the same lemma re-reaches balanced tree.
            service.rollback().unwrap();
            assert_eq!(
                service.run_runtime(&flock, &mut Fuel::new(service.execution_fuel())),
                Ok(fold_oracle.tag)
            );
            let req3 = make_req(&service, Decision::Accepted);
            let reply3 = req3.propose().unwrap().unwrap();
            let (kind3, reuse_bytes) = decode_reply(&reply3, req3.head).unwrap();
            assert_eq!(kind3, Kind::Upgrade);
            service
                .auto_upgrade(&mut VerifyFuel::new(10_000))
                .try_upgrade(reuse_bytes)
                .unwrap();
            assert_eq!(
                service.run_runtime_in(
                    &flock,
                    &mut arena,
                    &mut Fuel::new(service.execution_fuel())
                ),
                Ok(balanced_oracle.tag)
            );
            assert!(service.verify_chain());
        }
    });
}

fn eval_compare_swap(program: &[Step], input: &[u16]) -> (u16, u16) {
    let mut wires = input.to_vec();
    for &step in program {
        let Compare(i, j) = step else {
            panic!("unexpected probe in endpoint program")
        };
        if wires[i] > wires[j] {
            wires.swap(i, j);
        }
    }
    (wires[0], wires[wires.len() - 1])
}

fn compute_claims(width: usize, program: &[Step]) -> Vec<Claim> {
    let mut wires = vec![Claim { min: 1, max: 1 }; width];
    let mut claims = Vec::with_capacity(program.len());
    for &step in program {
        let Compare(i, j) = step else {
            claims.push(Claim { min: 0, max: 0 });
            continue;
        };
        let min = wires[i].min + wires[j].min;
        let max = wires[i].max + wires[j].max;
        wires[i] = Claim { min, max: 0 };
        wires[j] = Claim { min: 0, max };
        claims.push(Claim { min, max });
    }
    claims
}

fn check_const_tournament<const N: usize>(rng: &mut Case) {
    let program = tournament::<N>().unwrap();
    let claims = propose::<N>(&program).unwrap();
    let charge = N + program.len();
    let mut budget = VerifyFuel::new(3 * charge);
    let ep = Endpoints::<N>::verify(&program, &claims, &mut budget).unwrap();
    let obl = verify::<N, 10, Oblivious>(&program, &claims, &mut budget).unwrap();
    let adp = verify::<N, 10, Adaptive>(&program, &claims, &mut budget).unwrap();
    assert_eq!(budget.remaining(), 0);

    let weights = adversarial_weights(rng, N);
    let input: [u16; N] = weights.as_slice().try_into().unwrap();
    let expected = (*input.iter().min().unwrap(), *input.iter().max().unwrap());
    assert_eq!(eval_compare_swap(&program, &input), expected);

    let mut fuel = Fuel::new(ep.max_fuel());
    assert_eq!(ep.run(&input, &mut fuel), Ok(expected));
    assert_eq!(fuel.remaining(), 0);
    let mut arena = Arena::try_new(N).unwrap();
    assert_eq!(
        ep.run_in(&input, &mut arena, &mut Fuel::new(ep.max_fuel())),
        Ok(expected)
    );
    let flag_expected = expected.1 - expected.0 >= 10;
    assert_eq!(
        obl.run_in(&input, &mut arena, &mut Fuel::new(obl.max_fuel())),
        Ok(flag_expected)
    );
    assert_eq!(
        adp.run_in(&input, &mut arena, &mut Fuel::new(adp.max_fuel())),
        Ok(flag_expected)
    );

    // Fuel underflow and undersized arena must fail before spending fuel on tournament fast path.
    let mut short = Fuel::new(ep.max_fuel() - 1);
    assert!(matches!(ep.run(&input, &mut short), Err(RunError::Fuel(_))));
    assert_eq!(short.remaining(), ep.max_fuel() - 1);
    if N > 1 {
        let mut small = Arena::try_new(N - 1).unwrap();
        let mut intact = Fuel::new(ep.max_fuel());
        assert_eq!(
            ep.run_in(&input, &mut small, &mut intact),
            Err(RunError::AllocationFailed)
        );
        assert_eq!(intact.remaining(), ep.max_fuel());
    }

    // Crafted valid non-tournament schedule (extra redundant comparison at end) must still match.
    if N >= 2 {
        let mut extra = program.clone();
        extra.push(Compare(0, N - 1));
        let extra_claims = propose::<N>(&extra).unwrap();
        let non_tourn =
            Endpoints::<N>::verify(&extra, &extra_claims, &mut VerifyFuel::new(N + extra.len()))
                .unwrap();
        assert_eq!(
            non_tourn.run(&input, &mut Fuel::new(non_tourn.max_fuel())),
            Ok(expected)
        );
    }

    // Malformed networks must always be rejected.
    if !program.is_empty() {
        let drop_idx = rng.pick(program.len());
        let mut dropped = program.clone();
        dropped.remove(drop_idx);
        let dropped_claims = propose::<N>(&dropped).unwrap();
        assert_eq!(
            Endpoints::<N>::verify(
                &dropped,
                &dropped_claims,
                &mut VerifyFuel::new(N + dropped.len())
            )
            .unwrap_err(),
            ProofError::MissingExtrema
        );

        let bad_idx = rng.pick(program.len());
        for bad_step in [Compare(0, 0), Compare(N - 1, 0), Compare(0, N)] {
            let mut bad = program.clone();
            bad[bad_idx] = bad_step;
            assert_eq!(
                Endpoints::<N>::verify(&bad, &claims, &mut VerifyFuel::new(charge)).unwrap_err(),
                ProofError::InvalidWire
            );
        }

        let mut with_probe = program.clone();
        with_probe.push(Probe(0, N - 1));
        let probe_claims = propose::<N>(&with_probe).unwrap();
        assert_eq!(
            Endpoints::<N>::verify(
                &with_probe,
                &probe_claims,
                &mut VerifyFuel::new(N + with_probe.len())
            )
            .unwrap_err(),
            ProofError::BadCertificate
        );

        let mut bad_claims = claims.clone();
        let cidx = rng.pick(bad_claims.len());
        bad_claims[cidx].min ^= 1;
        assert_eq!(
            Endpoints::<N>::verify(&program, &bad_claims, &mut VerifyFuel::new(charge))
                .unwrap_err(),
            ProofError::BadCertificate
        );
    }
}

#[test]
fn certified_endpoint_tournaments_and_crafted_networks_match_oracle() {
    cases(|rng| {
        match rng.pick(16) {
            0 => check_const_tournament::<1>(rng),
            1 => check_const_tournament::<2>(rng),
            2 => check_const_tournament::<3>(rng),
            3 => check_const_tournament::<4>(rng),
            4 => check_const_tournament::<5>(rng),
            5 => check_const_tournament::<7>(rng),
            6 => check_const_tournament::<8>(rng),
            7 => check_const_tournament::<9>(rng),
            8 => check_const_tournament::<15>(rng),
            9 => check_const_tournament::<16>(rng),
            10 => check_const_tournament::<17>(rng),
            11 => check_const_tournament::<31>(rng),
            12 => check_const_tournament::<32>(rng),
            13 => check_const_tournament::<33>(rng),
            14 => check_const_tournament::<63>(rng),
            _ => check_const_tournament::<65>(rng),
        }

        // Also test runtime widths through the full PGR1 Endpoints upgrade path (up to 257).
        let n = [3, 6, 12, 19, 34, 48, 64, 97, 127, 128, 129, 255, 256, 257][rng.pick(14)];
        let scan_fuel = 3 * n - 2;
        let source = compile(&format!(
            "service Ep<{n}> {{
                grant {{ fuel <= {scan_fuel} cost oblivious domain owner {{ observe Extrema; quota 0 }} }}
                graph {{ emit owner <- Extrema(batch) }}
                evolve {{ preserves exact_output improves work verify <= 8000 }}
            }}"
        ))
        .unwrap();
        let input = adversarial_weights(rng, n);
        let expected = Extrema(*input.iter().min().unwrap(), *input.iter().max().unwrap());
        let (batch, key) = RuntimeBatch::owned(input.clone(), Disclosure::Private).unwrap();
        let mut host = source
            .deploy_runtime(
                &batch,
                HostGrant {
                    owner: &key,
                    board: None,
                    max_fuel: scan_fuel,
                    max_verify: 8000,
                },
            )
            .unwrap();
        let upgraded = propose_width(n, &source.plan(), Strategy::Endpoints)
            .unwrap()
            .unwrap();
        let GraphNode::Endpoints { program, claims } = &upgraded.nodes[0] else {
            panic!("expected Endpoints node");
        };
        assert_eq!(*claims, compute_claims(n, program));
        assert_eq!(
            eval_compare_swap(program, &input),
            match expected {
                Extrema(a, b) => (a, b),
                _ => unreachable!(),
            }
        );
        let frame = upgraded.encode_width(n, host.head()).unwrap();
        let mut vfuel = VerifyFuel::new(8000);
        host.auto_upgrade(&mut vfuel).try_upgrade(&frame).unwrap();
        let mut arena = Arena::try_new(n).unwrap();
        let mut rfuel = Fuel::new(host.cost().work);
        let values = host.execute_in(&mut arena, &mut rfuel).unwrap();
        assert_eq!(rfuel.remaining(), 0);
        let sealed = values.owner_output(&host.slot(0).unwrap()).unwrap();
        assert_eq!(key.read_selection(&sealed), Some(expected));

        // Dropping a single comparison from the tournament PGR1 frame must be refused.
        let mut broken_prog = program.clone();
        broken_prog.remove(rng.pick(broken_prog.len()));
        let broken = GraphPlan {
            nodes: vec![GraphNode::Endpoints {
                claims: compute_claims(n, &broken_prog),
                program: broken_prog,
            }],
            outputs: vec![0],
        };
        let bad_frame = broken.encode_width(n, host.head()).unwrap();
        assert!(
            host.auto_upgrade(&mut VerifyFuel::new(8000))
                .try_upgrade(&bad_frame)
                .is_err()
        );
    });
}

fn scalar_val(s: Scalar, lo: u16, hi: u16) -> u16 {
    match s {
        Scalar::Min => lo,
        Scalar::Max => hi,
        Scalar::Diff => hi - lo,
    }
}

fn oracle_value(obs: Observation, sorted: &[u16]) -> Value {
    let lo = sorted[0];
    let hi = sorted[sorted.len() - 1];
    let gap = hi - lo;
    match obs {
        Observation::Extrema => Extrema(lo, hi),
        Observation::MinWeight => Weight(lo),
        Observation::MaxWeight => Weight(hi),
        Observation::Difference => Difference(gap),
        Observation::SpreadFlag(k) => Flag(gap >= k),
        Observation::WithinRange(k) => Flag(gap < k),
        Observation::SpreadBucket(w) => Bucket(gap / w),
        Observation::SpreadBand { at_least, below } => Flag(gap >= at_least && gap < below),
        Observation::Pair(a, b) => Pair(scalar_val(a, lo, hi), scalar_val(b, lo, hi)),
        Observation::OrderStatistic(k) => Weight(sorted[usize::from(k)]),
        Observation::CountAtLeast(k) => Count(sorted.iter().filter(|&&x| x >= k).count() as u16),
        Observation::SumClamped => {
            let sum: u32 = sorted.iter().copied().map(u32::from).sum();
            Sum(sum.min(u32::from(u16::MAX)) as u16)
        }
        Observation::Sorted => unreachable!(),
    }
}

fn check_fused_and_rank_width(rng: &mut Case, width: usize) {
    let input = adversarial_weights(rng, width);
    let mut sorted = input.clone();
    sorted.sort_unstable();

    // Part A: Fused single-Extrema DAG (Scan + Endpoints upgrade) vs unfused shadow graph vs oracle.
    let t0 = rng.weight();
    let t1 = if rng.pick(2) == 0 { 0 } else { u16::MAX };
    let bucket = match rng.pick(4) {
        0 => 1,
        1 => 2,
        2 => u16::MAX,
        _ => 1 + (rng.pick(1000) as u16),
    };
    let a = rng.pick(65535) as u16;
    let b = a + 1 + rng.pick(65535 - usize::from(a)) as u16;
    let scalars = [Scalar::Min, Scalar::Max, Scalar::Diff];
    let s1 = scalars[rng.pick(3)];
    let s2 = scalars[rng.pick(3)];

    let s1_name = match s1 {
        Scalar::Min => "Min",
        Scalar::Max => "Max",
        Scalar::Diff => "Diff",
    };
    let s2_name = match s2 {
        Scalar::Min => "Min",
        Scalar::Max => "Max",
        Scalar::Diff => "Diff",
    };
    let base_fuel = 3 * width - 2;
    let fused_src = format!(
        "service Fused<{width}> {{
            grant {{ fuel <= {base_fuel} cost oblivious domain owner {{ observe Extrema; quota 0 }} }}
            graph {{
                r = Extrema(batch)
                d = Diff(r)
                f0 = SpreadFlag(d, {t0})
                w0 = Not(f0)
                p = Pair(r, {s1_name}, {s2_name})
                emit owner <- r, d, Min(r), Max(r), f0, w0, Not(w0), SpreadFlag(r, {t1}),
                              Bucket(d, {bucket}), Band(d, {a}..{b}), p, First(p), Second(p),
                              Identity(Band(r, {a}..{b}))
            }}
            evolve {{ preserves exact_output improves pareto(work, depth) verify <= 8000 }}
        }}"
    );
    let shadow_fuel = base_fuel + width;
    let shadow_src = format!(
        "service Shadow<{width}> {{
            grant {{ fuel <= {shadow_fuel} cost oblivious domain owner {{ observe Sorted; quota 0 }} }}
            graph {{
                r = Extrema(batch)
                extra = CountAtLeast(batch, 0)
                d = Diff(r)
                f0 = SpreadFlag(d, {t0})
                w0 = Not(f0)
                p = Pair(r, {s1_name}, {s2_name})
                emit owner <- r, d, Min(r), Max(r), f0, w0, Not(w0), SpreadFlag(r, {t1}),
                              Bucket(d, {bucket}), Band(d, {a}..{b}), p, First(p), Second(p),
                              Identity(Band(r, {a}..{b}))
            }}
            evolve {{ preserves exact_output improves pareto(work, depth) verify <= 8000 }}
        }}"
    );
    let fused_compiled = compile(&fused_src).unwrap();
    let shadow_compiled = compile(&shadow_src).unwrap();
    let (batch, key) = RuntimeBatch::owned(input.clone(), Disclosure::Private).unwrap();
    let mut fused = fused_compiled
        .deploy_runtime(
            &batch,
            HostGrant {
                owner: &key,
                board: None,
                max_fuel: base_fuel,
                max_verify: 8000,
            },
        )
        .unwrap();
    let shadow = shadow_compiled
        .deploy_runtime(
            &batch,
            HostGrant {
                owner: &key,
                board: None,
                max_fuel: shadow_fuel,
                max_verify: 8000,
            },
        )
        .unwrap();
    let mut arena = Arena::try_new(width).unwrap();
    let read_all = |svc: &pasco::frontend::RuntimeService<'_>,
                    outputs: &[pasco::frontend::Output],
                    arena: &mut Arena| {
        let mut f = Fuel::new(svc.cost().work);
        let run = svc.execute_in(arena, &mut f).unwrap();
        assert_eq!(f.remaining(), 0);
        outputs
            .iter()
            .enumerate()
            .map(|(i, _)| {
                let s = run.owner_output(&svc.slot(i).unwrap()).unwrap();
                key.read_selection(&s).unwrap()
            })
            .collect::<Vec<_>>()
    };
    let expected_fused: Vec<_> = fused_compiled
        .outputs()
        .iter()
        .map(|o| oracle_value(o.observation, &sorted))
        .collect();
    assert_eq!(
        read_all(&fused, fused_compiled.outputs(), &mut arena),
        expected_fused
    );
    assert_eq!(
        read_all(&shadow, shadow_compiled.outputs(), &mut arena),
        expected_fused
    );

    // Upgrade fused graph with Bypass + Endpoints (exercises fused tournament path!)
    for strategy in [Strategy::Bypass, Strategy::Endpoints] {
        if let Ok(Some(next)) = propose_width(width, &fused.plan().unwrap(), strategy) {
            let frame = next.encode_width(width, fused.head()).unwrap();
            let _ = fused
                .auto_upgrade(&mut VerifyFuel::new(8000))
                .try_upgrade(&frame);
            assert_eq!(
                read_all(&fused, fused_compiled.outputs(), &mut arena),
                expected_fused
            );
        }
    }

    // Part B: Shared rank network + mixed OrderStatistic / CountAtLeast / SumClamped / Extrema.
    // Exercise 0, 1, and multiple interior ranks to hit every branch of rank::use_network.
    let mut ranks = vec![0usize, width - 1];
    if width >= 3 {
        let interior_count = match rng.pick(3) {
            0 => 0,
            1 => 1,
            _ => 2 + rng.pick(4),
        };
        for _ in 0..interior_count {
            ranks.push(1 + rng.pick(width - 2));
        }
    }
    let rank_exprs: Vec<_> = ranks
        .iter()
        .map(|&r| format!("OrderStatistic(batch, {r})"))
        .collect();
    let count_k = rng.weight();
    let rank_unit = root_cost(width, Observation::OrderStatistic(0))
        .unwrap()
        .work;
    let total_fuel = ranks.len() * rank_unit + 2 * width + (3 * width - 2);
    let mix_src = format!(
        "service Mix<{width}> {{
            grant {{ fuel <= {total_fuel} cost oblivious domain owner {{ observe Sorted; quota 0 }} }}
            graph {{
                r = Extrema(batch)
                emit owner <- {}, CountAtLeast(batch, {count_k}), SumClamped(batch),
                              Min(r), Max(r), Diff(r)
            }}
            evolve {{ preserves exact_output improves pareto(work, depth) verify <= 8000 }}
        }}",
        rank_exprs.join(", ")
    );
    let mix_compiled = compile(&mix_src).unwrap();
    let mut mix = mix_compiled
        .deploy_runtime(
            &batch,
            HostGrant {
                owner: &key,
                board: None,
                max_fuel: total_fuel,
                max_verify: 8000,
            },
        )
        .unwrap();
    let expected_mix: Vec<_> = mix_compiled
        .outputs()
        .iter()
        .map(|o| oracle_value(o.observation, &sorted))
        .collect();
    assert_eq!(
        read_all(&mix, mix_compiled.outputs(), &mut arena),
        expected_mix
    );

    // Verify Strategy::Share deduplicates repeated ranks without changing semantics.
    if let Ok(Some(shared)) = propose_width(width, &mix.plan().unwrap(), Strategy::Share) {
        let frame = shared.encode_width(width, mix.head()).unwrap();
        let _ = mix
            .auto_upgrade(&mut VerifyFuel::new(8000))
            .try_upgrade(&frame);
        assert_eq!(
            read_all(&mix, mix_compiled.outputs(), &mut arena),
            expected_mix
        );
    }

    // Short fuel must fail cleanly without mutating remaining fuel.
    let mut short = Fuel::new(mix.cost().work - 1);
    assert!(mix.execute_in(&mut arena, &mut short).is_err());
    assert_eq!(short.remaining(), mix.cost().work - 1);
}

#[test]
fn fused_endpoint_views_and_shared_rank_networks_match_oracle() {
    const CRITICAL_WIDTHS: &[usize] = &[
        1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 48, 63, 64, 65, 128,
    ];
    cases(|rng| {
        let width = if rng.pick(2) == 0 {
            CRITICAL_WIDTHS[rng.pick(CRITICAL_WIDTHS.len())]
        } else {
            1 + rng.pick(65)
        };
        check_fused_and_rank_width(rng, width);
    });
}

#[test]
fn exhaustive_width_sweep_1_through_65_and_128_matches_oracle() {
    // Deterministically hit every single width in 1..=65 plus 128 so every
    // padded sorting block boundary (4, 8, 16, 32, 64) and >64 fallback is covered.
    let mut rng = Case(0x5041_5343_0000_0001);
    for width in (1..=65).chain([128]) {
        check_fused_and_rank_width(&mut rng, width);
    }

    // Direct const-width GraphService check covering rank::Sorted + SumClamped overflow at 64.
    let domain = DomainId::fresh();
    let rank_unit = root_cost(64, Observation::OrderStatistic(0)).unwrap().work;
    let fuel = 4 * rank_unit + 128;
    let grant = GraphGrant {
        max_mode: CostMode::Oblivious,
        max_fuel: fuel,
        domains: vec![DomainGrant {
            domain: domain.clone(),
            max_disclosure: InfoClass::Sorted,
            max_quota: 0,
        }],
    };
    let mut g = ContractGraph::<64>::new(grant).unwrap();
    let r0 = g.add_order_statistic(0).unwrap();
    let r1 = g.add_order_statistic(17).unwrap();
    let r2 = g.add_order_statistic(48).unwrap();
    let r3 = g.add_order_statistic(63).unwrap();
    let cnt = g.add_count_at_least(32768).unwrap();
    let sum = g.add_sum_clamped().unwrap();
    for node in [r0, r1, r2, r3, cnt, sum] {
        g.bind_output(node, &domain, 0).unwrap();
    }
    let service = GraphService::deploy(g, GraphPolicy::default()).unwrap();
    let mut arena = Arena::try_new(64).unwrap();
    for input in [
        [u16::MAX; 64],
        [0; 64],
        std::array::from_fn(|i| if i % 2 == 0 { 32768 } else { 32767 }),
        std::array::from_fn(|i| 1024u16.wrapping_mul(i as u16)),
    ] {
        let mut sorted = input;
        sorted.sort_unstable();
        let vals = service
            .run_in(&input, &mut arena, &mut Fuel::new(fuel))
            .unwrap();
        assert_eq!(vals.get(&service.slot(0).unwrap()), Some(Weight(sorted[0])));
        assert_eq!(
            vals.get(&service.slot(1).unwrap()),
            Some(Weight(sorted[17]))
        );
        assert_eq!(
            vals.get(&service.slot(2).unwrap()),
            Some(Weight(sorted[48]))
        );
        assert_eq!(
            vals.get(&service.slot(3).unwrap()),
            Some(Weight(sorted[63]))
        );
        let expected_cnt = input.iter().filter(|&&x| x >= 32768).count() as u16;
        let expected_sum: u32 = input.iter().copied().map(u32::from).sum();
        assert_eq!(
            vals.get(&service.slot(4).unwrap()),
            Some(Count(expected_cnt))
        );
        assert_eq!(
            vals.get(&service.slot(5).unwrap()),
            Some(Sum(expected_sum.min(65535) as u16))
        );
    }
}
