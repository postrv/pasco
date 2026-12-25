//! Deterministic structure-aware regression tests. A failing case prints
//! its seed. Replay it with e.g.
//! PASCO_FUZZ_SEED=42 PASCO_FUZZ_ROUNDS=1 cargo test --test structured_fuzz
use pasco::Fuel;
use pasco::contract::Value::{Difference, Flag, Weight};
use pasco::digest::{Hasher, sha256};
use pasco::farm::{Disclosure, RuntimeBatch};
use pasco::frontend::{HostGrant, compile};
use pasco::graph::proposer::{Strategy, propose_width};
use pasco::graph::wire::decode_snapshot;
use pasco::proof::spread::{Step, Step::*, propose, verify};
use pasco::proof::{Merge, ProofError, Rewrite::AssocRight, Selection, VerifyFuel};
use pasco::spread::Adaptive;
use pasco::tags::{MinSheepIndependent as Tagged, RuntimeFlock, Sheep, Tag};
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
