use newlang::Fuel;
use newlang::contract::{
    Contract, ContractSpec,
    CostMode::{Adaptive, Oblivious},
    DeriveError as E, Effects, MAX_PROJECTIONS, Observation as O, Projection as P,
    Scalar::{Diff, Min},
    Value,
};
use newlang::farm::Noticeboard;
use newlang::proof::VerifyFuel;
use newlang::proof::spread::{
    Checked,
    Step::{Compare, Probe},
    propose, verify,
};
use newlang::spread;

fn fixed(obs: O) -> ContractSpec {
    ContractSpec {
        obs,
        cost_mode: Oblivious,
        work_limit: 10,
        effects: Effects::NoEffect,
    }
}

fn adaptive(obs: O) -> ContractSpec {
    ContractSpec {
        cost_mode: Adaptive,
        ..fixed(obs)
    }
}

fn output(contract: &Contract<4>, input: [u16; 4]) -> Value {
    contract
        .run(&input, &mut Fuel::new(contract.max_fuel()))
        .unwrap()
}

#[test]
fn a_pair_must_be_available_from_the_same_parent() {
    let root = Contract::<4>::public_extrema(Oblivious, 10).unwrap();
    let pair = root
        .derive(P::Pair(Min, Diff), fixed(O::Pair(Min, Diff)))
        .unwrap();
    let first = pair.derive(P::First, fixed(O::MinWeight)).unwrap();
    let second = pair.derive(P::Second, fixed(O::Difference)).unwrap();
    let input = [7, 20, 10, 3];
    assert_eq!(output(&root, input), Value::Extrema(3, 20));
    assert_eq!(output(&pair, input), Value::Pair(3, 17));
    assert_eq!(output(&first, input), Value::Weight(3));
    assert_eq!(output(&second, input), Value::Difference(17));
    let bucket = second
        .derive(P::Bucket(10), fixed(O::SpreadBucket(10)))
        .unwrap();
    assert_eq!(output(&bucket, input), Value::Bucket(1));
    assert_eq!(
        first.derive(P::Identity, fixed(O::MaxWeight)).err(),
        Some(E::Projection)
    );
    for parent in [first, second] {
        assert!(
            parent
                .derive(P::Pair(Min, Diff), fixed(O::Pair(Min, Diff)))
                .is_err()
        );
    }
}

#[test]
fn projections_cannot_add_work_adaptivity_or_a_publication_right() {
    let root = Contract::<4>::public_extrema(Oblivious, 10).unwrap();
    assert_eq!(
        root.derive(P::Min, adaptive(O::MinWeight)).err(),
        Some(E::CostMode)
    );
    for work_limit in [9, 11] {
        let request = ContractSpec {
            work_limit,
            ..fixed(O::MinWeight)
        };
        assert_eq!(root.derive(P::Min, request).err(), Some(E::WorkLimit));
    }
    let board = Noticeboard::default().id();
    for effects in [
        Effects::ObliviousPost {
            board: board.clone(),
            quota: 1,
        },
        Effects::ConditionalPost { board, quota: 1 },
    ] {
        let request = ContractSpec {
            effects,
            ..fixed(O::SpreadFlag(10))
        };
        assert_eq!(
            root.derive(P::Threshold(10), request).err(),
            Some(E::Effect)
        );
    }
}

fn early() -> Checked<4, 10, spread::Adaptive> {
    let steps = [
        Compare(0, 1),
        Compare(2, 3),
        Probe(0, 1),
        Probe(2, 3),
        Probe(1, 2),
    ];
    let claims = propose::<4>(&steps).unwrap();
    verify(&steps, &claims, &mut VerifyFuel::new(65)).unwrap()
}

fn network<const K: u16>() -> Checked<4, K, spread::Oblivious> {
    let steps = [Compare(0, 1), Compare(2, 3), Compare(0, 2), Compare(1, 3)];
    let claims = propose::<4>(&steps).unwrap();
    verify(&steps, &claims, &mut VerifyFuel::new(8)).unwrap()
}

#[test]
fn fusion_preserves_the_bit_and_its_derivatives_without_restoring_extrema() {
    let root = Contract::<4>::public_extrema(Adaptive, 10).unwrap();
    let mut flag = root
        .derive(P::Threshold(10), adaptive(O::SpreadFlag(10)))
        .unwrap();
    assert_eq!(flag.max_fuel(), 10);
    flag.install(early()).unwrap();
    assert_eq!(flag.max_fuel(), 9);
    let mode_change = flag.derive(P::Identity, fixed(O::SpreadFlag(10)));
    assert_eq!(mode_change.err(), Some(E::CostMode));
    assert!(
        flag.derive(P::Threshold(100), adaptive(O::SpreadFlag(100)))
            .is_err()
    );
    assert!(flag.derive(P::Min, adaptive(O::MinWeight)).is_err());
    let narrowed = ContractSpec {
        work_limit: 9,
        ..adaptive(O::WithinRange(10))
    };
    let within = flag.derive(P::Not, narrowed).unwrap();
    assert_eq!(within.spec().work_limit, 9);
    assert!(within.derive(P::Not, adaptive(O::SpreadFlag(10))).is_err());
    for (input, hit, spent) in [
        ([0, 10, 5, 5], true, 7),
        ([10, 5, 5, 0], true, 9),
        ([9, 5, 5, 0], false, 9),
    ] {
        let mut fuel = Fuel::new(9);
        assert_eq!(flag.run(&input, &mut fuel), Ok(Value::Flag(hit)));
        assert_eq!(9 - fuel.remaining(), spent);
        assert_eq!(output(&within, input), Value::Flag(!hit));
    }
    flag.install(network::<10>()).unwrap();
    let fixed_flag = flag.derive(P::Identity, fixed(O::SpreadFlag(10))).unwrap();
    assert_eq!(fixed_flag.max_fuel(), 8);
}

#[test]
fn fixed_fusion_requires_the_right_threshold_mode_and_a_strict_saving() {
    let root = Contract::<4>::public_extrema(Oblivious, 10).unwrap();
    let mut flag = root
        .derive(P::Threshold(10), fixed(O::SpreadFlag(10)))
        .unwrap();
    assert_eq!(flag.install(early()), Err(E::CostMode));
    assert_eq!(flag.install(network::<100>()), Err(E::Projection));
    assert_eq!(flag.max_fuel(), 10);
    flag.install(network::<10>()).unwrap();
    assert_eq!(flag.install(network::<10>()), Err(E::NoImprovement));
    assert_eq!(flag.max_fuel(), 8);
    assert_eq!(output(&flag, [0, 10, 0, 10]), Value::Flag(true));
}

#[test]
fn the_projection_limit_counts_computations_and_spares_identity() {
    let root = Contract::<4>::public_extrema(Oblivious, 10).unwrap();
    let mut child = root
        .derive(P::Threshold(10), fixed(O::SpreadFlag(10)))
        .unwrap();
    let mut next = O::WithinRange(10);
    for _ in 1..MAX_PROJECTIONS {
        let previous = child.spec().obs;
        child = child.derive(P::Not, fixed(next)).unwrap();
        next = previous;
    }
    let same = child.derive(P::Identity, child.spec().clone()).unwrap();
    assert_eq!(
        same.derive(P::Not, fixed(next)).err(),
        Some(E::TooManyProjections)
    );
}
