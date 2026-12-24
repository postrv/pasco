//! A projection may narrow the observation without gaining a post.
use newlang::Fuel;
use newlang::contract::{
    ContractSpec, CostMode, DeriveError, Effects, Observation as O, Projection as P, Value,
};
use newlang::farm::{Denied, Disclosure, Noticeboard, WeighIn};
use newlang::proof::spread::{Step::Compare, propose, verify};
use newlang::proof::{RunError, VerifyFuel};
use newlang::spread::{Adaptive, Oblivious};

#[test]
fn the_owner_grant_and_the_board_grant_are_different() {
    let yard = Noticeboard::default();
    let sample = [50, 58, 59, 60];
    let (batch, owner) = WeighIn::owned(sample, yard.disclosure());
    let (_, neighbor) = WeighIn::owned(sample, yard.disclosure());
    assert!(matches!(
        batch.extrema_contract(&neighbor, 10),
        Err(DeriveError::WrongOwner)
    ));
    let root = batch.extrema_contract(&owner, 10).unwrap();
    let confidential = |obs| ContractSpec {
        obs,
        effects: Effects::NoEffect,
        ..root.spec().clone()
    };
    let high = root
        .derive(P::Threshold(100), confidential(O::SpreadFlag(100)))
        .unwrap();
    let answer = high.run(&mut Fuel::new(10)).unwrap();
    assert_eq!(owner.read_selection(&answer), Some(Value::Flag(false)));
    assert_eq!(neighbor.read_selection(&answer), None);
    let mut budget = Fuel::new(10);
    assert!(matches!(
        high.review(&mut budget),
        Err(DeriveError::Projection)
    ));
    assert_eq!(budget.remaining(), 10);
    let wrong = ContractSpec {
        obs: O::SpreadFlag(100),
        ..root.spec().clone()
    };
    assert!(matches!(
        root.derive(P::Threshold(100), wrong),
        Err(DeriveError::Effect)
    ));

    let quiet = root
        .derive(P::Threshold(10), confidential(O::SpreadFlag(10)))
        .unwrap();
    assert!(matches!(
        quiet.review(&mut budget),
        Err(DeriveError::Effect)
    ));
    let regrant = ContractSpec {
        obs: O::SpreadFlag(10),
        ..root.spec().clone()
    };
    assert!(matches!(
        quiet.derive(P::Identity, regrant),
        Err(DeriveError::Effect)
    ));
    let inverse = quiet
        .derive(P::Not, confidential(O::WithinRange(10)))
        .unwrap();
    let value = inverse.run(&mut budget).unwrap();
    assert_eq!(owner.read_selection(&value), Some(Value::Flag(false)));
    assert_eq!(yard.posted(), None);
}

#[test]
fn the_policy_checker_blocks_wider_modes_and_effects() {
    let yard = Noticeboard::default();
    let other = Noticeboard::default();
    let (batch, owner) = WeighIn::owned([0; 4], yard.disclosure());
    let root = batch.extrema_contract(&owner, 10).unwrap();
    let flag = ContractSpec {
        obs: O::SpreadFlag(10),
        ..root.spec().clone()
    };
    for effects in [
        Effects::ObliviousPost {
            board: yard.id(),
            quota: 2,
        },
        Effects::ObliviousPost {
            board: other.id(),
            quota: 1,
        },
        Effects::ConditionalPost {
            board: yard.id(),
            quota: 1,
        },
    ] {
        let request = ContractSpec {
            effects,
            ..flag.clone()
        };
        assert_eq!(
            root.derive(P::Threshold(10), request).err(),
            Some(DeriveError::Effect)
        );
    }
    let adaptive = ContractSpec {
        cost_mode: CostMode::Adaptive,
        ..flag.clone()
    };
    assert_eq!(
        root.derive(P::Threshold(10), adaptive).err(),
        Some(DeriveError::CostMode)
    );
    let (sealed, key) = WeighIn::owned([0; 4], Disclosure::Private);
    let private = sealed.extrema_contract(&key, 10).unwrap();
    assert_eq!(
        private.derive(P::Threshold(10), flag).err(),
        Some(DeriveError::Effect)
    );
}

#[test]
fn fixed_fusion_preserves_the_one_release_across_all_siblings() {
    let steps = [Compare(0, 1), Compare(2, 3), Compare(0, 2), Compare(1, 3)];
    let claims = propose::<4>(&steps).unwrap();
    for (gap, expected) in [(9, false), (10, true)] {
        let mut yard = Noticeboard::default();
        let mut other = Noticeboard::default();
        let (batch, owner) = WeighIn::owned([gap, 1, 0, 5], yard.disclosure());
        let root = batch.extrema_contract(&owner, 10).unwrap();
        let spec = ContractSpec {
            obs: O::SpreadFlag(10),
            ..root.spec().clone()
        };
        let mut flag = root.derive(P::Threshold(10), spec.clone()).unwrap();
        let sibling = root.derive(P::Threshold(10), spec.clone()).unwrap();
        let before = flag.review(&mut Fuel::new(10)).unwrap();
        let mut check = VerifyFuel::new(32);
        let adaptive = verify::<4, 10, Adaptive>(&steps, &claims, &mut check).unwrap();
        assert_eq!(flag.install(adaptive), Err(DeriveError::CostMode));
        let wrong = verify::<4, 100, Oblivious>(&steps, &claims, &mut check).unwrap();
        assert_eq!(flag.install(wrong), Err(DeriveError::Projection));
        assert_eq!(flag.max_fuel(), 10);
        let fused = verify::<4, 10, Oblivious>(&steps, &claims, &mut check).unwrap();
        flag.install(fused).unwrap();
        assert_eq!(flag.spec(), &spec);
        assert_eq!(
            (root.max_fuel(), sibling.max_fuel(), flag.max_fuel()),
            (10, 10, 8)
        );
        let mut short = Fuel::new(7);
        assert!(matches!(
            flag.review(&mut short),
            Err(DeriveError::Execution(RunError::Fuel(_)))
        ));
        assert_eq!(short.remaining(), 7);
        let after = flag.review(&mut Fuel::new(8)).unwrap();
        assert_eq!(owner.read_review(&before), Some(expected));
        assert_eq!(owner.read_review(&after), Some(expected));
        assert_eq!(other.permit().post_review(&after), Err(Denied::WrongBoard));
        yard.permit().post_review(&after).unwrap();
        let legacy = verify::<4, 10, Oblivious>(&steps, &claims, &mut check).unwrap();
        let legacy_review = batch.review_certified(&legacy, &mut Fuel::new(8)).unwrap();
        let sibling_review = sibling.review(&mut Fuel::new(10)).unwrap();
        for prior in [before, sibling_review, legacy_review] {
            assert_eq!(
                yard.permit().post_review(&prior),
                Err(Denied::AlreadyReleased)
            );
        }
        assert_eq!(yard.posted(), Some(expected));
        assert_eq!(other.posted(), None);
    }
}
