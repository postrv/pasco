//! A private 16-sheep grant, two derived views and one direct replacement.
use newlang::Fuel;
use newlang::contract::{
    ContractSpec, CostMode, DeriveError, Effects,
    Observation::{MinWeight, SpreadFlag},
    Projection, Value,
};
use newlang::farm::{Noticeboard, WeighIn};
use newlang::proof::{
    VerifyFuel,
    spread::{Step::Compare, propose},
    wire::{encode_spread, verify_spread},
};
use newlang::spread::Oblivious;

fn main() {
    let mut yard = Noticeboard::default();
    let other = Noticeboard::default();
    let mut readings = [54; 16];
    readings[4] = 48;
    readings[13] = 58;
    let (batch, owner) = WeighIn::try_owned(&readings, yard.disclosure()).unwrap();
    let root = batch.extrema_contract(&owner, 46).unwrap();
    let flag_spec = ContractSpec {
        obs: SpreadFlag(10),
        ..root.spec().clone()
    };
    let mut flag = root
        .derive(Projection::Threshold(10), flag_spec.clone())
        .unwrap();
    let minimum = root
        .derive(
            Projection::Min,
            ContractSpec {
                obs: MinWeight,
                effects: Effects::NoEffect,
                ..root.spec().clone()
            },
        )
        .unwrap();
    let lightest = minimum.run(&mut Fuel::new(46)).unwrap();
    assert_eq!(owner.read_selection(&lightest), Some(Value::Weight(48)));
    println!("Owner derived the minimum (48 kg) and the yard's 10 kg flag from Extrema(16).");

    let requests = [
        (
            "change 10 kg to 100 kg",
            Projection::Threshold(100),
            ContractSpec {
                obs: SpreadFlag(100),
                effects: Effects::NoEffect,
                ..flag_spec.clone()
            },
            DeriveError::Projection,
        ),
        (
            "use adaptive work",
            Projection::Identity,
            ContractSpec {
                cost_mode: CostMode::Adaptive,
                ..flag_spec.clone()
            },
            DeriveError::CostMode,
        ),
        (
            "change the board",
            Projection::Identity,
            ContractSpec {
                effects: Effects::ObliviousPost {
                    board: other.id(),
                    quota: 1,
                },
                ..flag_spec.clone()
            },
            DeriveError::Effect,
        ),
        (
            "post only true",
            Projection::Identity,
            ContractSpec {
                effects: Effects::ConditionalPost {
                    board: yard.id(),
                    quota: 1,
                },
                ..flag_spec.clone()
            },
            DeriveError::Effect,
        ),
    ];
    for (label, projection, spec, reason) in requests {
        let refusal = flag.derive(projection, spec).err().unwrap();
        assert_eq!(refusal, reason);
        println!("Declined '{label}' ({refusal:?}).");
    }

    // The original child uses the parent's scan followed by a threshold.
    let before = flag.max_fuel();
    let baseline = flag.review(&mut Fuel::new(before)).unwrap();
    let program: Vec<_> = (0..16)
        .step_by(2)
        .map(|i| Compare(i, i + 1))
        .chain((2..16).step_by(2).map(|i| Compare(0, i)))
        .chain((1..15).step_by(2).map(|i| Compare(i, 15)))
        .collect();
    let claims = propose::<16>(&program).unwrap();
    let bytes = encode_spread::<16, 10>(&program, &claims).unwrap();
    let mut check = VerifyFuel::new(1 + bytes.len() + 16 + program.len());
    let fused = verify_spread::<16, 10, Oblivious>(&bytes, &mut check).unwrap();
    flag.install(fused).unwrap();
    assert_eq!(check.remaining(), 0);
    assert_eq!(flag.spec(), &flag_spec);
    let after = flag.max_fuel();
    let result = flag.review(&mut Fuel::new(after)).unwrap();
    assert_eq!((before, after), (46, 38));
    assert_eq!(owner.read_review(&baseline), owner.read_review(&result));
    yard.permit().post_review(&result).unwrap();
    assert_eq!(yard.posted(), Some(true));
    assert!(other.posted().is_none());
    println!(
        "Fused flag costs {after} fuel, down from {before}. One true flag reached the approved yard."
    );
}

#[test]
fn derived_contract_and_replacement_keep_the_same_grant() {
    main();
}
