use newlang::Fuel;
use newlang::evolution::{Cost, CostImprovement, Declined, ProofService, Refusal, Rejected};
use newlang::proof::wire::encode_upgrade;
use newlang::proof::{Merge, ProofError, Rewrite::*, Selection, VerifyFuel};
use newlang::tags::{
    Flock, MinSheepAny, MinSheepCanonical, MinSheepIndependent, MinWeight, Sheep, Tag,
};

const SCAN: [Merge; 3] = [Merge(0, 1), Merge(0, 2), Merge(0, 3)];
const TREE: [Merge; 3] = [Merge(0, 1), Merge(2, 3), Merge(0, 2)];
const CROSSED: [Merge; 3] = [Merge(0, 2), Merge(1, 3), Merge(0, 1)];

type Tagged = Selection<MinSheepIndependent, 4>;

fn tied() -> Flock<4> {
    Flock::try_from([40, 20, 30, 10].map(|tag| Sheep {
        tag: Tag(tag),
        kg: 50,
    }))
    .unwrap()
}

#[test]
fn a_single_sheep_costs_one_copy_and_no_merges() {
    let input = Flock::try_from([Sheep {
        tag: Tag(6),
        kg: 41,
    }])
    .unwrap();
    let one = Selection::<MinWeight, 1>::verify(&[], &mut VerifyFuel::new(1)).unwrap();
    assert_eq!(one.cost().work, 0);
    assert_eq!(one.execution_fuel(), 1);
    assert!(one.run(&input, &mut Fuel::new(0)).is_err());
    let mut exact = Fuel::new(1);
    assert_eq!(one.run(&input, &mut exact), Ok(41));
    assert_eq!(exact.remaining(), 0);
}

#[test]
fn initial_proof_requires_a_complete_reduction_on_live_wires() {
    let fuel = &mut VerifyFuel::new(1000);
    assert!(matches!(
        Selection::<MinWeight, 0>::verify(&[], fuel),
        Err(ProofError::InvalidWidth)
    ));
    assert!(matches!(
        Tagged::verify(&[Merge(0, usize::MAX), Merge(0, 2), Merge(0, 3)], fuel),
        Err(ProofError::InvalidWire)
    ));
    assert!(Tagged::verify(&SCAN[..2], fuel).is_err());
    // Wire 1 has been consumed, even for a self-merge.
    assert!(Tagged::verify(&[Merge(0, 1), Merge(1, 1), Merge(0, 2), Merge(0, 3)], fuel).is_err());
    assert!(Tagged::verify(&CROSSED, fuel).is_ok());
    assert!(Selection::<MinSheepCanonical, 4>::verify(&CROSSED, fuel).is_err());
}

#[test]
fn exchanging_operands_preserves_weight_but_can_change_a_tied_tag() {
    let fuel = &mut VerifyFuel::new(1000);
    let swapped = [Merge(1, 0), Merge(2, 3), Merge(0, 2)];
    let tag = Tagged::verify(&TREE, fuel).unwrap();
    let other = Tagged::verify(&swapped, fuel).unwrap();
    assert_eq!(tag.run(&tied(), &mut Fuel::new(7)), Ok(Tag(10)));
    assert_eq!(other.run(&tied(), &mut Fuel::new(7)), Ok(Tag(20)));
    assert!(matches!(
        tag.check_upgrade(&swapped, &[Commute(0)], fuel),
        Err(ProofError::ForbiddenCommute)
    ));
    let any = Selection::<MinSheepAny, 4>::verify(&TREE, fuel).unwrap();
    assert!(matches!(
        any.check_upgrade(&swapped, &[Commute(0)], fuel),
        Err(ProofError::ForbiddenCommute)
    ));
    let weight = Selection::<MinWeight, 4>::verify(&TREE, fuel).unwrap();
    let next = weight.check_upgrade(&swapped, &[Commute(0)], fuel).unwrap();
    assert_eq!(next.run(&tied(), &mut Fuel::new(7)), Ok(50));
}

#[test]
fn a_certificate_is_bound_to_both_schedules() {
    let fuel = &mut VerifyFuel::new(1000);
    let scan = Tagged::verify(&SCAN, fuel).unwrap();
    let proof = [AssocRight(1)];
    assert!(matches!(
        scan.check_upgrade(&CROSSED, &proof, fuel),
        Err(ProofError::BadCertificate)
    ));
    assert!(scan.check_upgrade(&TREE, &[], fuel).is_err());
    let tree = scan.check_upgrade(&TREE, &proof, fuel).unwrap();
    assert!(tree.check_upgrade(&TREE, &proof, fuel).is_err());
    // Another valid schedule, but both exchanged gates depend on wire 0.
    let reordered = [Merge(0, 2), Merge(0, 1), Merge(0, 3)];
    assert!(
        scan.check_upgrade(&reordered, &[CommuteDisjoint(0)], fuel)
            .is_err()
    );
    for invalid in [AssocLeft(usize::MAX), AssocRight(usize::MAX), Idempotent(0)] {
        assert!(scan.check_upgrade(&SCAN, &[invalid], fuel).is_err());
    }
}

#[test]
fn removing_a_self_merge_preserves_later_certificate_slot_numbers() {
    let fuel = &mut VerifyFuel::new(1000);
    let padded = [Merge(0, 0), Merge(0, 1), Merge(0, 2), Merge(0, 3)];
    let original = Tagged::verify(&padded, fuel).unwrap();
    // Treating the repeated wire as two subtrees is not an associativity step.
    let moved = [Merge(0, 1), Merge(0, 0), Merge(0, 2), Merge(0, 3)];
    assert!(
        original
            .check_upgrade(&moved, &[AssocRight(0)], fuel)
            .is_err()
    );
    let proof = [Idempotent(0), AssocRight(2)];
    let tree = original.check_upgrade(&TREE, &proof, fuel).unwrap();
    assert_eq!(original.cost().work, 4);
    assert_eq!(tree.cost(), Cost { work: 3, depth: 2 });
    assert!(
        original
            .check_upgrade(&SCAN, &[Idempotent(0), Idempotent(0)], fuel)
            .is_err()
    );
    assert_eq!(tree.execution_fuel(), 7);
    let mut short = Fuel::new(6);
    assert!(tree.run(&tied(), &mut short).is_err());
    assert_eq!(short.remaining(), 6);
    let mut exact = Fuel::new(tree.execution_fuel());
    assert_eq!(tree.run(&tied(), &mut exact), Ok(Tag(10)));
    assert_eq!(exact.remaining(), 0);
}

#[test]
fn even_a_valid_round_trip_proof_must_fit_the_verification_budget() {
    let scan = Tagged::verify(&SCAN, &mut VerifyFuel::new(100)).unwrap();
    let proof: Vec<_> = (0..32)
        .flat_map(|_| [AssocRight(1), AssocLeft(1)])
        .collect();
    let mut short = VerifyFuel::new(32);
    assert!(matches!(
        scan.check_upgrade(&SCAN, &proof, &mut short),
        Err(ProofError::Exhausted)
    ));
    let mut enough = VerifyFuel::new(1000);
    assert!(scan.check_upgrade(&SCAN, &proof, &mut enough).is_ok());
    assert!(enough.remaining() <= 1000 - proof.len());
    assert_eq!(scan.run(&tied(), &mut Fuel::new(7)), Ok(Tag(10)));
}

#[test]
fn the_owner_sets_the_budget_objective_and_migration_boundary() {
    let padded = [Merge(0, 0), SCAN[0], SCAN[1], SCAN[2]];
    let large = encode_upgrade::<MinSheepCanonical, 4>(1, &padded, &[]).unwrap();
    let balanced = encode_upgrade::<MinSheepCanonical, 4>(1, &TREE, &[AssocRight(1)]).unwrap();
    let mut check = VerifyFuel::new(7 + 11 + 7 + 7 + 2 + 21 + balanced.len());
    let mut service =
        ProofService::<MinSheepCanonical, 4>::deploy(&SCAN, 3, CostImprovement::Work, &mut check)
            .unwrap();
    let mut delegate = service.auto_upgrade(&mut check);
    assert_eq!(delegate.try_upgrade(&large), Err(Declined));
    // This valid proof saves depth but the owner asked for a work saving.
    assert_eq!(delegate.try_upgrade(&balanced), Err(Declined));
    assert_eq!(
        service.refusals().front().unwrap().reason,
        Rejected::WorkLimit {
            needed: 4,
            limit: 3
        }
    );
    assert!(matches!(
        service.refusals().back().unwrap().reason,
        Rejected::Step(Refusal::Cost { .. })
    ));
    assert_eq!(service.cost().depth, 3);
    assert!(matches!(
        service.authorize_migration(&CROSSED, &mut check),
        Err(Rejected::Proof(ProofError::NonCanonical))
    ));
    {
        let _cancelled = service.authorize_migration(&TREE, &mut check).unwrap();
    }
    assert_eq!(service.epoch(), 0);
    assert_eq!(service.revision(), 1);
    assert_eq!(service.cost().depth, 3);
    assert_eq!(check.remaining(), 0);
    assert!(matches!(
        service.authorize_migration(&TREE, &mut check),
        Err(Rejected::Proof(ProofError::Exhausted))
    ));
}

#[test]
fn delegated_proposals_share_fuel_and_use_the_current_incumbent() {
    let frame = encode_upgrade::<MinSheepIndependent, 4>(1, &TREE, &[AssocRight(1)]).unwrap();
    let updated = encode_upgrade::<MinSheepIndependent, 4>(2, &TREE, &[AssocRight(1)]).unwrap();
    let mut check = VerifyFuel::new(7 + 2 * (1 + frame.len() + 11));
    let mut service = ProofService::<MinSheepIndependent, 4>::deploy(
        &SCAN,
        3,
        CostImprovement::Depth,
        &mut check,
    )
    .unwrap();
    let mut delegate = service.auto_upgrade(&mut check);
    assert_eq!(delegate.try_upgrade(&frame), Ok(()));
    assert_eq!(delegate.try_upgrade(&updated), Err(Declined));
    assert_eq!(delegate.try_upgrade(&updated), Err(Declined));
    assert_eq!(
        service.refusals().front().unwrap().reason,
        Rejected::Proof(ProofError::BadCertificate)
    );
    assert_eq!(
        service.refusals().back().unwrap().reason,
        Rejected::Proof(ProofError::Exhausted)
    );
    assert_eq!(service.cost().depth, 2);
    assert_eq!(service.epoch(), 0);
    assert_eq!(check.remaining(), 0);
}
