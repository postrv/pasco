use newlang::evolution::{Action, CostImprovement, Declined, ProofService, Rejected};
use newlang::proof::wire::{encode_lemma, encode_upgrade};
use newlang::proof::{CertifiedLemma, Merge, ProofError, Rewrite::*, Selection, VerifyFuel};
use newlang::tags::{MinSheepIndependent as Tagged, MinWeight};

const SCAN: [Merge; 3] = [Merge(0, 1), Merge(0, 2), Merge(0, 3)];
const TREE: [Merge; 3] = [Merge(0, 1), Merge(2, 3), Merge(0, 2)];

fn lemma() -> CertifiedLemma<Tagged> {
    let bytes = encode_lemma::<Tagged, 4>(&SCAN, &TREE, &[AssocRight(1)]).unwrap();
    let mut fuel = VerifyFuel::new(1 + bytes.len() + 7 + 11);
    let rule = CertifiedLemma::<Tagged>::verify::<4>(&bytes, &mut fuel).unwrap();
    assert_eq!(rule.canonical_bytes(), bytes);
    assert_eq!(fuel.remaining(), 0);
    rule
}

#[test]
fn deletion_preserves_slot_names_and_skips_consecutive_holes() {
    let mut fuel = VerifyFuel::new(100);
    let padded = [SCAN[0], SCAN[1], Merge(0, 0), Merge(0, 0), SCAN[2]];
    let original = Selection::<Tagged, 4>::verify(&padded, &mut fuel).unwrap();
    for (i, j) in [(2, 3), (3, 2)] {
        let steps = [Idempotent(i), Idempotent(j), AssocRight(1)];
        let next = original.check_upgrade(&TREE, &steps, &mut fuel).unwrap();
        assert_eq!(next.cost().depth, 2);
    }
    assert_eq!(
        original
            .check_upgrade(&TREE, &[Idempotent(2), AssocRight(2)], &mut fuel)
            .unwrap_err(),
        ProofError::BadCertificate
    );
}

#[test]
fn a_weight_lemma_stays_scoped_to_its_observation() {
    let crossed = [Merge(0, 2), Merge(1, 3), Merge(0, 1)];
    let proof = [AssocRight(0), Commute(0), AssocLeft(0), AssocRight(1)];
    let bytes = encode_lemma::<MinWeight, 4>(&SCAN, &crossed, &proof).unwrap();
    let mut budget = VerifyFuel::new(1000);
    assert_eq!(
        CertifiedLemma::<Tagged>::verify::<4>(&bytes, &mut budget).unwrap_err(),
        ProofError::WrongContract
    );
    let tagged = encode_lemma::<Tagged, 4>(&SCAN, &crossed, &proof).unwrap();
    assert_eq!(
        CertifiedLemma::<Tagged>::verify::<4>(&tagged, &mut budget).unwrap_err(),
        ProofError::ForbiddenCommute
    );
    let weight = CertifiedLemma::<MinWeight>::verify::<4>(&bytes, &mut budget).unwrap();
    let mut host =
        ProofService::<MinWeight, 4>::deploy(&SCAN, 3, CostImprovement::Depth, &mut budget)
            .unwrap();
    let id = host.register_lemma(weight).unwrap();
    let frame = encode_upgrade::<MinWeight, 4>(
        host.revision(),
        &crossed,
        &[ApplyLemma {
            id,
            slot: 0,
            offset: 0,
        }],
    )
    .unwrap();
    host.auto_upgrade(&mut budget).try_upgrade(&frame).unwrap();
    assert_eq!(host.cost().depth, 2);
}

#[test]
fn lookup_is_local_and_replay_checks_the_pattern_and_meter() {
    let mut budget = VerifyFuel::new(1000);
    let mut host =
        ProofService::<Tagged, 4>::deploy(&SCAN, 3, CostImprovement::Depth, &mut budget).unwrap();
    let id = host.register_lemma(lemma()).unwrap();
    assert_eq!(host.register_lemma(lemma()).unwrap(), id);
    assert_eq!(host.revision(), 2);
    assert_eq!(host.history()[1].action, Action::RegisterLemma);
    let frame = |id, slot, offset| {
        encode_upgrade::<Tagged, 4>(2, &TREE, &[ApplyLemma { id, slot, offset }]).unwrap()
    };
    for (bytes, reason) in [
        (frame(id + 1, 0, 0), ProofError::UnknownLemma),
        (frame(id, 1, 0), ProofError::BadCertificate),
        (frame(id, 0, 1), ProofError::InvalidWire),
    ] {
        assert_eq!(
            host.auto_upgrade(&mut budget).try_upgrade(&bytes),
            Err(Declined)
        );
        assert_eq!(
            host.refusals().back().unwrap().reason,
            Rejected::Proof(reason)
        );
        assert_eq!(host.revision(), 2);
    }
    let bytes = frame(id, 0, 0);
    let cost = 1 + bytes.len() + 11 + SCAN.len();
    let mut short = VerifyFuel::new(cost - 1);
    assert_eq!(
        host.auto_upgrade(&mut short).try_upgrade(&bytes),
        Err(Declined)
    );
    assert_eq!(short.remaining(), 2);
    assert_eq!(host.cost().depth, 3);
    let mut exact = VerifyFuel::new(cost);
    host.auto_upgrade(&mut exact).try_upgrade(&bytes).unwrap();
    assert_eq!(exact.remaining(), 0);
    host.rollback().unwrap();
    assert_eq!(host.revision(), 4);
    let reorder = [SCAN[0], SCAN[2], SCAN[1]];
    host.authorize_migration(&reorder, &mut budget)
        .unwrap()
        .commit();
    let fresh = encode_upgrade::<Tagged, 4>(
        host.revision(),
        &TREE,
        &[ApplyLemma {
            id,
            slot: 0,
            offset: 0,
        }],
    )
    .unwrap();
    assert_eq!(
        host.auto_upgrade(&mut budget).try_upgrade(&fresh),
        Err(Declined)
    );
    assert_eq!(
        host.refusals().back().unwrap().reason,
        Rejected::Proof(ProofError::BadCertificate)
    );
    assert_eq!(host.cost().depth, 3);
}

#[test]
fn a_shrinking_lemma_leaves_usable_neighbors() {
    let mut fuel = VerifyFuel::new(500);
    let before = [Merge(0, 0), Merge(0, 1)];
    let bytes = encode_lemma::<Tagged, 2>(&before, &before[1..], &[Idempotent(0)]).unwrap();
    let rule = CertifiedLemma::<Tagged>::verify::<2>(&bytes, &mut fuel).unwrap();
    let padded = [before[0], SCAN[0], SCAN[1], SCAN[2]];
    let mut host =
        ProofService::<Tagged, 4>::deploy(&padded, 4, CostImprovement::Work, &mut fuel).unwrap();
    let id = host.register_lemma(rule).unwrap();
    let after = [Merge(1, 2), Merge(0, 1), Merge(0, 3)];
    let proof = [
        ApplyLemma {
            id,
            slot: 0,
            offset: 0,
        },
        AssocRight(0),
    ];
    let frame = encode_upgrade::<Tagged, 4>(host.revision(), &after, &proof).unwrap();
    host.auto_upgrade(&mut fuel).try_upgrade(&frame).unwrap();
    assert_eq!(host.cost().work, 3);
}
