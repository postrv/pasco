use pasco::digest::sha256;
use pasco::evolution::{CostImprovement::Pareto, Declined, ProofLimits, ProofService, Rejected};
use pasco::proof::wire::{
    decode_selection_snapshot, encode_lemma, encode_lemma_width, encode_upgrade,
    encode_upgrade_width,
};
use pasco::proof::{
    CertifiedLemma, MAX_WIDTH, Merge, ProofError, Rewrite::*, RunError, Selection, VerifyFuel,
};
use pasco::tags::{
    Flock, MinSheepCanonical as Canonical, MinSheepIndependent as Independent, RuntimeFlock, Sheep,
    Tag,
};
use pasco::{Arena, Fuel};

// Two independent four-wire folds and a singleton.
const SOURCE: [Merge; 8] = [
    Merge(0, 1),
    Merge(0, 2),
    Merge(0, 3),
    Merge(4, 5),
    Merge(4, 6),
    Merge(4, 7),
    Merge(0, 4),
    Merge(0, 8),
];
const TARGET: [Merge; 8] = [
    Merge(0, 1),
    Merge(2, 3),
    Merge(0, 2),
    Merge(4, 5),
    Merge(6, 7),
    Merge(4, 6),
    Merge(0, 4),
    Merge(0, 8),
];

fn tied(width: usize) -> Vec<Sheep> {
    (1..=width)
        .rev()
        .map(|i| Sheep {
            tag: Tag(i as u16),
            kg: 42,
        })
        .collect()
}

#[test]
fn runtime_width_is_checked_before_debiting_or_borrowing_scratch() {
    for n in [1, 3, 67, 601, MAX_WIDTH] {
        let scan: Vec<_> = (1..n).map(|i| Merge(0, i)).collect();
        let price = n + scan.len();
        let mut check = VerifyFuel::new(price);
        let plan = Selection::<Canonical, 0>::verify_width(n, &scan, &mut check).unwrap();
        assert_eq!(check.remaining(), 0);
        let input = RuntimeFlock::try_from(tied(n)).unwrap();
        assert_eq!(
            (input.width(), plan.width(), plan.execution_fuel()),
            (n, n, price)
        );
        let mut short = Fuel::new(price - 1);
        assert!(matches!(
            plan.run_runtime(&input, &mut short),
            Err(RunError::Fuel(_))
        ));
        assert_eq!(short.remaining(), price - 1);
        let mut exact = Fuel::new(price);
        assert_eq!(plan.run_runtime(&input, &mut exact), Ok(Tag(1)));
        assert_eq!(exact.remaining(), 0);
    }
    let mut check = VerifyFuel::new(17);
    for n in [0, MAX_WIDTH + 1] {
        assert!(RuntimeFlock::try_from(tied(n)).is_err());
        assert_eq!(
            Selection::<Canonical, 0>::verify_width(n, &[], &mut check).unwrap_err(),
            ProofError::InvalidWidth
        );
    }
    assert!(RuntimeFlock::try_from(vec![tied(1)[0]; 2]).is_err());
    assert_eq!(
        Selection::<Canonical, 4>::verify_width(9, &SOURCE, &mut check).unwrap_err(),
        ProofError::InvalidWidth
    );
    let plan = Selection::<Canonical, 0>::verify_width(9, &SOURCE, &mut check).unwrap();
    let mut fuel = Fuel::new(17);
    let mut arena = Arena::try_new(8).unwrap();
    assert_eq!(
        plan.run_runtime(&RuntimeFlock::try_from(tied(8)).unwrap(), &mut fuel),
        Err(RunError::InvalidProgram)
    );
    assert_eq!(
        plan.run_runtime_in(
            &RuntimeFlock::try_from(tied(9)).unwrap(),
            &mut arena,
            &mut fuel
        ),
        Err(RunError::AllocationFailed)
    );
    assert_eq!(fuel.remaining(), 17);
}

#[test]
fn runtime_and_fixed_services_share_lemma_ids_charges_and_history() {
    let check = &mut VerifyFuel::new(1000);
    let limits = ProofLimits::default();
    let mut host =
        ProofService::<Independent, 0>::deploy_runtime(9, &SOURCE, 8, Pareto, limits, check)
            .unwrap();
    let mut typed =
        ProofService::<Independent, 9>::deploy_compact(&SOURCE, 8, Pareto, limits, check).unwrap();
    assert_eq!(host.history(), typed.history());
    let bytes =
        encode_lemma_width::<Independent>(4, &SOURCE[..3], &TARGET[..3], &[AssocRight(1)]).unwrap();
    assert_eq!(
        bytes,
        encode_lemma::<Independent, 4>(&SOURCE[..3], &TARGET[..3], &[AssocRight(1)]).unwrap()
    );
    let mut exact = VerifyFuel::new(1 + bytes.len() + 7 + 11);
    assert_eq!(host.register_lemma_bytes(&bytes, &mut exact), Ok(0));
    assert_eq!(exact.remaining(), 0);
    let lemma = CertifiedLemma::verify_width(4, &bytes, check).unwrap();
    assert_eq!(typed.register_lemma(lemma), Ok(0));
    assert_eq!(host.register_lemma_bytes(&bytes, check), Ok(0));
    assert_eq!(host.revision(), 2);
    assert!(host.lemma_digests().eq([sha256(&bytes)]));
    let calls = [
        ApplyLemma {
            id: 0,
            slot: 0,
            offset: 0,
        },
        ApplyLemma {
            id: 0,
            slot: 3,
            offset: 4,
        },
    ];
    let frame = encode_upgrade_width::<Independent>(9, 2, &TARGET, &calls).unwrap();
    assert_eq!(
        frame,
        encode_upgrade::<Independent, 9>(2, &TARGET, &calls).unwrap()
    );
    let mut exact = VerifyFuel::new(1 + frame.len() + 9 + 8 + 8 + calls.len() + 6);
    host.auto_upgrade(&mut exact).try_upgrade(&frame).unwrap();
    assert_eq!(exact.remaining(), 0);
    typed.auto_upgrade(check).try_upgrade(&frame).unwrap();
    assert_eq!(host.history(), typed.history());
    assert_eq!(host.program(), TARGET);
    assert_eq!((host.cost().depth, host.width()), (4, 9));
    let records: [Sheep; 9] = tied(9).try_into().unwrap();
    let input = RuntimeFlock::try_from(records.as_slice()).unwrap();
    assert_eq!(
        host.run_runtime_in(&input, &mut Arena::try_new(9).unwrap(), &mut Fuel::new(17)),
        typed.run(&Flock::try_from(records).unwrap(), &mut Fuel::new(17))
    );

    host.rollback().unwrap();
    typed.rollback().unwrap();
    assert_eq!(host.history(), typed.history());
    assert_eq!(host.program(), SOURCE);
    assert!(host.lemma_digests().eq([sha256(&bytes)]));
    let mut changed = SOURCE;
    changed[0] = Merge(1, 0);
    host.authorize_migration(&changed, check).unwrap().commit();
    typed.authorize_migration(&changed, check).unwrap().commit();
    assert_eq!(host.history(), typed.history());
    assert_eq!(host.run_runtime(&input, &mut Fuel::new(17)), Ok(Tag(2)));
    assert!(host.verify_chain());
}

#[test]
fn declarations_require_owner_admission_and_a_matching_typed_contract() {
    let limits = ProofLimits {
        max_proof_bytes: 2,
        ..ProofLimits::default()
    };
    let mut service = ProofService::<Canonical, 0>::deploy_runtime(
        9,
        &SOURCE,
        8,
        Pareto,
        limits,
        &mut VerifyFuel::new(17),
    )
    .unwrap();
    let lemma = |width| {
        encode_lemma_width::<Canonical>(width, &SOURCE[..3], &TARGET[..3], &[AssocRight(1)])
            .unwrap()
    };
    let foreign =
        encode_lemma_width::<Independent>(4, &SOURCE[..3], &TARGET[..3], &[AssocRight(1)]).unwrap();
    for (bytes, reason) in [
        (foreign, ProofError::WrongContract),
        (lemma(10), ProofError::InvalidWidth),
        (lemma(4), ProofError::TooLarge),
    ] {
        let mut header = VerifyFuel::new(22);
        assert_eq!(
            service.register_lemma_bytes(&bytes, &mut header),
            Err(Rejected::Proof(reason))
        );
        assert_eq!(header.remaining(), 0);
    }
    let wrong = encode_upgrade_width::<Canonical>(8, 1, &TARGET, &[]).unwrap();
    for bytes in [wrong, lemma(4)] {
        let mut header = VerifyFuel::new(22);
        assert_eq!(
            service.auto_upgrade(&mut header).try_upgrade(&bytes),
            Err(Declined)
        );
        assert_eq!(
            service.refusals().back().unwrap().reason,
            Rejected::Proof(ProofError::WrongContract)
        );
    }
    assert_eq!(service.revision(), 1);
    assert_eq!(service.lemma_digests().len(), 0);
}

#[test]
fn public_snapshot_requires_a_single_proof_free_schedule() {
    let frame = encode_upgrade_width::<Canonical>(9, 7, &SOURCE, &[]).unwrap();
    let snapshot = decode_selection_snapshot(&frame).unwrap();
    assert_eq!(
        (snapshot.width, snapshot.observation, snapshot.revision),
        (9, 2, 7)
    );
    assert_eq!(snapshot.program, SOURCE);
    let mut trailing = frame;
    trailing.push(0);
    for invalid in [
        trailing,
        encode_upgrade_width::<Canonical>(8, 7, &SOURCE, &[]).unwrap(),
        encode_upgrade_width::<Canonical>(9, 7, &TARGET, &[AssocRight(1)]).unwrap(),
        encode_lemma_width::<Canonical>(4, &SOURCE[..3], &SOURCE[..3], &[]).unwrap(),
    ] {
        assert!(decode_selection_snapshot(&invalid).is_err());
    }
}
