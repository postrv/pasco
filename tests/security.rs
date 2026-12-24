//! Host policy and canonical-format conformance tests using synthetic data.
use newlang::Fuel;
use newlang::evolution::{Action, CostImprovement, Declined, MAX_RECORDS, ProofService, Rejected};
use newlang::proof::spread::{Step::Compare, propose};
use newlang::proof::wire::{MAX_FRAME, encode_spread, encode_upgrade, verify_spread};
use newlang::proof::{
    MAX_REWRITES, MAX_STEPS, MAX_WIDTH, Merge, ProofError, Rewrite, Selection, VerifyFuel,
};
use newlang::spread::Oblivious;
use newlang::tags::{MinSheepIndependent, MinWeight};

type Host = ProofService<MinSheepIndependent, 4>;
const SCAN: [Merge; 3] = [Merge(0, 1), Merge(0, 2), Merge(0, 3)];
const TREE: [Merge; 3] = [Merge(0, 1), Merge(2, 3), Merge(0, 2)];
const ROTATE: [Rewrite; 1] = [Rewrite::AssocRight(1)];

fn host() -> Host {
    Host::deploy(&SCAN, 3, CostImprovement::Depth, &mut VerifyFuel::new(7)).unwrap()
}

fn frame(head: u64) -> Vec<u8> {
    encode_upgrade::<MinSheepIndependent, 4>(head, &TREE, &ROTATE).unwrap()
}

#[test]
fn admission_precedes_parsing_and_proof_work() {
    let mut service = host();
    let bytes = frame(1);
    let mut budget = VerifyFuel::new(3);
    for (input, left) in [(&[][..], 2), (&bytes[..], 1), (&bytes[..], 0)] {
        assert_eq!(
            service.auto_upgrade(&mut budget).try_upgrade(input),
            Err(Declined)
        );
        assert_eq!(budget.remaining(), left);
    }
    assert_eq!(
        service.refusals().front().unwrap().reason,
        Rejected::Proof(ProofError::InvalidFrame)
    );
    assert_eq!(
        service.refusals().back().unwrap().reason,
        Rejected::Proof(ProofError::Exhausted)
    );
    let mut short = VerifyFuel::new(1 + bytes.len() + 10);
    assert_eq!(
        service.auto_upgrade(&mut short).try_upgrade(&bytes),
        Err(Declined)
    );
    assert_eq!(short.remaining(), 10);
    assert_eq!(service.revision(), 1);
    assert_eq!(service.cost().depth, 3);
}

#[test]
fn only_a_complete_frame_for_the_host_contract_can_install() {
    let mut service = host();
    let valid = frame(1);
    let mut budget = VerifyFuel::new(10000);
    for end in 0..valid.len() {
        assert_eq!(
            service.auto_upgrade(&mut budget).try_upgrade(&valid[..end]),
            Err(Declined)
        );
    }
    let mut trailing = valid.clone();
    trailing.push(0);
    let mut unknown = valid.clone();
    unknown[33] = 0xff;
    let other = encode_upgrade::<MinWeight, 4>(1, &TREE, &ROTATE).unwrap();
    let wide = encode_upgrade::<MinSheepIndependent, 5>(1, &TREE, &ROTATE).unwrap();
    for input in [trailing, unknown, other, wide] {
        assert_eq!(
            service.auto_upgrade(&mut budget).try_upgrade(&input),
            Err(Declined)
        );
    }
    assert_eq!(service.refusals().len(), 32);
    assert_eq!(service.revision(), 1);
    assert_eq!(
        service.auto_upgrade(&mut budget).try_upgrade(&valid),
        Ok(())
    );
    assert_eq!(service.revision(), 2);
}

#[test]
fn resource_limits_apply_before_copying_or_replay() {
    let mut fuel = VerifyFuel::new(1);
    assert_eq!(
        host()
            .auto_upgrade(&mut fuel)
            .try_upgrade(&vec![0; MAX_FRAME + 1]),
        Err(Declined)
    );
    assert_eq!(fuel.remaining(), 0);
    assert_eq!(
        Selection::<MinWeight, { MAX_WIDTH + 1 }>::verify(&[], &mut fuel).unwrap_err(),
        ProofError::InvalidWidth
    );
    assert_eq!(
        Selection::<MinWeight, 1>::verify(&vec![Merge(0, 0); MAX_STEPS + 1], &mut fuel)
            .unwrap_err(),
        ProofError::TooLarge
    );
    let scan = Selection::<MinWeight, 4>::verify(&SCAN, &mut VerifyFuel::new(7)).unwrap();
    assert_eq!(
        scan.check_upgrade(&TREE, &vec![ROTATE[0]; MAX_REWRITES + 1], &mut fuel)
            .unwrap_err(),
        ProofError::TooLarge
    );
}

#[test]
fn spread_frames_match_the_requested_predicate_and_width() {
    let program = [Compare(0, 1), Compare(2, 3), Compare(0, 2), Compare(1, 3)];
    let claims = propose::<4>(&program).unwrap();
    let bytes = encode_spread::<4, 10>(&program, &claims).unwrap();
    let mut budget = VerifyFuel::new(1 + bytes.len() + 8);
    let checked = verify_spread::<4, 10, Oblivious>(&bytes, &mut budget).unwrap();
    assert_eq!(budget.remaining(), 0);
    assert_eq!(checked.run(&[4, 5, 6, 14], &mut Fuel::new(8)), Ok(true));
    let mut fuel = VerifyFuel::new(1000);
    assert_eq!(
        verify_spread::<4, 100, Oblivious>(&bytes, &mut fuel).unwrap_err(),
        ProofError::WrongContract
    );
    assert_eq!(
        verify_spread::<4, 10, Oblivious>(&frame(1), &mut fuel).unwrap_err(),
        ProofError::WrongContract
    );
    let mut service = host();
    assert_eq!(
        service.auto_upgrade(&mut fuel).try_upgrade(&bytes),
        Err(Declined)
    );
}

#[test]
fn rollback_appends_and_never_rewinds_the_head() {
    let mut budget = VerifyFuel::new(1000);
    let mut service = host();
    let first = frame(1);
    assert_eq!(service.rollback(), Err(Rejected::NoReplacement));
    service
        .auto_upgrade(&mut budget)
        .try_upgrade(&first)
        .unwrap();
    assert_eq!(service.cost().depth, 2);
    service.rollback().unwrap();
    assert_eq!(service.cost().depth, 3);
    assert_eq!(service.revision(), 3);
    assert_eq!(
        service.auto_upgrade(&mut budget).try_upgrade(&first),
        Err(Declined)
    );
    assert_eq!(
        service.refusals().back().unwrap().reason,
        Rejected::Proof(ProofError::StaleRevision)
    );
    service
        .auto_upgrade(&mut budget)
        .try_upgrade(&frame(3))
        .unwrap();
    service
        .authorize_migration(&SCAN, &mut budget)
        .unwrap()
        .commit();
    assert_eq!(service.epoch(), 1);
    assert_eq!(service.rollback(), Err(Rejected::NoReplacement));
    service
        .auto_upgrade(&mut budget)
        .try_upgrade(&frame(5))
        .unwrap();
    service.rollback().unwrap();
    let records = service.history();
    assert_eq!(records.len(), 7);
    assert_eq!(records[2].action, Action::Rollback);
    assert_eq!(records[4].action, Action::Migrate);
    assert_eq!(records[6].anchor, 5);
    assert_eq!(records[6].epoch, 1);
    for (i, record) in records.iter().enumerate() {
        assert_eq!(record.parent, i as u64);
    }
    assert!(records[1].canonical_bytes().ends_with(&first));
    assert_ne!(records[0].canonical_bytes(), records[2].canonical_bytes());
    let mut other = host();
    other.auto_upgrade(&mut budget).try_upgrade(&first).unwrap();
    assert_eq!(other.history(), &records[..2]);
}

#[test]
fn a_full_history_preserves_the_last_committed_state() {
    let mut service = host();
    let mut fuel = VerifyFuel::new(100_000);
    for _ in 1..MAX_RECORDS - 2 {
        service
            .authorize_migration(&SCAN, &mut fuel)
            .unwrap()
            .commit();
    }
    let bytes = frame(service.revision());
    service.auto_upgrade(&mut fuel).try_upgrade(&bytes).unwrap();
    service.rollback().unwrap();
    assert_eq!(service.history().len(), MAX_RECORDS);
    assert!(matches!(
        service.authorize_migration(&TREE, &mut fuel),
        Err(Rejected::LedgerFull)
    ));
    assert_eq!(service.cost().depth, 3);
}

#[test]
fn the_host_declines_mismatched_headers_before_body_charges() {
    use newlang::evolution::ProofLimits;
    let limits = ProofLimits {
        max_proof_bytes: 2,
        ..ProofLimits::default()
    };
    let mut service = Host::deploy_with_limits(
        &SCAN,
        3,
        CostImprovement::Depth,
        limits,
        &mut VerifyFuel::new(7),
    )
    .unwrap();
    let other = encode_upgrade::<MinWeight, 4>(1, &TREE, &ROTATE).unwrap();
    let long = encode_upgrade::<MinSheepIndependent, 4>(1, &[Merge(0, 0); 4], &[]).unwrap();
    for (bytes, reason) in [
        (other, Rejected::Proof(ProofError::WrongContract)),
        (frame(0), Rejected::Proof(ProofError::StaleRevision)),
        (
            long,
            Rejected::WorkLimit {
                needed: 4,
                limit: 3,
            },
        ),
        (frame(1), Rejected::Proof(ProofError::TooLarge)),
    ] {
        let mut fuel = VerifyFuel::new(22);
        assert_eq!(
            service.auto_upgrade(&mut fuel).try_upgrade(&bytes),
            Err(Declined)
        );
        assert_eq!(fuel.remaining(), 0);
        assert_eq!(service.refusals().back().unwrap().reason, reason);
        assert_eq!(service.revision(), 1);
    }
}

#[test]
fn byte_limits_keep_room_for_delegated_recovery() {
    use newlang::evolution::ProofLimits;
    let anchor = host().ledger_bytes();
    let needed = 3 * anchor + 3; // same merge count, plus one encoded rotation
    let limited = |max_ledger_bytes| {
        let limits = ProofLimits {
            max_proof_bytes: 3,
            max_ledger_bytes,
        };
        Host::deploy_with_limits(
            &SCAN,
            3,
            CostImprovement::Depth,
            limits,
            &mut VerifyFuel::new(7),
        )
    };
    assert!(matches!(limited(anchor - 1), Err(Rejected::LedgerFull)));
    let mut fuel = VerifyFuel::new(200);
    let mut short = limited(needed - 1).unwrap();
    assert_eq!(
        short.auto_upgrade(&mut fuel).try_upgrade(&frame(1)),
        Err(Declined)
    );
    assert_eq!(
        short.refusals().back().unwrap().reason,
        Rejected::LedgerFull
    );
    assert_eq!(short.ledger_bytes(), anchor);
    assert_eq!(short.cost().depth, 3);
    let mut service = limited(needed).unwrap();
    service
        .auto_upgrade(&mut fuel)
        .try_upgrade(&frame(1))
        .unwrap();
    assert_eq!(service.ledger_bytes(), needed - anchor);
    service.rollback_handle().rollback().unwrap();
    assert_eq!(service.ledger_bytes(), needed);
    assert_eq!(service.revision(), 3);
    assert_eq!(service.execution_fuel(), 7);
    assert_eq!(service.cost().depth, 3);
}

#[test]
fn proof_byte_limit_applies_to_registered_declarations_too() {
    use newlang::evolution::ProofLimits;
    use newlang::proof::{CertifiedLemma, wire::encode_lemma};
    let limits = ProofLimits {
        max_proof_bytes: 2,
        ..ProofLimits::default()
    };
    let mut fuel = VerifyFuel::new(200);
    let mut service =
        Host::deploy_with_limits(&SCAN, 3, CostImprovement::Depth, limits, &mut fuel).unwrap();
    let bytes = encode_lemma::<MinSheepIndependent, 4>(&SCAN, &TREE, &ROTATE).unwrap();
    let lemma = CertifiedLemma::verify::<4>(&bytes, &mut fuel).unwrap();
    assert_eq!(
        service.register_lemma(lemma),
        Err(Rejected::Proof(ProofError::TooLarge))
    );
    assert_eq!(service.revision(), 1);
}
