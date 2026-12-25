use pasco::digest::{Digest, sha256};
use pasco::evolution::{
    COMPACT_RECORD_BYTES, CostImprovement, Declined, ProofLimits, ProofService, Rejected,
};
use pasco::farm::{Disclosure, PrivateFlock, WeighIn};
use pasco::memory::INLINE_WIRES;
use pasco::proof::spread::{Step::Compare, propose, verify as verify_spread};
use pasco::proof::wire::{encode_lemma, encode_upgrade};
use pasco::proof::{CertifiedLemma, Merge, ProofError, Rewrite, RunError, VerifyFuel};
use pasco::spread::Oblivious;
use pasco::tags::{Flock, MinSheepIndependent, Sheep, Tag};
use pasco::{Arena, Fuel};

const SCAN4: [Merge; 3] = [Merge(0, 1), Merge(0, 2), Merge(0, 3)];
const TREE4: [Merge; 3] = [Merge(0, 1), Merge(2, 3), Merge(0, 2)];

#[test]
fn compact_ledger_hashes_records_and_lifts_the_eight_kib_proof_cap() {
    // 3,000 round-trip rotations + 1 final rotation = 9,003 encoded rewrite bytes (> 8 KiB).
    let mut big_proof: Vec<Rewrite> = (0..1500)
        .flat_map(|_| [Rewrite::AssocRight(1), Rewrite::AssocLeft(1)])
        .collect();
    big_proof.push(Rewrite::AssocRight(1));
    assert!(big_proof.len() * 3 > 8 * 1024);

    let mut fuel = VerifyFuel::new(100_000);
    let mut full = ProofService::<MinSheepIndependent, 4>::deploy(
        &SCAN4,
        3,
        CostImprovement::Depth,
        &mut fuel,
    )
    .unwrap();
    let big_frame =
        encode_upgrade::<MinSheepIndependent, 4>(full.revision(), &TREE4, &big_proof).unwrap();
    assert_eq!(
        full.auto_upgrade(&mut fuel).try_upgrade(&big_frame),
        Err(Declined)
    );
    assert_eq!(
        full.refusals().back().unwrap().reason,
        Rejected::Proof(ProofError::TooLarge)
    );

    // Compact mode keeps only 134-byte hash-chained headers in hot RAM, so a
    // 16 KiB proof cap fits easily inside a 512-byte ledger ceiling.
    let compact_limits = ProofLimits {
        max_proof_bytes: 16 * 1024,
        max_ledger_bytes: 4 * COMPACT_RECORD_BYTES,
    };
    let mut compact = ProofService::<MinSheepIndependent, 4>::deploy_compact(
        &SCAN4,
        3,
        CostImprovement::Depth,
        compact_limits,
        &mut fuel,
    )
    .unwrap();
    assert_eq!(compact.ledger_bytes(), COMPACT_RECORD_BYTES);
    assert!(compact.verify_chain());

    let compact_frame =
        encode_upgrade::<MinSheepIndependent, 4>(compact.revision(), &TREE4, &big_proof).unwrap();
    compact
        .auto_upgrade(&mut fuel)
        .try_upgrade(&compact_frame)
        .unwrap();
    assert_eq!(compact.cost().depth, 2);
    assert_eq!(compact.ledger_bytes(), 2 * COMPACT_RECORD_BYTES);
    assert_eq!(compact.history()[1].frame_digest, sha256(&compact_frame));
    assert_eq!(
        compact.history()[1].prev_digest,
        compact.history()[0].digest
    );
    assert_eq!(compact.history()[0].prev_digest, Digest::ZERO);

    compact.rollback_handle().rollback().unwrap();
    assert_eq!(compact.cost().depth, 3);
    assert_eq!(compact.ledger_bytes(), 3 * COMPACT_RECORD_BYTES);
    assert!(compact.verify_chain());
}

#[test]
fn full_and_compact_ledgers_produce_identical_head_digests_under_identical_policy() {
    let limits = ProofLimits::default();
    let mut fuel = VerifyFuel::new(10_000);
    let mut full = ProofService::<MinSheepIndependent, 4>::deploy_with_limits(
        &SCAN4,
        3,
        CostImprovement::Depth,
        limits,
        &mut fuel,
    )
    .unwrap();
    let mut compact = ProofService::<MinSheepIndependent, 4>::deploy_compact(
        &SCAN4,
        3,
        CostImprovement::Depth,
        limits,
        &mut fuel,
    )
    .unwrap();
    assert_eq!(full.head_digest(), compact.head_digest());

    let lemma_bytes =
        encode_lemma::<MinSheepIndependent, 4>(&SCAN4, &TREE4, &[Rewrite::AssocRight(1)]).unwrap();
    let l1 = CertifiedLemma::<MinSheepIndependent>::verify::<4>(&lemma_bytes, &mut fuel).unwrap();
    let l2 = CertifiedLemma::<MinSheepIndependent>::verify::<4>(&lemma_bytes, &mut fuel).unwrap();
    assert_eq!(l1.digest(), sha256(&lemma_bytes));
    let id1 = full.register_lemma(l1).unwrap();
    let id2 = compact.register_lemma(l2).unwrap();
    assert_eq!(id1, id2);
    assert_eq!(full.head_digest(), compact.head_digest());

    let upgrade = encode_upgrade::<MinSheepIndependent, 4>(
        full.revision(),
        &TREE4,
        &[Rewrite::ApplyLemma {
            id: id1,
            slot: 0,
            offset: 0,
        }],
    )
    .unwrap();
    full.auto_upgrade(&mut fuel).try_upgrade(&upgrade).unwrap();
    compact
        .auto_upgrade(&mut fuel)
        .try_upgrade(&upgrade)
        .unwrap();
    assert_eq!(full.head_digest(), compact.head_digest());
    assert!(full.verify_chain());
    assert!(compact.verify_chain());
    assert!(compact.ledger_bytes() < full.ledger_bytes());
}

#[test]
fn reusable_arena_runs_wide_programs_without_reallocating_and_guards_capacity() {
    const W: usize = INLINE_WIRES + 32; // 96 wires: exercises heap fallback vs. arena
    let scan: Vec<_> = (1..W).map(|i| Merge(0, i)).collect();
    let mut vfuel = VerifyFuel::new(1000);
    let service = ProofService::<MinSheepIndependent, W>::deploy(
        &scan,
        W - 1,
        CostImprovement::Depth,
        &mut vfuel,
    )
    .unwrap();

    let sheep: [Sheep; W] = std::array::from_fn(|i| Sheep {
        tag: Tag((i + 1) as u16),
        kg: if i == 77 { 12 } else { 50 + (i as u16 % 10) },
    });
    let flock = Flock::try_from(sheep).unwrap();
    let (private_flock, flock_owner) = PrivateFlock::owned(flock);

    let mut small = Arena::try_new(INLINE_WIRES).unwrap();
    let mut fuel = Fuel::new(service.execution_fuel());
    assert_eq!(
        private_flock
            .select_in(&service, &mut small, &mut fuel)
            .err(),
        Some(RunError::AllocationFailed)
    );
    // Undersized arena fails before charging execution fuel.
    assert_eq!(fuel.remaining(), service.execution_fuel());

    let mut arena = Arena::try_new(W).unwrap();
    for _ in 0..8 {
        let mut f = Fuel::new(service.execution_fuel());
        let selected = private_flock
            .select_in(&service, &mut arena, &mut f)
            .unwrap();
        assert_eq!(flock_owner.read_selection(&selected), Some(Tag(78)));
        assert_eq!(f.remaining(), 0);
    }
    assert_eq!(arena.capacity(), W);

    // Wide certified spread (96 wires) using the same arena.
    let spread_steps: Vec<_> = (0..W)
        .step_by(2)
        .map(|i| Compare(i, i + 1))
        .chain((2..W).step_by(2).map(|i| Compare(0, i)))
        .chain((1..W - 1).step_by(2).map(|i| Compare(i, W - 1)))
        .collect();
    let claims = propose::<W>(&spread_steps).unwrap();
    let spread = verify_spread::<W, 10, Oblivious>(&spread_steps, &claims, &mut vfuel).unwrap();
    let mut readings = [40u16; W];
    readings[80] = 50;
    let (batch, owner) = WeighIn::try_owned(&readings, Disclosure::Private).unwrap();
    let mut short_fuel = Fuel::new(spread.max_fuel());
    assert_eq!(
        batch
            .review_certified_in(&spread, &mut small, &mut short_fuel)
            .err(),
        Some(RunError::AllocationFailed)
    );
    assert_eq!(short_fuel.remaining(), spread.max_fuel());
    let review = batch
        .review_certified_in(&spread, &mut arena, &mut short_fuel)
        .unwrap();
    assert_eq!(owner.read_review(&review), Some(true));
    assert_eq!(short_fuel.remaining(), 0);
}
