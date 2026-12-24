//! Certify an eight-wire rewrite once, then use it in four locations.
//! Both the inline proof and the compressed proof go through byte ingress.
use newlang::Fuel;
use newlang::evolution::{CostImprovement, ProofService};
use newlang::proof::spread::{
    Step::{Compare, Probe},
    propose, verify,
};
use newlang::proof::wire::{encode_lemma, encode_upgrade};
use newlang::proof::{
    CertifiedLemma, Merge,
    Rewrite::{self, ApplyLemma, AssocRight, CommuteDisjoint},
    VerifyFuel,
};
use newlang::spread::Adaptive;
use newlang::tags::{Flock, MinSheepIndependent, Sheep, Tag};

type Service = ProofService<MinSheepIndependent, 32>;

// Balance a left fold, then schedule independent right subtrees first.
// Operand order inside each merge still favors the earlier tag.
fn derive(slot: usize) -> Vec<Rewrite> {
    [3, 4, 5, 1, 4]
        .map(|i| AssocRight(i + slot))
        .into_iter()
        .chain([0, 3, 2, 1, 0, 3, 2, 1, 4, 3, 2].map(|i| CommuteDisjoint(i + slot)))
        .collect()
}

fn four_groups(local: &[Merge]) -> Vec<Merge> {
    (0..32)
        .step_by(8)
        .flat_map(|base| {
            local
                .iter()
                .map(move |&Merge(i, j)| Merge(i + base, j + base))
        })
        .chain([Merge(0, 8), Merge(16, 24), Merge(0, 16)])
        .collect()
}

fn install(service: &mut Service, target: &[Merge], proof: &[Rewrite]) -> usize {
    let frame =
        encode_upgrade::<MinSheepIndependent, 32>(service.revision(), target, proof).unwrap();
    let mut fuel = VerifyFuel::new(1000);
    service.auto_upgrade(&mut fuel).try_upgrade(&frame).unwrap();
    1000 - fuel.remaining()
}

fn reuse() {
    let scan: Vec<_> = (1..8).map(|i| Merge(0, i)).collect();
    let tree = [
        Merge(6, 7),
        Merge(4, 5),
        Merge(4, 6),
        Merge(2, 3),
        Merge(0, 1),
        Merge(0, 2),
        Merge(0, 4),
    ];
    let original = four_groups(&scan);
    let target = four_groups(&tree);
    let mut service = Service::deploy(
        &original,
        31,
        CostImprovement::Depth,
        &mut VerifyFuel::new(63),
    )
    .unwrap();
    let before = service.cost();
    let tied = Flock::try_from(std::array::from_fn(|i| Sheep {
        tag: Tag(i as u16),
        kg: if i == 5 || i == 19 { 40 } else { 55 },
    }))
    .unwrap();
    let winner = service
        .run(&tied, &mut Fuel::new(service.execution_fuel()))
        .unwrap();
    let expanded: Vec<_> = (0..4).flat_map(|i| derive(7 * i)).collect();
    let direct = install(&mut service, &target, &expanded);
    let after = service.cost();
    assert_eq!(
        service.run(&tied, &mut Fuel::new(service.execution_fuel())),
        Ok(winner)
    );
    service.rollback().unwrap();

    let bytes = encode_lemma::<MinSheepIndependent, 8>(&scan, &tree, &derive(0)).unwrap();
    let mut budget = VerifyFuel::new(1000);
    let lemma = CertifiedLemma::<MinSheepIndependent>::verify::<8>(&bytes, &mut budget).unwrap();
    let once = 1000 - budget.remaining();
    let id = service.register_lemma(lemma).unwrap();
    let calls = [0, 1, 2, 3].map(|i| ApplyLemma {
        id,
        slot: 7 * i,
        offset: 8 * i,
    });
    let cached = install(&mut service, &target, &calls);

    assert_eq!((before.depth, after.depth, after.work), (9, 5, 31));
    assert_eq!(service.cost(), after);
    assert_eq!(
        service.run(&tied, &mut Fuel::new(service.execution_fuel())),
        Ok(Tag(5))
    );
    assert_eq!((direct, once, cached), (496, 181, 300));
    println!(
        "32 sheep, depth {} → {}, work {}, winning tag {}",
        before.depth, after.depth, after.work, winner.0
    );
    println!("64 primitive rewrites cost {direct} units including ingress.");
    println!(
        "One declaration costs {once} units. Four lemma calls in one upgrade cost {cached} units including ingress."
    );
}

fn probes() {
    let steps = [
        Compare(0, 1),
        Compare(2, 3),
        Probe(0, 1),
        Probe(2, 3),
        Probe(1, 2),
    ];
    let claims = propose::<4>(&steps).unwrap();
    let mut check = VerifyFuel::new(65);
    let program = verify::<4, 10, Adaptive>(&steps, &claims, &mut check).unwrap();
    assert_eq!(check.remaining(), 0);
    assert_eq!(
        program.run(&[10, 5, 5, 0], &mut Fuel::new(program.max_fuel())),
        Ok(true)
    );
    println!("01 23 ?01 ?23 ?12 verified in 65 units. The last probe finds the 10 kg gap.");
}

fn main() {
    reuse();
    probes();
}

#[test]
fn both_proof_forms_reach_the_same_result() {
    main();
}
