//! Proposer code lives outside the checker. Only the schedules and proof data
//! cross into the host.
use newlang::Fuel;
use newlang::evolution::{Cost, CostImprovement, Declined, ProofService, Rejected};
use newlang::proof::spread::{
    Step::{Compare, Probe},
    propose, verify,
};
use newlang::proof::wire::encode_upgrade;
use newlang::proof::{Merge, ProofError, Rewrite, Selection, VerifyFuel};
use newlang::spread::{Adaptive, Oblivious};
use newlang::tags::{Flock, MinSheepIndependent, MinWeight, Sheep, Tag};

const N: usize = 16;

fn tree(start: usize, n: usize, out: &mut Vec<Merge>) {
    if n < 2 {
        return;
    }
    let mid = start + n / 2;
    tree(start, n / 2, out);
    tree(mid, n - n / 2, out);
    out.push(Merge(start, mid));
}

// Convert a left fold into two smaller left folds and a final merge.
// Peeling the right half off takes one rotation per additional right leaf.
fn rotations(slot: usize, n: usize, out: &mut Vec<Rewrite>) {
    if n <= 2 {
        return;
    }
    let right = slot + n / 2 - 1;
    out.extend((right..slot + n - 2).map(Rewrite::AssocRight));
    rotations(slot, n / 2, out);
    rotations(right, n - n / 2, out);
}

fn tagged_upgrade() {
    let scan: Vec<_> = (1..N).map(|i| Merge(0, i)).collect();
    let mut balanced = vec![];
    let mut proof = vec![];
    tree(0, N, &mut balanced);
    rotations(0, N, &mut proof);
    assert_eq!(proof.len(), 17);

    let mut service = ProofService::<MinSheepIndependent, N>::deploy(
        &scan,
        15,
        CostImprovement::Pareto,
        &mut VerifyFuel::new(31),
    )
    .unwrap();
    let tied = Flock::try_from(std::array::from_fn(|i| Sheep {
        tag: Tag(i as u16),
        kg: if i == 1 || i == 2 { 40 } else { 50 },
    }))
    .unwrap();
    assert_eq!(
        service.cost(),
        Cost {
            work: 15,
            depth: 15
        }
    );
    assert_eq!(
        service.run(&tied, &mut Fuel::new(service.execution_fuel())),
        Ok(Tag(1))
    );

    let mut crossed = balanced.clone();
    crossed[..3].copy_from_slice(&[Merge(0, 2), Merge(1, 3), Merge(0, 1)]);
    let frame =
        encode_upgrade::<MinSheepIndependent, N>(service.revision(), &balanced, &proof).unwrap();
    let ingress = 1 + frame.len();
    let mut short = VerifyFuel::new(ingress + 62);
    assert_eq!(
        service.auto_upgrade(&mut short).try_upgrade(&frame),
        Err(Declined)
    );
    assert_eq!(short.remaining(), 62);
    let wrong =
        encode_upgrade::<MinSheepIndependent, N>(service.revision(), &crossed, &proof).unwrap();
    let mut budget = VerifyFuel::new(ingress + 63);
    assert_eq!(
        service.auto_upgrade(&mut budget).try_upgrade(&wrong),
        Err(Declined)
    );
    assert_eq!(
        service.refusals().back().unwrap().reason,
        Rejected::Proof(ProofError::BadCertificate)
    );
    assert_eq!(service.cost().depth, 15);
    println!("Declined a short proof budget and a crossed tree with the wrong certificate.");

    // Expose the pair (1, 2), exchange its priorities, and restore the scan
    // before balancing. Only the weight projection permits this exchange.
    let mut crossing = vec![
        Rewrite::AssocRight(0),
        Rewrite::Commute(0),
        Rewrite::AssocLeft(0),
    ];
    crossing.extend_from_slice(&proof);
    let mut weight_budget = VerifyFuel::new(31 + 66);
    let weight = Selection::<MinWeight, N>::verify(&scan, &mut weight_budget).unwrap();
    let next = weight
        .check_upgrade(&crossed, &crossing, &mut weight_budget)
        .unwrap();
    assert_eq!(
        next.run(&tied, &mut Fuel::new(next.execution_fuel())),
        Ok(40)
    );
    let swap =
        encode_upgrade::<MinSheepIndependent, N>(service.revision(), &crossed, &crossing).unwrap();
    let mut budget = VerifyFuel::new(1 + swap.len() + 66 + ingress + 63);
    assert_eq!(
        service.auto_upgrade(&mut budget).try_upgrade(&swap),
        Err(Declined)
    );
    assert_eq!(
        service.refusals().back().unwrap().reason,
        Rejected::Proof(ProofError::ForbiddenCommute)
    );
    println!("The crossed-tree proof preserves the minimum weight but can change the tag.");

    service
        .auto_upgrade(&mut budget)
        .try_upgrade(&frame)
        .unwrap();
    assert_eq!(budget.remaining(), 0);
    assert_eq!(service.cost(), Cost { work: 15, depth: 4 });
    assert_eq!(
        service.run(&tied, &mut Fuel::new(service.execution_fuel())),
        Ok(Tag(1))
    );
    println!("Scan16 → BalancedTree16 in 17 rotations, {ingress} ingress units and 63 proof units");
    println!("Depth 15 → 4, work 15 → 15, winning tag 1 → 1");

    service
        .authorize_migration(&crossed, &mut VerifyFuel::new(31))
        .unwrap()
        .commit();
    assert_eq!(service.epoch(), 1);
    assert_eq!(
        service.run(&tied, &mut Fuel::new(service.execution_fuel())),
        Ok(Tag(2))
    );
    println!("Owner migration to the crossed tree starts epoch 1 and selects tag 2.");
}

fn spread_proofs() {
    // Compare pairs, then find the lightest of the lows and heaviest of the highs.
    let fixed: Vec<_> = (0..N)
        .step_by(2)
        .map(|i| Compare(i, i + 1))
        .chain((2..N).step_by(2).map(|i| Compare(0, i)))
        .chain((1..N - 1).step_by(2).map(|i| Compare(i, N - 1)))
        .collect();
    let early: Vec<_> = std::iter::once(Probe(0, 1))
        .chain(fixed.iter().copied())
        .collect();
    let mut budget = VerifyFuel::new(38 + 39);
    let claims = propose::<N>(&fixed).unwrap();
    let fixed = verify::<N, 100, Oblivious>(&fixed, &claims, &mut budget).unwrap();
    let claims = propose::<N>(&early).unwrap();
    let adaptive = verify::<N, 100, Adaptive>(&early, &claims, &mut budget).unwrap();
    assert_eq!(budget.remaining(), 0);
    assert_eq!(
        verify::<N, 100, Oblivious>(&early, &claims, &mut VerifyFuel::new(39)).unwrap_err(),
        ProofError::VariableWork
    );

    for (index, high, expected, work) in [(1, 100, true, 1), (7, 100, true, 23), (1, 99, false, 23)]
    {
        let mut public = [0; N];
        public[index] = high;
        let mut fuel = Fuel::new(adaptive.max_fuel());
        assert_eq!(adaptive.run(&public, &mut fuel), Ok(expected));
        assert_eq!(adaptive.max_fuel() - fuel.remaining(), N + work);
        assert_eq!(
            fixed.run(&public, &mut Fuel::new(fixed.max_fuel())),
            Ok(expected)
        );
    }
    println!("Spread(16, 100) verified in 38 and 39 units");
    println!(
        "Fixed work {}, adaptive work {}–{} on public inputs",
        fixed.max_work(),
        adaptive.min_work(),
        adaptive.max_work()
    );
}

fn main() {
    tagged_upgrade();
    spread_proofs();
}

#[test]
fn sixteen_sheep_preserve_ties_until_migration() {
    tagged_upgrade();
}

#[test]
fn sixteen_sheep_use_both_spread_policies() {
    spread_proofs();
}
