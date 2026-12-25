//! Ten derived child contracts sharing one 16-sheep root grant, plus
//! mechanical rejection of fuel, quota, cost-mode and collusion escalations.
//! Run with `cargo run --example graph`.

use pasco::contract::{CostMode, Observation, Projection, Scalar, Value};
use pasco::farm::{Noticeboard, WeighIn};
use pasco::graph::{ContractGraph, DomainGrant, DomainId, GraphError, GraphGrant, InfoClass};
use pasco::proof::VerifyFuel;
use pasco::proof::spread::{
    Step::{Compare, Probe},
    propose, verify as verify_spread,
};
use pasco::spread::{Adaptive, Oblivious};
use pasco::{Arena, Fuel};

fn fixed_spread_16() -> Vec<pasco::proof::spread::Step> {
    (0..16)
        .step_by(2)
        .map(|i| Compare(i, i + 1))
        .chain((2..16).step_by(2).map(|i| Compare(0, i)))
        .chain((1..15).step_by(2).map(|i| Compare(i, 15)))
        .collect()
}

fn demo() {
    let mut yard = Noticeboard::default();
    let readings: [u16; 16] = [
        52, 61, 48, 55, 63, 50, 57, 60, 49, 54, 58, 51, 56, 62, 53, 59,
    ];
    let (batch, owner) = WeighIn::try_owned(&readings, yard.disclosure()).unwrap();
    let mut arena = Arena::try_new(16).unwrap();

    // 1. Ten children sharing one Extrema(16) compute root pay 46 fuel once (not 460).
    let mut graph = batch.contract_graph(&owner, 46).unwrap();
    let root = graph.add_extrema().unwrap();
    let n_min = graph.project(root, Projection::Min).unwrap();
    let n_max = graph.project(root, Projection::Max).unwrap();
    let n_diff = graph.project(root, Projection::Diff).unwrap();
    let n_flag10 = graph.project(n_diff, Projection::Threshold(10)).unwrap();
    let n_within10 = graph.project(n_flag10, Projection::Not).unwrap();
    let n_flag20 = graph.project(n_diff, Projection::Threshold(20)).unwrap();
    let n_flag100 = graph.project(n_diff, Projection::Threshold(100)).unwrap();
    let n_bucket5 = graph.project(n_diff, Projection::Bucket(5)).unwrap();
    let n_band = graph
        .project(
            n_diff,
            Projection::And {
                at_least: 10,
                below: 20,
            },
        )
        .unwrap();
    let n_pair = graph
        .project(root, Projection::Pair(Scalar::Min, Scalar::Diff))
        .unwrap();

    let o_min = graph.bind_owner(n_min).unwrap();
    let o_max = graph.bind_owner(n_max).unwrap();
    let _o_diff = graph.bind_owner(n_diff).unwrap();
    let _o_within10 = graph.bind_owner(n_within10).unwrap();
    let _o_flag20 = graph.bind_owner(n_flag20).unwrap();
    let _o_flag100 = graph.bind_owner(n_flag100).unwrap();
    let _o_bucket5 = graph.bind_owner(n_bucket5).unwrap();
    let o_band = graph.bind_owner(n_band).unwrap();
    let _o_pair = graph.bind_owner(n_pair).unwrap();
    let review_slot = graph.bind_board(n_flag10, &yard.id()).unwrap();

    // 2. Mechanical rejections inside the same 46-fuel grant.
    let second_root = graph.add_extrema().unwrap_err();
    let second_post = graph.bind_board(n_flag10, &yard.id()).unwrap_err();
    let steps = fixed_spread_16();
    let mut early = vec![Probe(0, 1)];
    early.extend_from_slice(&steps);
    let mut vfuel = VerifyFuel::new(200);
    let adaptive =
        verify_spread::<16, 10, Adaptive>(&early, &propose::<16>(&early).unwrap(), &mut vfuel)
            .unwrap();
    let adaptive_err = graph.add_spread(adaptive).unwrap_err();

    // 3. Cross-sink disclosure collusion check in a multi-output domain.
    let colluding_yard = DomainId::fresh();
    let mut policy_graph = ContractGraph::<16>::new(GraphGrant {
        max_fuel: 46,
        max_mode: CostMode::Oblivious,
        domains: vec![DomainGrant {
            domain: colluding_yard.clone(),
            max_disclosure: InfoClass::of(Observation::SpreadFlag(10)),
            max_quota: 4,
        }],
    })
    .unwrap();
    let pr = policy_graph.add_extrema().unwrap();
    let pf10 = policy_graph.project(pr, Projection::Threshold(10)).unwrap();
    let pf20 = policy_graph.project(pr, Projection::Threshold(20)).unwrap();
    policy_graph.bind_output(pf10, &colluding_yard, 1).unwrap();
    let collusion_err = policy_graph
        .bind_output(pf20, &colluding_yard, 1)
        .unwrap_err();

    // 4. Execute all 10 children in one zero-allocation Arena pass.
    let mut fuel = Fuel::new(46);
    let run = graph.execute_in(&mut arena, &mut fuel).unwrap();
    assert_eq!(fuel.remaining(), 0);
    let min_v = owner
        .read_selection(&run.owner_output(o_min).unwrap())
        .unwrap();
    let max_v = owner
        .read_selection(&run.owner_output(o_max).unwrap())
        .unwrap();
    let band_v = owner
        .read_selection(&run.owner_output(o_band).unwrap())
        .unwrap();
    assert_eq!(
        (min_v, max_v, band_v),
        (Value::Weight(48), Value::Weight(63), Value::Flag(true))
    );
    yard.permit()
        .post_review(&run.review(review_slot).unwrap())
        .unwrap();

    // 5. Compare with a single fused SpreadFlag(10) graph (38 fuel vs. 46 shared).
    let fused10 =
        verify_spread::<16, 10, Oblivious>(&steps, &propose::<16>(&steps).unwrap(), &mut vfuel)
            .unwrap();
    let fused100 =
        verify_spread::<16, 100, Oblivious>(&steps, &propose::<16>(&steps).unwrap(), &mut vfuel)
            .unwrap();
    let mut single = batch.contract_graph(&owner, 46).unwrap();
    single.add_spread(fused10).unwrap();
    let double_fused = single.add_spread(fused100).unwrap_err();

    println!(
        "10-child graph sharing Extrema(16): {} fuel (vs. 460 unshared), min 48 kg, max 63 kg, band [10,20) true, yard posted {}.",
        graph.total_fuel(),
        yard.posted().unwrap()
    );
    println!(
        "Single fused SpreadFlag(10) graph: {} fuel; adding a second fused node declined ({double_fused:?}).",
        single.total_fuel()
    );
    println!("Declined second Extrema root: {second_root:?}");
    println!("Declined second yard post:    {second_post:?}");
    println!("Declined adaptive node:       {adaptive_err:?}");
    println!("Declined Flag(10)⊔Flag(20):   {collusion_err:?}");

    assert!(matches!(second_root, GraphError::FuelExceeded { .. }));
    assert!(matches!(second_post, GraphError::QuotaExceeded { .. }));
    assert_eq!(adaptive_err, GraphError::CostMode);
    assert!(matches!(
        collusion_err,
        GraphError::DisclosureExceeded { .. }
    ));
    assert!(matches!(double_fused, GraphError::FuelExceeded { .. }));
}

fn main() {
    demo();
}

#[test]
fn ten_children_compose_within_one_grant() {
    demo();
}
