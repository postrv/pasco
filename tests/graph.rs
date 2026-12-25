use pasco::contract::{CostMode, Observation, Projection, Scalar, Value};
use pasco::farm::{Denied, Disclosure, Noticeboard, WeighIn};
use pasco::graph::{
    ContractGraph, DiffAtom, DomainGrant, DomainId, GraphError, GraphGrant, InfoClass,
};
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

#[test]
fn ten_derived_children_share_one_extrema_scan_within_a_single_fuel_grant() {
    let mut yard = Noticeboard::default();
    let other_board = Noticeboard::default();
    let readings: [u16; 16] = [
        52, 61, 48, 55, 63, 50, 57, 60, 49, 54, 58, 51, 56, 62, 53, 59,
    ];
    // min = 48, max = 63, diff = 15
    let (batch, owner) = WeighIn::try_owned(&readings, yard.disclosure()).unwrap();
    let (_, stranger) = WeighIn::try_owned(&readings, yard.disclosure()).unwrap();

    assert_eq!(
        batch.contract_graph(&stranger, 46).err(),
        Some(GraphError::WrongOwner)
    );

    let mut graph = batch.contract_graph(&owner, 46).unwrap();
    let root = graph.add_extrema().unwrap();
    assert_eq!(graph.total_fuel(), 46);

    // Adding a second unshared Extrema scan exceeds the 46-fuel grant (92 > 46).
    assert_eq!(
        graph.add_extrema(),
        Err(GraphError::FuelExceeded {
            needed: 92,
            limit: 46,
        })
    );

    // Derive 10 distinct child contracts sharing the single Extrema ancestor:
    // 9 owner views + 1 yard review flag.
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
    let o_diff = graph.bind_owner(n_diff).unwrap();
    let o_within10 = graph.bind_owner(n_within10).unwrap();
    let o_flag20 = graph.bind_owner(n_flag20).unwrap();
    let o_flag100 = graph.bind_owner(n_flag100).unwrap();
    let o_bucket5 = graph.bind_owner(n_bucket5).unwrap();
    let o_band = graph.bind_owner(n_band).unwrap();
    let o_pair = graph.bind_owner(n_pair).unwrap();

    // Board checks: wrong board, wrong threshold, inverted predicate all fail closed.
    assert_eq!(
        graph.bind_board(n_flag10, &other_board.id()),
        Err(GraphError::WrongBoard)
    );
    assert_eq!(
        graph.bind_board(n_flag100, &yard.id()),
        Err(GraphError::DisclosureExceeded {
            combined: InfoClass::DiffAtom(DiffAtom::Threshold(100)),
            allowed: InfoClass::DiffAtom(DiffAtom::Threshold(10)),
        })
    );
    assert_eq!(
        graph.bind_board(n_within10, &yard.id()),
        Err(GraphError::InvalidProjection)
    );

    // Bind the single authorized 10 kg flag to the yard.
    let review_slot = graph.bind_board(n_flag10, &yard.id()).unwrap();
    // A second board binding fails statically on the linear quota!
    assert_eq!(
        graph.bind_board(n_flag10, &yard.id()),
        Err(GraphError::QuotaExceeded { used: 2, limit: 1 })
    );

    // Total graph fuel is STILL 46 for all 10 children (vs. 460 unshared).
    assert_eq!(graph.total_fuel(), 46);
    assert_eq!(graph.output_count(), 10);

    // Oblivious refusal leaves fuel untouched.
    let mut short = Fuel::new(45);
    assert!(graph.execute(&mut short).is_err());
    assert_eq!(short.remaining(), 45);

    // Execute the entire 10-child graph in one zero-alloc arena pass.
    let mut arena = Arena::try_new(16).unwrap();
    let mut fuel = Fuel::new(46);
    let run = graph.execute_in(&mut arena, &mut fuel).unwrap();
    assert_eq!(fuel.remaining(), 0);

    for (out, expected) in [
        (o_min, Value::Weight(48)),
        (o_max, Value::Weight(63)),
        (o_diff, Value::Difference(15)),
        (o_within10, Value::Flag(false)),
        (o_flag20, Value::Flag(false)),
        (o_flag100, Value::Flag(false)),
        (o_bucket5, Value::Bucket(3)),
        (o_band, Value::Flag(true)),
        (o_pair, Value::Pair(48, 15)),
    ] {
        let sealed = run.owner_output(out).unwrap();
        assert_eq!(owner.read_selection(&sealed), Some(expected));
        assert_eq!(stranger.read_selection(&sealed), None);
    }

    let review = run.review(review_slot).unwrap();
    assert_eq!(owner.read_review(&review), Some(true));
    yard.permit().post_review(&review).unwrap();
    assert_eq!(yard.posted(), Some(true));

    // Shared batch release bit prevents a second release even on a fresh graph run.
    let second_run = graph.execute_in(&mut arena, &mut Fuel::new(46)).unwrap();
    let second_review = second_run.review(review_slot).unwrap();
    assert_eq!(
        yard.permit().post_review(&second_review),
        Err(Denied::AlreadyReleased)
    );
}

#[test]
fn per_domain_disclosure_join_prevents_split_sink_and_binary_search_collusion() {
    let yard = DomainId::fresh();
    let regulator = DomainId::fresh();

    // Yard may learn at most SpreadFlag(10) (quota 2).
    // Regulator may learn at most MinWeight (quota 2).
    let grant = GraphGrant {
        max_fuel: 46,
        max_mode: CostMode::Oblivious,
        domains: vec![
            DomainGrant {
                domain: yard.clone(),
                max_disclosure: InfoClass::of(Observation::SpreadFlag(10)),
                max_quota: 2,
            },
            DomainGrant {
                domain: regulator.clone(),
                max_disclosure: InfoClass::MinWeight,
                max_quota: 2,
            },
        ],
    };
    let mut graph = ContractGraph::<16>::new(grant).unwrap();
    let root = graph.add_extrema().unwrap();
    let flag10 = graph.project(root, Projection::Threshold(10)).unwrap();
    let within10 = graph.project(flag10, Projection::Not).unwrap();
    let min_w = graph.project(root, Projection::Min).unwrap();
    let max_w = graph.project(root, Projection::Max).unwrap();
    let diff = graph.project(root, Projection::Diff).unwrap();

    // Flag(10) and WithinRange(10) are bijective complements: same InfoClass.
    graph.bind_output(flag10, &yard, 1).unwrap();
    graph.bind_output(within10, &yard, 1).unwrap();
    assert_eq!(
        graph.domain_disclosed(&yard),
        Some(InfoClass::DiffAtom(DiffAtom::Threshold(10)))
    );
    assert_eq!(graph.domain_used_quota(&yard), Some(2));

    // Attempting a 3rd output exceeds the domain's linear quota.
    assert_eq!(
        graph.bind_output(flag10, &yard, 1),
        Err(GraphError::QuotaExceeded { used: 3, limit: 2 })
    );

    // Binary-search attack: Flag(10) ⊔ Flag(20) = Difference ⋢ Flag(10)!
    let mut search_attack = ContractGraph::<16>::new(GraphGrant {
        max_fuel: 46,
        max_mode: CostMode::Oblivious,
        domains: vec![DomainGrant {
            domain: yard.clone(),
            max_disclosure: InfoClass::of(Observation::SpreadFlag(10)),
            max_quota: 5,
        }],
    })
    .unwrap();
    let r = search_attack.add_extrema().unwrap();
    let f10 = search_attack.project(r, Projection::Threshold(10)).unwrap();
    let f20 = search_attack.project(r, Projection::Threshold(20)).unwrap();
    search_attack.bind_output(f10, &yard, 1).unwrap();
    assert_eq!(
        search_attack.bind_output(f20, &yard, 1),
        Err(GraphError::DisclosureExceeded {
            combined: InfoClass::Difference,
            allowed: InfoClass::DiffAtom(DiffAtom::Threshold(10)),
        })
    );

    // Cross-sink collusion in Regulator domain: MinWeight ⊔ Diff = Extrema ⋢ MinWeight!
    graph.bind_output(min_w, &regulator, 1).unwrap();
    assert_eq!(
        graph.bind_output(diff, &regulator, 1),
        Err(GraphError::DisclosureExceeded {
            combined: InfoClass::Extrema,
            allowed: InfoClass::MinWeight,
        })
    );
    assert_eq!(
        graph.bind_output(max_w, &regulator, 1),
        Err(GraphError::DisclosureExceeded {
            combined: InfoClass::Extrema,
            allowed: InfoClass::MinWeight,
        })
    );
    // State remains intact after rejected attacks.
    assert_eq!(
        graph.domain_disclosed(&regulator),
        Some(InfoClass::MinWeight)
    );
    assert_eq!(graph.domain_used_quota(&regulator), Some(1));
}

#[test]
fn graph_compares_single_fusion_against_shared_extrema_and_blocks_adaptive_nodes() {
    let steps = fixed_spread_16();
    let claims = propose::<16>(&steps).unwrap();
    let mut vfuel = VerifyFuel::new(200);
    let fused10 = verify_spread::<16, 10, Oblivious>(&steps, &claims, &mut vfuel).unwrap();
    let fused100 = verify_spread::<16, 100, Oblivious>(&steps, &claims, &mut vfuel).unwrap();

    let mut early = vec![Probe(0, 1)];
    early.extend_from_slice(&steps);
    let early_claims = propose::<16>(&early).unwrap();
    let adaptive = verify_spread::<16, 10, Adaptive>(&early, &early_claims, &mut vfuel).unwrap();

    let mut yard = Noticeboard::default();
    let (batch, owner) = WeighIn::try_owned(&[50u16; 16], yard.disclosure()).unwrap();

    // Private graph refuses any Adaptive compute node anywhere in the DAG.
    let mut private_graph = batch.contract_graph(&owner, 46).unwrap();
    assert_eq!(
        private_graph.add_spread(adaptive),
        Err(GraphError::CostMode)
    );

    // One fused spread costs 38 fuel (beats 46-fuel Extrema scan!).
    let node10 = private_graph.add_spread(fused10).unwrap();
    assert_eq!(private_graph.total_fuel(), 38);

    // Adding a second fused spread (38 + 38 = 76 > 46) exceeds the grant,
    // demonstrating why a multi-child graph prefers sharing one Extrema node (46).
    assert_eq!(
        private_graph.add_spread(fused100),
        Err(GraphError::FuelExceeded {
            needed: 76,
            limit: 46,
        })
    );

    let slot = private_graph.bind_board(node10, &yard.id()).unwrap();
    let mut fuel = Fuel::new(38);
    let run = private_graph.execute(&mut fuel).unwrap();
    assert_eq!(fuel.remaining(), 0);
    yard.permit()
        .post_review(&run.review(slot).unwrap())
        .unwrap();
    assert_eq!(yard.posted(), Some(false));

    // A Disclosure::Private batch rejects any board binding.
    let (sealed, key) = WeighIn::try_owned(&[50u16; 16], Disclosure::Private).unwrap();
    let mut sealed_graph = sealed.contract_graph(&key, 46).unwrap();
    let root = sealed_graph.add_extrema().unwrap();
    let flag = sealed_graph
        .project(root, Projection::Threshold(10))
        .unwrap();
    assert_eq!(
        sealed_graph.bind_board(flag, &yard.id()),
        Err(GraphError::WrongBoard)
    );
}
