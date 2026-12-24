use pasco::contract::{CostMode, Projection, Projection::*, Value};
use pasco::evolution::{
    Action, COMPACT_RECORD_BYTES, Cost, CostImprovement, Declined, GraphPolicy, GraphService,
    Refusal, Rejected, Rejected::Proof,
};
use pasco::graph::wire::{GraphNode, GraphPlan};
use pasco::graph::{ContractGraph, DomainGrant, DomainId, GraphError, GraphGrant, InfoClass};
use pasco::proof::spread::{Step::*, propose};
use pasco::proof::{ProofError::*, VerifyFuel, wire::encode_spread};
use pasco::{Arena, Fuel};

fn empty<const N: usize>(owner: &DomainId) -> ContractGraph<N> {
    ContractGraph::new(GraphGrant {
        max_fuel: 46,
        max_mode: CostMode::Adaptive,
        domains: vec![DomainGrant {
            domain: owner.clone(),
            max_disclosure: InfoClass::Extrema,
            max_quota: 1,
        }],
    })
    .unwrap()
}

const BAND: Projection = And {
    at_least: 10,
    below: 20,
};

fn example(owner: &DomainId, quota: usize) -> ContractGraph<16> {
    let mut g = empty(owner);
    let root = g.add_extrema().unwrap();
    let gap = g.project(root, Diff).unwrap();
    let min = g.project(root, Min).unwrap();
    let max = g.project(root, Max).unwrap();
    let band = g.project(gap, BAND).unwrap();
    let flag = g.project(gap, Threshold(10)).unwrap();
    for node in [min, max, gap, band] {
        g.bind_output(node, owner, 0).unwrap();
    }
    g.bind_output(flag, owner, quota).unwrap();
    g
}

fn deploy(policy: GraphPolicy) -> GraphService<16> {
    GraphService::deploy(example(&DomainId::fresh(), 1), policy).unwrap()
}

fn bypass(service: &GraphService<16>, nodes: &[usize]) -> GraphPlan {
    let mut plan = service.plan().unwrap();
    for &i in nodes {
        match &mut plan.nodes[i] {
            GraphNode::Project { parent, .. } => *parent = 0,
            _ => panic!("expected projection at node {i}"),
        }
    }
    plan
}

// Only the host can see the reason. Proposals may spend verification fuel
// and append diagnostics even when they leave the deployment unchanged.
fn rejected<'a, const N: usize>(
    s: &'a mut GraphService<N>,
    frame: &[u8],
    fuel: &mut VerifyFuel,
) -> &'a Rejected {
    let state = |s: &GraphService<N>| {
        (
            s.head(),
            s.epoch(),
            s.cost(),
            s.plan().unwrap(),
            s.ledger_bytes(),
        )
    };
    let before = state(s);
    assert_eq!(s.auto_upgrade(fuel).try_upgrade(frame), Err(Declined));
    assert_eq!(state(s), before);
    assert!(s.verify_chain());
    &s.refusals().back().unwrap().reason
}

#[test]
fn only_the_joint_bypass_improves_depth_and_costs_exactly_91_to_check() {
    let mut s = deploy(GraphPolicy::default());
    let before = s.cost();
    assert_eq!((before.work, before.depth), (46, 17));
    for i in [4, 5] {
        let frame = bypass(&s, &[i]).encode::<16>(s.head()).unwrap();
        assert_eq!(
            rejected(&mut s, &frame, &mut VerifyFuel::new(91)),
            &Rejected::Step(Refusal::Cost {
                before,
                after: before
            })
        );
    }

    let plan = bypass(&s, &[4, 5]);
    let frame = plan.encode::<16>(s.head()).unwrap();
    assert_eq!(frame.len(), 79);
    let mut short = VerifyFuel::new(90);
    assert_eq!(rejected(&mut s, &frame, &mut short), &Proof(Exhausted));
    assert_eq!(short.remaining(), 10);
    let mut fuel = VerifyFuel::new(91);
    s.auto_upgrade(&mut fuel).try_upgrade(&frame).unwrap();
    assert_eq!(fuel.remaining(), 0);
    assert_eq!(
        s.cost(),
        Cost {
            depth: 16,
            ..before
        }
    );
    assert_eq!(s.plan().unwrap(), plan);
    assert_eq!(s.revision(), 2);
    let mut stale = VerifyFuel::new(53);
    assert_eq!(rejected(&mut s, &frame, &mut stale), &Proof(StaleRevision));
    assert_eq!(stale.remaining(), 0);
}

#[test]
fn output_count_order_threshold_and_polarity_are_frozen() {
    let mut s = deploy(GraphPolicy::default());
    let plan = bypass(&s, &[4, 5]);
    let mut dropped = plan.clone();
    dropped.outputs.pop();
    let frame = dropped.encode::<16>(s.head()).unwrap();
    let mut fuel = VerifyFuel::new(500);
    assert_eq!(rejected(&mut s, &frame, &mut fuel), &Proof(WrongContract));

    let mut swapped = plan.clone();
    swapped.outputs.swap(0, 1);
    let mut changed = plan.clone();
    changed.nodes[5] = GraphNode::Project {
        parent: 0,
        projection: Threshold(11),
    };
    let mut inverted = plan;
    inverted.nodes.push(GraphNode::Project {
        parent: 5,
        projection: Not,
    });
    inverted.outputs[4] = 6;
    for (candidate, expected_slot) in [(swapped, 0), (changed, 4), (inverted, 4)] {
        let frame = candidate.encode::<16>(s.head()).unwrap();
        assert!(matches!(rejected(&mut s, &frame, &mut fuel),
            Rejected::Graph(GraphError::OutputMismatch { slot, .. }) if *slot == expected_slot));
    }
}

#[test]
fn an_adaptive_grant_does_not_relax_the_live_oblivious_mode() {
    let owner = DomainId::fresh();
    let mut g = empty::<4>(&owner);
    let scan = g.add_extrema().unwrap();
    let flag = g.project(scan, Threshold(10)).unwrap();
    g.bind_output(flag, &owner, 1).unwrap();
    let mut s = GraphService::deploy(
        g,
        GraphPolicy {
            objective: CostImprovement::Work,
            ..Default::default()
        },
    )
    .unwrap();
    let steps = [
        Probe(0, 3),
        Compare(0, 1),
        Compare(2, 3),
        Compare(0, 2),
        Compare(1, 3),
    ];
    let frame = encode_spread::<4, 10>(&steps, &propose::<4>(&steps).unwrap()).unwrap();
    let plan = GraphPlan {
        nodes: vec![GraphNode::Flag { frame }],
        outputs: vec![0],
    };
    let bytes = plan.encode::<4>(s.head()).unwrap();
    assert_eq!(
        rejected(&mut s, &bytes, &mut VerifyFuel::new(500)),
        &Proof(VariableWork)
    );
}

#[test]
fn policy_caps_and_output_bindings_are_part_of_the_head() {
    let policy = GraphPolicy::default();
    let original = deploy(policy);
    assert_eq!(original.head(), deploy(policy).head());
    let other = GraphService::deploy(example(&DomainId::fresh(), 0), policy).unwrap();
    assert_eq!(original.plan(), other.plan());
    assert_ne!(original.head(), other.head());

    let mut capped = deploy(GraphPolicy {
        max_verify: 90,
        ..policy
    });
    let plan = bypass(&capped, &[4, 5]);
    let mut fuel = VerifyFuel::new(500);
    let foreign = plan.encode::<16>(original.head()).unwrap();
    assert_eq!(
        rejected(&mut capped, &foreign, &mut fuel),
        &Proof(StaleRevision)
    );
    let frame = plan.encode::<16>(capped.head()).unwrap();
    assert_eq!(rejected(&mut capped, &frame, &mut fuel), &Proof(Exhausted));
    assert_eq!(fuel.remaining(), 500 - 53 - 80);

    let mut tight = policy;
    tight.limits.max_proof_bytes = frame.len() - 1;
    let mut small = deploy(tight);
    let frame = plan.encode::<16>(small.head()).unwrap();
    assert_eq!(
        rejected(&mut small, &frame, &mut VerifyFuel::new(1)),
        &Proof(TooLarge)
    );
}

#[test]
fn upgrade_reserves_the_last_rollback_record_and_preserves_slot_handles() {
    let room = 3 * COMPACT_RECORD_BYTES;
    let mut policy = GraphPolicy::default();
    policy.limits.max_ledger_bytes = room - 1;
    let mut short = deploy(policy);
    let plan = bypass(&short, &[4, 5]);
    let frame = plan.encode::<16>(short.head()).unwrap();
    assert_eq!(
        rejected(&mut short, &frame, &mut VerifyFuel::new(91)),
        &Rejected::LedgerFull
    );

    policy.limits.max_ledger_bytes = room;
    let mut s = deploy(policy);
    let slots = [0, 1, 2, 3, 4].map(|i| s.slot(i).unwrap());
    let mut arena = Arena::try_new(16).unwrap();
    let mut check_all_gaps = |s: &GraphService<16>| {
        use Value::{Difference, Flag, Weight};
        let mut short = Fuel::new(45);
        assert!(s.run_in(&[0; 16], &mut arena, &mut short).is_err());
        assert_eq!(short.remaining(), 45);
        for gap in 0..=u16::MAX {
            let hi = u16::MAX;
            let lo = hi - gap;
            let mut batch = [hi; 16];
            batch[0] = lo;
            let mut fuel = Fuel::new(46);
            let values = s.run_in(&batch, &mut arena, &mut fuel).unwrap();
            let expected = [
                Weight(lo),
                Weight(hi),
                Difference(gap),
                Flag((10..20).contains(&gap)),
                Flag(gap >= 10),
            ];
            assert_eq!(
                slots.each_ref().map(|slot| values.get(slot)),
                expected.map(Some)
            );
            assert_eq!(fuel.remaining(), 0);
        }
    };
    let anchor = s.plan().unwrap();
    let frame = plan.encode::<16>(s.head()).unwrap();
    s.auto_upgrade(&mut VerifyFuel::new(91))
        .try_upgrade(&frame)
        .unwrap();
    check_all_gaps(&s);
    s.rollback_handle().rollback().unwrap();
    check_all_gaps(&s);
    assert_eq!(s.plan().unwrap(), anchor);
    assert_eq!(s.ledger_bytes(), room);
    assert_eq!((s.epoch(), s.revision()), (0, 3));
    assert_eq!(s.history()[2].action, Action::Rollback);
    assert!(s.verify_chain());
}

#[test]
fn migration_changes_slot_scope_only_on_commit_and_requires_the_same_grant() {
    let id = DomainId::fresh();
    let mut s = GraphService::deploy(example(&id, 1), GraphPolicy::default()).unwrap();
    let old = s.slot(0).unwrap();
    let head = s.head();
    let next = |owner: &DomainId| {
        let mut g = empty(owner);
        let root = g.add_extrema().unwrap();
        g.bind_output(root, owner, 0).unwrap();
        g
    };
    assert_eq!(
        s.authorize_migration(next(&DomainId::fresh())).err(),
        Some(Rejected::Graph(GraphError::GrantChanged))
    );
    drop(s.authorize_migration(next(&id)).unwrap());
    assert_eq!(s.head(), head);
    let prior = s.run(&[42; 16], &mut Fuel::new(46)).unwrap();
    assert_eq!(prior.get(&old), Some(Value::Weight(42)));
    assert_eq!(
        prior.get(&deploy(GraphPolicy::default()).slot(0).unwrap()),
        None
    );

    s.authorize_migration(next(&id)).unwrap().commit();
    assert_eq!((s.epoch(), s.revision()), (1, 2));
    let values = s.run(&[42; 16], &mut Fuel::new(46)).unwrap();
    assert_eq!(values.get(&old), None);
    assert_eq!(
        values.get(&s.slot(0).unwrap()),
        Some(Value::Extrema(42, 42))
    );
    assert_eq!(s.history()[1].anchor, 2);
    assert_eq!(s.rollback_handle().rollback(), Err(Rejected::NoReplacement));
    assert!(s.verify_chain());
}

#[test]
fn the_endpoint_rewrite_costs_exactly_307_and_preserves_all_five_outputs() {
    use pasco::graph::proposer::{Strategy, propose};
    let mut service = deploy(GraphPolicy::default());
    let slots = [0, 1, 2, 3, 4].map(|i| service.slot(i).unwrap());
    let mut remaining = VerifyFuel::new(91);
    let initial = bypass(&service, &[4, 5])
        .encode::<16>(service.head())
        .unwrap();
    service
        .auto_upgrade(&mut remaining)
        .try_upgrade(&initial)
        .unwrap();
    let candidate = propose::<16>(&service.plan().unwrap(), Strategy::Endpoints)
        .unwrap()
        .unwrap();
    let frame = candidate.encode::<16>(service.head()).unwrap();
    assert_eq!(frame.len(), 257);
    let mut short = VerifyFuel::new(306);
    assert_eq!(
        rejected(&mut service, &frame, &mut short),
        &Proof(Exhausted)
    );
    assert_eq!(short.remaining(), 37);
    let mut exact = VerifyFuel::new(307);
    service
        .auto_upgrade(&mut exact)
        .try_upgrade(&frame)
        .unwrap();
    assert_eq!(exact.remaining(), 0);
    assert_eq!(service.cost(), Cost { work: 38, depth: 5 });
    assert_eq!(service.plan().unwrap(), candidate);
    let mut arena = Arena::try_new(16).unwrap();
    for gap in 0..=u16::MAX {
        let mut input = [u16::MAX - gap; 16];
        input[7] = u16::MAX;
        let values = service
            .run_in(&input, &mut arena, &mut Fuel::new(38))
            .unwrap();
        let expected = [
            Value::Weight(u16::MAX - gap),
            Value::Weight(u16::MAX),
            Value::Difference(gap),
            Value::Flag((10..20).contains(&gap)),
            Value::Flag(gap >= 10),
        ];
        assert_eq!(
            slots.each_ref().map(|slot| values.get(slot)),
            expected.map(Some)
        );
    }
    service.rollback_handle().rollback().unwrap();
    assert_eq!(
        service.cost(),
        Cost {
            work: 46,
            depth: 17
        }
    );
    assert!(service.verify_chain());
}
