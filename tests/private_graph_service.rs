use pasco::contract::Projection::{Max, Min, Not, Threshold};
use pasco::contract::Value;
use pasco::evolution::{Cost, Declined, GraphPolicy, Rejected};
use pasco::farm::{Denied, Noticeboard, WeighIn};
use pasco::graph::GraphError;
use pasco::graph::wire::{GraphNode, GraphPlan};
use pasco::proof::spread::{Step::Compare, propose};
use pasco::proof::wire::encode_dynamic;
use pasco::proof::{ProofError, VerifyFuel};
use pasco::{Arena, Fuel};

fn flag(k: u16) -> GraphPlan {
    let steps: Vec<_> = (0..16)
        .step_by(2)
        .map(|i| Compare(i, i + 1))
        .chain((2..16).step_by(2).map(|i| Compare(0, i)))
        .chain((1..15).step_by(2).map(|i| Compare(i, 15)))
        .collect();
    let frame = encode_dynamic::<16>(k, &steps, &propose::<16>(&steps).unwrap()).unwrap();
    GraphPlan {
        nodes: vec![GraphNode::Flag { frame }],
        outputs: vec![0],
    }
}

#[test]
fn only_the_approved_review_survives_fusion_rollback_and_migration() {
    let mut yard = Noticeboard::default();
    let mut wrong_board = Noticeboard::default();
    let (batch, owner) = WeighIn::try_owned(&[55; 16], yard.disclosure()).unwrap();
    let (other, stranger) = WeighIn::try_owned(&[55; 16], yard.disclosure()).unwrap();
    let mut graph = batch.contract_graph(&owner, 46).unwrap();
    let root = graph.add_extrema().unwrap();
    let review = graph.project(root, Threshold(10)).unwrap();
    graph.bind_board(review, &yard.id()).unwrap();
    let mut service = graph.deploy(GraphPolicy::default()).unwrap();
    let slot = service.slot(0).unwrap();
    let initial = service.execute(&mut Fuel::new(46)).unwrap();
    assert!(initial.owner_output(&slot).is_none());
    let sealed = initial.review(&slot).unwrap();
    assert_eq!(stranger.read_review(&sealed), None);
    assert_eq!(owner.read_review(&sealed), Some(false));
    assert_eq!(
        wrong_board.permit().post_review(&sealed),
        Err(Denied::WrongBoard)
    );
    yard.permit().post_review(&sealed).unwrap();

    let head = service.head();
    let mut vf = VerifyFuel::new(5000);
    let mut inverted = flag(10);
    inverted.nodes.push(GraphNode::Project {
        parent: 0,
        projection: Not,
    });
    inverted.outputs[0] = 1;
    for bad in [inverted, flag(20)] {
        let frame = bad.encode::<16>(head).unwrap();
        assert_eq!(
            service.auto_upgrade(&mut vf).try_upgrade(&frame),
            Err(Declined)
        );
        assert!(matches!(
            service.refusals().back().unwrap().reason,
            Rejected::Graph(GraphError::OutputMismatch { slot: 0, .. })
        ));
    }
    let good = flag(10).encode::<16>(head).unwrap();
    let mut bad = good.clone();
    let i = bad.len() - 2;
    bad[i] ^= 1;
    assert_eq!(
        service.auto_upgrade(&mut vf).try_upgrade(&bad),
        Err(Declined)
    );
    assert_eq!(
        service.refusals().back().unwrap().reason,
        Rejected::Proof(ProofError::BadCertificate)
    );
    assert_eq!(service.head(), head);
    service.auto_upgrade(&mut vf).try_upgrade(&good).unwrap();
    assert_eq!(service.cost(), Cost { work: 38, depth: 9 });
    assert_eq!(service.plan().unwrap(), flag(10));

    let mut arena = Arena::try_new(16).unwrap();
    for expected in [38, 46] {
        if expected == 46 {
            service.rollback_handle().rollback().unwrap();
        }
        let mut short = Fuel::new(expected - 1);
        assert!(service.execute_in(&mut arena, &mut short).is_err());
        assert_eq!(short.remaining(), expected - 1);
        let mut enough = Fuel::new(expected);
        let run = service.execute_in(&mut arena, &mut enough).unwrap();
        assert_eq!(enough.remaining(), 0);
        assert_eq!(
            yard.permit().post_review(&run.review(&slot).unwrap()),
            Err(Denied::AlreadyReleased)
        );
    }
    let before = service.head();
    let unrelated = other.contract_graph(&stranger, 46).unwrap();
    assert_eq!(
        service.authorize_migration(&owner, unrelated).err(),
        Some(Rejected::Graph(GraphError::WrongOwner))
    );
    assert!(service.migration_graph(&stranger).is_err());
    let next = service.migration_graph(&owner).unwrap();
    assert_eq!(
        service.authorize_migration(&stranger, next).err(),
        Some(Rejected::Graph(GraphError::WrongOwner))
    );
    let next = service.migration_graph(&owner).unwrap();
    drop(service.authorize_migration(&owner, next).unwrap());
    assert_eq!(service.head(), before);

    let mut next = service.migration_graph(&owner).unwrap();
    let root = next.add_extrema().unwrap();
    let min = next.project(root, Min).unwrap();
    let review = next.project(root, Threshold(10)).unwrap();
    next.bind_owner(min).unwrap();
    assert_eq!(
        next.bind_board(review, &wrong_board.id()),
        Err(GraphError::WrongBoard)
    );
    next.bind_board(review, &yard.id()).unwrap();
    service.authorize_migration(&owner, next).unwrap().commit();
    assert_eq!(service.epoch(), 1);
    assert!(service.verify_chain());
    let now = service.execute(&mut Fuel::new(46)).unwrap();
    assert!(now.owner_output(&slot).is_none());
    assert!(now.review(&slot).is_none());
    let min = service.slot(0).unwrap();
    assert_eq!(
        owner.read_selection(&now.owner_output(&min).unwrap()),
        Some(Value::Weight(55))
    );
    assert!(initial.review(&min).is_none());
    let fresh = now.review(&service.slot(1).unwrap()).unwrap();
    assert_eq!(
        yard.permit().post_review(&fresh),
        Err(Denied::AlreadyReleased)
    );
}

#[test]
fn attempt_limits_do_not_refill_the_balance_or_leak_another_services_slots() {
    let yard = Noticeboard::default();
    let (batch, key) = WeighIn::try_owned(&[0; 16], yard.disclosure()).unwrap();
    let deploy = || {
        let mut g = batch.contract_graph(&key, 46).unwrap();
        let root = g.add_extrema().unwrap();
        let max = g.project(root, Max).unwrap();
        g.bind_owner(max).unwrap();
        g.deploy(GraphPolicy {
            max_attempts: 1,
            ..GraphPolicy::default()
        })
        .unwrap()
    };
    let mut a = deploy();
    let b = deploy();
    let slot = b.slot(0).unwrap();
    assert!(
        a.execute(&mut Fuel::new(46))
            .unwrap()
            .owner_output(&slot)
            .is_none()
    );
    let mut vf = VerifyFuel::new(100);
    let mut h = a.auto_upgrade(&mut vf);
    for _ in 0..40 {
        assert_eq!(h.try_upgrade(&[]), Err(Declined));
    }
    assert_eq!(vf.remaining(), 99);
    assert_eq!(a.refusals().len(), 32);
    assert_eq!(
        a.refusals().back().unwrap().reason,
        Rejected::AttemptsExhausted
    );
    assert_eq!(a.head(), b.head());
}
