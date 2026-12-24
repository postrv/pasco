//! Exercise each public strategy across the actual proposal boundary.
use pasco::contract::{CostMode, Projection, Value};
use pasco::evolution::{
    Cost, CostImprovement, Declined, GraphPolicy, GraphService, Refusal, Rejected,
};
use pasco::graph::proposer::{Strategy, propose, tournament};
use pasco::graph::wire::{GraphNode, GraphPlan};
use pasco::graph::{ContractGraph, DomainGrant, DomainId, GraphGrant, InfoClass};
use pasco::proof::spread::{Endpoints, propose as claims, verify};
use pasco::proof::{ProofError, VerifyFuel};
use pasco::spread::Oblivious;
use pasco::{Arena, Fuel};

fn graph(limit: usize) -> (ContractGraph<16>, DomainId) {
    let owner = DomainId::fresh();
    let grant = GraphGrant {
        max_fuel: limit,
        max_mode: CostMode::Oblivious,
        domains: vec![DomainGrant {
            domain: owner.clone(),
            max_disclosure: InfoClass::Extrema,
            max_quota: 0,
        }],
    };
    (ContractGraph::new(grant).unwrap(), owner)
}

fn submit(service: &mut GraphService<16>, strategy: Strategy) -> Result<(), Declined> {
    let plan = service.plan().unwrap();
    let candidate = propose::<16>(&plan, strategy).unwrap().unwrap();
    let frame = candidate.encode::<16>(service.head()).unwrap();
    let result = service
        .auto_upgrade(&mut VerifyFuel::new(2000))
        .try_upgrade(&frame);
    if result.is_ok() {
        assert_eq!(service.plan().unwrap(), candidate);
    } else {
        assert_eq!(service.plan().unwrap(), plan);
    }
    assert!(service.verify_chain());
    result
}

#[test]
fn tournament_preserves_both_extrema_for_every_binary_input() {
    let program = tournament::<16>().unwrap();
    assert_eq!(program.len(), 22);
    let mut vf = VerifyFuel::new(38);
    let network =
        Endpoints::<16>::verify(&program, &claims::<16>(&program).unwrap(), &mut vf).unwrap();
    assert_eq!(vf.remaining(), 0);
    assert_eq!((network.max_fuel(), network.depth()), (38, 4));
    let mut arena = Arena::try_new(16).unwrap();
    for bits in 0..=u16::MAX {
        let input = std::array::from_fn(|i| (bits >> i) & 1);
        let actual = network
            .run_in(&input, &mut arena, &mut Fuel::new(38))
            .unwrap();
        let expected = (*input.iter().min().unwrap(), *input.iter().max().unwrap());
        assert_eq!(actual, expected, "input mask {bits}");
    }
}

#[test]
fn short_last_blocks_remain_covered_at_non_power_of_two_widths() {
    fn check<const N: usize>() {
        let program = tournament::<N>().unwrap();
        let claims = claims::<N>(&program).unwrap();
        let net =
            Endpoints::<N>::verify(&program, &claims, &mut VerifyFuel::new(N + program.len()))
                .unwrap();
        let input = std::array::from_fn(|i| (N - i) as u16);
        assert_eq!(
            net.run(&input, &mut Fuel::new(net.max_fuel())).unwrap(),
            (1, N as u16)
        );
    }
    check::<1>();
    check::<2>();
    check::<3>();
    check::<5>();
    check::<15>();
    check::<17>();
    check::<65>();
    check::<4095>();
    check::<4096>();
    assert_eq!(tournament::<0>(), Err(ProofError::InvalidWidth));
    assert_eq!(tournament::<4097>(), Err(ProofError::InvalidWidth));
}

#[test]
fn pruning_then_sharing_retains_order_across_ten_clients() {
    let (mut g, owner) = graph(506);
    g.add_extrema().unwrap(); // A dead compute node before the live subgraph.
    for k in 1..=10 {
        let root = g.add_extrema().unwrap();
        let flag = g.project(root, Projection::Threshold(k)).unwrap();
        g.bind_output(flag, &owner, 0).unwrap();
    }
    let mut s = GraphService::deploy(g, GraphPolicy::default()).unwrap();
    let slots: Vec<_> = (0..10).map(|i| s.slot(i).unwrap()).collect();
    assert_eq!(s.cost().work, 506);
    submit(&mut s, Strategy::Prune).unwrap();
    assert_eq!(s.cost().work, 460);
    submit(&mut s, Strategy::Share).unwrap();
    assert_eq!(
        s.cost(),
        Cost {
            work: 46,
            depth: 16
        }
    );
    assert!(
        propose::<16>(&s.plan().unwrap(), Strategy::Fuse)
            .unwrap()
            .is_none()
    );
    let mut input = [50; 16];
    input[14] = 55;
    let values = s.run(&input, &mut Fuel::new(46)).unwrap();
    for (i, slot) in slots.iter().enumerate() {
        assert_eq!(values.get(slot), Some(Value::Flag(i < 5)));
    }
}

#[test]
fn fuse_only_the_isolated_flag_and_recheck_the_nested_certificate() {
    let (mut g, owner) = graph(46);
    let root = g.add_extrema().unwrap();
    let flag = g.project(root, Projection::Threshold(57)).unwrap();
    g.bind_output(flag, &owner, 0).unwrap();
    let mut s = GraphService::deploy(g, GraphPolicy::default()).unwrap();
    let slot = s.slot(0).unwrap();
    submit(&mut s, Strategy::Fuse).unwrap();
    assert_eq!(s.cost(), Cost { work: 38, depth: 5 });
    for gap in [0, 56, 57, 65535] {
        let mut input = [0; 16];
        input[13] = gap;
        let values = s.run(&input, &mut Fuel::new(38)).unwrap();
        assert_eq!(values.get(&slot), Some(Value::Flag(gap >= 57)));
    }
}

#[test]
fn two_direct_flags_can_save_work_by_sharing_but_increase_depth() {
    for objective in [CostImprovement::Work, CostImprovement::Pareto] {
        let (mut g, owner) = graph(76);
        let p = tournament::<16>().unwrap();
        let c = claims::<16>(&p).unwrap();
        let mut vf = VerifyFuel::new(76);
        let a = g
            .add_spread(verify::<16, 10, Oblivious>(&p, &c, &mut vf).unwrap())
            .unwrap();
        let b = g
            .add_spread(verify::<16, 20, Oblivious>(&p, &c, &mut vf).unwrap())
            .unwrap();
        g.bind_output(a, &owner, 0).unwrap();
        g.bind_output(b, &owner, 0).unwrap();
        let mut s = GraphService::deploy(
            g,
            GraphPolicy {
                objective,
                ..GraphPolicy::default()
            },
        )
        .unwrap();
        let before = Cost { work: 76, depth: 5 };
        let after = Cost {
            work: 46,
            depth: 16,
        };
        assert_eq!(s.cost(), before);
        let result = submit(&mut s, Strategy::Share);
        if objective == CostImprovement::Work {
            result.unwrap();
            assert_eq!(s.cost(), after);
        } else {
            assert_eq!(result, Err(Declined));
            assert_eq!(
                s.refusals().back().unwrap().reason,
                Rejected::Step(Refusal::Cost { before, after })
            );
        }
    }
}

#[test]
fn forged_or_incomplete_network_cannot_replace_the_scan() {
    let (mut g, owner) = graph(46);
    let root = g.add_extrema().unwrap();
    g.bind_output(root, &owner, 0).unwrap();
    let mut s = GraphService::deploy(g, GraphPolicy::default()).unwrap();
    let head = s.head();
    let mut vf = VerifyFuel::new(1000);
    for reason in [ProofError::BadCertificate, ProofError::MissingExtrema] {
        let mut program = tournament::<16>().unwrap();
        if reason == ProofError::MissingExtrema {
            program.pop();
        }
        let mut claims = claims::<16>(&program).unwrap();
        if reason == ProofError::BadCertificate {
            claims[0].min += 1;
        }
        let candidate = GraphPlan {
            nodes: vec![GraphNode::Endpoints { program, claims }],
            outputs: vec![0],
        };
        let frame = candidate.encode::<16>(head).unwrap();
        assert_eq!(s.auto_upgrade(&mut vf).try_upgrade(&frame), Err(Declined));
        assert_eq!(s.refusals().back().unwrap().reason, Rejected::Proof(reason));
        assert_eq!(s.head(), head);
    }
    submit(&mut s, Strategy::Endpoints).unwrap();
    assert_eq!(s.cost(), Cost { work: 38, depth: 4 });
}
