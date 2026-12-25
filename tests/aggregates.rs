//! Compare the fixed schedules with reference sorting and wide arithmetic.
use pasco::contract::{CostMode, Observation, Projection, Value};
use pasco::evolution::{Cost, Declined, GraphPolicy, GraphService, Rejected};
use pasco::graph::proposer::{Strategy, propose};
use pasco::graph::wire::{GraphNode, decode_snapshot};
use pasco::graph::{
    ContractGraph, DomainGrant, DomainId, GraphError, GraphGrant, InfoClass, root_cost,
};
use pasco::proof::{ProofError, VerifyFuel};
use pasco::{Arena, Fuel};

fn graph<const N: usize>(ceiling: InfoClass, fuel: usize) -> (ContractGraph<N>, DomainId) {
    let domain = DomainId::fresh();
    let grant = GraphGrant {
        max_mode: CostMode::Oblivious,
        max_fuel: fuel,
        domains: vec![DomainGrant {
            domain: domain.clone(),
            max_disclosure: ceiling,
            max_quota: 0,
        }],
    };
    (ContractGraph::new(grant).unwrap(), domain)
}

#[test]
fn every_rank_and_aggregate_agrees_on_ties_and_u16_boundaries() {
    let (mut g, owner) = graph::<4>(InfoClass::Sorted, 328);
    let slots: [_; 4] = std::array::from_fn(|k| {
        let rank = g.add_order_statistic(k as u16).unwrap();
        g.bind_output(rank, &owner, 0).unwrap()
    });
    let count = g.add_count_at_least(10).unwrap();
    let count = g.project(count, Projection::Identity).unwrap();
    let count = g.bind_output(count, &owner, 0).unwrap();
    let sum = g.add_sum_clamped().unwrap();
    let sum = g.bind_output(sum, &owner, 0).unwrap();
    assert_eq!(
        g.cost(),
        Cost {
            work: 328,
            depth: 80
        }
    );
    assert_eq!(g.cost_mode(), CostMode::Oblivious);
    let mut short = Fuel::new(327);
    assert!(g.run(&[0; 4], &mut short).is_err());
    assert_eq!(short.remaining(), 327);

    let alphabet = [0, 9, 10, 32767, 32768, u16::MAX];
    for mut index in 0..alphabet.len().pow(4) {
        let input = std::array::from_fn(|_| {
            let value = alphabet[index % alphabet.len()];
            index /= alphabet.len();
            value
        });
        let mut fuel = Fuel::new(328);
        let values = g.run(&input, &mut fuel).unwrap();
        assert_eq!(fuel.remaining(), 0);
        let mut sorted = input;
        sorted.sort_unstable();
        for (slot, weight) in slots.into_iter().zip(sorted) {
            assert_eq!(values.get(slot), Some(Value::Weight(weight)));
        }
        let total: u32 = input.into_iter().map(u32::from).sum();
        let high = input.into_iter().filter(|&n| n >= 10).count();
        assert_eq!(values.get(sum), Some(Value::Sum(total.min(65535) as u16)));
        assert_eq!(values.get(count), Some(Value::Count(high as u16)));
    }
}

#[test]
fn invalid_ranks_and_unfunded_nodes_leave_the_budget_unchanged() {
    let (mut g, owner) = graph::<4096>(InfoClass::Sorted, 65552 + 4096);
    assert_eq!(root_cost(4096, Observation::OrderStatistic(4096)), None);
    assert_eq!(g.add_order_statistic(4096), Err(GraphError::InvalidRank));
    assert_eq!(g.total_fuel(), 0);
    let last = g.add_order_statistic(4095).unwrap();
    let count = g.add_count_at_least(0).unwrap();
    let max_slot = g.bind_output(last, &owner, 0).unwrap();
    let all_slot = g.bind_output(count, &owner, 0).unwrap();
    assert!(matches!(
        g.add_sum_clamped(),
        Err(GraphError::FuelExceeded { .. })
    ));
    assert_eq!(g.node_count(), 2);
    let mut arena = Arena::try_new(4096).unwrap();
    let mut fuel = Fuel::new(65552 + 4096);
    let mut input = [0; 4096];
    input[4095] = u16::MAX;
    let result = g.run_in(&input, &mut arena, &mut fuel).unwrap();
    assert_eq!(result.get(max_slot), Some(Value::Weight(u16::MAX)));
    assert_eq!(result.get(all_slot), Some(Value::Count(4096)));
    assert_eq!(fuel.remaining(), 0);
}

#[test]
fn aggregate_grants_are_scoped_to_the_exact_parameter() {
    let ceiling = InfoClass::CountAtLeast(10);
    let (mut g, owner) = graph::<4>(ceiling, 102);
    let approved = g.add_count_at_least(10).unwrap();
    g.bind_output(approved, &owner, 0).unwrap();
    g.bind_output(approved, &owner, 0).unwrap();
    for other in [
        g.add_count_at_least(11).unwrap(),
        g.add_sum_clamped().unwrap(),
        g.add_order_statistic(1).unwrap(),
        g.add_extrema().unwrap(),
    ] {
        assert_eq!(
            g.bind_output(other, &owner, 0),
            Err(GraphError::DisclosureExceeded {
                combined: InfoClass::Sorted,
                allowed: ceiling
            })
        );
    }
    assert_eq!(g.domain_disclosed(&owner), Some(ceiling));
    assert_eq!(g.output_count(), 2);
    assert_eq!(
        g.project(approved, Projection::Diff),
        Err(GraphError::InvalidProjection)
    );
    assert!(!InfoClass::OrderStatistic(1).is_within(InfoClass::Extrema));
}

#[test]
fn shared_aggregate_proofs_preserve_the_parameters_and_slot_order() {
    let (mut g, owner) = graph::<4>(InfoClass::Sorted, 176);
    for _ in 0..2 {
        for node in [
            g.add_order_statistic(1).unwrap(),
            g.add_count_at_least(257).unwrap(),
            g.add_sum_clamped().unwrap(),
        ] {
            g.bind_output(node, &owner, 0).unwrap();
        }
    }
    let mut service = GraphService::deploy(g, GraphPolicy::default()).unwrap();
    let head = service.head();
    let plan = propose::<4>(&service.plan().unwrap(), Strategy::Share)
        .unwrap()
        .unwrap();
    assert_eq!(
        plan.nodes,
        [
            GraphNode::OrderStatistic(1),
            GraphNode::CountAtLeast(257),
            GraphNode::SumClamped
        ]
    );
    assert_eq!(plan.outputs, [0, 1, 2, 0, 1, 2]);
    let frame = plan.encode::<4>(head).unwrap();
    assert_eq!(decode_snapshot(&frame), Ok((4, head, plan.clone())));
    let mut bad = plan.clone();
    bad.nodes[0] = GraphNode::OrderStatistic(4);
    assert_eq!(bad.encode::<4>(head), Err(ProofError::InvalidFrame));
    let mut malformed = frame.clone();
    malformed[53] = 4; // overwrite the first rank in a PGR1 body
    assert_eq!(decode_snapshot(&malformed), Err(ProofError::InvalidFrame));
    let mut budget = VerifyFuel::new(500);
    bad.nodes[0] = GraphNode::OrderStatistic(2);
    let wrong = bad.encode::<4>(head).unwrap();
    assert_eq!(
        service.auto_upgrade(&mut budget).try_upgrade(&wrong),
        Err(Declined)
    );
    assert!(matches!(
        service.refusals().back().unwrap().reason,
        Rejected::Graph(GraphError::OutputMismatch { slot: 0, .. })
    ));
    assert_eq!(service.head(), head);
    service
        .auto_upgrade(&mut budget)
        .try_upgrade(&frame)
        .unwrap();
    assert_eq!(service.plan().unwrap(), plan);
    assert_eq!(
        service.cost(),
        Cost {
            work: 88,
            depth: 80
        }
    );
    let values = service
        .run(&[257, 256, 412, 9], &mut Fuel::new(88))
        .unwrap();
    for (i, result) in [Value::Weight(256), Value::Count(2), Value::Sum(934)]
        .into_iter()
        .enumerate()
    {
        for index in [i, i + 3] {
            assert_eq!(values.get(&service.slot(index).unwrap()), Some(result));
        }
    }
    assert!(service.verify_chain());
}
