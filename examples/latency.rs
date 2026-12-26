//! Try `cargo run --example latency -- 6` and then change 6 to 5 or 7.
//! Only the cutoff is open to the proposer. All inputs here are synthetic.
//! The two graphs return private scalars to this Rust host. The final comparison
//! is outside Pasco today. See proofs/RankThreshold.lean for the model.
use pasco::Fuel;
use pasco::contract::{CostMode, Observation, Value};
use pasco::graph::{
    ContractGraph, DomainGrant, DomainId, GraphGrant, InfoClass, OutputId, root_cost,
};
use std::process::ExitCode;

// Breach means the 95th smallest whole-millisecond latency exceeds 200 ms.
const N: usize = 100;
const INDEX: u16 = 94;
const THRESHOLD: u16 = 201;
const REQUIRED: usize = N - INDEX as usize;

struct Query {
    graph: ContractGraph<N>,
    slot: OutputId,
}

impl Query {
    fn build(observation: Observation) -> Self {
        let host = DomainId::fresh();
        let mut graph = ContractGraph::new(GraphGrant {
            max_fuel: root_cost(N, observation).unwrap().work,
            max_mode: CostMode::Oblivious,
            domains: vec![DomainGrant {
                domain: host.clone(),
                max_disclosure: InfoClass::of(observation),
                max_quota: 0,
            }],
        })
        .unwrap();
        let node = match observation {
            Observation::OrderStatistic(i) => graph.add_order_statistic(i),
            Observation::CountAtLeast(t) => graph.add_count_at_least(t),
            _ => unreachable!("only the two latency queries are built"),
        }
        .unwrap();
        let slot = graph.bind_output(node, &host, 0).unwrap();
        Self { graph, slot }
    }

    fn read(&self, window: &[u16; N]) -> Value {
        let mut fuel = Fuel::new(self.graph.total_fuel());
        let result = self.graph.run(window, &mut fuel).unwrap();
        assert_eq!(fuel.remaining(), 0);
        result.get(self.slot).unwrap()
    }
}

fn boundary(hits: usize) -> [u16; N] {
    std::array::from_fn(|i| if i < hits { THRESHOLD } else { THRESHOLD - 1 })
}

fn decisions(rank: &Query, count: &Query, window: &[u16; N], cutoff: u16) -> (bool, bool) {
    let Value::Weight(ms) = rank.read(window) else {
        unreachable!()
    };
    let Value::Count(hits) = count.read(window) else {
        unreachable!()
    };
    (ms >= THRESHOLD, hits >= cutoff)
}

// The criterion and witness follow RankThreshold.check_iff. The threshold
// is fixed and positive. Sampling is never the basis for agreement.
fn counterexample(cutoff: u16) -> Option<usize> {
    let k = usize::from(cutoff);
    (k != REQUIRED).then_some(k.min(REQUIRED))
}

fn main() -> ExitCode {
    let mut args = std::env::args().skip(1);
    let cutoff = args.next().unwrap_or_else(|| REQUIRED.to_string());
    let Some(k) = cutoff.parse::<u16>().ok().filter(|_| args.next().is_none()) else {
        eprintln!("Usage: cargo run --example latency -- [COUNT_CUTOFF]");
        return ExitCode::from(2);
    };
    let rank = Query::build(Observation::OrderStatistic(INDEX));
    let count = Query::build(Observation::CountAtLeast(THRESHOLD));
    println!(
        "Compare nearest-rank p95 > 200 ms with at least {k} of {N} readings >= {THRESHOLD} ms."
    );
    if let Some(m) = counterexample(k) {
        let (a, b) = decisions(&rank, &count, &boundary(m), k);
        assert_ne!(a, b);
        println!("Different on {m} × 201 ms and {} × 200 ms.", N - m);
        println!("Original breach = {a}, proposed breach = {b}.");
        return ExitCode::FAILURE;
    }
    println!("Equivalent by the rank/count rule. {N} - {INDEX} = {k}.");
    println!(
        "Pasco root fuel   {} → {}",
        rank.graph.total_fuel(),
        count.graph.total_fuel()
    );
    for m in [REQUIRED - 1, REQUIRED] {
        let (a, b) = decisions(&rank, &count, &boundary(m), k);
        assert_eq!(a, b);
        println!("{m} slow readings   breach = {a}");
    }
    ExitCode::SUCCESS
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_hit_count_agrees_in_both_input_orders() {
        let rank = Query::build(Observation::OrderStatistic(INDEX));
        let count = Query::build(Observation::CountAtLeast(THRESHOLD));
        assert_eq!(
            (rank.graph.total_fuel(), count.graph.total_fuel()),
            (1616, 100)
        );
        assert_eq!(counterexample(6), None);
        for m in 0..=N {
            let mut input = boundary(m);
            let expected = m >= 6;
            for _ in 0..2 {
                assert_eq!(decisions(&rank, &count, &input, 6), (expected, expected));
                input.reverse();
            }
        }
    }

    #[test]
    fn wrong_cutoffs_have_a_replayable_witness() {
        let rank = Query::build(Observation::OrderStatistic(INDEX));
        let count = Query::build(Observation::CountAtLeast(THRESHOLD));
        for k in (0..=101).chain([u16::MAX]).filter(|&k| k != 6) {
            let m = counterexample(k).unwrap();
            let (a, b) = decisions(&rank, &count, &boundary(m), k);
            assert_ne!(a, b);
        }
    }
}
