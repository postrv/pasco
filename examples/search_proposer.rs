//! Native bounded search, or a one-request candidate menu for the model
//! adapter. See docs/agents.md. The host owns all admission decisions.

#[path = "support/search.rs"]
mod search;

use pasco::graph::wire::GraphNode;
use pasco::protocol::{Request, serve_with};
use std::fmt::Write;
use std::io::{self, Read};

fn main() -> io::Result<()> {
    match std::env::args_os().nth(1) {
        None => serve_with(io::stdin().lock(), io::stdout().lock(), search::best),
        Some(arg) if arg == "--menu" => menu(),
        _ => Err(io::ErrorKind::InvalidInput.into()),
    }
}

// The Python adapter retains the proposal bytes locally. The model sees
// only the public graph, named transformations, costs and numeric IDs.
fn menu() -> io::Result<()> {
    let mut input = Vec::new();
    io::stdin().take(8227).read_to_end(&mut input)?;
    if input.len() > 8226 {
        return Err(io::ErrorKind::InvalidData.into());
    }
    let bad = |_| io::Error::from(io::ErrorKind::InvalidData);
    let mut request = Request::decode(&input).map_err(bad)?;
    request.max_bytes = request.max_bytes.min(8192);
    let candidates = search::search(&request).map_err(bad)?;

    // All labels are built from fixed ASCII operation names and integers.
    let nodes: Vec<_> = request
        .plan
        .nodes
        .iter()
        .map(|node| match node {
            GraphNode::Project { parent, projection } => format!("{projection:?} from {parent}"),
            GraphNode::Endpoints { program, .. } => {
                format!("Endpoints ({} compares)", program.len())
            }
            GraphNode::Flag { frame } => {
                format!("SpreadFlag({})", u16::from_le_bytes([frame[7], frame[8]]))
            }
            root => format!("{root:?}"),
        })
        .collect();
    let mut choices = Vec::new();
    for (id, candidate) in candidates.iter().enumerate() {
        let frame = candidate
            .graph
            .encode_width(request.width, request.head)
            .map_err(bad)?;
        let mut hex = String::with_capacity(frame.len() * 2);
        for b in frame {
            write!(hex, "{b:02x}").map_err(|_| io::ErrorKind::InvalidData)?;
        }
        choices.push(format!(
            r#"{{"id":{},"steps":{:?},"work":{},"depth":{},"verify":{},"frame":"{hex}"}}"#,
            id + 1,
            candidate.steps,
            candidate.cost.work,
            candidate.cost.depth,
            candidate.verify
        ));
    }
    println!(
        concat!(
            r#"{{"width":{},"revision":{},"objective":"{:?}","work":{},"depth":{},"max_verify":{},"#,
            r#""nodes":{:?},"outputs":{:?},"choices":[{}]}}"#
        ),
        request.width,
        request.head.revision,
        request.objective,
        request.cost.work,
        request.cost.depth,
        request.max_verify,
        nodes,
        request.plan.outputs,
        choices.join(",")
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use pasco::contract::Projection;
    use pasco::digest::Digest;
    use pasco::evolution::Cost;
    use pasco::farm::{Noticeboard, RuntimeBatch};
    use pasco::frontend::{HostGrant, compile};
    use pasco::graph::wire::{GraphHead, GraphPlan};
    use pasco::proof::VerifyFuel;
    use pasco::protocol::Decision;

    fn farm() -> Request {
        let source = compile(include_str!("farm.pasco")).unwrap();
        Request {
            previous: Decision::Initial,
            objective: source.policy().objective,
            cost: source.cost(),
            max_verify: source.policy().max_verify,
            max_bytes: 8192,
            width: source.width(),
            head: GraphHead {
                revision: 1,
                digest: Digest::ZERO,
            },
            plan: source.plan(),
        }
    }

    #[test]
    fn combine_two_steps_in_one_verified_revision() {
        let mut req = farm();
        let yard = Noticeboard::default();
        let (batch, key) = RuntimeBatch::owned(vec![55; req.width], yard.disclosure()).unwrap();
        let source = compile(include_str!("farm.pasco")).unwrap();
        let mut service = source
            .deploy_runtime(
                &batch,
                HostGrant {
                    owner: &key,
                    board: Some(&yard.id()),
                    max_fuel: 46,
                    max_verify: req.max_verify,
                },
            )
            .unwrap();
        req.head = service.head();
        let plans = search::search(&req).unwrap();
        assert_eq!(plans[0].steps, ["bypass", "endpoints"]);
        assert_eq!(plans[0].verify, 307);
        let frame = plans[0].graph.encode_width(req.width, req.head).unwrap();
        let mut budget = VerifyFuel::new(plans[0].verify);
        service
            .auto_upgrade(&mut budget)
            .try_upgrade(&frame)
            .unwrap();
        assert_eq!(budget.remaining(), 0);
        assert_eq!(service.cost(), Cost { work: 38, depth: 5 });
        assert_eq!(service.head().revision, 2);
    }

    #[test]
    fn verifier_budget_and_declines_narrow_the_menu() {
        let mut req = farm();
        req.max_verify = 91;
        assert_eq!(search::search(&req).unwrap()[0].steps, ["bypass"]);
        req.max_verify = 90;
        assert!(search::best(&req).unwrap().is_none());
        req.max_verify = 2000;
        req.previous = Decision::Declined;
        assert!(search::best(&req).unwrap().is_none());
    }

    #[test]
    fn remove_aliases_without_changing_output_multiplicity() {
        let mut req = farm();
        req.plan = GraphPlan {
            nodes: vec![
                GraphNode::Scan,
                GraphNode::Project {
                    parent: 0,
                    projection: Projection::Identity,
                },
            ],
            outputs: vec![1, 0, 1],
        };
        req.cost.depth = 16;
        let plans = search::search(&req).unwrap();
        assert_eq!(plans[0].steps, ["aliases", "endpoints"]);
        assert_eq!(plans[0].graph.outputs, [0, 0, 0]);
        assert_eq!(plans[0].cost, Cost { work: 38, depth: 4 });
    }
}
