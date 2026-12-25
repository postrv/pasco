//! Bounded breadth-first search on a public graph. Estimates guide the
//! proposer only. The host rechecks each proof, output, cost and grant.

use pasco::contract::{Observation, Projection};
use pasco::evolution::{Cost, CostImprovement};
use pasco::graph::proposer::{Strategy, propose_width};
use pasco::graph::root_cost;
use pasco::graph::wire::{GraphNode, GraphPlan};
use pasco::proof::{ProofError, spread::Step};
use pasco::protocol::{Decision, Request};

const MAX_STATES: usize = 24;
const MAX_PASSES: usize = 4;

pub struct Candidate {
    pub graph: GraphPlan,
    pub steps: Vec<&'static str>,
    pub cost: Cost,
    pub verify: usize,
}

struct Profile {
    cost: Cost,
    outputs: Vec<Observation>,
    extra_verify: usize,
}

// A compare writes both wires at one level above their previous maximum.
fn compare(levels: &mut [usize], i: usize, j: usize) -> Option<()> {
    let [a, b] = levels.get_disjoint_mut([i, j]).ok()?;
    *a = (*a).max(*b) + 1;
    *b = *a;
    Some(())
}

// Model the comparison-only NLG1 flags produced by Fuse. Probe schedules
// have different depth and proof costs, so this search leaves them alone.
fn flag(width: usize, frame: &[u8]) -> Option<(Observation, Cost)> {
    let (header, body) = frame.split_first_chunk::<21>()?;
    let (steps, rest) = body.as_chunks::<9>();
    if !header.starts_with(b"NLG1\x02")
        || !rest.is_empty()
        || u16::from_le_bytes([header[5], header[6]]) as usize != width
        || u16::from_le_bytes([header[17], header[18]]) as usize != steps.len()
    {
        return None;
    }
    let k = u16::from_le_bytes([header[7], header[8]]);
    let mut levels = vec![0; width];
    for &[op, a, b, c, d, ..] in steps {
        if op != 0 {
            return None;
        }
        compare(
            &mut levels,
            u16::from_le_bytes([a, b]) as usize,
            u16::from_le_bytes([c, d]) as usize,
        )?;
    }
    let test = 1 + (*levels.first()?).max(*levels.last()?);
    let depth = test.max(levels.into_iter().max()?);
    Some((
        Observation::SpreadFlag(k),
        Cost {
            work: width + steps.len(),
            depth,
        },
    ))
}

fn profile(width: usize, graph: &GraphPlan) -> Option<Profile> {
    use GraphNode::*;
    let mut nodes: Vec<(Observation, usize)> = Vec::new();
    let mut cost = Cost { work: 0, depth: 0 };
    let mut extra_verify = 0;
    for node in &graph.nodes {
        let (observation, local) = match node {
            Project { parent, projection } => {
                let &(source, depth) = nodes.get(*parent)?;
                (
                    projection.output(source)?,
                    Cost {
                        work: 0,
                        depth: depth + 1,
                    },
                )
            }
            Endpoints { program, .. } => {
                let mut levels = vec![0; width];
                for &step in program {
                    let Step::Compare(i, j) = step else {
                        return None;
                    };
                    compare(&mut levels, i, j)?;
                }
                let work = width + program.len();
                extra_verify += work;
                (
                    Observation::Extrema,
                    Cost {
                        work,
                        depth: levels.into_iter().max()?,
                    },
                )
            }
            Flag { frame } => {
                let (obs, cost) = flag(width, frame)?;
                extra_verify += 1 + frame.len() + cost.work;
                (obs, cost)
            }
            root => {
                let obs = match root {
                    Scan => Observation::Extrema,
                    OrderStatistic(k) => Observation::OrderStatistic(*k),
                    CountAtLeast(k) => Observation::CountAtLeast(*k),
                    SumClamped => Observation::SumClamped,
                    _ => return None,
                };
                (obs, root_cost(width, obs)?)
            }
        };
        nodes.push((observation, local.depth));
        cost.work += local.work;
        cost.depth = cost.depth.max(local.depth);
    }
    let outputs = graph
        .outputs
        .iter()
        .map(|&id| nodes.get(id).map(|n| n.0))
        .collect::<Option<_>>()?;
    Some(Profile {
        cost,
        outputs,
        extra_verify,
    })
}

// Identity projections are aliases. Rewrite each use, including repeated
// output references, while preserving the order of all surviving nodes.
fn aliases(graph: &GraphPlan) -> Option<GraphPlan> {
    let mut nodes = Vec::new();
    let mut map = Vec::new();
    for node in &graph.nodes {
        let mut node = node.clone();
        if let GraphNode::Project { parent, projection } = &mut node {
            *parent = *map.get(*parent)?;
            if *projection == Projection::Identity {
                map.push(*parent);
                continue;
            }
        }
        map.push(nodes.len());
        nodes.push(node);
    }
    if nodes.len() == graph.nodes.len() {
        return None;
    }
    let outputs = graph
        .outputs
        .iter()
        .map(|&id| map.get(id).copied())
        .collect::<Option<_>>()?;
    Some(GraphPlan { nodes, outputs })
}

pub fn search(request: &Request) -> Result<Vec<Candidate>, ProofError> {
    use Strategy::*;
    let Some(start) = profile(request.width, &request.plan) else {
        return Ok(Vec::new());
    };
    if request.previous == Decision::Declined || start.cost != request.cost {
        return Ok(Vec::new());
    }
    let mut states = vec![Candidate {
        graph: request.plan.clone(),
        cost: request.cost,
        steps: Vec::new(),
        verify: 0,
    }];
    let mut cursor = 0;
    while cursor < states.len() && states.len() < MAX_STATES {
        let current = cursor;
        cursor += 1;
        if states[current].steps.len() >= MAX_PASSES {
            continue;
        }
        for (name, rule) in [
            ("aliases", None),
            ("prune", Some(Prune)),
            ("share", Some(Share)),
            ("bypass", Some(Bypass)),
            ("fuse", Some(Fuse)),
            ("endpoints", Some(Endpoints)),
        ] {
            let state = &states[current];
            let next = match rule {
                None => aliases(&state.graph),
                Some(strategy) => match propose_width(request.width, &state.graph, strategy) {
                    Ok(graph) => graph,
                    Err(ProofError::TooLarge) => continue,
                    Err(e) => return Err(e),
                },
            };
            let Some(graph) = next else { continue };
            if states.iter().any(|s| s.graph == graph) {
                continue;
            }
            let bytes = graph.encode_width(request.width, request.head)?.len();
            if bytes > request.max_bytes {
                continue;
            }
            let Some(info) = profile(request.width, &graph) else {
                continue;
            };
            if info.outputs != start.outputs {
                continue;
            }
            let verify = 1 + bytes + graph.nodes.len() + graph.outputs.len() + info.extra_verify;
            let mut steps = state.steps.clone();
            steps.push(name);
            states.push(Candidate {
                graph,
                cost: info.cost,
                steps,
                verify,
            });
            if states.len() == MAX_STATES {
                break;
            }
        }
    }
    // Retain cost-neutral intermediate plans during expansion. Two changes
    // can improve the entire graph even when neither helps in isolation.
    states.retain(|s| {
        s.verify <= request.max_verify && request.objective.accepts(request.cost, s.cost)
    });
    states.sort_by_key(|s| match request.objective {
        CostImprovement::Depth => (s.cost.depth, s.cost.work, s.verify),
        _ => (s.cost.work, s.cost.depth, s.verify),
    });
    Ok(states)
}

pub fn best(request: &Request) -> Result<Option<GraphPlan>, ProofError> {
    Ok(search(request)?.into_iter().next().map(|s| s.graph))
}
