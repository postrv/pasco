//! A deterministic, unprivileged proposer over the public graph. Each strategy
//! offers one candidate. The service alone decides whether it improves the live
//! graph. After an acceptance, fetch a fresh plan and head before continuing.

use super::MAX_NODES;
use super::wire::{GraphNode, GraphPlan};
use crate::contract::Projection::{And, Bucket, Diff, Threshold};
use crate::proof::spread::{Step, Step::Compare, propose_width as claims};
use crate::proof::wire::{encode_dynamic_width, spread_threshold};
use crate::proof::{MAX_WIDTH, ProofError, reserved};
use GraphNode::{CountAtLeast, Endpoints, Flag, OrderStatistic, Project, Scan, SumClamped};
use ProofError::InvalidFrame;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Strategy {
    Prune,
    Share,
    Bypass,
    Fuse,
    Endpoints,
}

impl Strategy {
    pub const ALL: [Self; 5] = [
        Self::Prune,
        Self::Share,
        Self::Bypass,
        Self::Fuse,
        Self::Endpoints,
    ];
}

/// Compare adjacent pairs, then merge their low and high wires separately.
/// A short final block (even a singleton) participates in the same merge.
pub fn tournament<const N: usize>() -> Result<Vec<Step>, ProofError> {
    tournament_width(N)
}

fn tournament_width(width: usize) -> Result<Vec<Step>, ProofError> {
    if !(1..=MAX_WIDTH).contains(&width) {
        return Err(ProofError::InvalidWidth);
    }
    let mut program = reserved(2 * width)?;
    for i in (0..width - 1).step_by(2) {
        program.push(Compare(i, i + 1));
    }
    let mut half = 2;
    while half < width {
        for start in (0..width).step_by(2 * half) {
            let mid = start + half;
            if mid < width {
                program.push(Compare(start, mid));
                program.push(Compare(mid - 1, (start + 2 * half).min(width) - 1));
            }
        }
        half *= 2;
    }
    Ok(program)
}

/// Run one unmetered proposer pass. No access to a service or input is needed.
pub fn propose<const N: usize>(
    plan: &GraphPlan,
    strategy: Strategy,
) -> Result<Option<GraphPlan>, ProofError> {
    propose_width(N, plan, strategy)
}

/// The same strategy for a width supplied by a public protocol request.
pub fn propose_width(
    width: usize,
    plan: &GraphPlan,
    strategy: Strategy,
) -> Result<Option<GraphPlan>, ProofError> {
    // Check all indices and bound the public plan before copying it.
    plan.encoded_len(width)?;
    let mut next = plan.clone();
    match strategy {
        Strategy::Prune | Strategy::Share => (),
        Strategy::Bypass => {
            for node in &mut next.nodes {
                if let Project {
                    parent,
                    projection: Threshold(_) | Bucket(_) | And { .. },
                } = node
                    && let Some(Project {
                        parent: root,
                        projection: Diff,
                    }) = plan.nodes.get(*parent)
                {
                    *parent = *root;
                }
            }
        }
        Strategy::Fuse => {
            if !fuse(width, &mut next)? {
                return Ok(None);
            }
        }
        Strategy::Endpoints => {
            let Some(scan) = next.nodes.iter_mut().find(|node| matches!(node, Scan)) else {
                return Ok(None);
            };
            let program = tournament_width(width)?;
            *scan = Endpoints {
                claims: claims(width, &program)?,
                program,
            };
        }
    }
    let next = compact(width, next, strategy == Strategy::Share)?;
    if next == *plan || next.nodes.len() > MAX_NODES {
        return Ok(None);
    }
    next.encoded_len(width)?;
    Ok(Some(next))
}

// A threshold can own its own scan only when no other live client needs
// that scan. Bypass first if the threshold still reads an intermediate gap.
fn fuse(width: usize, plan: &mut GraphPlan) -> Result<bool, ProofError> {
    for (i, node) in plan.nodes.iter().enumerate() {
        let &Project {
            parent,
            projection: Threshold(k),
        } = node
        else {
            continue;
        };
        if !matches!(plan.nodes.get(parent), Some(Scan))
            || plan.outputs.contains(&parent)
            || plan
                .nodes
                .iter()
                .enumerate()
                .any(|(j, n)| i != j && matches!(n, Project {parent:p, ..} if *p==parent))
        {
            continue;
        }
        let steps = tournament_width(width)?;
        let frame = encode_dynamic_width(width, k, &steps, &claims(width, &steps)?)?;
        *plan.nodes.get_mut(i).ok_or(InvalidFrame)? = Flag { frame };
        return Ok(true);
    }
    Ok(false)
}

// Walk backwards to mark live ancestors, then forwards to renumber them.
// Share scans and direct flags through a single extrema root. Other scan
// roots can only share when both the operation and parameter are identical.
fn compact(width: usize, plan: GraphPlan, share: bool) -> Result<GraphPlan, ProofError> {
    let mut live = [false; MAX_NODES];
    for &id in &plan.outputs {
        *live.get_mut(id).ok_or(InvalidFrame)? = true;
    }
    for (i, node) in plan.nodes.iter().enumerate().rev() {
        if let Project { parent, .. } = node
            && *live.get(i).ok_or(InvalidFrame)?
        {
            *live.get_mut(*parent).ok_or(InvalidFrame)? = true;
        }
    }
    let share_extrema = share
        && plan
            .nodes
            .iter()
            .zip(live)
            .filter(|(node, used)| *used && matches!(node, Scan | Flag { .. }))
            .count()
            >= 2;
    let mut map = [None; MAX_NODES];
    let mut nodes = reserved(plan.nodes.len() + usize::from(share_extrema))?;
    if share_extrema {
        nodes.push(Scan);
    }
    for (i, (node, used)) in plan.nodes.into_iter().zip(live).enumerate() {
        if !used {
            continue;
        }
        if share
            && matches!(node, OrderStatistic(_) | CountAtLeast(_) | SumClamped)
            && let Some(prior) = nodes.iter().position(|existing| existing == &node)
        {
            *map.get_mut(i).ok_or(InvalidFrame)? = Some(prior);
            continue;
        }
        let node = match node {
            Scan if share_extrema => {
                *map.get_mut(i).ok_or(InvalidFrame)? = Some(0);
                continue;
            }
            Flag { frame } if share_extrema => Project {
                parent: 0,
                projection: Threshold(spread_threshold(width, &frame)?),
            },
            Project { parent, projection } => Project {
                parent: map.get(parent).copied().flatten().ok_or(InvalidFrame)?,
                projection,
            },
            other => other,
        };
        *map.get_mut(i).ok_or(InvalidFrame)? = Some(nodes.len());
        nodes.push(node);
    }
    let mut outputs = plan.outputs;
    for id in &mut outputs {
        *id = map.get(*id).copied().flatten().ok_or(InvalidFrame)?;
    }
    Ok(GraphPlan { nodes, outputs })
}
