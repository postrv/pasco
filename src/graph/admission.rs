//! Only checked kernels and closed projections can produce output observations.
//! The host supplies every binding, including the quota and actual domain.

use super::wire::{GraphHead, GraphNode, GraphPlan, MAX_FRAME};
use super::*;
use crate::digest::Digest;
use crate::evolution::{GraphPolicy, Rejected};
use crate::proof::wire::{encode_dynamic_width, verify_dynamic_width};
use crate::proof::{ProofError, VerifyFuel, spread::propose_width};

impl From<ProofError> for Rejected {
    fn from(err: ProofError) -> Self {
        Self::Proof(err)
    }
}

impl From<GraphError> for Rejected {
    fn from(err: GraphError) -> Self {
        Self::Graph(err)
    }
}

impl<const N: usize> ContractGraph<N> {
    pub(crate) fn empty_copy(&self) -> Result<Self, Rejected> {
        let mut domains = reserved(self.domains.len())?;
        domains.extend(self.domains.iter().map(|state| state.grant.clone()));
        Ok(Self::with_width(
            self.width,
            GraphGrant {
                max_fuel: self.max_fuel,
                max_mode: self.max_mode,
                domains,
            },
        )?)
    }

    pub(crate) fn same_grant(&self, other: &Self) -> bool {
        self.width == other.width
            && self.max_fuel == other.max_fuel
            && self.max_mode == other.max_mode
            && self
                .domains
                .iter()
                .map(|d| &d.grant)
                .eq(other.domains.iter().map(|d| &d.grant))
    }

    pub(crate) fn output_id(&self, slot: usize) -> Option<OutputId> {
        self.outputs.get(slot).map(|_| OutputId(slot))
    }

    pub(crate) fn output_for(&self, domain: &DomainId) -> Option<OutputId> {
        let i = self
            .domains
            .iter()
            .position(|d| &d.grant.domain == domain)?;
        self.outputs
            .iter()
            .position(|b| b.domain_index == i)
            .map(OutputId)
    }

    /// Replay a complete replacement against the epoch's ordered observations.
    pub(crate) fn rebuild(
        &self,
        plan: GraphPlan,
        mode: CostMode,
        fuel: &mut VerifyFuel,
    ) -> Result<Self, Rejected> {
        if plan.outputs.len() != self.outputs.len() {
            return Err(ProofError::WrongContract.into());
        }
        let mut next = self.empty_copy()?;
        for node in plan.nodes {
            match node {
                GraphNode::Scan => next.add_extrema()?,
                GraphNode::OrderStatistic(rank) => next.add_order_statistic(rank)?,
                GraphNode::CountAtLeast(k) => next.add_count_at_least(k)?,
                GraphNode::SumClamped => next.add_sum_clamped()?,
                GraphNode::Project { parent, projection } => {
                    next.project(NodeId(parent), projection)?
                }
                GraphNode::Endpoints { program, claims } => next.add_endpoints(
                    Endpoints::verify_width(self.width, &program, &claims, fuel)?,
                )?,
                GraphNode::Flag { frame } => {
                    let flag = verify_dynamic_width::<N>(self.width, &frame, mode, fuel)?;
                    next.add_compute(ComputeKernel::Flag(flag))?
                }
            };
        }
        for (slot, (binding, index)) in self.outputs.iter().zip(plan.outputs).enumerate() {
            let node = NodeId(index);
            let expected = self
                .node_observation(binding.node)
                .ok_or(GraphError::UnknownNode)?;
            let proposed = next.node_observation(node).ok_or(GraphError::UnknownNode)?;
            if proposed != expected {
                return Err(GraphError::OutputMismatch {
                    slot,
                    expected,
                    proposed,
                }
                .into());
            }
            let grant = &self
                .domains
                .get(binding.domain_index)
                .ok_or(GraphError::UnknownDomain)?
                .grant;
            next.bind_output(node, &grant.domain, binding.quota)?;
        }
        Ok(next)
    }

    /// Export only the graph of computations. Never expose a batch, grant or destination.
    pub(crate) fn public_plan(&self) -> Result<GraphPlan, ProofError> {
        let mut nodes = reserved(self.nodes.len())?;
        let mut outputs = reserved(self.outputs.len())?;
        let mut nested_bytes = 0usize;
        for node in &self.nodes {
            nodes.push(match &node.kind {
                NodeKind::Compute(ComputeKernel::Scan) => GraphNode::Scan,
                NodeKind::Compute(ComputeKernel::OrderStatistic(rank)) => {
                    GraphNode::OrderStatistic(*rank)
                }
                NodeKind::Compute(ComputeKernel::CountAtLeast(k)) => GraphNode::CountAtLeast(*k),
                NodeKind::Compute(ComputeKernel::SumClamped) => GraphNode::SumClamped,
                NodeKind::Compute(ComputeKernel::Endpoints(network)) => {
                    let steps = network.program();
                    nested_bytes = nested_bytes
                        .checked_add(8 * steps.len())
                        .ok_or(ProofError::TooLarge)?;
                    if nested_bytes > MAX_FRAME {
                        return Err(ProofError::TooLarge);
                    }
                    let mut program = reserved(steps.len())?;
                    program.extend_from_slice(steps);
                    GraphNode::Endpoints {
                        program,
                        claims: propose_width(self.width, steps)?,
                    }
                }
                NodeKind::Compute(ComputeKernel::Flag(flag)) => {
                    let steps = flag.program();
                    let frame = encode_dynamic_width(
                        self.width,
                        flag.threshold(),
                        steps,
                        &propose_width(self.width, steps)?,
                    )?;
                    nested_bytes = nested_bytes
                        .checked_add(frame.len())
                        .ok_or(ProofError::TooLarge)?;
                    if nested_bytes > MAX_FRAME {
                        return Err(ProofError::TooLarge);
                    }
                    GraphNode::Flag { frame }
                }
                NodeKind::Project { parent, projection } => GraphNode::Project {
                    parent: parent.0,
                    projection: *projection,
                },
            });
        }
        outputs.extend(self.outputs.iter().map(|binding| binding.node.0));
        Ok(GraphPlan { nodes, outputs })
    }

    /// Commit the schedule and ordered output producers, plus their host-side
    /// policy. Observations follow uniquely from the checked producers. Farm
    /// domains 0 and 1 denote the owner and yard, respectively.
    pub(crate) fn snapshot(&self, policy: GraphPolicy, farm: bool) -> Result<Vec<u8>, ProofError> {
        let plan = self.public_plan()?.encode_width(
            self.width,
            GraphHead {
                revision: 0,
                digest: Digest::ZERO,
            },
        )?;
        // Fixed part, then <=14 bytes per domain, one mode per node and
        // nine bytes per binding. All counts are capped by the graph builder.
        let mut bytes = reserved(
            32 + self.domains.len() * 14 + self.nodes.len() + self.outputs.len() * 9 + plan.len(),
        )?;
        bytes.extend(b"PGD1");
        bytes.extend([1, u8::from(farm), mode_tag(self.max_mode)]);
        bytes.extend((policy.max_verify as u64).to_le_bytes());
        bytes.extend((policy.max_attempts as u64).to_le_bytes());
        bytes.push(self.domains.len() as u8);
        for domain in &self.domains {
            encode_info(&mut bytes, domain.grant.max_disclosure);
            bytes.extend((domain.grant.max_quota as u64).to_le_bytes());
        }
        bytes.extend(plan);
        for node in &self.nodes {
            let mode = match &node.kind {
                NodeKind::Compute(ComputeKernel::Flag(flag)) => flag.mode(),
                _ => CostMode::Oblivious,
            };
            bytes.push(mode_tag(mode));
        }
        for binding in &self.outputs {
            bytes.push(binding.domain_index as u8);
            bytes.extend((binding.quota as u64).to_le_bytes());
        }
        Ok(bytes)
    }
}

fn mode_tag(mode: CostMode) -> u8 {
    match mode {
        CostMode::Oblivious => 0,
        CostMode::Adaptive => 1,
    }
}

fn encode_info(bytes: &mut Vec<u8>, info: InfoClass) {
    match info {
        InfoClass::Nothing => bytes.push(0),
        InfoClass::MinWeight => bytes.push(1),
        InfoClass::MaxWeight => bytes.push(2),
        InfoClass::Difference => bytes.push(3),
        InfoClass::Extrema => bytes.push(4),
        InfoClass::DiffAtom(DiffAtom::Threshold(k)) => {
            bytes.push(5);
            bytes.extend(k.to_le_bytes());
        }
        InfoClass::DiffAtom(DiffAtom::Bucket(w)) => {
            bytes.push(6);
            bytes.extend(w.to_le_bytes());
        }
        InfoClass::DiffAtom(DiffAtom::Band { at_least, below }) => {
            bytes.push(7);
            bytes.extend(at_least.to_le_bytes());
            bytes.extend(below.to_le_bytes());
        }
        InfoClass::Sorted => bytes.push(8),
        InfoClass::OrderStatistic(rank) => {
            bytes.push(9);
            bytes.extend(rank.to_le_bytes());
        }
        InfoClass::CountAtLeast(k) => {
            bytes.push(10);
            bytes.extend(k.to_le_bytes());
        }
        InfoClass::SumClamped => bytes.push(11),
    }
}
