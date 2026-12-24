//! Compile private farm services before opening a batch. Only the host can
//! supply the capabilities to turn a checked source into a live service.
mod check;
mod parser;
use crate::contract::Observation;
use crate::evolution::{Cost, GraphPolicy, Rejected};
use crate::farm::{BoardId, GraphInput, OwnerKey, PrivateGraphService, RuntimeBatch, WeighIn};
use crate::graph::wire::{GraphNode, GraphPlan};
use crate::graph::{GraphError, InfoClass};
use crate::proof::reserved;
pub use parser::{Diagnostic, MAX_SOURCE, Span};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    Owner,
    Yard,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Domain {
    pub ceiling: InfoClass,
    pub quota: usize,
    pub span: Span,
}
#[derive(Debug)]
pub struct LocatedNode {
    pub node: GraphNode,
    pub span: Span,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Output {
    pub role: Role,
    pub node: usize,
    pub observation: Observation,
    pub span: Span,
}
#[derive(Debug)]
pub struct CompiledService {
    name: String,
    width: usize,
    fuel: usize,
    owner: Domain,
    yard: Option<Domain>,
    policy: GraphPolicy,
    nodes: Vec<LocatedNode>,
    outputs: Vec<Output>,
    cost: Cost,
}

/// The host approves resource limits independently of the source file.
pub struct HostGrant<'a> {
    pub owner: &'a OwnerKey,
    pub board: Option<&'a BoardId>,
    pub max_fuel: usize,
    pub max_verify: usize,
}

pub fn compile(source: &str) -> Result<CompiledService, Vec<Diagnostic>> {
    check::check(parser::parse(source).map_err(|d| vec![d])?)
}

/// A live private service whose width comes from the checked source.
pub type RuntimeService<'a> = PrivateGraphService<'a, 0>;

impl CompiledService {
    pub fn name(&self) -> &str {
        &self.name
    }
    pub fn width(&self) -> usize {
        self.width
    }
    pub fn fuel_limit(&self) -> usize {
        self.fuel
    }
    pub fn cost(&self) -> Cost {
        self.cost
    }
    pub fn policy(&self) -> GraphPolicy {
        self.policy
    }
    pub fn owner(&self) -> Domain {
        self.owner
    }
    pub fn yard(&self) -> Option<Domain> {
        self.yard
    }
    pub fn nodes(&self) -> &[LocatedNode] {
        &self.nodes
    }
    pub fn outputs(&self) -> &[Output] {
        &self.outputs
    }
    pub fn plan(&self) -> GraphPlan {
        GraphPlan {
            nodes: self.nodes.iter().map(|n| n.node.clone()).collect(),
            outputs: self.outputs.iter().map(|o| o.node).collect(),
        }
    }
    pub fn deploy<'a, const N: usize>(
        &self,
        batch: &'a WeighIn<N>,
        host: HostGrant<'_>,
    ) -> Result<PrivateGraphService<'a, N>, Rejected> {
        self.bind(batch.input(), host)
    }
    pub fn deploy_runtime<'a>(
        &self,
        batch: &'a RuntimeBatch,
        host: HostGrant<'_>,
    ) -> Result<RuntimeService<'a>, Rejected> {
        self.bind(batch.input(), host)
    }

    fn bind<'a, const N: usize>(
        &self,
        input: GraphInput<'a>,
        host: HostGrant<'_>,
    ) -> Result<PrivateGraphService<'a, N>, Rejected> {
        if self.fuel > host.max_fuel {
            return Err(GraphError::FuelExceeded {
                needed: self.fuel,
                limit: host.max_fuel,
            }
            .into());
        }
        if self.policy.max_verify > host.max_verify {
            return Err(Rejected::WorkLimit {
                needed: self.policy.max_verify,
                limit: host.max_verify,
            });
        }
        let yard = match self.yard {
            Some(d) => Some((host.board.ok_or(GraphError::WrongBoard)?, d.quota)),
            None => None,
        };
        let mut graph = input.graph(host.owner, self.width, self.fuel, self.owner.ceiling, yard)?;
        let mut ids = reserved(self.nodes.len())?;
        for node in &self.nodes {
            ids.push(match node.node {
                GraphNode::Scan => graph.add_extrema()?,
                GraphNode::Project { parent, projection } => {
                    graph.project(*ids.get(parent).ok_or(GraphError::UnknownNode)?, projection)?
                }
                GraphNode::Flag { .. } | GraphNode::Endpoints { .. } => {
                    return Err(GraphError::InvalidProjection.into());
                }
            });
        }
        for output in &self.outputs {
            let id = *ids.get(output.node).ok_or(GraphError::UnknownNode)?;
            match output.role {
                Role::Owner => {
                    graph.bind_owner(id)?;
                }
                Role::Yard => {
                    graph.bind_board(id, host.board.ok_or(GraphError::WrongBoard)?)?;
                }
            }
        }
        let service = graph.deploy(self.policy)?;
        if service.cost() != self.cost {
            return Err(GraphError::GrantChanged.into());
        }
        Ok(service)
    }
}
