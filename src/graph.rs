//! Compositional contract graphs. Multiple derived children share one root
//! grant across three algebras:
//!
//! 1. **Linear fuel and quota conservation**: compute nodes and external
//!    posts partition the root budget; shared DAG ancestors pay once.
//! 2. **Per-domain disclosure join**: all observations reaching any sink in
//!    a trust domain join in a bounded semilattice (`InfoClass`) that must
//!    stay below the domain's ceiling, preventing split-sink collusion.
//! 3. **Graph-wide cost-mode join**: an oblivious grant forbids any adaptive
//!    node anywhere in the graph.

mod admission;
pub mod proposer;
pub mod wire;

use std::fmt;
use std::sync::Arc;

use crate::Fuel;
use crate::contract::{
    CostMode, Observation, Projection, Scalar, Value, extrema_fuel, run_extrema,
};
use crate::evolution::Cost;
use crate::memory::Arena;
use crate::proof::spread::{Dynamic, Endpoints};
use crate::proof::{MAX_WIDTH, RunError, reserved, spread::Checked};
use crate::spread::sealed::Mode;

pub const MAX_DOMAINS: usize = 16;
pub const MAX_NODES: usize = 64;
pub const MAX_OUTPUTS: usize = 64;

/// An opaque trust domain (principal or collusion group). Multiple physical
/// sinks that may collude share one `DomainId`.
#[derive(Clone)]
pub struct DomainId(Arc<()>);

impl DomainId {
    pub fn fresh() -> Self {
        Self(Arc::new(()))
    }
}

impl PartialEq for DomainId {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for DomainId {}

impl fmt::Debug for DomainId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("DomainId(<opaque>)")
    }
}

/// An atomic observation derived solely from `hi - lo`. Complementary flags
/// (`SpreadFlag(k)` and `WithinRange(k)`) carry identical information.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DiffAtom {
    Threshold(u16),
    Bucket(u16),
    Band { at_least: u16, below: u16 },
}

/// Bounded join-semilattice of disclosed information under an `Extrema` root.
///
/// ```text
///                Extrema
///             /     |     \
///     MinWeight  Difference  MaxWeight
///                   |
///              DiffAtom(a)
///                   |
///                Nothing
/// ```
///
/// Distinct `DiffAtom`s join to `Difference`; any two distinct elements from
/// `{MinWeight, MaxWeight, Difference}` (or a weight plus a `DiffAtom`) join
/// to `Extrema` because knowing e.g. `(lo, hi - lo)` reveals `hi`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InfoClass {
    Nothing,
    DiffAtom(DiffAtom),
    Difference,
    MinWeight,
    MaxWeight,
    Extrema,
}

impl InfoClass {
    pub fn of(obs: Observation) -> Self {
        match obs {
            Observation::Extrema => Self::Extrema,
            Observation::MinWeight => Self::MinWeight,
            Observation::MaxWeight => Self::MaxWeight,
            Observation::Difference => Self::Difference,
            Observation::SpreadFlag(k) | Observation::WithinRange(k) => {
                Self::DiffAtom(DiffAtom::Threshold(k))
            }
            Observation::SpreadBucket(w) => Self::DiffAtom(DiffAtom::Bucket(w)),
            Observation::SpreadBand { at_least, below } => {
                Self::DiffAtom(DiffAtom::Band { at_least, below })
            }
            Observation::Pair(a, b) => Self::of_scalar(a).join(Self::of_scalar(b)),
        }
    }

    fn of_scalar(scalar: Scalar) -> Self {
        match scalar {
            Scalar::Min => Self::MinWeight,
            Scalar::Max => Self::MaxWeight,
            Scalar::Diff => Self::Difference,
        }
    }

    /// Exact least upper bound in the disclosure semilattice.
    pub fn join(self, other: Self) -> Self {
        if self == other {
            return self;
        }
        match (self, other) {
            (Self::Nothing, x) | (x, Self::Nothing) => x,
            (Self::Extrema, _) | (_, Self::Extrema) => Self::Extrema,
            (Self::DiffAtom(_), Self::DiffAtom(_))
            | (Self::DiffAtom(_), Self::Difference)
            | (Self::Difference, Self::DiffAtom(_)) => Self::Difference,
            // Any combination of two distinct components among {Min, Max, Diff/DiffAtom}
            // determines both endpoints (e.g. min + diff => max).
            _ => Self::Extrema,
        }
    }

    /// Partial order `self ⊑ ceiling` (`self.join(ceiling) == ceiling`).
    pub fn is_within(self, ceiling: Self) -> bool {
        self.join(ceiling) == ceiling
    }
}

/// Host-authorized disclosure and quota ceiling for one trust domain.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DomainGrant {
    pub domain: DomainId,
    pub max_disclosure: InfoClass,
    pub max_quota: usize,
}

/// Root authority envelope shared across an entire graph of derived contracts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GraphGrant {
    pub max_fuel: usize,
    pub max_mode: CostMode,
    pub domains: Vec<DomainGrant>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct NodeId(usize);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct OutputId(usize);

#[derive(Debug, PartialEq, Eq)]
pub enum GraphError {
    InvalidWidth,
    TooManyDomains,
    DuplicateDomain,
    UnknownDomain,
    UnknownNode,
    TooManyNodes,
    TooManyOutputs,
    InvalidProjection,
    WrongOwner,
    WrongBoard,
    GrantChanged,
    OutputMismatch {
        slot: usize,
        expected: Observation,
        proposed: Observation,
    },
    FuelExceeded {
        needed: usize,
        limit: usize,
    },
    CostMode,
    DisclosureExceeded {
        combined: InfoClass,
        allowed: InfoClass,
    },
    QuotaExceeded {
        used: usize,
        limit: usize,
    },
    AllocationFailed,
    Execution(RunError),
}

impl From<RunError> for GraphError {
    fn from(error: RunError) -> Self {
        Self::Execution(error)
    }
}

// Keep a closed representation so snapshots and proposals describe every
// executable kernel, including the actual comparison schedule.
enum ComputeKernel<const N: usize> {
    Scan,
    Flag(Dynamic<N>),
    Endpoints(Endpoints<N>),
}

impl<const N: usize> ComputeKernel<N> {
    fn execute(
        &self,
        input: &[u16],
        arena: Option<&mut Arena>,
        fuel: &mut Fuel,
    ) -> Result<Value, RunError> {
        match self {
            Self::Scan => run_extrema(input, fuel),
            Self::Endpoints(network) => network
                .run_slice(input, arena, fuel)
                .map(|(lo, hi)| Value::Extrema(lo, hi)),
            Self::Flag(program) => program.run_slice(input, arena, fuel).map(Value::Flag),
        }
    }

    fn properties(&self, width: usize) -> (Observation, CostMode, Cost) {
        match self {
            Self::Scan => (
                Observation::Extrema,
                CostMode::Oblivious,
                Cost {
                    work: extrema_fuel(width),
                    depth: width.saturating_sub(1),
                },
            ),
            Self::Endpoints(network) => (
                Observation::Extrema,
                CostMode::Oblivious,
                Cost {
                    work: network.max_fuel(),
                    depth: network.depth(),
                },
            ),
            Self::Flag(program) => (
                Observation::SpreadFlag(program.threshold()),
                program.mode(),
                Cost {
                    work: program.max_fuel(),
                    depth: program.depth(),
                },
            ),
        }
    }
}

enum NodeKind<const N: usize> {
    Compute(ComputeKernel<N>),
    Project {
        parent: NodeId,
        projection: Projection,
    },
}

struct Node<const N: usize> {
    obs: Observation,
    level: usize,
    kind: NodeKind<N>,
}

struct DomainState {
    grant: DomainGrant,
    disclosed: InfoClass,
    used_quota: usize,
}

struct OutputBinding {
    node: NodeId,
    domain_index: usize,
    quota: usize,
}

/// Values computed by one complete evaluation of a `ContractGraph`, stored
/// inline without touching the global allocator.
#[derive(Debug, PartialEq, Eq)]
pub struct GraphValues {
    outputs: [Option<Value>; MAX_OUTPUTS],
    len: usize,
}

impl GraphValues {
    pub fn get(&self, id: OutputId) -> Option<Value> {
        if id.0 >= self.len {
            return None;
        }
        self.outputs.get(id.0).copied().flatten()
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }
}

/// A DAG of shared compute nodes and derived projections governed by a single
/// root grant. Every addition checks fuel, cost mode, per-domain disclosure
/// joins and per-domain linear quotas before mutating the graph.
pub struct ContractGraph<const N: usize> {
    width: usize,
    max_fuel: usize,
    max_mode: CostMode,
    used_fuel: usize,
    actual_mode: CostMode,
    domains: Vec<DomainState>,
    nodes: Vec<Node<N>>,
    outputs: Vec<OutputBinding>,
}

impl<const N: usize> ContractGraph<N> {
    pub fn new(grant: GraphGrant) -> Result<Self, GraphError> {
        Self::with_width(N, grant)
    }

    // N = 0 is reserved for internal runtime-width bindings. A real width
    // is always required, including when an epoch is replayed or migrated.
    pub(crate) fn with_width(width: usize, grant: GraphGrant) -> Result<Self, GraphError> {
        if !(1..=MAX_WIDTH).contains(&width) || (N != 0 && N != width) {
            return Err(GraphError::InvalidWidth);
        }
        if grant.domains.len() > MAX_DOMAINS {
            return Err(GraphError::TooManyDomains);
        }
        let mut domains: Vec<DomainState> =
            reserved(grant.domains.len()).map_err(|_| GraphError::AllocationFailed)?;
        for item in grant.domains {
            if domains.iter().any(|d| d.grant.domain == item.domain) {
                return Err(GraphError::DuplicateDomain);
            }
            domains.push(DomainState {
                grant: item,
                disclosed: InfoClass::Nothing,
                used_quota: 0,
            });
        }
        Ok(Self {
            width,
            max_fuel: grant.max_fuel,
            max_mode: grant.max_mode,
            used_fuel: 0,
            actual_mode: CostMode::Oblivious,
            domains,
            nodes: reserved(MAX_NODES).map_err(|_| GraphError::AllocationFailed)?,
            outputs: reserved(MAX_OUTPUTS).map_err(|_| GraphError::AllocationFailed)?,
        })
    }

    /// Worst-case execution fuel summed across all compute nodes in this graph.
    /// Derived projection nodes share their parent's value at zero extra scan fuel.
    pub fn total_fuel(&self) -> usize {
        self.used_fuel
    }

    /// Total scan fuel and the longest dependency path, including projections.
    pub fn cost(&self) -> Cost {
        Cost {
            work: self.used_fuel,
            depth: self.nodes.iter().map(|node| node.level).max().unwrap_or(0),
        }
    }

    pub fn width(&self) -> usize {
        self.width
    }

    pub fn fuel_limit(&self) -> usize {
        self.max_fuel
    }

    pub fn cost_mode(&self) -> CostMode {
        self.actual_mode
    }

    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    pub fn output_count(&self) -> usize {
        self.outputs.len()
    }

    pub fn node_observation(&self, node: NodeId) -> Option<Observation> {
        self.nodes.get(node.0).map(|n| n.obs)
    }

    pub fn domain_disclosed(&self, domain: &DomainId) -> Option<InfoClass> {
        self.domains
            .iter()
            .find(|d| &d.grant.domain == domain)
            .map(|d| d.disclosed)
    }

    pub fn domain_used_quota(&self, domain: &DomainId) -> Option<usize> {
        self.domains
            .iter()
            .find(|d| &d.grant.domain == domain)
            .map(|d| d.used_quota)
    }

    /// Add a shared `Extrema` compute node (`N + 2*(N-1)` worst-case fuel).
    pub fn add_extrema(&mut self) -> Result<NodeId, GraphError> {
        self.add_compute(ComputeKernel::Scan)
    }

    /// Add a comparison network with complete minimum and maximum coverage.
    pub fn add_endpoints(&mut self, network: Endpoints<N>) -> Result<NodeId, GraphError> {
        self.add_compute(ComputeKernel::Endpoints(network))
    }

    /// Add a certified direct `SpreadFlag(K)` compute node.
    pub fn add_spread<const K: u16, M: Mode>(
        &mut self,
        program: Checked<N, K, M>,
    ) -> Result<NodeId, GraphError> {
        self.add_compute(ComputeKernel::Flag(program.into_dynamic()))
    }

    fn add_compute(&mut self, kernel: ComputeKernel<N>) -> Result<NodeId, GraphError> {
        if self.nodes.len() >= MAX_NODES {
            return Err(GraphError::TooManyNodes);
        }
        let (obs, mode, cost) = kernel.properties(self.width);
        if !self.max_mode.admits(mode) {
            return Err(GraphError::CostMode);
        }
        let needed = self
            .used_fuel
            .checked_add(cost.work)
            .ok_or(GraphError::FuelExceeded {
                needed: usize::MAX,
                limit: self.max_fuel,
            })?;
        if needed > self.max_fuel {
            return Err(GraphError::FuelExceeded {
                needed,
                limit: self.max_fuel,
            });
        }
        let id = NodeId(self.nodes.len());
        self.nodes.push(Node {
            obs,
            level: cost.depth,
            kind: NodeKind::Compute(kernel),
        });
        self.used_fuel = needed;
        if mode == CostMode::Adaptive {
            self.actual_mode = CostMode::Adaptive;
        }
        Ok(id)
    }

    /// Derive a child node from any existing node in the DAG, sharing its
    /// computed value at zero additional scan fuel.
    pub fn project(
        &mut self,
        parent: NodeId,
        projection: Projection,
    ) -> Result<NodeId, GraphError> {
        if self.nodes.len() >= MAX_NODES {
            return Err(GraphError::TooManyNodes);
        }
        let source = self.nodes.get(parent.0).ok_or(GraphError::UnknownNode)?;
        let obs = projection
            .output(source.obs)
            .ok_or(GraphError::InvalidProjection)?;
        let id = NodeId(self.nodes.len());
        self.nodes.push(Node {
            obs,
            level: source.level + 1,
            kind: NodeKind::Project { parent, projection },
        });
        Ok(id)
    }

    /// Bind a node's output to a trust domain, checking both the domain's
    /// cumulative disclosure semilattice join and its linear quota.
    pub fn bind_output(
        &mut self,
        node: NodeId,
        domain: &DomainId,
        quota: usize,
    ) -> Result<OutputId, GraphError> {
        if self.outputs.len() >= MAX_OUTPUTS {
            return Err(GraphError::TooManyOutputs);
        }
        let node_obs = self.nodes.get(node.0).ok_or(GraphError::UnknownNode)?.obs;
        let domain_index = self
            .domains
            .iter()
            .position(|d| &d.grant.domain == domain)
            .ok_or(GraphError::UnknownDomain)?;
        let state = self
            .domains
            .get(domain_index)
            .ok_or(GraphError::UnknownDomain)?;
        let combined = state.disclosed.join(InfoClass::of(node_obs));
        if !combined.is_within(state.grant.max_disclosure) {
            return Err(GraphError::DisclosureExceeded {
                combined,
                allowed: state.grant.max_disclosure,
            });
        }
        let used = state
            .used_quota
            .checked_add(quota)
            .ok_or(GraphError::QuotaExceeded {
                used: usize::MAX,
                limit: state.grant.max_quota,
            })?;
        if used > state.grant.max_quota {
            return Err(GraphError::QuotaExceeded {
                used,
                limit: state.grant.max_quota,
            });
        }
        let state_mut = self
            .domains
            .get_mut(domain_index)
            .ok_or(GraphError::UnknownDomain)?;
        state_mut.disclosed = combined;
        state_mut.used_quota = used;
        let id = OutputId(self.outputs.len());
        self.outputs.push(OutputBinding {
            node,
            domain_index,
            quota,
        });
        Ok(id)
    }

    /// Execute the entire graph once in topological order. Oblivious graphs
    /// reserve the entire graph's fuel up front so refusal cannot depend on
    /// input values.
    pub fn run(&self, input: &[u16; N], fuel: &mut Fuel) -> Result<GraphValues, GraphError> {
        self.execute(input, None, fuel)
    }

    /// Execute the entire graph using a reusable host-owned arena for zero
    /// global-allocator scratch traffic.
    pub fn run_in(
        &self,
        input: &[u16; N],
        arena: &mut Arena,
        fuel: &mut Fuel,
    ) -> Result<GraphValues, GraphError> {
        self.execute(input, Some(arena), fuel)
    }

    pub(crate) fn execute(
        &self,
        input: &[u16],
        mut arena: Option<&mut Arena>,
        fuel: &mut Fuel,
    ) -> Result<GraphValues, GraphError> {
        if input.len() != self.width {
            return Err(GraphError::InvalidWidth);
        }
        if arena
            .as_ref()
            .is_some_and(|buf| buf.capacity() < self.width)
        {
            return Err(GraphError::Execution(RunError::AllocationFailed));
        }
        // For oblivious graphs, verify the full fuel budget before reading
        // any input so a partial-graph refusal cannot leak intermediate state.
        let mut inner_fuel = if self.actual_mode == CostMode::Oblivious {
            fuel.reserve(self.used_fuel).map_err(RunError::from)?;
            Some(Fuel::new(self.used_fuel))
        } else {
            None
        };
        let active_fuel = inner_fuel.as_mut().unwrap_or(fuel);

        let mut values = [None; MAX_NODES];
        for (idx, node) in self.nodes.iter().enumerate() {
            let value = match &node.kind {
                NodeKind::Compute(kernel) => {
                    kernel.execute(input, arena.as_deref_mut(), active_fuel)?
                }
                NodeKind::Project { parent, projection } => {
                    let parent_node = self.nodes.get(parent.0).ok_or(RunError::InvalidProgram)?;
                    let parent_value = values
                        .get(parent.0)
                        .copied()
                        .flatten()
                        .ok_or(RunError::InvalidProgram)?;
                    projection
                        .apply(parent_node.obs, parent_value)
                        .ok_or(RunError::InvalidProgram)?
                }
            };
            *values.get_mut(idx).ok_or(RunError::InvalidProgram)? = Some(value);
        }

        let mut outputs = [None; MAX_OUTPUTS];
        for (idx, binding) in self.outputs.iter().enumerate() {
            let value = values
                .get(binding.node.0)
                .copied()
                .flatten()
                .ok_or(RunError::InvalidProgram)?;
            *outputs.get_mut(idx).ok_or(RunError::InvalidProgram)? = Some(value);
        }
        Ok(GraphValues {
            outputs,
            len: self.outputs.len(),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn info_class_satisfies_bounded_join_semilattice_axioms() {
        let all = [
            InfoClass::Nothing,
            InfoClass::DiffAtom(DiffAtom::Threshold(10)),
            InfoClass::DiffAtom(DiffAtom::Threshold(20)),
            InfoClass::DiffAtom(DiffAtom::Bucket(10)),
            InfoClass::DiffAtom(DiffAtom::Band {
                at_least: 10,
                below: 50,
            }),
            InfoClass::Difference,
            InfoClass::MinWeight,
            InfoClass::MaxWeight,
            InfoClass::Extrema,
        ];
        for &a in &all {
            // Idempotence and bounds.
            assert_eq!(a.join(a), a);
            assert_eq!(InfoClass::Nothing.join(a), a);
            assert_eq!(a.join(InfoClass::Extrema), InfoClass::Extrema);
            assert!(InfoClass::Nothing.is_within(a));
            assert!(a.is_within(InfoClass::Extrema));
            for &b in &all {
                // Commutativity and upper bound.
                assert_eq!(a.join(b), b.join(a));
                assert!(a.is_within(a.join(b)));
                assert!(b.is_within(a.join(b)));
                for &c in &all {
                    // Associativity.
                    assert_eq!(a.join(b).join(c), a.join(b.join(c)));
                    // Exact least upper bound property: (a ⊑ c ∧ b ⊑ c) ⇔ (a ⊔ b ⊑ c).
                    assert_eq!(a.is_within(c) && b.is_within(c), a.join(b).is_within(c));
                }
            }
        }
    }
}
