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
pub(crate) mod rank;
pub mod wire;

use std::fmt;
use std::sync::atomic::{AtomicU64, Ordering};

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

static NEXT_DOMAIN_ID: AtomicU64 = AtomicU64::new(1);

/// An opaque trust domain (principal or collusion group). Multiple physical
/// sinks that may collude share one `DomainId`.
#[derive(Clone, PartialEq, Eq)]
pub struct DomainId(u64);

impl DomainId {
    pub fn fresh() -> Self {
        Self(NEXT_DOMAIN_ID.fetch_add(1, Ordering::Relaxed))
    }
}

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

/// Bounded join-semilattice of disclosed information. Sorted reveals the
/// whole multiset, including every rank, count, sum and endpoint observation.
/// Each aggregate parameter is a separate atom. Combining different atoms or
/// an aggregate with any nonempty endpoint disclosure conservatively requires
/// Sorted. This abstraction makes no width-specific equivalences.
///
/// The Extrema branch retains its own more precise joins.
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
    Sorted,
    OrderStatistic(u16),
    CountAtLeast(u16),
    SumClamped,
    DiffAtom(DiffAtom),
    Difference,
    MinWeight,
    MaxWeight,
    Extrema,
}

impl InfoClass {
    pub fn of(obs: Observation) -> Self {
        match obs {
            Observation::Sorted => Self::Sorted,
            Observation::OrderStatistic(rank) => Self::OrderStatistic(rank),
            Observation::CountAtLeast(k) => Self::CountAtLeast(k),
            Observation::SumClamped => Self::SumClamped,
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
        use InfoClass::{CountAtLeast, OrderStatistic, Sorted, SumClamped};
        if self == other {
            return self;
        }
        match (self, other) {
            (Self::Nothing, x) | (x, Self::Nothing) => x,
            (Sorted | OrderStatistic(_) | CountAtLeast(_) | SumClamped, _)
            | (_, Sorted | OrderStatistic(_) | CountAtLeast(_) | SumClamped) => Sorted,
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

impl OutputId {
    #[inline(always)]
    pub(crate) fn index(self) -> usize {
        self.0
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum GraphError {
    InvalidWidth,
    InvalidRank,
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

// The reference rank algorithm visits every wire for each bit decision.
// MAX_WIDTH bounds the charge at 65,552 units.
fn rank_work(width: usize) -> usize {
    u16::BITS as usize * (width + 1)
}

/// Cost of a sealed scan root at the requested width. Count and sum have
/// one accumulator update per reading. Ranks are charged for sixteen serial scans.
/// Returns None for invalid widths, out-of-range ranks and non-scan observations.
pub fn root_cost(width: usize, observation: Observation) -> Option<Cost> {
    if !(1..=MAX_WIDTH).contains(&width) {
        return None;
    }
    let serial = |work| Cost { work, depth: work };
    match observation {
        Observation::Extrema => Some(Cost {
            work: extrema_fuel(width),
            depth: width - 1,
        }),
        Observation::OrderStatistic(k) if usize::from(k) < width => Some(serial(rank_work(width))),
        Observation::CountAtLeast(_) | Observation::SumClamped => Some(serial(width)),
        _ => None,
    }
}

// Keep a closed representation so snapshots and proposals describe every
// executable kernel, including the actual comparison schedule.
enum ComputeKernel<const N: usize> {
    Scan,
    OrderStatistic(u16),
    CountAtLeast(u16),
    SumClamped,
    Flag(Dynamic<N>),
    Endpoints(Endpoints<N>),
}

impl<const N: usize> ComputeKernel<N> {
    fn execute(
        &self,
        input: &[u16],
        arena: Option<&mut Arena>,
        sorted: Option<&rank::Sorted>,
        fuel: &mut Fuel,
    ) -> Result<Value, RunError> {
        match self {
            Self::Scan => run_extrema(input, fuel).map(|(lo, hi)| Value::Extrema(lo, hi)),
            Self::OrderStatistic(rank) => {
                fuel.reserve(rank_work(input.len()))?;
                Ok(Value::Weight(match sorted {
                    Some(values) => values.get(*rank)?,
                    None => rank::select(input, *rank)?,
                }))
            }
            Self::CountAtLeast(k) => {
                fuel.reserve(input.len())?;
                Ok(Value::Count(count_at_least_slice(input, *k)))
            }
            Self::SumClamped => {
                fuel.reserve(input.len())?;
                Ok(Value::Sum(sum_clamped_slice(input)))
            }
            Self::Endpoints(network) => network
                .run_slice(input, arena, fuel)
                .map(|(lo, hi)| Value::Extrema(lo, hi)),
            Self::Flag(program) => program.run_slice(input, arena, fuel).map(Value::Flag),
        }
    }

    fn properties(&self, width: usize) -> Result<(Observation, CostMode, Cost), GraphError> {
        let scan = |obs| {
            root_cost(width, obs)
                .map(|cost| (obs, CostMode::Oblivious, cost))
                .ok_or(GraphError::InvalidRank)
        };
        match self {
            Self::Scan => scan(Observation::Extrema),
            Self::OrderStatistic(rank) => scan(Observation::OrderStatistic(*rank)),
            Self::CountAtLeast(k) => scan(Observation::CountAtLeast(*k)),
            Self::SumClamped => scan(Observation::SumClamped),
            Self::Endpoints(network) => Ok((
                Observation::Extrema,
                CostMode::Oblivious,
                Cost {
                    work: network.max_fuel(),
                    depth: network.depth(),
                },
            )),
            Self::Flag(program) => Ok((
                Observation::SpreadFlag(program.threshold()),
                program.mode(),
                Cost {
                    work: program.max_fuel(),
                    depth: program.depth(),
                },
            )),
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
    first_output: Option<OutputId>,
}

#[derive(Clone, Copy)]
struct OutputBinding {
    node: NodeId,
    domain_index: usize,
    quota: usize,
}

#[derive(Clone, Copy)]
enum OutputOp {
    Endpoint(Observation),
    Rank(u16),
    SelectedRank(u8),
    CountAtLeast(u8),
    SumClamped,
}

// Compact scalar/pair encoding shared by branchless endpoint output descriptors.
#[inline(always)]
fn scalar_code(s: Scalar) -> u16 {
    match s {
        Scalar::Min => 0,
        Scalar::Max => 1,
        Scalar::Diff => 2,
    }
}

#[inline(always)]
fn pair_code(a: Scalar, b: Scalar) -> u16 {
    scalar_code(a) | (scalar_code(b) << 2)
}

#[inline(always)]
fn read_scalar(code: u16, lo: u16, hi: u16) -> u16 {
    match code {
        0 => lo,
        1 => hi,
        _ => hi.wrapping_sub(lo),
    }
}

// Branchless 8-byte aligned output descriptor for <= 8 endpoint-derived
// outputs (excluding SpreadBucket). Evaluates in ~5 branchless instructions:
//   - scalar (`Min`/`Max`/`Diff`): shifts `[lo, hi, gap, 0]` (`const_or=0, range_mask=0`)
//   - `Extrema` / empty range: `shift=48` (`0`), `const_or=0`, `range_mask=0`
//   - `Pair(a, b)`: `shift=48` (`0`), `const_or=pair_code(a, b)`, `range_mask=0`
//   - `SpreadFlag` / `WithinRange` / `SpreadBand`: unsigned wraparound range
//     check `gap.wrapping_sub(lo) <= span` masked by `range_mask=1`.
#[repr(C)]
#[derive(Clone, Copy)]
struct EndpointSlot {
    lo: u16,
    span: u16,
    const_or: u16,
    shift: u8,
    range_mask: u8,
}

impl EndpointSlot {
    const ZERO: Self = Self {
        lo: 0,
        span: 0,
        const_or: 0,
        shift: 48,
        range_mask: 0,
    };

    fn from_obs(obs: Observation) -> Option<Self> {
        Some(match obs {
            Observation::Extrema => Self::ZERO,
            Observation::MinWeight => Self {
                shift: 0,
                ..Self::ZERO
            },
            Observation::MaxWeight => Self {
                shift: 16,
                ..Self::ZERO
            },
            Observation::Difference => Self {
                shift: 32,
                ..Self::ZERO
            },
            Observation::Pair(a, b) => Self {
                const_or: pair_code(a, b),
                ..Self::ZERO
            },
            Observation::SpreadFlag(k) => Self {
                lo: k,
                span: u16::MAX - k,
                range_mask: 1,
                ..Self::ZERO
            },
            Observation::WithinRange(0) => Self::ZERO,
            Observation::WithinRange(k) => Self {
                lo: 0,
                span: k - 1,
                range_mask: 1,
                ..Self::ZERO
            },
            Observation::SpreadBand { at_least, below } => {
                let hi = below.checked_sub(1)?;
                if at_least > hi {
                    Self::ZERO
                } else {
                    Self {
                        lo: at_least,
                        span: hi - at_least,
                        range_mask: 1,
                        ..Self::ZERO
                    }
                }
            }
            _ => return None,
        })
    }

    #[inline(always)]
    fn eval(self, packed: u64, gap: u16) -> u16 {
        let scalar = ((packed >> self.shift) as u16) | self.const_or;
        let in_range =
            u16::from(gap.wrapping_sub(self.lo) <= self.span) & u16::from(self.range_mask);
        scalar | in_range
    }
}

// Branchless 8-byte aligned output descriptor for width-4 oblivious graphs
// (<= 16 outputs, <= 1 count threshold, no SpreadBucket). Reads one u16 from:
//   w0 = [0, s0, s1, s2]         (shifts 0, 16, 32, 48; flags bit 0 = 0)
//   w1 = [s3, gap, sum, count0]  (shifts 0, 16, 32, 48; flags bit 0 = 1)
#[repr(C)]
#[derive(Clone, Copy)]
struct Slot4 {
    lo: u16,
    span: u16,
    const_or: u16,
    shift: u8,
    flags: u8, // bit 0: read from w1, bit 1: range_mask (0 or 1 via `>> 1`)
}

impl Slot4 {
    const ZERO: Self = Self {
        lo: 0,
        span: 0,
        const_or: 0,
        shift: 0,
        flags: 0,
    };

    fn from_obs(obs: Observation) -> Option<Self> {
        Some(match obs {
            Observation::Extrema => Self::ZERO,
            Observation::MinWeight => Self {
                shift: 16,
                ..Self::ZERO
            },
            Observation::MaxWeight => Self {
                shift: 0,
                flags: 1,
                ..Self::ZERO
            },
            Observation::Difference => Self {
                shift: 16,
                flags: 1,
                ..Self::ZERO
            },
            Observation::Pair(a, b) => Self {
                const_or: pair_code(a, b),
                ..Self::ZERO
            },
            Observation::OrderStatistic(r) if r < 3 => Self {
                shift: 16 * (r as u8 + 1),
                ..Self::ZERO
            },
            Observation::OrderStatistic(3) => Self {
                shift: 0,
                flags: 1,
                ..Self::ZERO
            },
            Observation::SumClamped => Self {
                shift: 32,
                flags: 1,
                ..Self::ZERO
            },
            Observation::CountAtLeast(_) => Self {
                shift: 48,
                flags: 1,
                ..Self::ZERO
            },
            Observation::SpreadFlag(k) => Self {
                lo: k,
                span: u16::MAX - k,
                flags: 2,
                ..Self::ZERO
            },
            Observation::WithinRange(0) => Self::ZERO,
            Observation::WithinRange(k) => Self {
                lo: 0,
                span: k - 1,
                flags: 2,
                ..Self::ZERO
            },
            Observation::SpreadBand { at_least, below } => {
                let hi = below.checked_sub(1)?;
                if at_least > hi {
                    Self::ZERO
                } else {
                    Self {
                        lo: at_least,
                        span: hi - at_least,
                        flags: 2,
                        ..Self::ZERO
                    }
                }
            }
            _ => return None,
        })
    }

    #[inline(always)]
    fn eval(self, w0: u64, w1: u64, gap: u16) -> u16 {
        let word = if (self.flags & 1) != 0 { w1 } else { w0 };
        let scalar = ((word >> self.shift) as u16) | self.const_or;
        let in_range =
            u16::from(gap.wrapping_sub(self.lo) <= self.span) & u16::from(self.flags >> 1);
        scalar | in_range
    }
}

fn obs_value_tag(obs: Observation) -> u8 {
    match obs {
        Observation::Extrema => 0,
        Observation::MinWeight | Observation::MaxWeight | Observation::OrderStatistic(_) => 1,
        Observation::CountAtLeast(_) => 2,
        Observation::SumClamped => 3,
        Observation::Difference => 4,
        Observation::SpreadFlag(_)
        | Observation::WithinRange(_)
        | Observation::SpreadBand { .. } => 5,
        Observation::SpreadBucket(_) => 6,
        Observation::Pair(..) => 7,
        Observation::Sorted => 0,
    }
}

// Precompiled flat execution plan derived solely from the public graph
// structure at construction/upgrade time. Never affects logical fuel or
// disclosure checks.
enum ExecPlan {
    /// Branchless inline plan for <= 8 endpoint-derived outputs (no buckets).
    EndpointsSmall {
        slots: [EndpointSlot; 8],
        tags: u32,
        len: u8,
    },
    EndpointsOnly {
        outputs: Vec<Observation>,
    },
    /// Outputs are exactly OrderStatistic(0..width) for width <= 64.
    SortedOnly,
    /// Branchless inline plan for width-4 oblivious graphs (<= 16 outputs).
    Oblivious4 {
        slots: [Slot4; 16],
        tags: u64,
        len: u8,
        needs_sort: bool,
        needs_sum: bool,
        count_k: Option<u16>,
    },
    Oblivious {
        needs_extrema: bool,
        needs_sum: bool,
        needs_sort: bool,
        counts: Vec<u16>,
        selected_ranks: Vec<u16>,
        outputs: Vec<OutputOp>,
    },
    Adaptive,
}

#[inline(always)]
fn pack_value_16(obs: Observation, v: Value) -> (u16, u8) {
    match v {
        Value::Extrema(..) => (0, 0),
        Value::Weight(x) => (x, 1),
        Value::Count(x) => (x, 2),
        Value::Sum(x) => (x, 3),
        Value::Difference(x) => (x, 4),
        Value::Flag(b) => (u16::from(b), 5),
        Value::Bucket(x) => (x, 6),
        Value::Pair(..) => {
            let code = match obs {
                Observation::Pair(a, b) => pair_code(a, b),
                _ => 0,
            };
            (code, 7)
        }
    }
}

#[inline(always)]
fn unpack_value_16(payload: u16, tag: u8, lo: u16, hi: u16) -> Value {
    match tag {
        0 => Value::Extrema(lo, hi),
        1 => Value::Weight(payload),
        2 => Value::Count(payload),
        3 => Value::Sum(payload),
        4 => Value::Difference(payload),
        5 => Value::Flag(payload != 0),
        6 => Value::Bucket(payload),
        _ => Value::Pair(
            read_scalar(payload & 3, lo, hi),
            read_scalar((payload >> 2) & 3, lo, hi),
        ),
    }
}

// Every 32-bit Pasco Value (Extrema and Pair(Scalar, Scalar)) is derived from
// the batch's single (lo, hi) pair; every other Value fits in 16 bits. Storing
// (lo, hi) once shrinks Large from 296 B to 168 B and Small from 40 B to 28 B.
#[derive(Clone, Copy)]
#[allow(clippy::large_enum_variant)]
enum ValuesStorage {
    Small {
        lo: u16,
        hi: u16,
        tags: u32,
        data: [u16; 8],
        len: u8,
    },
    Medium {
        lo: u16,
        hi: u16,
        tags: u64,
        data: [u16; 16],
        len: u8,
    },
    Weights {
        weights: [u16; MAX_OUTPUTS],
        len: u8,
    },
    Large {
        lo: u16,
        hi: u16,
        tags: [u64; 4],
        data: [u16; MAX_OUTPUTS],
        len: u8,
    },
}

/// Values computed by one complete evaluation of a `ContractGraph`, stored
/// inline without touching the global allocator.
pub struct GraphValues(ValuesStorage);

impl GraphValues {
    #[inline]
    pub fn get(&self, id: OutputId) -> Option<Value> {
        let idx = id.0;
        match &self.0 {
            ValuesStorage::Small {
                lo,
                hi,
                tags,
                data,
                len,
            } => {
                if idx >= usize::from(*len) {
                    return None;
                }
                let payload = *data.get(idx)?;
                let tag = ((*tags >> (idx * 4)) & 0xF) as u8;
                Some(unpack_value_16(payload, tag, *lo, *hi))
            }
            ValuesStorage::Medium {
                lo,
                hi,
                tags,
                data,
                len,
            } => {
                if idx >= usize::from(*len) {
                    return None;
                }
                let payload = *data.get(idx)?;
                let tag = ((*tags >> (idx * 4)) & 0xF) as u8;
                Some(unpack_value_16(payload, tag, *lo, *hi))
            }
            ValuesStorage::Weights { weights, len } => {
                if idx >= usize::from(*len) {
                    return None;
                }
                Some(Value::Weight(*weights.get(idx)?))
            }
            ValuesStorage::Large {
                lo,
                hi,
                tags,
                data,
                len,
            } => {
                if idx >= usize::from(*len) {
                    return None;
                }
                let payload = *data.get(idx)?;
                let word = *tags.get(idx >> 4)?;
                let tag = ((word >> ((idx & 15) * 4)) & 0xF) as u8;
                Some(unpack_value_16(payload, tag, *lo, *hi))
            }
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        match &self.0 {
            ValuesStorage::Small { len, .. }
            | ValuesStorage::Medium { len, .. }
            | ValuesStorage::Weights { len, .. }
            | ValuesStorage::Large { len, .. } => usize::from(*len),
        }
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

impl PartialEq for GraphValues {
    fn eq(&self, other: &Self) -> bool {
        let n = self.len();
        if n != other.len() {
            return false;
        }
        (0..n).all(|i| self.get(OutputId(i)) == other.get(OutputId(i)))
    }
}

impl Eq for GraphValues {}

impl fmt::Debug for GraphValues {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut list = f.debug_list();
        for i in 0..self.len() {
            if let Some(v) = self.get(OutputId(i)) {
                list.entry(&v);
            }
        }
        list.finish()
    }
}

#[inline(always)]
fn build_values<T: Copy>(
    items: &[T],
    lo: u16,
    hi: u16,
    mut eval: impl FnMut(T) -> Result<(Observation, Value), RunError>,
) -> Result<GraphValues, GraphError> {
    let len = items.len();
    if len <= 8 {
        let mut data = [0u16; 8];
        let mut tags = 0u32;
        for (i, (slot, &item)) in data.iter_mut().zip(items).enumerate() {
            let (obs, val) = eval(item)?;
            let (payload, tag) = pack_value_16(obs, val);
            *slot = payload;
            tags |= u32::from(tag) << (i * 4);
        }
        Ok(GraphValues(ValuesStorage::Small {
            lo,
            hi,
            tags,
            data,
            len: len as u8,
        }))
    } else if len <= 16 {
        let mut data = [0u16; 16];
        let mut tags = 0u64;
        for (i, (slot, &item)) in data.iter_mut().zip(items).enumerate() {
            let (obs, val) = eval(item)?;
            let (payload, tag) = pack_value_16(obs, val);
            *slot = payload;
            tags |= u64::from(tag) << (i * 4);
        }
        Ok(GraphValues(ValuesStorage::Medium {
            lo,
            hi,
            tags,
            data,
            len: len as u8,
        }))
    } else {
        let mut data = [0u16; MAX_OUTPUTS];
        let mut tags = [0u64; 4];
        for (i, (slot, &item)) in data.iter_mut().zip(items).enumerate() {
            let (obs, val) = eval(item)?;
            let (payload, tag) = pack_value_16(obs, val);
            *slot = payload;
            if let Some(word) = tags.get_mut(i >> 4) {
                *word |= u64::from(tag) << ((i & 15) * 4);
            }
        }
        Ok(GraphValues(ValuesStorage::Large {
            lo,
            hi,
            tags,
            data,
            len: len as u8,
        }))
    }
}

// Clears intermediate private node values on every exit path from the general
// interpreter.
struct NodeValues {
    buf: [Value; MAX_NODES],
    len: usize,
}

impl Drop for NodeValues {
    fn drop(&mut self) {
        if let Some(active) = self.buf.get_mut(..self.len) {
            active.fill(Value::Extrema(0, 0));
            std::hint::black_box(active);
        }
    }
}

// Single-pass associative reductions using saturating u16 lanes (uqadd.8h)
// alongside umin.8h / umax.8h / cmhs.8h + sub.8h so all 4 reductions fuse
// into 5 NEON ops per 8 elements with zero register spills.
#[inline]
fn sum_clamped_slice(input: &[u16]) -> u16 {
    let mut acc = [0u16; 32];
    let (blocks, rem) = input.as_chunks::<32>();
    for block in blocks {
        for (s, &x) in acc.iter_mut().zip(block) {
            *s = s.saturating_add(x);
        }
    }
    let mut total: u32 = 0;
    for s in acc {
        total += u32::from(s);
    }
    for &x in rem {
        total += u32::from(x);
    }
    total.min(u32::from(u16::MAX)) as u16
}

#[inline]
fn count_at_least_slice(input: &[u16], threshold: u16) -> u16 {
    let mut count = 0u16;
    for &x in input {
        count = count.wrapping_add(u16::from(x >= threshold));
    }
    count
}

#[inline]
fn extrema_sum_count_slice(input: &[u16], threshold: u16) -> (u16, u16, u16, u16) {
    let mut lo = [u16::MAX; 32];
    let mut hi = [0u16; 32];
    let mut sum = [0u16; 32];
    let mut cnt = [0u16; 32];
    let (blocks, rem) = input.as_chunks::<32>();
    for block in blocks {
        for ((((l, h), s), c), &x) in lo
            .iter_mut()
            .zip(&mut hi)
            .zip(&mut sum)
            .zip(&mut cnt)
            .zip(block)
        {
            *l = (*l).min(x);
            *h = (*h).max(x);
            *s = s.saturating_add(x);
            *c = c.wrapping_add(u16::from(x >= threshold));
        }
    }
    let mut r_lo = u16::MAX;
    let mut r_hi = 0u16;
    let mut r_sum = 0u32;
    let mut r_cnt = 0u16;
    for (((&l, &h), &s), &c) in lo.iter().zip(&hi).zip(&sum).zip(&cnt) {
        r_lo = r_lo.min(l);
        r_hi = r_hi.max(h);
        r_sum += u32::from(s);
        r_cnt = r_cnt.wrapping_add(c);
    }
    for &x in rem {
        r_lo = r_lo.min(x);
        r_hi = r_hi.max(x);
        r_sum += u32::from(x);
        r_cnt = r_cnt.wrapping_add(u16::from(x >= threshold));
    }
    (r_lo, r_hi, r_sum.min(u32::from(u16::MAX)) as u16, r_cnt)
}

#[inline]
fn extrema_sum_slice(input: &[u16]) -> (u16, u16, u16) {
    let mut lo = [u16::MAX; 32];
    let mut hi = [0u16; 32];
    let mut sum = [0u16; 32];
    let (blocks, rem) = input.as_chunks::<32>();
    for block in blocks {
        for (((l, h), s), &x) in lo.iter_mut().zip(&mut hi).zip(&mut sum).zip(block) {
            *l = (*l).min(x);
            *h = (*h).max(x);
            *s = s.saturating_add(x);
        }
    }
    let mut r_lo = u16::MAX;
    let mut r_hi = 0u16;
    let mut r_sum = 0u32;
    for ((&l, &h), &s) in lo.iter().zip(&hi).zip(&sum) {
        r_lo = r_lo.min(l);
        r_hi = r_hi.max(h);
        r_sum += u32::from(s);
    }
    for &x in rem {
        r_lo = r_lo.min(x);
        r_hi = r_hi.max(x);
        r_sum += u32::from(x);
    }
    (r_lo, r_hi, r_sum.min(u32::from(u16::MAX)) as u16)
}

#[inline]
fn extrema_count_slice(input: &[u16], threshold: u16) -> (u16, u16, u16) {
    let mut lo = u16::MAX;
    let mut hi = 0u16;
    let mut count = 0u16;
    for &x in input {
        lo = lo.min(x);
        hi = hi.max(x);
        count = count.wrapping_add(u16::from(x >= threshold));
    }
    (lo, hi, count)
}

#[inline]
fn sum_count_slice(input: &[u16], threshold: u16) -> (u16, u16) {
    let mut sum = [0u16; 32];
    let mut cnt = [0u16; 32];
    let (blocks, rem) = input.as_chunks::<32>();
    for block in blocks {
        for ((s, c), &x) in sum.iter_mut().zip(&mut cnt).zip(block) {
            *s = s.saturating_add(x);
            *c = c.wrapping_add(u16::from(x >= threshold));
        }
    }
    let mut r_sum = 0u32;
    let mut r_cnt = 0u16;
    for (&s, &c) in sum.iter().zip(&cnt) {
        r_sum += u32::from(s);
        r_cnt = r_cnt.wrapping_add(c);
    }
    for &x in rem {
        r_sum += u32::from(x);
        r_cnt = r_cnt.wrapping_add(u16::from(x >= threshold));
    }
    (r_sum.min(u32::from(u16::MAX)) as u16, r_cnt)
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
    interior_ranks: usize,
    single_extrema: bool,
    domain1_id: u64,
    domain1_first: u8,
    domains: Vec<DomainState>,
    nodes: Vec<Node<N>>,
    outputs: Vec<OutputBinding>,
    plan: ExecPlan,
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
                first_output: None,
            });
        }
        let domain1_id = domains.get(1).map_or(0, |d| d.grant.domain.0);
        Ok(Self {
            width,
            max_fuel: grant.max_fuel,
            max_mode: grant.max_mode,
            used_fuel: 0,
            actual_mode: CostMode::Oblivious,
            interior_ranks: 0,
            single_extrema: false,
            domain1_id,
            domain1_first: u8::MAX,
            domains,
            nodes: reserved(MAX_NODES).map_err(|_| GraphError::AllocationFailed)?,
            outputs: reserved(MAX_OUTPUTS).map_err(|_| GraphError::AllocationFailed)?,
            plan: ExecPlan::EndpointsSmall {
                slots: [EndpointSlot::ZERO; 8],
                tags: 0,
                len: 0,
            },
        })
    }

    #[inline(always)]
    pub(crate) fn first_output_at(&self, hint: usize, domain: &DomainId) -> Option<OutputId> {
        if hint == 1 && self.domain1_id == domain.0 {
            return (self.domain1_first != u8::MAX)
                .then_some(OutputId(usize::from(self.domain1_first)));
        }
        self.first_output_slow(hint, domain)
    }

    #[cold]
    #[inline(never)]
    fn first_output_slow(&self, hint: usize, domain: &DomainId) -> Option<OutputId> {
        if let Some(d) = self.domains.get(hint)
            && d.grant.domain == *domain
        {
            return d.first_output;
        }
        self.output_for(domain)
    }

    fn rebuild_plan(&mut self) -> Result<(), GraphError> {
        if self.actual_mode == CostMode::Adaptive {
            self.plan = ExecPlan::Adaptive;
            return Ok(());
        }
        let all_endpoints = self.outputs.iter().all(|b| {
            self.nodes
                .get(b.node.0)
                .is_some_and(|n| n.obs.is_endpoint_derived())
        });
        if all_endpoints {
            if self.outputs.len() <= 8 {
                let mut slots = [EndpointSlot::ZERO; 8];
                let mut tags = 0u32;
                let mut ok = true;
                for (i, (dst, b)) in slots.iter_mut().zip(&self.outputs).enumerate() {
                    if let Some(n) = self.nodes.get(b.node.0)
                        && let Some(spec) = EndpointSlot::from_obs(n.obs)
                    {
                        *dst = spec;
                        tags |= u32::from(obs_value_tag(n.obs)) << (i * 4);
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    self.plan = ExecPlan::EndpointsSmall {
                        slots,
                        tags,
                        len: self.outputs.len() as u8,
                    };
                    return Ok(());
                }
            }
            let mut outputs =
                reserved(self.outputs.len()).map_err(|_| GraphError::AllocationFailed)?;
            for b in &self.outputs {
                if let Some(n) = self.nodes.get(b.node.0) {
                    outputs.push(n.obs);
                }
            }
            self.plan = ExecPlan::EndpointsOnly { outputs };
            return Ok(());
        }

        if self.width <= MAX_OUTPUTS
            && self.outputs.len() == self.width
            && self.outputs.iter().enumerate().all(|(i, b)| {
                self.nodes
                    .get(b.node.0)
                    .is_some_and(|n| n.obs == Observation::OrderStatistic(i as u16))
            })
        {
            self.plan = ExecPlan::SortedOnly;
            return Ok(());
        }

        if self.width == 4 && self.outputs.len() <= 16 {
            let mut slots = [Slot4::ZERO; 16];
            let mut tags = 0u64;
            let mut needs_sort = false;
            let mut needs_sum = false;
            let mut count_k: Option<u16> = None;
            let mut ok = true;
            for (i, (dst, b)) in slots.iter_mut().zip(&self.outputs).enumerate() {
                let Some(obs) = self.nodes.get(b.node.0).map(|n| n.obs) else {
                    ok = false;
                    break;
                };
                if let Observation::CountAtLeast(k) = obs {
                    if let Some(prev) = count_k {
                        if prev != k {
                            ok = false;
                            break;
                        }
                    } else {
                        count_k = Some(k);
                    }
                }
                if matches!(obs, Observation::OrderStatistic(1 | 2)) {
                    needs_sort = true;
                }
                if matches!(obs, Observation::SumClamped) {
                    needs_sum = true;
                }
                if let Some(spec) = Slot4::from_obs(obs) {
                    *dst = spec;
                    tags |= u64::from(obs_value_tag(obs)) << (i * 4);
                } else {
                    ok = false;
                    break;
                }
            }
            if ok {
                self.plan = ExecPlan::Oblivious4 {
                    slots,
                    tags,
                    len: self.outputs.len() as u8,
                    needs_sort,
                    needs_sum,
                    count_k,
                };
                return Ok(());
            }
        }

        let mut unique_interior = 0usize;
        let mut seen_ranks: [u16; MAX_OUTPUTS] = [0; MAX_OUTPUTS];
        for b in &self.outputs {
            if let Some(Node {
                obs: Observation::OrderStatistic(r),
                ..
            }) = self.nodes.get(b.node.0)
                && rank::interior(self.width, *r)
                && !seen_ranks
                    .get(..unique_interior)
                    .is_some_and(|s| s.contains(r))
                && let Some(slot) = seen_ranks.get_mut(unique_interior)
            {
                *slot = *r;
                unique_interior += 1;
            }
        }
        let needs_sort = rank::use_native_network(self.width, unique_interior);

        let mut needs_extrema = false;
        let mut needs_sum = false;
        let mut counts: Vec<u16> = Vec::new();
        let mut selected_ranks: Vec<u16> = Vec::new();
        let mut outputs = reserved(self.outputs.len()).map_err(|_| GraphError::AllocationFailed)?;

        for b in &self.outputs {
            let Some(obs) = self.nodes.get(b.node.0).map(|n| n.obs) else {
                continue;
            };
            let op = match obs {
                Observation::SumClamped => {
                    needs_sum = true;
                    OutputOp::SumClamped
                }
                Observation::CountAtLeast(k) => {
                    let idx = if let Some(pos) = counts.iter().position(|&c| c == k) {
                        pos
                    } else {
                        counts
                            .try_reserve(1)
                            .map_err(|_| GraphError::AllocationFailed)?;
                        counts.push(k);
                        counts.len() - 1
                    };
                    OutputOp::CountAtLeast(idx as u8)
                }
                Observation::OrderStatistic(r) => {
                    if needs_sort {
                        OutputOp::Rank(r)
                    } else if r == 0 {
                        needs_extrema = true;
                        OutputOp::Endpoint(Observation::MinWeight)
                    } else if usize::from(r) + 1 == self.width {
                        needs_extrema = true;
                        OutputOp::Endpoint(Observation::MaxWeight)
                    } else {
                        let idx = if let Some(pos) = selected_ranks.iter().position(|&s| s == r) {
                            pos
                        } else {
                            selected_ranks
                                .try_reserve(1)
                                .map_err(|_| GraphError::AllocationFailed)?;
                            selected_ranks.push(r);
                            selected_ranks.len() - 1
                        };
                        OutputOp::SelectedRank(idx as u8)
                    }
                }
                other => {
                    needs_extrema = true;
                    OutputOp::Endpoint(other)
                }
            };
            outputs.push(op);
        }

        self.plan = ExecPlan::Oblivious {
            needs_extrema,
            needs_sum,
            needs_sort,
            counts,
            selected_ranks,
            outputs,
        };
        Ok(())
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

    /// Select a zero-based ascending rank, counting duplicate weights separately.
    pub fn add_order_statistic(&mut self, rank: u16) -> Result<NodeId, GraphError> {
        self.add_compute(ComputeKernel::OrderStatistic(rank))
    }

    /// Count readings greater than or equal to the threshold.
    pub fn add_count_at_least(&mut self, threshold: u16) -> Result<NodeId, GraphError> {
        self.add_compute(ComputeKernel::CountAtLeast(threshold))
    }

    /// Sum readings with saturation at u16::MAX.
    pub fn add_sum_clamped(&mut self) -> Result<NodeId, GraphError> {
        self.add_compute(ComputeKernel::SumClamped)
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
        let (obs, mode, cost) = kernel.properties(self.width)?;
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
        // Only compute nodes change this flag. Any second root, even
        // when unbound, permanently disables the single-root path.
        self.single_extrema = id.0 == 0 && obs == Observation::Extrema;
        self.used_fuel = needed;
        if let Observation::OrderStatistic(k) = obs {
            self.interior_ranks += usize::from(rank::interior(self.width, k));
        }
        if mode == CostMode::Adaptive {
            self.actual_mode = CostMode::Adaptive;
            self.plan = ExecPlan::Adaptive;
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
        let id = OutputId(self.outputs.len());
        let state_mut = self
            .domains
            .get_mut(domain_index)
            .ok_or(GraphError::UnknownDomain)?;
        state_mut.disclosed = combined;
        state_mut.used_quota = used;
        state_mut.first_output.get_or_insert(id);
        if domain_index == 1 && self.domain1_first == u8::MAX {
            self.domain1_first = id.0 as u8;
        }
        self.outputs.push(OutputBinding {
            node,
            domain_index,
            quota,
        });
        self.rebuild_plan()?;
        Ok(id)
    }

    /// Execute the entire graph once in topological order. Oblivious graphs
    /// reserve the entire graph's fuel up front so refusal cannot depend on
    /// input values.
    #[inline]
    pub fn run(&self, input: &[u16; N], fuel: &mut Fuel) -> Result<GraphValues, GraphError> {
        self.execute(input, None, fuel)
    }

    /// Execute the entire graph using a reusable host-owned arena for zero
    /// global-allocator scratch traffic.
    #[inline]
    pub fn run_in(
        &self,
        input: &[u16; N],
        arena: &mut Arena,
        fuel: &mut Fuel,
    ) -> Result<GraphValues, GraphError> {
        self.execute(input, Some(arena), fuel)
    }

    #[inline(always)]
    pub(crate) fn execute(
        &self,
        input: &[u16],
        arena: Option<&mut Arena>,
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
        match &self.plan {
            ExecPlan::EndpointsSmall { slots, tags, len } => {
                fuel.reserve(self.used_fuel).map_err(RunError::from)?;
                if *len == 0 {
                    return Ok(GraphValues(ValuesStorage::Small {
                        lo: 0,
                        hi: 0,
                        tags: 0,
                        data: [0u16; 8],
                        len: 0,
                    }));
                }
                let (lo, hi) = crate::proof::spread::extrema_slice(input)?;
                let gap = hi.wrapping_sub(lo);
                // `[lo, hi, gap, 0]`: shift 0/16/32 selects scalar, shift 48 gives 0.
                let packed = u64::from(lo) | (u64::from(hi) << 16) | (u64::from(gap) << 32);
                let [s0, s1, s2, s3, s4, s5, s6, s7] = *slots;
                let data = if *len <= 4 {
                    [
                        s0.eval(packed, gap),
                        s1.eval(packed, gap),
                        s2.eval(packed, gap),
                        s3.eval(packed, gap),
                        0,
                        0,
                        0,
                        0,
                    ]
                } else {
                    [
                        s0.eval(packed, gap),
                        s1.eval(packed, gap),
                        s2.eval(packed, gap),
                        s3.eval(packed, gap),
                        s4.eval(packed, gap),
                        s5.eval(packed, gap),
                        s6.eval(packed, gap),
                        s7.eval(packed, gap),
                    ]
                };
                Ok(GraphValues(ValuesStorage::Small {
                    lo,
                    hi,
                    tags: *tags,
                    data,
                    len: *len,
                }))
            }
            ExecPlan::Oblivious4 {
                slots,
                tags,
                len,
                needs_sort,
                needs_sum,
                count_k,
            } => {
                fuel.reserve(self.used_fuel).map_err(RunError::from)?;
                let &[a, b, c, d] = input else {
                    return Err(GraphError::InvalidWidth);
                };
                let [s0, s1, s2, s3] = if *needs_sort {
                    rank::sort4([a, b, c, d])
                } else {
                    let lo = a.min(b).min(c.min(d));
                    let hi = a.max(b).max(c.max(d));
                    [lo, 0, 0, hi]
                };
                let gap = s3.wrapping_sub(s0);
                let sum = if *needs_sum {
                    (u32::from(a) + u32::from(b) + u32::from(c) + u32::from(d))
                        .min(u32::from(u16::MAX)) as u16
                } else {
                    0
                };
                let count0 = match *count_k {
                    Some(k) => {
                        u16::from(a >= k)
                            + u16::from(b >= k)
                            + u16::from(c >= k)
                            + u16::from(d >= k)
                    }
                    None => 0,
                };
                let w0: u64 = (u64::from(s0) << 16) | (u64::from(s1) << 32) | (u64::from(s2) << 48);
                let w1: u64 = u64::from(s3)
                    | (u64::from(gap) << 16)
                    | (u64::from(sum) << 32)
                    | (u64::from(count0) << 48);
                let [
                    p0,
                    p1,
                    p2,
                    p3,
                    p4,
                    p5,
                    p6,
                    p7,
                    p8,
                    p9,
                    p10,
                    p11,
                    p12,
                    p13,
                    p14,
                    p15,
                ] = *slots;
                if *len <= 8 {
                    let data = [
                        p0.eval(w0, w1, gap),
                        p1.eval(w0, w1, gap),
                        p2.eval(w0, w1, gap),
                        p3.eval(w0, w1, gap),
                        p4.eval(w0, w1, gap),
                        p5.eval(w0, w1, gap),
                        p6.eval(w0, w1, gap),
                        p7.eval(w0, w1, gap),
                    ];
                    Ok(GraphValues(ValuesStorage::Small {
                        lo: s0,
                        hi: s3,
                        tags: *tags as u32,
                        data,
                        len: *len,
                    }))
                } else if *len <= 10 {
                    let data = [
                        p0.eval(w0, w1, gap),
                        p1.eval(w0, w1, gap),
                        p2.eval(w0, w1, gap),
                        p3.eval(w0, w1, gap),
                        p4.eval(w0, w1, gap),
                        p5.eval(w0, w1, gap),
                        p6.eval(w0, w1, gap),
                        p7.eval(w0, w1, gap),
                        p8.eval(w0, w1, gap),
                        p9.eval(w0, w1, gap),
                        0,
                        0,
                        0,
                        0,
                        0,
                        0,
                    ];
                    Ok(GraphValues(ValuesStorage::Medium {
                        lo: s0,
                        hi: s3,
                        tags: *tags,
                        data,
                        len: *len,
                    }))
                } else {
                    let data = [
                        p0.eval(w0, w1, gap),
                        p1.eval(w0, w1, gap),
                        p2.eval(w0, w1, gap),
                        p3.eval(w0, w1, gap),
                        p4.eval(w0, w1, gap),
                        p5.eval(w0, w1, gap),
                        p6.eval(w0, w1, gap),
                        p7.eval(w0, w1, gap),
                        p8.eval(w0, w1, gap),
                        p9.eval(w0, w1, gap),
                        p10.eval(w0, w1, gap),
                        p11.eval(w0, w1, gap),
                        p12.eval(w0, w1, gap),
                        p13.eval(w0, w1, gap),
                        p14.eval(w0, w1, gap),
                        p15.eval(w0, w1, gap),
                    ];
                    Ok(GraphValues(ValuesStorage::Medium {
                        lo: s0,
                        hi: s3,
                        tags: *tags,
                        data,
                        len: *len,
                    }))
                }
            }
            ExecPlan::SortedOnly => {
                fuel.reserve(self.used_fuel).map_err(RunError::from)?;
                let weights = if let Some(full) = input.first_chunk::<MAX_OUTPUTS>() {
                    rank::sort64_full(full)
                } else {
                    let mut w = [u16::MAX; MAX_OUTPUTS];
                    rank::sort_into(input, &mut w)?;
                    w
                };
                Ok(GraphValues(ValuesStorage::Weights {
                    weights,
                    len: self.width as u8,
                }))
            }
            ExecPlan::EndpointsOnly { outputs } => {
                fuel.reserve(self.used_fuel).map_err(RunError::from)?;
                self.execute_endpoints_general(input, outputs)
            }
            ExecPlan::Oblivious {
                needs_extrema,
                needs_sum,
                needs_sort,
                counts,
                selected_ranks,
                outputs,
            } => {
                fuel.reserve(self.used_fuel).map_err(RunError::from)?;
                self.execute_oblivious_general(
                    input,
                    arena,
                    *needs_extrema,
                    *needs_sum,
                    *needs_sort,
                    counts,
                    selected_ranks,
                    outputs,
                )
            }
            ExecPlan::Adaptive => self.evaluate_nodes(input, arena, fuel),
        }
    }

    #[cold]
    #[inline(never)]
    fn execute_endpoints_general(
        &self,
        input: &[u16],
        outputs: &[Observation],
    ) -> Result<GraphValues, GraphError> {
        if outputs.is_empty() {
            return Ok(GraphValues(ValuesStorage::Small {
                lo: 0,
                hi: 0,
                tags: 0,
                data: [0u16; 8],
                len: 0,
            }));
        }
        let (lo, hi) = crate::proof::spread::extrema_slice(input)?;
        let gap = hi.wrapping_sub(lo);
        build_values(outputs, lo, hi, |obs| {
            let val = obs
                .evaluate_endpoints_gap(lo, hi, gap)
                .ok_or(RunError::InvalidProgram)?;
            Ok((obs, val))
        })
    }

    #[cold]
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn execute_oblivious_general(
        &self,
        input: &[u16],
        mut arena: Option<&mut Arena>,
        needs_extrema: bool,
        needs_sum: bool,
        needs_sort: bool,
        counts: &[u16],
        selected_ranks: &[u16],
        outputs: &[OutputOp],
    ) -> Result<GraphValues, GraphError> {
        let sorted = if needs_sort {
            Some(rank::Sorted::new(input)?)
        } else {
            None
        };

        let mut lo = 0u16;
        let mut hi = 0u16;
        let mut sum = 0u16;
        let mut count_vals = [0u16; MAX_OUTPUTS];
        let mut count_start = 0usize;

        if let Some(ref s) = sorted {
            if needs_extrema {
                lo = s.get(0)?;
                hi = s.get((self.width - 1) as u16)?;
            }
            if needs_sum && let Some(&k0) = counts.first() {
                let (s_val, c0) = sum_count_slice(input, k0);
                sum = s_val;
                if let Some(slot) = count_vals.first_mut() {
                    *slot = c0;
                }
                count_start = 1;
            } else if needs_sum {
                sum = sum_clamped_slice(input);
            }
        } else {
            match (needs_extrema, needs_sum, counts.first()) {
                (true, true, Some(&k0)) => {
                    let (l, h, s_val, c0) = extrema_sum_count_slice(input, k0);
                    lo = l;
                    hi = h;
                    sum = s_val;
                    if let Some(slot) = count_vals.first_mut() {
                        *slot = c0;
                    }
                    count_start = 1;
                }
                (true, true, None) => {
                    let (l, h, s_val) = extrema_sum_slice(input);
                    lo = l;
                    hi = h;
                    sum = s_val;
                }
                (true, false, Some(&k0)) => {
                    let (l, h, c0) = extrema_count_slice(input, k0);
                    lo = l;
                    hi = h;
                    if let Some(slot) = count_vals.first_mut() {
                        *slot = c0;
                    }
                    count_start = 1;
                }
                (true, false, None) => {
                    let (l, h) = crate::proof::spread::extrema_slice(input)?;
                    lo = l;
                    hi = h;
                }
                (false, true, Some(&k0)) => {
                    let (s_val, c0) = sum_count_slice(input, k0);
                    sum = s_val;
                    if let Some(slot) = count_vals.first_mut() {
                        *slot = c0;
                    }
                    count_start = 1;
                }
                (false, true, None) => {
                    sum = sum_clamped_slice(input);
                }
                (false, false, _) => {}
            }
        }

        if let (Some(dst_rem), Some(src_rem)) =
            (count_vals.get_mut(count_start..), counts.get(count_start..))
        {
            for (dst, &k) in dst_rem.iter_mut().zip(src_rem) {
                *dst = count_at_least_slice(input, k);
            }
        }

        let mut rank_vals = [0u16; MAX_OUTPUTS];
        for (dst, &r) in rank_vals.iter_mut().zip(selected_ranks) {
            *dst = rank::select_in(input, arena.as_deref_mut(), r)?;
        }

        let gap = hi.wrapping_sub(lo);
        let sorted_slice = sorted.as_ref().map(|s| s.as_slice(self.width));
        build_values(outputs, lo, hi, |op| match op {
            OutputOp::Endpoint(obs) => {
                let val = obs
                    .evaluate_endpoints_gap(lo, hi, gap)
                    .ok_or(RunError::InvalidProgram)?;
                Ok((obs, val))
            }
            OutputOp::Rank(r) => sorted_slice
                .and_then(|s| s.get(usize::from(r)))
                .copied()
                .map(|w| (Observation::OrderStatistic(r), Value::Weight(w)))
                .ok_or(RunError::InvalidProgram),
            OutputOp::SelectedRank(idx) => rank_vals
                .get(usize::from(idx))
                .copied()
                .map(|w| (Observation::MinWeight, Value::Weight(w)))
                .ok_or(RunError::InvalidProgram),
            OutputOp::CountAtLeast(idx) => count_vals
                .get(usize::from(idx))
                .copied()
                .map(|c| (Observation::CountAtLeast(0), Value::Count(c)))
                .ok_or(RunError::InvalidProgram),
            OutputOp::SumClamped => Ok((Observation::SumClamped, Value::Sum(sum))),
        })
    }

    #[cold]
    #[inline(never)]
    fn evaluate_nodes(
        &self,
        input: &[u16],
        mut arena: Option<&mut Arena>,
        fuel: &mut Fuel,
    ) -> Result<GraphValues, GraphError> {
        // For oblivious graphs, verify the full fuel budget before reading
        // any input so a partial-graph refusal cannot leak intermediate state.
        let mut inner_fuel = if self.actual_mode == CostMode::Oblivious {
            fuel.reserve(self.used_fuel).map_err(RunError::from)?;
            Some(Fuel::new(self.used_fuel))
        } else {
            None
        };
        // Adaptive programs must charge each node before reading its input.
        // Oblivious graphs already paid up front, so all rank nodes can
        // share a single fixed network when the public shape warrants one.
        let sorted = if inner_fuel.is_some() && rank::use_network(self.width, self.interior_ranks) {
            Some(rank::Sorted::new(input)?)
        } else {
            None
        };
        let active_fuel = inner_fuel.as_mut().unwrap_or(fuel);

        // Only the prefix ending before the current node is readable.
        // Drop clears all populated node values before returning.
        let mut values = NodeValues {
            buf: [Value::Extrema(0, 0); MAX_NODES],
            len: 0,
        };
        let mut lo = 0u16;
        let mut hi = 0u16;
        for (idx, node) in self.nodes.iter().enumerate() {
            let value = match &node.kind {
                NodeKind::Compute(kernel) => {
                    kernel.execute(input, arena.as_deref_mut(), sorted.as_ref(), active_fuel)?
                }
                NodeKind::Project { parent, projection } => {
                    let parent_value = values
                        .buf
                        .get(..idx)
                        .and_then(|prior| prior.get(parent.0))
                        .copied()
                        .ok_or(RunError::InvalidProgram)?;
                    projection
                        .apply_admitted(node.obs, parent_value)
                        .ok_or(RunError::InvalidProgram)?
                }
            };
            if let Value::Extrema(l, h) = value {
                lo = l;
                hi = h;
            }
            *values.buf.get_mut(idx).ok_or(RunError::InvalidProgram)? = value;
            values.len = idx + 1;
        }

        let computed = values
            .buf
            .get(..self.nodes.len())
            .ok_or(RunError::InvalidProgram)?;
        build_values(&self.outputs, lo, hi, |binding| {
            let obs = self
                .nodes
                .get(binding.node.0)
                .map(|n| n.obs)
                .ok_or(RunError::InvalidProgram)?;
            let val = computed
                .get(binding.node.0)
                .copied()
                .ok_or(RunError::InvalidProgram)?;
            Ok((obs, val))
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fused_output_stores_match_the_derivation_paths_for_every_gap() {
        use Projection::*;
        let domain = DomainId::fresh();
        let mut graph = ContractGraph::<2>::new(GraphGrant {
            max_mode: CostMode::Oblivious,
            max_fuel: 8,
            domains: vec![DomainGrant {
                domain: domain.clone(),
                max_disclosure: InfoClass::Extrema,
                max_quota: 0,
            }],
        })
        .unwrap();
        let root = graph.add_extrema().unwrap();
        let diff = graph.project(root, Diff).unwrap();
        let flag = graph.project(diff, Threshold(10)).unwrap();
        let within = graph.project(flag, Not).unwrap();
        let mut nodes = vec![
            root,
            diff,
            flag,
            within,
            graph.project(within, Not).unwrap(),
        ];
        for projection in [
            Min,
            Max,
            Bucket(1),
            Bucket(u16::MAX),
            Threshold(0),
            Threshold(u16::MAX),
            And {
                at_least: 10,
                below: 20,
            },
        ] {
            nodes.push(graph.project(root, projection).unwrap());
        }
        for a in [Scalar::Min, Scalar::Max, Scalar::Diff] {
            for b in [Scalar::Min, Scalar::Max, Scalar::Diff] {
                let pair = graph.project(root, Pair(a, b)).unwrap();
                let copy = graph.project(pair, Identity).unwrap();
                nodes.extend([
                    copy,
                    graph.project(copy, First).unwrap(),
                    graph.project(copy, Second).unwrap(),
                ]);
            }
        }
        // Output order and repeats are independent of node order.
        nodes.push(diff);
        for node in nodes.into_iter().rev() {
            graph.bind_output(node, &domain, 0).unwrap();
        }
        assert!(graph.single_extrema);
        for gap in 0..=u16::MAX {
            let input = [u16::MAX, u16::MAX - gap];
            let mut fuel = Fuel::new(8);
            let fused = graph.run(&input, &mut fuel).unwrap();
            let interpreted = graph.evaluate_nodes(&input, None, &mut fuel).unwrap();
            assert_eq!(fused, interpreted);
            assert_eq!(fuel.remaining(), 0);
        }
        // Even an unobserved second root must run and be fully charged.
        graph.add_extrema().unwrap();
        assert!(!graph.single_extrema);
        let mut short = Fuel::new(7);
        assert!(graph.run(&[0, 1], &mut short).is_err());
        assert_eq!(short.remaining(), 7);
        let mut full = Fuel::new(8);
        graph.run(&[0, 1], &mut full).unwrap();
        assert_eq!(full.remaining(), 0);
    }

    #[test]
    fn info_class_satisfies_bounded_join_semilattice_axioms() {
        let all = [
            InfoClass::Nothing,
            InfoClass::Sorted,
            InfoClass::OrderStatistic(0),
            InfoClass::OrderStatistic(1),
            InfoClass::CountAtLeast(10),
            InfoClass::CountAtLeast(20),
            InfoClass::SumClamped,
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
            assert_eq!(a.join(InfoClass::Sorted), InfoClass::Sorted);
            assert!(InfoClass::Nothing.is_within(a));
            assert!(a.is_within(InfoClass::Sorted));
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

    #[test]
    fn every_exec_plan_matches_reference_evaluator_and_fuel() {
        use Projection::*;

        fn check_graph(graph: &ContractGraph<0>, inputs: &[Vec<u16>]) {
            let mut arena = Arena::try_new(graph.width()).unwrap();
            let work = graph.total_fuel();
            for input in inputs {
                let mut f_fast = Fuel::new(work + 17);
                let mut f_ref = Fuel::new(work + 17);
                let fast = graph.execute(input, Some(&mut arena), &mut f_fast).unwrap();
                let reference = graph
                    .evaluate_nodes(input, Some(&mut arena), &mut f_ref)
                    .unwrap();
                assert_eq!(
                    fast,
                    reference,
                    "output mismatch at width={}",
                    graph.width()
                );
                assert_eq!(
                    f_fast.remaining(),
                    f_ref.remaining(),
                    "fuel mismatch at width={}",
                    graph.width()
                );
                // Stack fallback without Arena must also agree bit-for-bit.
                let mut f_stack = Fuel::new(work + 17);
                let stack = graph.execute(input, None, &mut f_stack).unwrap();
                assert_eq!(stack, reference);
                assert_eq!(f_stack.remaining(), f_ref.remaining());
            }
        }

        fn make_graph(width: usize, max_fuel: usize) -> (ContractGraph<0>, DomainId) {
            let domain = DomainId::fresh();
            let g = ContractGraph::<0>::with_width(
                width,
                GraphGrant {
                    max_mode: CostMode::Oblivious,
                    max_fuel,
                    domains: vec![DomainGrant {
                        domain: domain.clone(),
                        max_disclosure: InfoClass::Sorted,
                        max_quota: 0,
                    }],
                },
            )
            .unwrap();
            (g, domain)
        }

        // 1. EndpointsSmall: len = 0, len = 2, len = 4, len = 8 with Extrema, Pair,
        //    WithinRange(0), SpreadFlag(u16::MAX), SpreadBand, Min, Max, Diff.
        for count in [0usize, 2, 4, 8] {
            let (mut g, d) = make_graph(16, 256);
            let root = g.add_extrema().unwrap();
            let t0 = g.project(root, Threshold(0)).unwrap();
            let ops = [
                g.project(root, Diff).unwrap(),
                g.project(root, Threshold(10)).unwrap(),
                g.project(root, Pair(Scalar::Min, Scalar::Diff)).unwrap(),
                g.project(t0, Not).unwrap(), // WithinRange(0)
                root,
                g.project(root, Min).unwrap(),
                g.project(root, Max).unwrap(),
                g.project(
                    root,
                    And {
                        at_least: 5,
                        below: 15,
                    },
                )
                .unwrap(),
            ];
            for &node in &ops[..count] {
                g.bind_output(node, &d, 0).unwrap();
            }
            assert!(matches!(g.plan, ExecPlan::EndpointsSmall { .. }));
            check_graph(
                &g,
                &[
                    vec![0; 16],
                    vec![u16::MAX; 16],
                    (0..16).map(|i| 100 + i).collect(),
                    (0..16).map(|i| if i == 7 { 0 } else { u16::MAX }).collect(),
                    (0..16).map(|i| if i == 3 { 10 } else { 0 }).collect(),
                ],
            );
        }

        // 2. EndpointsOnly (SpreadBucket + >8 outputs exercising Medium & Large).
        {
            let (mut g, d) = make_graph(12, 256);
            let root = g.add_extrema().unwrap();
            let b1 = g.project(root, Bucket(1)).unwrap();
            let b7 = g.project(root, Bucket(7)).unwrap();
            let p = g.project(root, Pair(Scalar::Max, Scalar::Min)).unwrap();
            let f = g.project(root, Threshold(10)).unwrap();
            for i in 0..20 {
                let node = match i % 5 {
                    0 => root,
                    1 => b1,
                    2 => b7,
                    3 => p,
                    _ => f,
                };
                g.bind_output(node, &d, 0).unwrap();
            }
            assert!(matches!(g.plan, ExecPlan::EndpointsOnly { .. }));
            check_graph(
                &g,
                &[
                    vec![0; 12],
                    vec![u16::MAX; 12],
                    (0..12).map(|i| i * 3).collect(),
                    (0..12).map(|i| if i == 0 { 0 } else { u16::MAX }).collect(),
                ],
            );
        }

        // 3. SortedOnly across all width classes (1..=64).
        for &w in &[1usize, 2, 4, 5, 8, 9, 16, 17, 31, 32, 33, 48, 63, 64] {
            let (mut g, d) = make_graph(w, 200_000);
            for r in 0..w {
                let n = g.add_order_statistic(r as u16).unwrap();
                g.bind_output(n, &d, 0).unwrap();
            }
            assert!(matches!(g.plan, ExecPlan::SortedOnly));
            let mut state = 0x1357_9BDFu32;
            let rand: Vec<u16> = (0..w)
                .map(|_| {
                    state = state.wrapping_mul(1664525).wrapping_add(1013904223);
                    (state >> 16) as u16
                })
                .collect();
            check_graph(
                &g,
                &[
                    vec![0; w],
                    vec![u16::MAX; w],
                    (0..w).rev().map(|i| i as u16).collect(),
                    rand,
                ],
            );
        }

        // 4. Oblivious4: Small (<=8), Harvest-like (9..=10), and Medium (11..=16).
        for total_out in [5usize, 9, 14] {
            let (mut g, d) = make_graph(4, 2000);
            let root = g.add_extrema().unwrap();
            let s0 = g.add_order_statistic(0).unwrap();
            let s1 = g.add_order_statistic(1).unwrap();
            let s2 = g.add_order_statistic(2).unwrap();
            let s3 = g.add_order_statistic(3).unwrap();
            let cnt = g.add_count_at_least(50).unwrap();
            let sum = g.add_sum_clamped().unwrap();
            let flag = g.project(root, Threshold(10)).unwrap();
            let t0 = g.project(root, Threshold(0)).unwrap();
            let wr0 = g.project(t0, Not).unwrap();
            let pair = g.project(root, Pair(Scalar::Diff, Scalar::Max)).unwrap();
            let band = g
                .project(
                    root,
                    And {
                        at_least: 10,
                        below: 100,
                    },
                )
                .unwrap();
            let seq = [
                s0, s1, s2, s3, s3, s2, cnt, sum, flag, wr0, pair, band, root, cnt,
            ];
            for &node in &seq[..total_out] {
                g.bind_output(node, &d, 0).unwrap();
            }
            assert!(matches!(g.plan, ExecPlan::Oblivious4 { .. }));
            check_graph(
                &g,
                &[
                    vec![0, 0, 0, 0],
                    vec![u16::MAX, u16::MAX, u16::MAX, u16::MAX],
                    vec![50, 49, 51, 50],
                    vec![40_000, 30_000, 10, 5],
                    vec![100, 10, 90, 20],
                ],
            );
        }

        // 5. Oblivious general: multi-threshold counts, TopK + reductions,
        //    byte-split OrderStatistic at 65, 128, 257, 1024.
        for &w in &[15usize, 64, 65, 128, 257] {
            let (mut g, d) = make_graph(w, 200_000);
            let root = g.add_extrema().unwrap();
            let sum = g.add_sum_clamped().unwrap();
            let c1 = g.add_count_at_least(100).unwrap();
            let c2 = g.add_count_at_least(30_000).unwrap();
            let med = g.add_order_statistic((w / 2) as u16).unwrap();
            let pair = g.project(root, Pair(Scalar::Min, Scalar::Max)).unwrap();
            for node in [root, sum, c1, c2, med, pair] {
                g.bind_output(node, &d, 0).unwrap();
            }
            assert!(matches!(g.plan, ExecPlan::Oblivious { .. }));
            let mut st = 0xCAFE_1234u32 ^ (w as u32);
            let rand: Vec<u16> = (0..w)
                .map(|_| {
                    st = st.wrapping_mul(1664525).wrapping_add(1013904223);
                    (st >> 16) as u16
                })
                .collect();
            check_graph(&g, &[vec![0; w], vec![u16::MAX; w], rand]);
        }
    }
}
