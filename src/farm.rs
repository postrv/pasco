//! A trusted host for a private weigh-in. The guest language has no I/O.

mod input;
pub(crate) use input::GraphInput;
pub use input::RuntimeBatch;
mod service;
pub use service::{PrivateGraphService, PrivateServiceRun};

use std::fmt;
use std::sync::{
    Arc,
    atomic::{AtomicBool, AtomicU64, Ordering},
};

use crate::contract::{
    Contract, ContractSpec, CostMode, DeriveError, Effects, Observation, Projection, Value,
};
use crate::evolution::ProofService;
use crate::graph::{
    ContractGraph, DomainGrant, DomainId, GraphError, GraphGrant, GraphValues, InfoClass, NodeId,
    OutputId,
};
use crate::memory::Arena;
use crate::proof::{
    MAX_WIDTH, ProofError, RunError, SelectionContract, reserved, spread::Checked as Certified,
};
use crate::spread::{Checked, Oblivious, THRESHOLD, at_least_ten, sealed::Mode};
use crate::tags::Flock;
use crate::{Extrema4, Fuel, OutOfFuel, Verified};

/// An opaque destination issued by a particular noticeboard.
#[derive(Clone)]
pub struct BoardId(Arc<()>);

impl PartialEq for BoardId {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for BoardId {}

impl fmt::Debug for BoardId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("BoardId(<opaque>)")
    }
}

#[derive(Clone)]
pub enum Disclosure {
    Private,
    /// May release one flag to this board, across all evaluations of this batch.
    ReviewFlag(BoardId),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct BatchId(u64);

static NEXT_BATCH_ID: AtomicU64 = AtomicU64::new(1);

impl BatchId {
    fn fresh() -> Self {
        Self(NEXT_BATCH_ID.fetch_add(1, Ordering::Relaxed))
    }
}

struct Batch {
    id: BatchId,
    disclosure: Disclosure,
    released: AtomicBool,
}

impl Batch {
    fn new(disclosure: Disclosure) -> Arc<Self> {
        Arc::new(Self {
            id: BatchId::fresh(),
            disclosure,
            released: AtomicBool::new(false),
        })
    }
}

/// The owner attaches a disclosure rule when supplying the readings.
pub struct WeighIn<const N: usize = 4> {
    kg: Box<[u16; N]>,
    batch: Arc<Batch>,
}

impl<const N: usize> Drop for WeighIn<N> {
    fn drop(&mut self) {
        crate::memory::clear(self.kg.as_mut_slice());
    }
}

/// The verified range. Only the batch owner can inspect its endpoints.
pub struct Finding {
    range: (u16, u16),
    batch: Arc<Batch>,
}

/// A certified threshold result carrying the original disclosure rule.
pub struct Review {
    flag: bool,
    batch: Arc<Batch>,
}

/// Read access to one batch. Allocation identity distinguishes even identical inputs.
pub struct OwnerKey(Arc<Batch>);

impl OwnerKey {
    pub fn read(&self, finding: &Finding) -> Option<(u16, u16)> {
        Arc::ptr_eq(&self.0, &finding.batch).then_some(finding.range)
    }

    pub fn read_review(&self, review: &Review) -> Option<bool> {
        Arc::ptr_eq(&self.0, &review.batch).then_some(review.flag)
    }

    pub fn read_selection<T: Copy>(&self, selected: &Selected<T>) -> Option<T> {
        (self.0.id == selected.batch).then_some(selected.value)
    }
}

/// A normalized flock sealed for owner-only selection.
pub struct PrivateFlock<const N: usize = 4> {
    flock: Flock<N>,
    batch: Arc<Batch>,
}

/// Only the corresponding owner key may reveal this result.
///
/// ```compile_fail,E0308
/// use pasco::{farm::{Noticeboard, Selected}, tags::Tag};
/// fn publish(board: &mut Noticeboard, winner: &Selected<Tag>) {
///     let _ = board.permit().post_review(winner);
/// }
/// ```
pub struct Selected<T> {
    value: T,
    batch: BatchId,
}

impl<const N: usize> PrivateFlock<N> {
    pub fn owned(flock: Flock<N>) -> (Self, OwnerKey) {
        let batch = Batch::new(Disclosure::Private);
        let key = OwnerKey(Arc::clone(&batch));
        (Self { flock, batch }, key)
    }

    pub fn select<C: SelectionContract>(
        &self,
        service: &ProofService<C, N>,
        fuel: &mut Fuel,
    ) -> Result<Selected<C::Output>, RunError> {
        Ok(Selected {
            value: service.run(&self.flock, fuel)?,
            batch: self.batch.id,
        })
    }

    pub fn select_in<C: SelectionContract>(
        &self,
        service: &ProofService<C, N>,
        arena: &mut Arena,
        fuel: &mut Fuel,
    ) -> Result<Selected<C::Output>, RunError> {
        Ok(Selected {
            value: service.run_in(&self.flock, arena, fuel)?,
            batch: self.batch.id,
        })
    }
}

/// An owner-authorized contract bound to one sealed set of readings.
/// Derivations retain the same batch and its shared release quota.
pub struct PrivateContract<'a, const N: usize> {
    input: &'a WeighIn<N>,
    contract: Contract<N>,
}

impl<const N: usize> PrivateContract<'_, N> {
    pub fn spec(&self) -> &ContractSpec {
        self.contract.spec()
    }

    pub fn derive(
        &self,
        projection: Projection,
        requested: ContractSpec,
    ) -> Result<Self, DeriveError> {
        Ok(Self {
            input: self.input,
            contract: self.contract.derive(projection, requested)?,
        })
    }

    pub fn max_fuel(&self) -> usize {
        self.contract.max_fuel()
    }

    pub fn install<const K: u16, M: Mode + 'static>(
        &mut self,
        program: Certified<N, K, M>,
    ) -> Result<(), DeriveError> {
        self.contract.install(program)
    }

    /// Only this batch's owner can open the returned value.
    pub fn run(&self, fuel: &mut Fuel) -> Result<Selected<Value>, RunError> {
        Ok(Selected {
            value: self.contract.run(&self.input.kg, fuel)?,
            batch: self.input.batch.id,
        })
    }

    /// Only the farm's original ten-kilogram flag may reach a board permit.
    /// Check both the derived policy and the owner's original grant first.
    pub fn review(&self, fuel: &mut Fuel) -> Result<Review, DeriveError> {
        let spec = self.spec();
        if !matches!(spec.obs, Observation::SpreadFlag(THRESHOLD)) {
            return Err(DeriveError::Projection);
        }
        if !matches!(
            (&spec.effects, &self.input.batch.disclosure),
            (Effects::ObliviousPost { board, quota: 1 }, Disclosure::ReviewFlag(target))
                if board == target
        ) {
            return Err(DeriveError::Effect);
        }
        let Selected { value, .. } = self.run(fuel)?;
        let Value::Flag(flag) = value else {
            return Err(DeriveError::Projection);
        };
        Ok(Review {
            flag,
            batch: Arc::clone(&self.input.batch),
        })
    }
}

/// Identifies a board-bound review slot inside a `PrivateGraph`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ReviewSlot(OutputId);

/// Sealed outputs of one complete `PrivateGraph` run. Owner outputs require
/// the matching `OwnerKey`; review outputs carry the shared batch release bit.
pub struct PrivateGraphRun {
    values: GraphValues,
    batch: BatchHandle,
    review_slot: Option<OutputId>,
}

enum BatchHandle {
    OwnerOnly(BatchId),
    Reviewable(Arc<Batch>),
}

impl BatchHandle {
    #[inline(always)]
    fn id(&self) -> BatchId {
        match self {
            Self::OwnerOnly(id) => *id,
            Self::Reviewable(batch) => batch.id,
        }
    }

    #[inline(always)]
    fn clone_shared(&self) -> Option<Arc<Batch>> {
        match self {
            Self::OwnerOnly(_) => None,
            Self::Reviewable(batch) => Some(Arc::clone(batch)),
        }
    }
}

impl PrivateGraphRun {
    pub fn owner_output(&self, id: OutputId) -> Option<Selected<Value>> {
        if self.review_slot == Some(id) {
            return None;
        }
        let value = self.values.get(id)?;
        Some(Selected {
            value,
            batch: self.batch.id(),
        })
    }

    pub fn review(&self, slot: ReviewSlot) -> Option<Review> {
        if self.review_slot != Some(slot.0) {
            return None;
        }
        let Value::Flag(flag) = self.values.get(slot.0)? else {
            return None;
        };
        Some(Review {
            flag,
            batch: self.batch.clone_shared()?,
        })
    }
}

/// A compositional contract graph bound to one sealed `WeighIn` batch.
/// Fuel is accounted linearly across compute nodes (shared parents pay once),
/// the cost mode stays strictly `Oblivious`, and disclosure/quota ceilings
/// are enforced per trust domain (owner vs. yard).
pub struct PrivateGraph<'a, const N: usize> {
    input: GraphInput<'a>,
    graph: ContractGraph<N>,
    owner_domain: DomainId,
    yard_domain: DomainId,
    review_slot: Option<OutputId>,
}

impl<const N: usize> PrivateGraph<'_, N> {
    pub fn total_fuel(&self) -> usize {
        self.graph.total_fuel()
    }

    pub fn fuel_limit(&self) -> usize {
        self.graph.fuel_limit()
    }

    pub fn node_count(&self) -> usize {
        self.graph.node_count()
    }

    pub fn output_count(&self) -> usize {
        self.graph.output_count()
    }

    pub fn add_extrema(&mut self) -> Result<NodeId, GraphError> {
        self.graph.add_extrema()
    }

    pub fn add_order_statistic(&mut self, rank: u16) -> Result<NodeId, GraphError> {
        self.graph.add_order_statistic(rank)
    }

    pub fn add_count_at_least(&mut self, threshold: u16) -> Result<NodeId, GraphError> {
        self.graph.add_count_at_least(threshold)
    }

    pub fn add_sum_clamped(&mut self) -> Result<NodeId, GraphError> {
        self.graph.add_sum_clamped()
    }

    pub fn add_endpoints(
        &mut self,
        network: crate::proof::spread::Endpoints<N>,
    ) -> Result<NodeId, GraphError> {
        self.graph.add_endpoints(network)
    }

    pub fn add_spread<const K: u16, M: Mode>(
        &mut self,
        program: Certified<N, K, M>,
    ) -> Result<NodeId, GraphError> {
        self.graph.add_spread(program)
    }

    pub fn project(
        &mut self,
        parent: NodeId,
        projection: Projection,
    ) -> Result<NodeId, GraphError> {
        self.graph.project(parent, projection)
    }

    /// Expose a derived node to this batch's owner (sealed behind `OwnerKey`).
    pub fn bind_owner(&mut self, node: NodeId) -> Result<OutputId, GraphError> {
        self.graph.bind_output(node, &self.owner_domain, 0)
    }

    /// Expose the authorized 10 kg flag to the batch's approved noticeboard.
    /// Mechanically checks board identity, predicate exactness, cumulative
    /// domain disclosure and the single-post linear quota before admission.
    pub fn bind_board(&mut self, node: NodeId, board: &BoardId) -> Result<ReviewSlot, GraphError> {
        let Disclosure::ReviewFlag(target) = &self.input.batch.disclosure else {
            return Err(GraphError::WrongBoard);
        };
        if target != board {
            return Err(GraphError::WrongBoard);
        }
        let obs = self
            .graph
            .node_observation(node)
            .ok_or(GraphError::UnknownNode)?;
        let combined = self
            .graph
            .domain_disclosed(&self.yard_domain)
            .unwrap_or(InfoClass::Nothing)
            .join(InfoClass::of(obs));
        let allowed = InfoClass::of(Observation::SpreadFlag(THRESHOLD));
        if !combined.is_within(allowed) {
            return Err(GraphError::DisclosureExceeded { combined, allowed });
        }
        if obs != Observation::SpreadFlag(THRESHOLD) {
            return Err(GraphError::InvalidProjection);
        }
        let id = self.graph.bind_output(node, &self.yard_domain, 1)?;
        self.review_slot = Some(id);
        Ok(ReviewSlot(id))
    }

    pub fn execute(&self, fuel: &mut Fuel) -> Result<PrivateGraphRun, GraphError> {
        let batch = if self.review_slot.is_some() {
            BatchHandle::Reviewable(Arc::clone(self.input.batch))
        } else {
            BatchHandle::OwnerOnly(self.input.batch.id)
        };
        let values = self.graph.execute(self.input.kg, None, fuel)?;
        Ok(PrivateGraphRun {
            values,
            batch,
            review_slot: self.review_slot,
        })
    }

    pub fn execute_in(
        &self,
        arena: &mut Arena,
        fuel: &mut Fuel,
    ) -> Result<PrivateGraphRun, GraphError> {
        let batch = if self.review_slot.is_some() {
            BatchHandle::Reviewable(Arc::clone(self.input.batch))
        } else {
            BatchHandle::OwnerOnly(self.input.batch.id)
        };
        let values = self.graph.execute(self.input.kg, Some(arena), fuel)?;
        Ok(PrivateGraphRun {
            values,
            batch,
            review_slot: self.review_slot,
        })
    }
}

impl<const N: usize> WeighIn<N> {
    pub fn try_new(kg: &[u16; N], disclosure: Disclosure) -> Result<Self, ProofError> {
        if !(1..=MAX_WIDTH).contains(&N) {
            return Err(ProofError::InvalidWidth);
        }
        let mut copy = reserved(N)?;
        copy.extend_from_slice(kg);
        let kg = copy
            .into_boxed_slice()
            .try_into()
            .map_err(|_| ProofError::InvalidWidth)?;
        Ok(Self {
            kg,
            batch: Batch::new(disclosure),
        })
    }

    pub fn try_owned(
        kg: &[u16; N],
        disclosure: Disclosure,
    ) -> Result<(Self, OwnerKey), ProofError> {
        Ok(Self::try_new(kg, disclosure)?.with_key())
    }

    fn with_key(self) -> (Self, OwnerKey) {
        let key = OwnerKey(Arc::clone(&self.batch));
        (self, key)
    }

    /// Bind the root effects to this owner's actual disclosure grant.
    pub fn extrema_contract(
        &self,
        owner: &OwnerKey,
        work_limit: usize,
    ) -> Result<PrivateContract<'_, N>, DeriveError> {
        if !Arc::ptr_eq(&self.batch, &owner.0) {
            return Err(DeriveError::WrongOwner);
        }
        let effects = match &self.batch.disclosure {
            Disclosure::Private => Effects::NoEffect,
            Disclosure::ReviewFlag(board) => Effects::ObliviousPost {
                board: board.clone(),
                quota: 1,
            },
        };
        Ok(PrivateContract {
            input: self,
            contract: Contract::for_batch(effects, work_limit)?,
        })
    }

    /// Create a compositional contract graph rooted at this batch's exact
    /// owner and disclosure grant, enforcing oblivious execution, linear
    /// fuel and quota conservation, and per-domain disclosure ceilings.
    pub fn contract_graph(
        &self,
        owner: &OwnerKey,
        fuel_budget: usize,
    ) -> Result<PrivateGraph<'_, N>, GraphError> {
        let yard = match &self.batch.disclosure {
            Disclosure::Private => None,
            Disclosure::ReviewFlag(board) => Some((board, 1)),
        };
        self.input()
            .graph(owner, N, fuel_budget, InfoClass::Extrema, yard)
    }

    pub(crate) fn input(&self) -> GraphInput<'_> {
        GraphInput {
            kg: self.kg.as_slice(),
            batch: &self.batch,
        }
    }

    /// The farm fixes both the disclosure predicate and the cost policy.
    ///
    /// ```compile_fail,E0308
    /// use pasco::{Fuel, farm::WeighIn, proof::spread::Checked, spread::Adaptive};
    /// fn adaptive(batch: &WeighIn<16>, program: &Checked<16, 10, Adaptive>, fuel: &mut Fuel) {
    ///     let _ = batch.review_certified(program, fuel);
    /// }
    /// ```
    ///
    /// ```compile_fail,E0308
    /// use pasco::{Fuel, farm::WeighIn, proof::spread::Checked, spread::Oblivious};
    /// fn change_flag(batch: &WeighIn<16>, program: &Checked<16, 100, Oblivious>, fuel: &mut Fuel) {
    ///     let _ = batch.review_certified(program, fuel);
    /// }
    /// ```
    pub fn review_certified(
        &self,
        program: &Certified<N, THRESHOLD, Oblivious>,
        fuel: &mut Fuel,
    ) -> Result<Review, RunError> {
        Ok(Review {
            flag: program.run(&self.kg, fuel)?,
            batch: Arc::clone(&self.batch),
        })
    }

    pub fn review_certified_in(
        &self,
        program: &Certified<N, THRESHOLD, Oblivious>,
        arena: &mut Arena,
        fuel: &mut Fuel,
    ) -> Result<Review, RunError> {
        Ok(Review {
            flag: program.run_in(&self.kg, arena, fuel)?,
            batch: Arc::clone(&self.batch),
        })
    }
}

impl WeighIn<4> {
    pub fn new(kg: [u16; 4], disclosure: Disclosure) -> Self {
        Self {
            kg: Box::new(kg),
            batch: Batch::new(disclosure),
        }
    }

    pub fn owned(kg: [u16; 4], disclosure: Disclosure) -> (Self, OwnerKey) {
        Self::new(kg, disclosure).with_key()
    }

    pub fn assess(
        &self,
        program: &Verified<Extrema4>,
        fuel: &mut Fuel,
    ) -> Result<Finding, OutOfFuel> {
        Ok(Finding {
            range: program.run(*self.kg, fuel)?,
            batch: Arc::clone(&self.batch),
        })
    }

    /// Even a releasable flag must keep private readings out of the fuel trace.
    ///
    /// ```compile_fail,E0308
    /// use pasco::{Fuel, farm::WeighIn, spread::{Adaptive, Checked}};
    /// fn adaptive(input: &WeighIn, program: &Checked<Adaptive>, fuel: &mut Fuel) {
    ///     let _ = input.review(program, fuel);
    /// }
    /// ```
    pub fn review(
        &self,
        program: &Checked<Oblivious>,
        fuel: &mut Fuel,
    ) -> Result<Review, OutOfFuel> {
        Ok(Review {
            flag: program.run(*self.kg, fuel)?,
            batch: Arc::clone(&self.batch),
        })
    }
}

/// One in-memory slot. Issuing a permit requires exclusive access to this board.
pub struct Noticeboard {
    identity: BoardId,
    posted: Option<bool>,
}

impl Default for Noticeboard {
    fn default() -> Self {
        Self {
            identity: BoardId(Arc::new(())),
            posted: None,
        }
    }
}

impl Noticeboard {
    pub fn id(&self) -> BoardId {
        self.identity.clone()
    }

    /// Let an owner name this destination when creating a batch.
    pub fn disclosure(&self) -> Disclosure {
        Disclosure::ReviewFlag(self.id())
    }

    pub fn permit(&mut self) -> Permit<'_> {
        Permit(self)
    }

    pub fn posted(&self) -> Option<bool> {
        self.posted
    }
}

/// Authority to attempt one post to a specific destination.
///
/// ```compile_fail
/// use pasco::farm::{Finding, Noticeboard};
/// fn reuse(board: &mut Noticeboard, finding: &Finding) {
///     let permit = board.permit();
///     let _ = permit.post(finding);
///     let _ = permit.post(finding); // moved on the first attempt
/// }
/// ```
pub struct Permit<'a>(&'a mut Noticeboard);

#[derive(Debug, PartialEq, Eq)]
pub enum Denied {
    Private,
    WrongBoard,
    AlreadyReleased,
    AlreadyPosted,
}

impl Permit<'_> {
    pub fn post(self, finding: &Finding) -> Result<(), Denied> {
        // Extrema4 guarantees lo <= hi.
        let (lo, hi) = finding.range;
        self.commit(&finding.batch, at_least_ten(lo, hi))
    }

    pub fn post_review(self, review: &Review) -> Result<(), Denied> {
        self.commit(&review.batch, review.flag)
    }

    /// The only public release point. Both true and false take one slot.
    fn commit(self, batch: &Batch, flag: bool) -> Result<(), Denied> {
        let Disclosure::ReviewFlag(destination) = &batch.disclosure else {
            return Err(Denied::Private);
        };
        let board = self.0;
        if &board.identity != destination {
            return Err(Denied::WrongBoard);
        }
        // A full board must not consume a new batch's release.
        if board.posted.is_some() {
            return Err(if batch.released.load(Ordering::Acquire) {
                Denied::AlreadyReleased
            } else {
                Denied::AlreadyPosted
            });
        }
        batch
            .released
            .compare_exchange(false, true, Ordering::AcqRel, Ordering::Acquire)
            .map_err(|_| Denied::AlreadyReleased)?;
        board.posted = Some(flag);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn board_ids_preserve_identity_without_printing_it() {
        let board = Noticeboard::default();
        let id = board.id();
        assert_eq!(id, board.id());
        let other = Noticeboard::default().id();
        assert_ne!(id, other);
        assert_eq!(format!("{id:?}"), format!("{other:?}"));
    }

    #[test]
    fn owner_only_and_reviewable_services_enforce_authority_and_release_once() {
        use crate::evolution::GraphPolicy;

        // Owner-only service (BatchHandle::OwnerOnly) preserves owner isolation
        // and never produces a Review.
        let (w1, key1) = WeighIn::owned([10, 20, 30, 40], Disclosure::Private);
        let (_, key2) = WeighIn::owned([10, 20, 30, 40], Disclosure::Private);
        let mut g = w1.contract_graph(&key1, 64).unwrap();
        let root = g.add_extrema().unwrap();
        let diff = g.project(root, Projection::Diff).unwrap();
        g.bind_owner(diff).unwrap();
        let service = g.deploy(GraphPolicy::default()).unwrap();
        let slot0 = service.slot(0).unwrap();
        let mut arena = Arena::try_new(4).unwrap();
        let run = service
            .execute_in(&mut arena, &mut Fuel::new(service.cost().work))
            .unwrap();
        let sel = run.owner_output(&slot0).unwrap();
        assert_eq!(key1.read_selection(&sel), Some(Value::Difference(30)));
        assert_eq!(key2.read_selection(&sel), None);
        assert!(run.review(&slot0).is_none());

        // Reviewable service (BatchHandle::Reviewable) retains the shared
        // release bit even after the service is dropped.
        let mut board = Noticeboard::default();
        let (w_rev, key_rev) = WeighIn::owned([5, 10, 15, 25], board.disclosure());
        let mut g_rev = w_rev.contract_graph(&key_rev, 64).unwrap();
        let root_rev = g_rev.add_extrema().unwrap();
        let flag = g_rev
            .project(root_rev, Projection::Threshold(THRESHOLD))
            .unwrap();
        g_rev.bind_owner(root_rev).unwrap();
        g_rev.bind_board(flag, &board.id()).unwrap();
        let svc_rev = g_rev.deploy(GraphPolicy::default()).unwrap();
        let owner_slot = svc_rev.slot(0).unwrap();
        let review_slot = svc_rev.slot(1).unwrap();
        let run_a = svc_rev
            .execute_in(&mut arena, &mut Fuel::new(svc_rev.cost().work))
            .unwrap();
        let run_b = svc_rev
            .execute_in(&mut arena, &mut Fuel::new(svc_rev.cost().work))
            .unwrap();
        drop(svc_rev);

        assert_eq!(
            key_rev.read_selection(&run_a.owner_output(&owner_slot).unwrap()),
            Some(Value::Extrema(5, 25))
        );
        assert!(run_a.owner_output(&review_slot).is_none());
        let rev_a = run_a.review(&review_slot).unwrap();
        let rev_b = run_b.review(&review_slot).unwrap();
        assert_eq!(key_rev.read_review(&rev_a), Some(true));
        assert_eq!(board.permit().post_review(&rev_a), Ok(()));
        assert_eq!(board.posted(), Some(true));
        // Second release from the same batch must still be denied.
        assert_eq!(
            board.permit().post_review(&rev_b),
            Err(Denied::AlreadyReleased)
        );
    }
}
