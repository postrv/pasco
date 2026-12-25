//! Keep the batch, release bit and board binding outside the replacement DAG.

use super::*;
use crate::evolution::{
    Cost, GraphAutoUpgrade, GraphMigrationPermit, GraphPolicy, GraphRollbackHandle, GraphService,
    GraphSlot, Record, RefusedProposal, Rejected, ServiceValues,
};
use crate::graph::wire::{GraphHead, GraphPlan};
use crate::proof::VerifyFuel;
use std::collections::VecDeque;

pub struct PrivateGraphService<'a, const N: usize> {
    input: GraphInput<'a>,
    service: GraphService<N>,
    owner: DomainId,
    yard: DomainId,
}

impl<'a, const N: usize> PrivateGraph<'a, N> {
    /// Consume the checked builder. Acquire scoped output slots from the service.
    pub fn deploy(self, policy: GraphPolicy) -> Result<PrivateGraphService<'a, N>, Rejected> {
        Ok(PrivateGraphService {
            input: self.input,
            service: GraphService::start(self.graph, policy, true)?,
            owner: self.owner_domain,
            yard: self.yard_domain,
        })
    }
}

impl<'a, const N: usize> PrivateGraphService<'a, N> {
    pub fn cost(&self) -> Cost {
        self.service.cost()
    }
    pub fn head(&self) -> GraphHead {
        self.service.head()
    }
    pub fn epoch(&self) -> u64 {
        self.service.epoch()
    }
    pub fn history(&self) -> &[Record] {
        self.service.history()
    }
    pub fn verify_chain(&self) -> bool {
        self.service.verify_chain()
    }
    pub fn refusals(&self) -> &VecDeque<RefusedProposal> {
        self.service.refusals()
    }
    pub fn slot(&self, index: usize) -> Option<GraphSlot> {
        self.service.slot(index)
    }
    pub fn plan(&self) -> Result<GraphPlan, ProofError> {
        self.service.plan()
    }

    pub fn auto_upgrade<'b>(&'b mut self, fuel: &'b mut VerifyFuel) -> GraphAutoUpgrade<'b, N> {
        self.service.auto_upgrade(fuel)
    }

    pub fn rollback_handle(&mut self) -> GraphRollbackHandle<'_, N> {
        self.service.rollback_handle()
    }

    /// Build a fresh epoch using the original domains and limits. The builder's
    /// only path to the yard still checks the predicate and board identity.
    pub fn migration_graph(&self, key: &OwnerKey) -> Result<PrivateGraph<'a, N>, Rejected> {
        if !Arc::ptr_eq(&key.0, self.input.batch) {
            return Err(GraphError::WrongOwner.into());
        }
        Ok(PrivateGraph {
            input: self.input,
            graph: self.service.active().empty_copy()?,
            owner_domain: self.owner.clone(),
            yard_domain: self.yard.clone(),
            review_slot: None,
        })
    }

    pub fn authorize_migration(
        &mut self,
        key: &OwnerKey,
        next: PrivateGraph<'_, N>,
    ) -> Result<GraphMigrationPermit<'_, N>, Rejected> {
        if !Arc::ptr_eq(&key.0, self.input.batch)
            || !Arc::ptr_eq(next.input.batch, self.input.batch)
        {
            return Err(GraphError::WrongOwner.into());
        }
        self.service.authorize_migration(next.graph)
    }

    pub fn execute(&self, fuel: &mut Fuel) -> Result<PrivateServiceRun, GraphError> {
        let review = self.service.active().first_output_at(1, &self.yard);
        let batch = if review.is_some() {
            BatchHandle::Reviewable(Arc::clone(self.input.batch))
        } else {
            BatchHandle::OwnerOnly(self.input.batch.id)
        };
        let values = self.service.execute(self.input.kg, None, fuel)?;
        Ok(PrivateServiceRun {
            values,
            batch,
            review: review.map_or(u8::MAX, |id| id.index() as u8),
        })
    }

    #[inline(always)]
    pub fn execute_in(
        &self,
        arena: &mut Arena,
        fuel: &mut Fuel,
    ) -> Result<PrivateServiceRun, GraphError> {
        // Owner-only services (no yard review slot) bind the run with a Copy
        // monotonic BatchId instead of cloning Arc<Batch>, avoiding atomic
        // refcount traffic on every batch while preserving exact identity and
        // linear board release semantics whenever a review slot is present.
        let review = self.service.active().first_output_at(1, &self.yard);
        let batch = if review.is_some() {
            BatchHandle::Reviewable(Arc::clone(self.input.batch))
        } else {
            BatchHandle::OwnerOnly(self.input.batch.id)
        };
        let values = self.service.execute(self.input.kg, Some(arena), fuel)?;
        Ok(PrivateServiceRun {
            values,
            batch,
            review: review.map_or(u8::MAX, |id| id.index() as u8),
        })
    }
}

/// Values remain tied to their original epoch, even across later migrations.
pub struct PrivateServiceRun {
    values: ServiceValues,
    batch: BatchHandle,
    review: u8,
}

impl PrivateServiceRun {
    #[inline(always)]
    fn is_review(&self, slot: &GraphSlot) -> bool {
        self.review != u8::MAX && usize::from(self.review) == slot.id.index()
    }

    pub fn owner_output(&self, slot: &GraphSlot) -> Option<Selected<Value>> {
        if self.is_review(slot) {
            return None;
        }
        Some(Selected {
            value: self.values.get(slot)?,
            batch: self.batch.id(),
        })
    }

    pub fn review(&self, slot: &GraphSlot) -> Option<Review> {
        if !self.is_review(slot) {
            return None;
        }
        let Value::Flag(flag) = self.values.get(slot)? else {
            return None;
        };
        Some(Review {
            flag,
            batch: self.batch.clone_shared()?,
        })
    }
}
