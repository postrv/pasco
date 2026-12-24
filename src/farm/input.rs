//! Share the same grant and sealed batch between typed and runtime inputs.
use super::*;

/// Private input for a service whose width is known only after compilation.
pub struct RuntimeBatch {
    kg: Vec<u16>,
    batch: Arc<Batch>,
}

impl RuntimeBatch {
    pub fn owned(mut kg: Vec<u16>, disclosure: Disclosure) -> Result<(Self, OwnerKey), ProofError> {
        if !(1..=MAX_WIDTH).contains(&kg.len()) {
            crate::memory::clear(&mut kg);
            return Err(ProofError::InvalidWidth);
        }
        let batch = Batch::new(disclosure);
        let owner = OwnerKey(Arc::clone(&batch));
        Ok((Self { kg, batch }, owner))
    }

    pub(crate) fn input(&self) -> GraphInput<'_> {
        GraphInput {
            kg: &self.kg,
            batch: &self.batch,
        }
    }
}

impl Drop for RuntimeBatch {
    fn drop(&mut self) {
        crate::memory::clear(&mut self.kg);
    }
}

#[derive(Clone, Copy)]
pub(crate) struct GraphInput<'a> {
    pub(super) kg: &'a [u16],
    pub(super) batch: &'a Arc<Batch>,
}

impl<'a> GraphInput<'a> {
    pub(crate) fn graph<const N: usize>(
        self,
        owner: &OwnerKey,
        width: usize,
        fuel_budget: usize,
        ceiling: InfoClass,
        yard: Option<(&BoardId, usize)>,
    ) -> Result<PrivateGraph<'a, N>, GraphError> {
        if !Arc::ptr_eq(self.batch, &owner.0) {
            return Err(GraphError::WrongOwner);
        }
        if self.kg.len() != width {
            return Err(GraphError::InvalidWidth);
        }
        let owner_domain = DomainId::fresh();
        let yard_domain = DomainId::fresh();
        let (yard_ceiling, quota) = match yard {
            None => (InfoClass::Nothing, 0),
            Some((id, quota)) => {
                if !matches!(&self.batch.disclosure, Disclosure::ReviewFlag(target) if id==target) {
                    return Err(GraphError::WrongBoard);
                }
                if quota > 1 {
                    return Err(GraphError::QuotaExceeded {
                        used: quota,
                        limit: 1,
                    });
                }
                (InfoClass::of(Observation::SpreadFlag(THRESHOLD)), quota)
            }
        };
        let grant = GraphGrant {
            max_fuel: fuel_budget,
            max_mode: CostMode::Oblivious,
            domains: vec![
                DomainGrant {
                    domain: owner_domain.clone(),
                    max_disclosure: ceiling,
                    max_quota: 0,
                },
                DomainGrant {
                    domain: yard_domain.clone(),
                    max_disclosure: yard_ceiling,
                    max_quota: quota,
                },
            ],
        };
        Ok(PrivateGraph {
            input: self,
            graph: ContractGraph::with_width(width, grant)?,
            owner_domain,
            yard_domain,
            review_slot: None,
        })
    }
}
