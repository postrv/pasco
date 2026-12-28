//! Physical plan admission. PDP1 contains the exact approved contract, a
//! logical price, the executable postfix instructions and normalized proof.
//! No source parser, proposer, sink handles or native code in the plan.
use super::{
    Decision, PreparedService, Scalar, WindowGrant,
    expr::{Cmp, Expr, MAX_OPS, Op, Query},
};
use crate::digest::{Digest, sha256};
use std::collections::BTreeMap;

/// Structural ceilings independent of the semantic proof's own budget.
pub const MAX_OWNER_BYTES: usize = 384 * 1024;
/// Includes the entire typed law and at most 64 KiB of normalized evidence.
pub const MAX_PLAN_BYTES: usize = 512 * 1024;

const MAGIC: &[u8] = b"PDP1";
pub(super) const IMPLEMENTATION: &[u8] = b"Pasco decision implementation v1\0";

struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
        let (head, rest) = self.0.split_at_checked(n).ok_or("truncated plan")?;
        self.0 = rest;
        Ok(head)
    }

    fn number<const N: usize>(&mut self) -> Result<[u8; N], String> {
        self.take(N)?
            .try_into()
            .map_err(|_| "truncated integer".into())
    }

    fn byte(&mut self) -> Result<u8, String> {
        let [b] = self.number()?;
        Ok(b)
    }

    fn expression(&mut self, scalar: Scalar, width: usize) -> Result<Expr, String> {
        let n = usize::from(u16::from_le_bytes(self.number()?));
        if !(1..=MAX_OPS).contains(&n) {
            return Err("invalid physical instruction count".into());
        }
        let mut ops = Vec::with_capacity(n);
        let mut depth: usize = 0;
        for _ in 0..n {
            let op = match self.byte()? {
                b @ 0..=1 => Op::Const(b == 1),
                2 => Op::Not,
                3 => Op::And,
                4 => Op::Or,
                tag @ 5..=9 => {
                    let q = match tag {
                        5 => {
                            let i = u16::from_le_bytes(self.number()?);
                            if usize::from(i) >= width {
                                return Err("rank exceeds window".into());
                            }
                            Query::Rank(i)
                        }
                        6 => Query::Min,
                        7 => Query::Max,
                        _ => {
                            let t = u64::from_le_bytes(self.number()?);
                            if t > scalar.max() {
                                return Err("count threshold exceeds scalar range".into());
                            }
                            if tag == 8 {
                                Query::Count(t)
                            } else {
                                Query::Below(t)
                            }
                        }
                    };
                    let cmp = match self.byte()? {
                        0 => Cmp::Ge,
                        1 => Cmp::Gt,
                        2 => Cmp::Lt,
                        3 => Cmp::Le,
                        _ => return Err("unknown plan comparison".into()),
                    };
                    let value = u64::from_le_bytes(self.number()?);
                    if !matches!(q, Query::Count(_) | Query::Below(_)) && value > scalar.max() {
                        return Err("measured literal exceeds scalar range".into());
                    }
                    Op::Test(q, cmp, value)
                }
                _ => return Err("unknown plan instruction".into()),
            };
            let arity = match op {
                Op::Const(_) | Op::Test(..) => 0,
                Op::Not => 1,
                Op::And | Op::Or => 2,
            };
            depth = depth.checked_sub(arity).ok_or("missing plan operand")? + 1;
            ops.push(op);
        }
        if depth != 1 {
            return Err("plan must produce one result per slot".into());
        }
        let expr = Expr { ops, scalar };
        if expr.normalize(width).len() > MAX_OPS {
            return Err("plan exceeds normalized instruction limit".into());
        }
        Ok(expr)
    }
}

impl Decision {
    /// Export an already checked decision. The digest of the whole result
    /// identifies this exact artifact. Keep the approval separate from it.
    pub fn plan_bytes(&self) -> Result<Vec<u8>, String> {
        let owner = self.owner_bytes();
        if owner.len() > MAX_OWNER_BYTES {
            return Err("owner exceeds 384 KiB".into());
        }
        let cost = self.cost();
        let mut out = MAGIC.to_vec();
        out.extend((owner.len() as u32).to_le_bytes());
        out.extend(owner);
        out.extend((cost.work as u64).to_le_bytes());
        out.extend((cost.depth as u64).to_le_bytes());
        out.extend(self.implementation_bytes());
        out.extend(self.certificate().map_err(|r| r.message)?);
        if out.len() > MAX_PLAN_BYTES {
            return Err("physical plan exceeds 512 KiB".into());
        }
        Ok(out)
    }

    /// Recheck exactly the pinned bytes under this independently compiled law.
    /// A valid but different plan, including an older equivalent implementation,
    /// cannot be substituted under the same approval.
    pub fn load_plan(&self, bytes: &[u8], expected: Digest) -> Result<Self, String> {
        if bytes.len() > MAX_PLAN_BYTES {
            return Err("physical plan exceeds 512 KiB".into());
        }
        if sha256(bytes) != expected {
            return Err("plan differs from trusted pin".into());
        }
        let mut reader = Reader(bytes);
        if reader.take(MAGIC.len())? != MAGIC {
            return Err("expected PDP1".into());
        }
        let n = u32::from_le_bytes(reader.number()?) as usize;
        if n > MAX_OWNER_BYTES || reader.take(n)? != self.owner_bytes() {
            return Err("embedded owner differs from approved contract".into());
        }
        let work = u64::from_le_bytes(reader.number()?);
        let depth = u64::from_le_bytes(reader.number()?);
        if reader.take(IMPLEMENTATION.len())? != IMPLEMENTATION
            || reader.byte()? != self.scalar.bits()
            || usize::from(u16::from_le_bytes(reader.number()?)) != self.width
            || usize::from(reader.byte()?) != self.slots.len()
        {
            return Err("plan header differs from approved input or output shape".into());
        }
        // Inherit all authority and the ordered slot map from the owner.
        // The only untrusted data entering the executor are these expressions.
        let mut next = self.clone();
        let mut seen = BTreeMap::new();
        for slot in &mut next.slots {
            slot.expr = reader.expression(self.scalar, self.width)?;
            if let Some(prior) = seen.insert(&slot.name, &slot.expr)
                && prior != &slot.expr
            {
                return Err("inconsistent implementations for repeated output".into());
            }
        }
        if !(1..=65536).contains(&reader.0.len()) {
            return Err("missing or oversized normalized evidence".into());
        }
        let cost = next.cost();
        if (work, depth) != (cost.work as u64, cost.depth as u64) {
            return Err("plan work or depth differs from recomputation".into());
        }
        next.check_bounds().map_err(|e| e.message)?;
        // Rebuild every byte of the PDC statement, enforcing the owner's
        // verification cap, equality, disclosure and global routing order.
        let proof = next.certificate().map_err(|e| e.message)?;
        if reader.0 != proof {
            return Err("evidence differs from the checked physical plan".into());
        }
        Ok(next)
    }
}

impl PreparedService {
    /// Prepare the decoded instructions that were approved. The collector
    /// supplies the independent deployment pin, law, grant and sink binding.
    /// A new plan never creates fresh release authority or resets the ledger.
    pub fn from_plan(
        law: &Decision,
        bytes: &[u8],
        expected: Digest,
        grant: WindowGrant,
    ) -> Result<Self, String> {
        Self::check_grant(law, &grant).map_err(|e| e.to_string())?;
        let plan = law.load_plan(bytes, expected)?;
        Self::new(plan, grant).map_err(|e| e.to_string())
    }
}
