//! Primitive rewrite replay and closed, observation-specific derived rules.

use super::wire::{Reduction, decode_header};
use super::{Merge, ProofError, Rewrite, Selection, SelectionContract, VerifyFuel, reserved};
use crate::digest::{Digest, sha256};
use ProofError::BadCertificate;
use std::marker::PhantomData;

/// A verified local reduction with an immutable primitive derivation.
/// The observation is part of both the Rust type and the canonical bytes.
///
/// ```compile_fail,E0308
/// use pasco::evolution::ProofService;
/// use pasco::proof::CertifiedLemma;
/// use pasco::tags::{MinWeight, MinSheepIndependent};
/// fn mix(service: &mut ProofService<MinSheepIndependent, 16>, rule: CertifiedLemma<MinWeight>) {
///     service.register_lemma(rule).unwrap();
/// }
/// ```
#[derive(Debug)]
pub struct CertifiedLemma<C> {
    width: usize,
    before: Vec<Merge>,
    after: Vec<Merge>,
    bytes: Vec<u8>,
    digest: Digest,
    proof_bytes: usize,
    observation: PhantomData<C>,
}

impl<C: SelectionContract> CertifiedLemma<C> {
    /// Both sides reduce all W live inputs to wire zero. Replaying without
    /// a library means a declaration can use primitive rules only.
    pub fn verify<const W: usize>(bytes: &[u8], fuel: &mut VerifyFuel) -> Result<Self, ProofError> {
        Self::verify_width(W, bytes, fuel)
    }

    /// Check the exact width supplied by a host, independently of the claim in the frame.
    pub fn verify_width(
        width: usize,
        bytes: &[u8],
        fuel: &mut VerifyFuel,
    ) -> Result<Self, ProofError> {
        Self::verify_bounded(
            bytes,
            Some(width),
            super::MAX_WIDTH,
            super::wire::MAX_FRAME,
            fuel,
        )
    }

    pub(crate) fn verify_bounded(
        bytes: &[u8],
        expected: Option<usize>,
        max_width: usize,
        max_proof_bytes: usize,
        fuel: &mut VerifyFuel,
    ) -> Result<Self, ProofError> {
        let (
            width,
            Reduction {
                before,
                after,
                proof,
            },
        ) = decode_header(bytes, fuel)?.lemma::<C>(expected, max_width, max_proof_bytes, fuel)?;
        if before.is_empty() || after.len() > before.len() {
            return Err(BadCertificate);
        }
        let source = Selection::<C, 0>::verify_width(width, &before, fuel)?;
        source.check_upgrade(&after, &proof, fuel)?;
        let mut copy = reserved(bytes.len())?;
        copy.extend_from_slice(bytes);
        let digest = sha256(&copy);
        Ok(Self {
            width,
            before,
            after,
            bytes: copy,
            digest,
            proof_bytes: proof.len() * 3,
            observation: PhantomData,
        })
    }

    pub fn width(&self) -> usize {
        self.width
    }

    pub fn digest(&self) -> Digest {
        self.digest
    }

    /// Encoded bytes of the primitive derivation, excluding both schedules.
    pub fn proof_bytes(&self) -> usize {
        self.proof_bytes
    }

    pub fn canonical_bytes(&self) -> &[u8] {
        &self.bytes
    }

    // Uniform translation preserves operand order, equality and the
    // lower-index destination. Both patterns retire the same wires.
    fn apply(
        &self,
        width: usize,
        slots: &mut Slots,
        slot: usize,
        offset: usize,
        fuel: &mut VerifyFuel,
    ) -> Result<(), ProofError> {
        fuel.reserve(&[self.before.len()])?;
        if offset.checked_add(self.width).is_none_or(|end| end > width) {
            return Err(ProofError::InvalidWire);
        }
        let translate = |&Merge(a, b): &Merge| Merge(a + offset, b + offset);
        let mut cursor = Some(slot);
        for (n, expected) in self.before.iter().enumerate() {
            let i = cursor.ok_or(BadCertificate)?;
            let (actual, next) = slots.read(i)?;
            if actual != translate(expected) {
                return Err(BadCertificate);
            }
            // Scratch is discarded on any later mismatch. A shorter pattern
            // deletes the unused tail while preserving the surviving slots.
            slots.write(i, self.after.get(n).map(translate))?;
            cursor = next;
        }
        Ok(())
    }
}

// Intrusive links keep deletion and access to the next live slot O(1).
struct Slot {
    merge: Option<Merge>,
    prev: Option<usize>,
    next: Option<usize>,
}

struct Slots(Vec<Slot>);

impl Slots {
    fn read(&self, i: usize) -> Result<(Merge, Option<usize>), ProofError> {
        let slot = self.0.get(i).ok_or(BadCertificate)?;
        Ok((slot.merge.ok_or(BadCertificate)?, slot.next))
    }

    fn write(&mut self, i: usize, value: Option<Merge>) -> Result<(), ProofError> {
        let slot = self.0.get_mut(i).ok_or(BadCertificate)?;
        slot.merge = value;
        if value.is_none() {
            let (prev, next) = (slot.prev, slot.next);
            if let Some(p) = prev {
                self.0.get_mut(p).ok_or(BadCertificate)?.next = next;
            }
            if let Some(n) = next {
                self.0.get_mut(n).ok_or(BadCertificate)?.prev = prev;
            }
        }
        Ok(())
    }

    fn primitive<C: SelectionContract>(&mut self, rule: Rewrite) -> Result<(), ProofError> {
        use Rewrite::*;
        let index = match rule {
            Idempotent(i) => {
                let (Merge(a, b), _) = self.read(i)?;
                if a != b {
                    return Err(BadCertificate);
                }
                return self.write(i, None);
            }
            Commute(i) => {
                if !C::COMMUTES {
                    return Err(ProofError::ForbiddenCommute);
                }
                let (Merge(a, b), _) = self.read(i)?;
                return self.write(i, Some(Merge(b, a)));
            }
            AssocRight(i) | AssocLeft(i) | CommuteDisjoint(i) => i,
            ApplyLemma { .. } => return Err(BadCertificate),
        };
        let (left @ Merge(a, b), next) = self.read(index)?;
        let j = next.ok_or(BadCertificate)?;
        let (right @ Merge(c, d), _) = self.read(j)?;
        let (x, y) = match rule {
            // ((a b) d) -> (a (b d)). Distinct leaves prevent aliasing.
            AssocRight(_) if c == a.min(b) && a != b && d != a && d != b => {
                (Merge(b, d), Merge(a, b.min(d)))
            }
            // (c (a b)) -> ((c a) b).
            AssocLeft(_) if d == a.min(b) && a != b && c != a && c != b => {
                (Merge(c, a), Merge(c.min(a), b))
            }
            CommuteDisjoint(_) if a != c && a != d && b != c && b != d => (right, left),
            _ => return Err(BadCertificate),
        };
        self.write(index, Some(x))?;
        self.write(j, Some(y))
    }
}

pub(super) fn check<C: SelectionContract>(
    width: usize,
    source: &[Merge],
    candidate: &[Merge],
    proof: &[Rewrite],
    lemmas: &[CertifiedLemma<C>],
    fuel: &mut VerifyFuel,
) -> Result<(), ProofError> {
    let mut slots = Slots(reserved(source.len())?);
    slots
        .0
        .extend(source.iter().enumerate().map(|(i, &merge)| Slot {
            merge: Some(merge),
            prev: i.checked_sub(1),
            next: (i + 1 < source.len()).then_some(i + 1),
        }));
    for &rule in proof {
        if let Rewrite::ApplyLemma { id, slot, offset } = rule {
            let lemma = lemmas
                .get(usize::from(id))
                .ok_or(ProofError::UnknownLemma)?;
            lemma.apply(width, &mut slots, slot, offset, fuel)?;
        } else {
            slots.primitive::<C>(rule)?;
        }
    }
    if !slots
        .0
        .into_iter()
        .filter_map(|s| s.merge)
        .eq(candidate.iter().copied())
    {
        return Err(BadCertificate);
    }
    Ok(())
}

#[cfg(kani)]
mod proofs {
    use super::*;
    use crate::tags::MinSheepIndependent;

    // An independent local semantics, including the complete set of live
    // wires. Each source index is a distinct tag, even when weights tie.
    type Wires = [Option<(u16, u8)>; 4];

    fn reduce(mut wires: Wires, steps: [Option<Merge>; 2]) -> Option<Wires> {
        for op in steps {
            let Some(Merge(a, b)) = op else { continue };
            let left = wires[a]?;
            let right = wires[b]?;
            wires[a.max(b)] = None;
            wires[a.min(b)] = Some(if left.0 <= right.0 { left } else { right });
        }
        Some(wires)
    }

    #[kani::proof]
    #[kani::unwind(5)]
    fn replay_preserves_tagged_wires() {
        use Rewrite::*;
        let [a, b, c, d] = kani::any::<[u16; 4]>();
        let input = [Some((a, 0)), Some((b, 1)), Some((c, 2)), Some((d, 3))];
        let wire = || usize::from(kani::any::<u8>() & 3);
        let first = Some(Merge(wire(), wire()));
        let second = Some(Merge(wire(), wire()));
        let Some(before) = reduce(input, [first, second]) else {
            // The incumbent has already passed the live-wire check.
            return;
        };
        let mut slots = Slots(vec![
            Slot {
                merge: first,
                prev: None,
                next: Some(1),
            },
            Slot {
                merge: second,
                prev: Some(0),
                next: None,
            },
        ]);
        let rule = match kani::any::<u8>() {
            0 => AssocRight(0),
            1 => AssocLeft(0),
            2 => CommuteDisjoint(0),
            3 => Idempotent(0),
            4 => Idempotent(1),
            _ => Commute(0),
        };
        let result = slots.primitive::<MinSheepIndependent>(rule);
        if matches!(rule, Commute(_)) {
            assert!(matches!(result, Err(ProofError::ForbiddenCommute)));
        } else if result.is_ok() {
            kani::cover!(
                matches!(rule, AssocRight(_)) && a == b && b == c && c == d,
                "rotation on ties"
            );
            kani::cover!(matches!(rule, AssocLeft(_)), "reverse rotation");
            kani::cover!(matches!(rule, CommuteDisjoint(_)), "independent merges");
            kani::cover!(matches!(rule, Idempotent(_)), "deleted merge");
            let after = reduce(input, [slots.0[0].merge, slots.0[1].merge]);
            assert!(after == Some(before));
        }
    }
}
