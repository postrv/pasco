//! Canonical, bounded proposal frames. The owner supplies the expected
//! contract separately. Integer fields are little endian, with no padding.

use super::spread::{self, Claim, Step};
use super::{
    MAX_REWRITES, MAX_STEPS, MAX_WIDTH, Merge, ProofError, Rewrite, SelectionContract, VerifyFuel,
    reserved,
};
use crate::evolution::Rejected;
use crate::spread::sealed::Mode;
use ProofError::InvalidFrame;

const MAGIC: &[u8; 4] = b"NLG1";
const SELECT: u8 = 1;
const SPREAD: u8 = 2;
const LEMMA: u8 = 3;
const HEADER: usize = 21;
// The largest frame is an upgrade whose every rewrite is a lemma application.
pub const MAX_FRAME: usize = HEADER + MAX_STEPS * 4 + MAX_REWRITES * 7;

/// Parsed, metered header. No payload bytes have been read or copied.
pub(crate) struct Header<'a> {
    kind: u8,
    width: usize,
    parameter: u16,
    revision: u64,
    steps: usize,
    count: usize,
    body: &'a [u8],
}

pub(super) struct Reduction {
    pub before: Vec<Merge>,
    pub after: Vec<Merge>,
    pub proof: Vec<Rewrite>,
}

fn check_limits(width: usize, steps: usize, claims: usize) -> Result<(), ProofError> {
    if !(1..=MAX_WIDTH).contains(&width) {
        return Err(ProofError::InvalidWidth);
    }
    if steps > MAX_STEPS || claims > MAX_REWRITES {
        return Err(ProofError::TooLarge);
    }
    Ok(())
}

fn put(out: &mut Vec<u8>, n: usize) -> Result<(), ProofError> {
    out.extend(u16::try_from(n).map_err(|_| InvalidFrame)?.to_le_bytes());
    Ok(())
}

fn header(
    kind: u8,
    width: usize,
    parameter: u16,
    revision: u64,
    steps: usize,
    claims: usize,
    payload: usize,
) -> Result<Vec<u8>, ProofError> {
    let mut out = reserved(HEADER + payload)?;
    out.extend(MAGIC);
    out.push(kind);
    put(&mut out, width)?;
    out.extend(parameter.to_le_bytes());
    out.extend(revision.to_le_bytes());
    put(&mut out, steps)?;
    put(&mut out, claims)?;
    Ok(out)
}

/// Proposer helper. The revision is the current host-supplied head.
pub fn encode_upgrade<C: SelectionContract, const N: usize>(
    revision: u64,
    candidate: &[Merge],
    proof: &[Rewrite],
) -> Result<Vec<u8>, ProofError> {
    encode_reduction::<C, N>(revision, None, candidate, proof)
}

/// Declare a reusable reduction using only primitive rewrites.
pub fn encode_lemma<C: SelectionContract, const N: usize>(
    before: &[Merge],
    after: &[Merge],
    proof: &[Rewrite],
) -> Result<Vec<u8>, ProofError> {
    encode_reduction::<C, N>(0, Some(before), after, proof)
}

fn encode_reduction<C: SelectionContract, const N: usize>(
    revision: u64,
    before: Option<&[Merge]>,
    after: &[Merge],
    proof: &[Rewrite],
) -> Result<Vec<u8>, ProofError> {
    use Rewrite::*;
    let first = before.unwrap_or_default();
    check_limits(N, first.len().max(after.len()), proof.len())?;
    let calls = proof
        .iter()
        .filter(|rule| matches!(rule, ApplyLemma { .. }))
        .count();
    let (kind, extra) = match before {
        Some(_) if calls != 0 => return Err(InvalidFrame),
        Some(_) => (LEMMA, 2 + first.len() * 4),
        None => (SELECT, calls * 4),
    };
    let payload = extra + after.len() * 4 + proof.len() * 3;
    let mut out = header(
        kind,
        N,
        C::OBSERVATION,
        revision,
        after.len(),
        proof.len(),
        payload,
    )?;
    if kind == LEMMA {
        put(&mut out, first.len())?;
    }
    for &Merge(i, j) in first.iter().chain(after) {
        put(&mut out, i)?;
        put(&mut out, j)?;
    }
    for &rule in proof {
        let (opcode, slot) = match rule {
            AssocRight(i) => (0, i),
            AssocLeft(i) => (1, i),
            Idempotent(i) => (2, i),
            CommuteDisjoint(i) => (3, i),
            Commute(i) => (4, i),
            ApplyLemma { slot, .. } => (5, slot),
        };
        out.push(opcode);
        put(&mut out, slot)?;
        if let ApplyLemma { id, offset, .. } = rule {
            out.extend(id.to_le_bytes());
            put(&mut out, offset)?;
        }
    }
    Ok(out)
}

pub fn encode_spread<const N: usize, const K: u16>(
    program: &[Step],
    claims: &[Claim],
) -> Result<Vec<u8>, ProofError> {
    check_limits(N, program.len(), claims.len())?;
    if program.len() != claims.len() {
        return Err(InvalidFrame);
    }
    let mut out = header(
        SPREAD,
        N,
        K,
        0,
        program.len(),
        claims.len(),
        program.len() * 9,
    )?;
    for (&step, claim) in program.iter().zip(claims) {
        let (opcode, i, j) = match step {
            Step::Compare(i, j) => (0, i, j),
            Step::Probe(i, j) => (1, i, j),
        };
        out.push(opcode);
        for n in [i, j, claim.min, claim.max] {
            put(&mut out, n)?;
        }
    }
    Ok(out)
}

fn take<const L: usize>(bytes: &mut &[u8]) -> Result<[u8; L], ProofError> {
    let (field, rest) = bytes.split_first_chunk::<L>().ok_or(InvalidFrame)?;
    *bytes = rest;
    Ok(*field)
}

fn word(bytes: &mut &[u8]) -> Result<usize, ProofError> {
    Ok(usize::from(u16::from_le_bytes(take(bytes)?)))
}

fn rewrite(bytes: &mut &[u8], kind: u8) -> Result<Rewrite, ProofError> {
    use Rewrite::*;
    let [op] = take(bytes)?;
    let slot = word(bytes)?;
    Ok(match op {
        0 => AssocRight(slot),
        1 => AssocLeft(slot),
        2 => Idempotent(slot),
        3 => CommuteDisjoint(slot),
        4 => Commute(slot),
        5 if kind == SELECT => ApplyLemma {
            slot,
            id: u16::from_le_bytes(take(bytes)?),
            offset: word(bytes)?,
        },
        _ => return Err(InvalidFrame),
    })
}

fn merges(bytes: &mut &[u8], count: usize) -> Result<Vec<Merge>, ProofError> {
    let mut result = reserved(count)?;
    for _ in 0..count {
        result.push(Merge(word(bytes)?, word(bytes)?));
    }
    Ok(result)
}

/// A funded attempt always pays one unit. Oversized frames stop there.
/// The body remains borrowed until a consumer admits the header.
pub(crate) fn decode_header<'a>(
    mut bytes: &'a [u8],
    fuel: &mut VerifyFuel,
) -> Result<Header<'a>, ProofError> {
    fuel.reserve(&[1])?;
    if bytes.len() > MAX_FRAME {
        return Err(ProofError::TooLarge);
    }
    fuel.reserve(&[bytes.len().min(HEADER)])?;
    if &take::<4>(&mut bytes)? != MAGIC {
        return Err(InvalidFrame);
    }
    let [kind] = take(&mut bytes)?;
    let width = word(&mut bytes)?;
    let parameter = u16::from_le_bytes(take(&mut bytes)?);
    let revision = u64::from_le_bytes(take(&mut bytes)?);
    let steps = word(&mut bytes)?;
    let count = word(&mut bytes)?;
    check_limits(width, steps, count)?;
    match kind {
        SELECT => {}
        LEMMA if revision == 0 => {}
        SPREAD if revision == 0 && steps == count && bytes.len() == steps * 9 => {}
        _ => return Err(InvalidFrame),
    }
    Ok(Header {
        kind,
        width,
        parameter,
        revision,
        steps,
        count,
        body: bytes,
    })
}

impl Header<'_> {
    fn require(&self, kind: u8, width: usize, parameter: u16) -> Result<(), ProofError> {
        if (self.kind, self.width, self.parameter) != (kind, width, parameter) {
            return Err(ProofError::WrongContract);
        }
        Ok(())
    }

    pub(crate) fn selection<C: SelectionContract, const N: usize>(
        self,
        revision: u64,
        limit: usize,
        max_proof_bytes: usize,
        fuel: &mut VerifyFuel,
    ) -> Result<(Vec<Merge>, Vec<Rewrite>), Rejected> {
        self.require(SELECT, N, C::OBSERVATION)
            .map_err(Rejected::Proof)?;
        if self.revision != revision {
            return Err(Rejected::Proof(ProofError::StaleRevision));
        }
        if self.steps > limit {
            return Err(Rejected::WorkLimit {
                needed: self.steps,
                limit,
            });
        }
        // A primitive takes three bytes and a lemma call takes seven.
        // Charge the actual tail against the cap, independent of its count.
        let proof_bytes = self
            .body
            .len()
            .checked_sub(self.steps * 4)
            .ok_or(Rejected::Proof(InvalidFrame))?;
        if proof_bytes > max_proof_bytes {
            return Err(Rejected::Proof(ProofError::TooLarge));
        }
        let Reduction { after, proof, .. } = self.reduction(fuel).map_err(Rejected::Proof)?;
        Ok((after, proof))
    }

    pub(super) fn lemma<C: SelectionContract, const W: usize>(
        self,
        fuel: &mut VerifyFuel,
    ) -> Result<Reduction, ProofError> {
        self.require(LEMMA, W, C::OBSERVATION)?;
        self.reduction(fuel)
    }

    fn reduction(self, fuel: &mut VerifyFuel) -> Result<Reduction, ProofError> {
        fuel.reserve(&[self.body.len()])?;
        let mut bytes = self.body;
        let prior = if self.kind == LEMMA {
            word(&mut bytes)?
        } else {
            0
        };
        if prior > MAX_STEPS {
            return Err(ProofError::TooLarge);
        }
        // Both schedule lengths are capped. Walk the variable-width tail
        // without allocating, then use the same parser to decode it.
        let mut tail = bytes.get((prior + self.steps) * 4..).ok_or(InvalidFrame)?;
        for _ in 0..self.count {
            rewrite(&mut tail, self.kind)?;
        }
        if !tail.is_empty() {
            return Err(InvalidFrame);
        }
        let before = merges(&mut bytes, prior)?;
        let after = merges(&mut bytes, self.steps)?;
        let mut proof = reserved(self.count)?;
        for _ in 0..self.count {
            proof.push(rewrite(&mut bytes, self.kind)?);
        }
        Ok(Reduction {
            before,
            after,
            proof,
        })
    }
}

/// Host-only diagnostics. Neither a mode nor a disclosure policy is taken
/// from the proposal.
pub fn verify_spread<const N: usize, const K: u16, M: Mode>(
    bytes: &[u8],
    fuel: &mut VerifyFuel,
) -> Result<spread::Checked<N, K, M>, ProofError> {
    let header = decode_header(bytes, fuel)?;
    header.require(SPREAD, N, K)?;
    fuel.reserve(&[header.body.len()])?;
    let mut body = header.body;
    let mut program = reserved(header.steps)?;
    let mut claims = reserved(header.steps)?;
    for _ in 0..header.steps {
        let [op] = take(&mut body)?;
        let i = word(&mut body)?;
        let j = word(&mut body)?;
        program.push(match op {
            0 => Step::Compare(i, j),
            1 => Step::Probe(i, j),
            _ => return Err(InvalidFrame),
        });
        claims.push(Claim {
            min: word(&mut body)?,
            max: word(&mut body)?,
        });
    }
    spread::verify(&program, &claims, fuel)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::proof::CertifiedLemma;
    use crate::spread::Oblivious;
    use crate::tags::MinWeight;

    fn decode(bytes: &[u8]) -> Result<Reduction, ProofError> {
        let mut fuel = VerifyFuel::new(1 + bytes.len());
        let header = decode_header(bytes, &mut fuel)?;
        let result = header.reduction(&mut fuel);
        assert_eq!(fuel.remaining(), 0);
        result
    }

    const APPLY: Rewrite = Rewrite::ApplyLemma {
        id: 3,
        slot: 2,
        offset: 4,
    };

    #[test]
    fn a_selection_header_can_decline_a_body_without_funding_it() {
        let target = [Merge(0, 1)];
        let bytes = encode_upgrade::<MinWeight, 2>(7, &target, &[APPLY]).unwrap();
        for (revision, limit, cap, reason) in [
            (8, 1, 7, Rejected::Proof(ProofError::StaleRevision)),
            (
                7,
                0,
                7,
                Rejected::WorkLimit {
                    needed: 1,
                    limit: 0,
                },
            ),
            (7, 1, 6, Rejected::Proof(ProofError::TooLarge)),
            (7, 1, 7, Rejected::Proof(ProofError::Exhausted)),
        ] {
            let mut fuel = VerifyFuel::new(1 + HEADER);
            let header = decode_header(&bytes, &mut fuel).unwrap();
            assert_eq!(
                header.selection::<MinWeight, 2>(revision, limit, cap, &mut fuel),
                Err(reason)
            );
            assert_eq!(fuel.remaining(), 0);
        }
        let mut fuel = VerifyFuel::new(1 + bytes.len());
        let header = decode_header(&bytes, &mut fuel).unwrap();
        assert_eq!(
            header
                .selection::<MinWeight, 2>(7, 1, 7, &mut fuel)
                .unwrap(),
            (target.to_vec(), vec![APPLY])
        );
        assert_eq!(fuel.remaining(), 0);
    }

    #[test]
    fn mismatched_predicate_and_lemma_width_stop_at_the_header() {
        let spread =
            encode_spread::<2, 10>(&[Step::Compare(0, 1)], &[Claim { min: 2, max: 2 }]).unwrap();
        let lemma = encode_lemma::<MinWeight, 2>(&[Merge(0, 1)], &[Merge(0, 1)], &[]).unwrap();
        let mut fuel = VerifyFuel::new(2 * (1 + HEADER));
        assert!(matches!(
            verify_spread::<2, 11, Oblivious>(&spread, &mut fuel),
            Err(ProofError::WrongContract)
        ));
        assert!(matches!(
            CertifiedLemma::<MinWeight>::verify::<3>(&lemma, &mut fuel),
            Err(ProofError::WrongContract)
        ));
        assert_eq!(fuel.remaining(), 0);
    }

    #[test]
    fn a_lemma_call_has_four_extra_bytes_in_a_mixed_proof() {
        let rules = [Rewrite::AssocLeft(1), APPLY, Rewrite::Commute(0)];
        let mut frame = encode_upgrade::<MinWeight, 8>(7, &[], &rules).unwrap();
        assert_eq!(&frame[HEADER..], &[1, 1, 0, 5, 2, 0, 3, 0, 4, 0, 4, 0, 0]);
        assert_eq!(decode(&frame).unwrap().proof, rules);
        for end in HEADER..frame.len() {
            assert!(matches!(decode(&frame[..end]), Err(InvalidFrame)));
        }
        frame.push(0);
        assert!(matches!(decode(&frame), Err(InvalidFrame)));
    }

    #[test]
    fn declarations_bind_both_patterns_and_forbid_nesting_or_revision() {
        let src = [Merge(0, 0), Merge(0, 1)];
        let dst = [Merge(0, 1)];
        let rules = [Rewrite::Idempotent(0)];
        let mut frame = encode_lemma::<MinWeight, 2>(&src, &dst, &rules).unwrap();
        let Reduction {
            before,
            after,
            proof,
        } = decode(&frame).unwrap();
        assert_eq!(before, src);
        assert_eq!(after, dst);
        assert_eq!(proof, rules);
        frame[9] = 1;
        assert!(matches!(decode(&frame), Err(InvalidFrame)));
        frame[9] = 0;
        frame.truncate(frame.len() - 3);
        frame.extend([5, 2, 0, 3, 0, 4, 0]);
        assert!(matches!(decode(&frame), Err(InvalidFrame)));
        assert_eq!(
            encode_lemma::<MinWeight, 2>(&src, &dst, &[APPLY]),
            Err(InvalidFrame)
        );
    }
}
