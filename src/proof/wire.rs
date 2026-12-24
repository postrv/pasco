//! Canonical, bounded proposal frames. The owner supplies the expected
//! contract separately. Integer fields are little endian, with no padding.

use super::spread::{self, Claim, Step};
use super::{
    MAX_REWRITES, MAX_STEPS, MAX_WIDTH, Merge, ProofError, Rewrite, SelectionContract, VerifyFuel,
    reserved,
};
use crate::spread::sealed::Mode;
use ProofError::InvalidFrame;

const MAGIC: &[u8; 4] = b"NLG1";
const SELECT: u8 = 1;
const SPREAD: u8 = 2;
const LEMMA: u8 = 3;
const HEADER: usize = 21;
// The largest frame is an upgrade whose every rewrite is a lemma application.
pub const MAX_FRAME: usize = HEADER + MAX_STEPS * 4 + MAX_REWRITES * 7;

pub(crate) enum Proposal {
    Selection {
        width: usize,
        observation: u16,
        revision: u64,
        candidate: Vec<Merge>,
        proof: Vec<Rewrite>,
    },
    Lemma {
        width: usize,
        observation: u16,
        before: Vec<Merge>,
        after: Vec<Merge>,
        proof: Vec<Rewrite>,
    },
    Spread {
        width: usize,
        threshold: u16,
        program: Vec<Step>,
        claims: Vec<Claim>,
    },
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

// A funded attempt always pays one unit, even for an empty or oversized
// frame. Reserve the byte charge before reading the first field.
pub(crate) fn decode_proposal(
    mut bytes: &[u8],
    fuel: &mut VerifyFuel,
) -> Result<Proposal, ProofError> {
    fuel.reserve(&[1])?;
    if bytes.len() > MAX_FRAME {
        return Err(ProofError::TooLarge);
    }
    let len = bytes.len();
    fuel.reserve(&[len])?;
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
        SELECT | LEMMA => {
            let prior = if kind == LEMMA {
                if revision != 0 {
                    return Err(InvalidFrame);
                }
                word(&mut bytes)?
            } else {
                0
            };
            if prior > MAX_STEPS {
                return Err(ProofError::TooLarge);
            }
            // Both schedule lengths are capped. Walk the variable-width
            // tail once without allocating, then use the same parser to decode.
            let mut tail = bytes.get((prior + steps) * 4..).ok_or(InvalidFrame)?;
            for _ in 0..count {
                rewrite(&mut tail, kind)?;
            }
            if !tail.is_empty() {
                return Err(InvalidFrame);
            }
            let before = merges(&mut bytes, prior)?;
            let after = merges(&mut bytes, steps)?;
            let mut proof = reserved(count)?;
            for _ in 0..count {
                proof.push(rewrite(&mut bytes, kind)?);
            }
            if kind == LEMMA {
                Ok(Proposal::Lemma {
                    width,
                    observation: parameter,
                    before,
                    after,
                    proof,
                })
            } else {
                Ok(Proposal::Selection {
                    width,
                    observation: parameter,
                    revision,
                    candidate: after,
                    proof,
                })
            }
        }
        SPREAD if revision == 0 && steps == count && bytes.len() == steps * 9 => {
            let mut program = reserved(steps)?;
            let mut claims = reserved(steps)?;
            for _ in 0..steps {
                let [op] = take(&mut bytes)?;
                let i = word(&mut bytes)?;
                let j = word(&mut bytes)?;
                program.push(match op {
                    0 => Step::Compare(i, j),
                    1 => Step::Probe(i, j),
                    _ => return Err(InvalidFrame),
                });
                claims.push(Claim {
                    min: word(&mut bytes)?,
                    max: word(&mut bytes)?,
                });
            }
            Ok(Proposal::Spread {
                width,
                threshold: parameter,
                program,
                claims,
            })
        }
        _ => Err(InvalidFrame),
    }
}

/// Host-only diagnostics. Neither a mode nor a disclosure policy is taken
/// from the proposal.
pub fn verify_spread<const N: usize, const K: u16, M: Mode>(
    bytes: &[u8],
    fuel: &mut VerifyFuel,
) -> Result<spread::Checked<N, K, M>, ProofError> {
    let Proposal::Spread {
        width,
        threshold,
        program,
        claims,
    } = decode_proposal(bytes, fuel)?
    else {
        return Err(ProofError::WrongContract);
    };
    if width != N || threshold != K {
        return Err(ProofError::WrongContract);
    }
    spread::verify(&program, &claims, fuel)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tags::MinWeight;

    fn decode(bytes: &[u8]) -> Result<Proposal, ProofError> {
        let mut fuel = VerifyFuel::new(1 + bytes.len());
        let result = decode_proposal(bytes, &mut fuel);
        assert_eq!(fuel.remaining(), 0);
        result
    }

    const APPLY: Rewrite = Rewrite::ApplyLemma {
        id: 3,
        slot: 2,
        offset: 4,
    };

    #[test]
    fn a_lemma_call_has_four_extra_bytes_in_a_mixed_proof() {
        let rules = [Rewrite::AssocLeft(1), APPLY, Rewrite::Commute(0)];
        let mut frame = encode_upgrade::<MinWeight, 8>(7, &[], &rules).unwrap();
        assert_eq!(&frame[HEADER..], &[1, 1, 0, 5, 2, 0, 3, 0, 4, 0, 4, 0, 0]);
        let Proposal::Selection { proof, .. } = decode(&frame).unwrap() else {
            panic!("expected a selection frame");
        };
        assert_eq!(proof, rules);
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
        let Proposal::Lemma {
            before,
            after,
            proof,
            ..
        } = decode(&frame).unwrap()
        else {
            panic!("expected a lemma frame");
        };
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
