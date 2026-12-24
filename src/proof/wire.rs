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
const HEADER: usize = 21;
pub const MAX_FRAME: usize = HEADER + MAX_STEPS * 4 + MAX_REWRITES * 3;

pub(crate) enum Proposal {
    Selection {
        width: usize,
        observation: u16,
        revision: u64,
        candidate: Vec<Merge>,
        proof: Vec<Rewrite>,
    },
    Spread {
        width: usize,
        threshold: u16,
        program: Vec<Step>,
        claims: Vec<Claim>,
    },
}

fn size(kind: u8, width: usize, steps: usize, claims: usize) -> Result<usize, ProofError> {
    if !(1..=MAX_WIDTH).contains(&width) {
        return Err(ProofError::InvalidWidth);
    }
    if steps > MAX_STEPS || claims > MAX_REWRITES {
        return Err(ProofError::TooLarge);
    }
    // These counts are capped above, before any product or allocation.
    match kind {
        SELECT => Ok(HEADER + steps * 4 + claims * 3),
        SPREAD if steps == claims => Ok(HEADER + steps * 9),
        _ => Err(InvalidFrame),
    }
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
) -> Result<Vec<u8>, ProofError> {
    let mut out = reserved(size(kind, width, steps, claims)?)?;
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
    let mut out = header(
        SELECT,
        N,
        C::OBSERVATION,
        revision,
        candidate.len(),
        proof.len(),
    )?;
    for &Merge(i, j) in candidate {
        put(&mut out, i)?;
        put(&mut out, j)?;
    }
    for &rule in proof {
        use Rewrite::*;
        let (opcode, slot) = match rule {
            AssocRight(i) => (0, i),
            AssocLeft(i) => (1, i),
            Idempotent(i) => (2, i),
            CommuteDisjoint(i) => (3, i),
            Commute(i) => (4, i),
        };
        out.push(opcode);
        put(&mut out, slot)?;
    }
    Ok(out)
}

pub fn encode_spread<const N: usize, const K: u16>(
    program: &[Step],
    claims: &[Claim],
) -> Result<Vec<u8>, ProofError> {
    let mut out = header(SPREAD, N, K, 0, program.len(), claims.len())?;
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
    if len != size(kind, width, steps, count)? {
        return Err(InvalidFrame);
    }
    match kind {
        SELECT => {
            let mut candidate = reserved(steps)?;
            let mut proof = reserved(count)?;
            for _ in 0..steps {
                candidate.push(Merge(word(&mut bytes)?, word(&mut bytes)?));
            }
            for _ in 0..count {
                use Rewrite::*;
                let [op] = take(&mut bytes)?;
                let slot = word(&mut bytes)?;
                proof.push(match op {
                    0 => AssocRight(slot),
                    1 => AssocLeft(slot),
                    2 => Idempotent(slot),
                    3 => CommuteDisjoint(slot),
                    4 => Commute(slot),
                    _ => return Err(InvalidFrame),
                });
            }
            Ok(Proposal::Selection {
                width,
                observation: parameter,
                revision,
                candidate,
                proof,
            })
        }
        SPREAD if revision == 0 => {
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
