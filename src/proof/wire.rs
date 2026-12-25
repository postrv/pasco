//! Canonical, bounded proposal frames. The owner supplies the expected
//! contract separately. Integer fields are little endian, with no padding.

use super::spread::{self, Claim, Step};
use super::{
    MAX_REWRITES, MAX_STEPS, MAX_WIDTH, Merge, ProofError, Rewrite, SelectionContract, VerifyFuel,
    reserved,
};
use crate::contract::CostMode;
use crate::evolution::Rejected;
use crate::spread::sealed::Mode;
use ProofError::InvalidFrame;

const MAGIC: &[u8; 4] = b"NLG1";
const SELECT: u8 = 1;
const SPREAD: u8 = 2;
const LEMMA: u8 = 3;
pub(crate) const HEADER: usize = 21;
pub(crate) const SPREAD_STEP_BYTES: usize = 9;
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
    let mut out = reserved(
        HEADER
            .checked_add(payload)
            .ok_or(ProofError::SizeOverflow)?,
    )?;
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
    encode_upgrade_width::<C>(N, revision, candidate, proof)
}

/// Encode a proposal for a selection whose width comes from a public snapshot.
pub fn encode_upgrade_width<C: SelectionContract>(
    width: usize,
    revision: u64,
    candidate: &[Merge],
    proof: &[Rewrite],
) -> Result<Vec<u8>, ProofError> {
    encode_reduction::<C>(width, revision, None, candidate, proof)
}

/// Declare a reusable reduction using only primitive rewrites.
pub fn encode_lemma<C: SelectionContract, const N: usize>(
    before: &[Merge],
    after: &[Merge],
    proof: &[Rewrite],
) -> Result<Vec<u8>, ProofError> {
    encode_lemma_width::<C>(N, before, after, proof)
}

/// Encode a local declaration. Its width can be smaller than the service's.
pub fn encode_lemma_width<C: SelectionContract>(
    width: usize,
    before: &[Merge],
    after: &[Merge],
    proof: &[Rewrite],
) -> Result<Vec<u8>, ProofError> {
    encode_reduction::<C>(width, 0, Some(before), after, proof)
}

fn encode_reduction<C: SelectionContract>(
    width: usize,
    revision: u64,
    before: Option<&[Merge]>,
    after: &[Merge],
    proof: &[Rewrite],
) -> Result<Vec<u8>, ProofError> {
    use Rewrite::*;
    let first = before.unwrap_or_default();
    check_limits(width, first.len().max(after.len()), proof.len())?;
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
        width,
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

/// Public data only. A snapshot cannot stand in for a verified selection.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectionSnapshot {
    pub width: usize,
    pub observation: u16,
    pub revision: u64,
    pub program: Vec<Merge>,
}

/// Read a proof-free NLG1 schedule for a proposer. Check syntax and wire
/// bounds without trusting its claimed observation or executing the program.
pub fn decode_selection_snapshot(bytes: &[u8]) -> Result<SelectionSnapshot, ProofError> {
    use super::{MinSheepAny, MinSheepCanonical, MinSheepIndependent, MinWeight};
    let mut fuel = VerifyFuel::new(1 + MAX_FRAME);
    let header = decode_header(bytes, &mut fuel)?;
    if header.kind != SELECT
        || header.count != 0
        || !matches!(
            header.parameter,
            MinWeight::OBSERVATION
                | MinSheepCanonical::OBSERVATION
                | MinSheepIndependent::OBSERVATION
                | MinSheepAny::OBSERVATION
        )
    {
        return Err(InvalidFrame);
    }
    let width = header.width;
    let observation = header.parameter;
    let revision = header.revision;
    let program = header.reduction(&mut fuel)?.after;
    if program.iter().any(|&Merge(i, j)| i >= width || j >= width) {
        return Err(ProofError::InvalidWire);
    }
    Ok(SelectionSnapshot {
        width,
        observation,
        revision,
        program,
    })
}

pub fn encode_spread<const N: usize, const K: u16>(
    program: &[Step],
    claims: &[Claim],
) -> Result<Vec<u8>, ProofError> {
    encode_dynamic::<N>(K, program, claims)
}

/// Encode the same spread frame when a graph's threshold is known at runtime.
pub fn encode_dynamic<const N: usize>(
    threshold: u16,
    program: &[Step],
    claims: &[Claim],
) -> Result<Vec<u8>, ProofError> {
    encode_dynamic_width(N, threshold, program, claims)
}

pub(crate) fn encode_dynamic_width(
    width: usize,
    threshold: u16,
    program: &[Step],
    claims: &[Claim],
) -> Result<Vec<u8>, ProofError> {
    check_limits(width, program.len(), claims.len())?;
    if program.len() != claims.len() {
        return Err(InvalidFrame);
    }
    let payload = program
        .len()
        .checked_mul(SPREAD_STEP_BYTES)
        .ok_or(ProofError::SizeOverflow)?;
    let mut out = header(
        SPREAD,
        width,
        threshold,
        0,
        program.len(),
        claims.len(),
        payload,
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
        SPREAD
            if revision == 0
                && steps == count
                && steps.checked_mul(SPREAD_STEP_BYTES) == Some(bytes.len()) => {}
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

    pub(crate) fn selection<C: SelectionContract>(
        self,
        width: usize,
        revision: u64,
        limit: usize,
        max_proof_bytes: usize,
        fuel: &mut VerifyFuel,
    ) -> Result<(Vec<Merge>, Vec<Rewrite>), Rejected> {
        self.require(SELECT, width, C::OBSERVATION)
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

    pub(super) fn lemma<C: SelectionContract>(
        self,
        expected: Option<usize>,
        max_width: usize,
        max_proof_bytes: usize,
        fuel: &mut VerifyFuel,
    ) -> Result<(usize, Reduction), ProofError> {
        self.require(LEMMA, expected.unwrap_or(self.width), C::OBSERVATION)?;
        if self.width > max_width {
            return Err(ProofError::InvalidWidth);
        }
        // Lemmas contain only primitive, three-byte rewrites.
        if self.count * 3 > max_proof_bytes {
            return Err(ProofError::TooLarge);
        }
        Ok((self.width, self.reduction(fuel)?))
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

    fn spread(
        self,
        width: usize,
        expected_threshold: u16,
        fuel: &mut VerifyFuel,
    ) -> Result<(Vec<Step>, Vec<Claim>), ProofError> {
        self.require(SPREAD, width, expected_threshold)?;
        fuel.reserve(&[self.body.len()])?;
        let mut body = self.body;
        let mut program = reserved(self.steps)?;
        let mut claims = reserved(self.steps)?;
        for _ in 0..self.steps {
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
        Ok((program, claims))
    }
}

/// Host-only diagnostics. Neither a mode nor a disclosure policy is taken
/// from the proposal.
pub fn verify_spread<const N: usize, const K: u16, M: Mode>(
    bytes: &[u8],
    fuel: &mut VerifyFuel,
) -> Result<spread::Checked<N, K, M>, ProofError> {
    let (program, claims) = decode_header(bytes, fuel)?.spread(N, K, fuel)?;
    spread::verify(&program, &claims, fuel)
}

// Proposers can read a public threshold without running the proof. Executable
// nodes still require the full nested verifier on admission.
pub(crate) fn spread_threshold(width: usize, bytes: &[u8]) -> Result<u16, ProofError> {
    let header = decode_header(bytes, &mut VerifyFuel::new(1 + HEADER))?;
    header.require(SPREAD, width, header.parameter)?;
    Ok(header.parameter)
}

/// Each nested frame incurs the same ingress, byte and proof charges as
/// `verify_spread`. The graph checker binds the resulting threshold to a slot.
pub(crate) fn verify_dynamic_width<const N: usize>(
    width: usize,
    frame: &[u8],
    mode: CostMode,
    fuel: &mut VerifyFuel,
) -> Result<spread::Dynamic<N>, ProofError> {
    let header = decode_header(frame, fuel)?;
    spread::check_width::<N>(width)?;
    let threshold = header.parameter;
    let (program, claims) = header.spread(width, threshold, fuel)?;
    spread::verify_dynamic(width, threshold, mode, &program, &claims, fuel)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::proof::spread::{
        Step::{Compare, Probe},
        propose,
    };
    use crate::proof::{CertifiedLemma, RunError};
    use crate::spread::Oblivious;
    use crate::tags::MinWeight;
    use crate::{Arena, Fuel};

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
    fn runtime_width_checks_both_the_contract_and_the_execution_slice() {
        let steps = [Compare(0, 1)];
        let claims = propose::<2>(&steps).unwrap();
        let frame = encode_dynamic_width(2, 7, &steps, &claims).unwrap();
        assert_eq!(frame, encode_dynamic::<2>(7, &steps, &claims).unwrap());
        assert_eq!(spread_threshold(2, &frame), Ok(7));
        assert_eq!(spread_threshold(3, &frame), Err(ProofError::WrongContract));
        let mut header_budget = VerifyFuel::new(2 * (1 + HEADER));
        let mode = CostMode::Oblivious;
        assert_eq!(
            verify_dynamic_width::<0>(3, &frame, mode, &mut header_budget).unwrap_err(),
            ProofError::WrongContract
        );
        assert_eq!(
            verify_dynamic_width::<3>(2, &frame, mode, &mut header_budget).unwrap_err(),
            ProofError::InvalidWidth
        );
        assert_eq!(header_budget.remaining(), 0);
        let mut budget = VerifyFuel::new(1 + frame.len() + 3);
        let plan = verify_dynamic_width::<0>(2, &frame, mode, &mut budget).unwrap();
        assert_eq!(budget.remaining(), 0);
        assert_eq!((plan.max_fuel(), plan.depth()), (3, 2));
        let mut fuel = Fuel::new(3);
        let mut arena = Arena::try_new(3).unwrap();
        assert_eq!(
            plan.run_slice(&[0], Some(&mut arena), &mut fuel),
            Err(RunError::InvalidProgram)
        );
        assert_eq!(
            plan.run_slice(&[0, 1, 2], None, &mut fuel),
            Err(RunError::InvalidProgram)
        );
        assert_eq!(fuel.remaining(), 3);
        assert_eq!(plan.run_slice(&[8, 1], None, &mut fuel), Ok(true));
        assert_eq!(fuel.remaining(), 0);
    }

    #[test]
    fn runtime_flag_charges_for_every_wire_at_the_width_limit() {
        for width in [0, MAX_WIDTH + 1] {
            assert_eq!(
                encode_dynamic_width(width, 0, &[], &[]),
                Err(ProofError::InvalidWidth)
            );
        }
        assert_eq!(
            encode_dynamic::<0>(0, &[], &[]),
            Err(ProofError::InvalidWidth)
        );
        let frame = encode_dynamic_width(MAX_WIDTH, 0, &[], &[]).unwrap();
        let mut budget = VerifyFuel::new(1 + frame.len() + MAX_WIDTH);
        let plan =
            verify_dynamic_width::<0>(MAX_WIDTH, &frame, CostMode::Oblivious, &mut budget).unwrap();
        assert_eq!(budget.remaining(), 0);
        assert_eq!((plan.max_fuel(), plan.depth()), (MAX_WIDTH, 1));
        let mut fuel = Fuel::new(MAX_WIDTH);
        let mut arena = Arena::try_new(MAX_WIDTH).unwrap();
        assert_eq!(
            plan.run_slice(&[1; MAX_WIDTH], Some(&mut arena), &mut fuel),
            Ok(true)
        );
        assert_eq!(fuel.remaining(), 0);
    }

    #[test]
    fn typed_and_runtime_thresholds_share_bytes_charges_and_execution() {
        let steps = [Compare(0, 1), Compare(2, 3), Compare(0, 2), Compare(1, 3)];
        let claims = propose::<4>(&steps).unwrap();
        let frame = encode_dynamic::<4>(17, &steps, &claims).unwrap();
        assert_eq!(frame, encode_spread::<4, 17>(&steps, &claims).unwrap());
        let fee = 1 + frame.len() + 4 + steps.len();
        let mut budget = VerifyFuel::new(2 * fee);
        let typed = verify_spread::<4, 17, Oblivious>(&frame, &mut budget).unwrap();
        assert_eq!(budget.remaining(), fee);
        let runtime =
            verify_dynamic_width::<4>(4, &frame, CostMode::Oblivious, &mut budget).unwrap();
        assert_eq!(budget.remaining(), 0);
        let mut arena = Arena::try_new(4).unwrap();
        for checked in [typed.into_dynamic(), runtime] {
            assert_eq!(checked.threshold(), 17);
            assert_eq!(checked.mode(), CostMode::Oblivious);
            assert_eq!(checked.program(), steps);
            assert_eq!((checked.max_fuel(), checked.depth()), (8, 3));
            for (input, flag) in [([32, 25, 16, 24], false), ([32, 25, 15, 24], true)] {
                let mut short = Fuel::new(7);
                assert!(
                    checked
                        .run_slice(&input, Some(&mut arena), &mut short)
                        .is_err()
                );
                assert_eq!(short.remaining(), 7);
                let mut fuel = Fuel::new(16);
                assert_eq!(checked.run_slice(&input, None, &mut fuel), Ok(flag));
                assert_eq!(
                    checked.run_slice(&input, Some(&mut arena), &mut fuel),
                    Ok(flag)
                );
                assert_eq!(fuel.remaining(), 0);
            }
        }
    }

    #[test]
    fn flag_depth_uses_wire_dependencies_and_the_final_test() {
        let steps: Vec<_> = (0..16)
            .step_by(2)
            .map(|i| Compare(i, i + 1))
            .chain((2..16).step_by(2).map(|i| Compare(0, i)))
            .chain((1..15).step_by(2).map(|i| Compare(i, 15)))
            .collect();
        let claims = propose::<16>(&steps).unwrap();
        let frame = encode_dynamic::<16>(10, &steps, &claims).unwrap();
        let mut budget = VerifyFuel::new(1 + frame.len() + 38);
        let plan =
            verify_dynamic_width::<16>(16, &frame, CostMode::Oblivious, &mut budget).unwrap();
        assert_eq!((plan.max_fuel(), plan.depth()), (38, 9));
        assert_eq!(budget.remaining(), 0);
    }

    #[test]
    fn runtime_probes_pay_for_pair_coverage_and_use_the_longest_prefix() {
        let steps = [
            Compare(0, 1),
            Compare(2, 3),
            Probe(0, 1),
            Probe(2, 3),
            Probe(1, 2),
        ];
        let claims = propose::<4>(&steps).unwrap();
        let frame = encode_dynamic::<4>(10, &steps, &claims).unwrap();
        let base = 1 + frame.len() + 4 + steps.len();
        let pair_fee = 4 * (8 + steps.len() + 1);
        let mut short = VerifyFuel::new(base + pair_fee - 1);
        assert_eq!(
            verify_dynamic_width::<0>(4, &frame, CostMode::Adaptive, &mut short).unwrap_err(),
            ProofError::Exhausted
        );
        assert_eq!(short.remaining(), pair_fee - 1);
        let mut budget = VerifyFuel::new(2 * (base + pair_fee));
        assert_eq!(
            verify_dynamic_width::<0>(4, &frame, CostMode::Oblivious, &mut budget).unwrap_err(),
            ProofError::VariableWork
        );
        let adaptive =
            verify_dynamic_width::<0>(4, &frame, CostMode::Adaptive, &mut budget).unwrap();
        assert_eq!(budget.remaining(), 0);
        assert_eq!((adaptive.max_fuel(), adaptive.depth()), (9, 6));
        let mut fuel = Fuel::new(9);
        assert_eq!(
            adaptive.run_slice(&[0, 10, 5, 5], None, &mut fuel),
            Ok(true)
        );
        assert_eq!(fuel.remaining(), 2);

        // With K = 0 the first probe is unconditional, even in fixed mode.
        let zero = encode_dynamic::<4>(0, &steps, &claims).unwrap();
        let mut budget = VerifyFuel::new(base);
        let fixed = verify_dynamic_width::<0>(4, &zero, CostMode::Oblivious, &mut budget).unwrap();
        assert_eq!(budget.remaining(), 0);
        assert_eq!((fixed.max_fuel(), fixed.depth()), (7, 4));
        assert_eq!(fixed.run_slice(&[0; 4], None, &mut Fuel::new(7)), Ok(true));
    }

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
                header.selection::<MinWeight>(2, revision, limit, cap, &mut fuel),
                Err(reason)
            );
            assert_eq!(fuel.remaining(), 0);
        }
        let mut fuel = VerifyFuel::new(1 + bytes.len());
        let header = decode_header(&bytes, &mut fuel).unwrap();
        assert_eq!(
            header
                .selection::<MinWeight>(2, 7, 1, 7, &mut fuel)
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
        let mut fuel = VerifyFuel::new(3 * (1 + HEADER));
        assert!(matches!(
            verify_spread::<2, 11, Oblivious>(&spread, &mut fuel),
            Err(ProofError::WrongContract)
        ));
        assert!(matches!(
            verify_dynamic_width::<3>(3, &spread, CostMode::Adaptive, &mut fuel),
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
