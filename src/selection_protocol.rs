//! Selection proposer I/O. Each PSQ1 request carries a proof-free public NLG1
//! schedule and the digests of certified lemmas in ID order. A PSR1 reply
//! commits to the supplied revision and digest and wraps one NLG1 proposal.
//! The host still checks the inner proof against its own service and budget.

use std::io::{self, Read, Write};

use crate::digest::{Digest, sha256};
use crate::evolution::{Cost, CostImprovement, MAX_LEMMAS};
use crate::graph::wire::GraphHead;
use crate::proof::wire::{
    self, SelectionSnapshot, decode_selection_snapshot, encode_lemma_width, encode_upgrade_width,
};
use crate::proof::{MAX_STEPS, Merge, ProofError, Rewrite, SelectionContract, reserved};
use crate::protocol::Decision;
use crate::tags::{MinSheepAny, MinSheepCanonical, MinSheepIndependent, MinWeight};
use ProofError::{InvalidFrame, StaleRevision, TooLarge};

const REQUEST_HEADER: usize = 4 + 2 + 3 * 8 + 4 + 40 + 1;
const MAX_SNAPSHOT: usize = wire::HEADER + MAX_STEPS * 4;
pub const MAX_REQUEST: usize = REQUEST_HEADER + MAX_LEMMAS * 32 + MAX_SNAPSHOT;
/// Magic, request head and proposal kind. Excludes the u32 transport prefix.
pub const REPLY_HEADER: usize = 4 + 40 + 1;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Request {
    pub previous: Decision,
    pub objective: CostImprovement,
    pub cost: Cost,
    pub max_verify: usize,
    /// Maximum inner NLG1 length, excluding the PSR1 envelope.
    pub max_bytes: usize,
    pub head: GraphHead,
    pub snapshot: Vec<u8>,
    pub lemmas: Vec<Digest>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Lemma,
    Upgrade,
}

fn take<const N: usize>(bytes: &mut &[u8]) -> Result<[u8; N], ProofError> {
    let (field, rest) = bytes.split_first_chunk().ok_or(InvalidFrame)?;
    *bytes = rest;
    Ok(*field)
}

fn units(bytes: &mut &[u8]) -> Result<usize, ProofError> {
    usize::try_from(u64::from_le_bytes(take(bytes)?)).map_err(|_| TooLarge)
}

fn put_head(out: &mut Vec<u8>, head: GraphHead) {
    out.extend(head.revision.to_le_bytes());
    out.extend(head.digest.as_bytes());
}

fn read_head(bytes: &mut &[u8]) -> Result<GraphHead, ProofError> {
    Ok(GraphHead {
        revision: u64::from_le_bytes(take(bytes)?),
        digest: Digest::from_bytes(take(bytes)?),
    })
}

impl Request {
    fn schedule(&self) -> Result<SelectionSnapshot, ProofError> {
        if self.max_bytes > wire::MAX_FRAME
            || self.lemmas.len() > MAX_LEMMAS
            || self.snapshot.len() > MAX_SNAPSHOT
        {
            return Err(TooLarge);
        }
        let snapshot = decode_selection_snapshot(&self.snapshot)?;
        if self.head.revision != snapshot.revision {
            return Err(StaleRevision);
        }
        Ok(snapshot)
    }

    pub fn encode(&self) -> Result<Vec<u8>, ProofError> {
        self.schedule()?;
        let mut out = reserved(REQUEST_HEADER + self.lemmas.len() * 32 + self.snapshot.len())?;
        out.extend(b"PSQ1");
        out.push(match self.previous {
            Decision::Initial => 0,
            Decision::Accepted => 1,
            Decision::Declined => 2,
        });
        out.push(match self.objective {
            CostImprovement::Work => 1,
            CostImprovement::Depth => 2,
            CostImprovement::Pareto => 3,
        });
        for value in [self.cost.work, self.cost.depth, self.max_verify] {
            out.extend((value as u64).to_le_bytes());
        }
        let max_bytes = u32::try_from(self.max_bytes).map_err(|_| TooLarge)?;
        let lemma_count = u8::try_from(self.lemmas.len()).map_err(|_| TooLarge)?;
        out.extend(max_bytes.to_le_bytes());
        put_head(&mut out, self.head);
        out.push(lemma_count);
        for digest in &self.lemmas {
            out.extend(digest.as_bytes());
        }
        out.extend(&self.snapshot);
        Ok(out)
    }

    pub fn decode(mut bytes: &[u8]) -> Result<Self, ProofError> {
        if bytes.len() > MAX_REQUEST {
            return Err(TooLarge);
        }
        if &take::<4>(&mut bytes)? != b"PSQ1" {
            return Err(InvalidFrame);
        }
        let [status, rule] = take(&mut bytes)?;
        let previous = match status {
            0 => Decision::Initial,
            1 => Decision::Accepted,
            2 => Decision::Declined,
            _ => return Err(InvalidFrame),
        };
        let objective = match rule {
            1 => CostImprovement::Work,
            2 => CostImprovement::Depth,
            3 => CostImprovement::Pareto,
            _ => return Err(InvalidFrame),
        };
        let cost = Cost {
            work: units(&mut bytes)?,
            depth: units(&mut bytes)?,
        };
        let max_verify = units(&mut bytes)?;
        let max_bytes =
            usize::try_from(u32::from_le_bytes(take(&mut bytes)?)).map_err(|_| TooLarge)?;
        let head = read_head(&mut bytes)?;
        let [n] = take(&mut bytes)?;
        let count = usize::from(n);
        if count > MAX_LEMMAS || max_bytes > wire::MAX_FRAME {
            return Err(TooLarge);
        }
        let mut lemmas = reserved(count)?;
        for _ in 0..count {
            lemmas.push(Digest::from_bytes(take(&mut bytes)?));
        }
        if bytes.len() > MAX_SNAPSHOT {
            return Err(TooLarge);
        }
        let mut snapshot = reserved(bytes.len())?;
        snapshot.extend_from_slice(bytes);
        let request = Self {
            previous,
            objective,
            cost,
            max_verify,
            max_bytes,
            head,
            snapshot,
            lemmas,
        };
        request.schedule()?;
        Ok(request)
    }

    /// Return the built-in proposer's next PSR1 message, or stop if the
    /// source is already balanced, unsuitable, or this strategy was declined.
    pub fn propose(&self) -> Result<Option<Vec<u8>>, ProofError> {
        let source = self.schedule()?;
        let width = source.width;
        if self.previous == Decision::Declined
            || width < 4
            || !source
                .program
                .iter()
                .copied()
                .eq((1..width).map(|i| Merge(0, i)))
        {
            return Ok(None);
        }
        let cost = Cost {
            work: width - 1,
            depth: width.next_power_of_two().trailing_zeros() as usize,
        };
        if !self.objective.accepts(self.cost, cost) {
            return Ok(None);
        }
        match source.observation {
            MinSheepCanonical::OBSERVATION => self.plan::<MinSheepCanonical>(source, cost),
            MinSheepIndependent::OBSERVATION => self.plan::<MinSheepIndependent>(source, cost),
            MinWeight::OBSERVATION => self.plan::<MinWeight>(source, cost),
            MinSheepAny::OBSERVATION => self.plan::<MinSheepAny>(source, cost),
            _ => Err(InvalidFrame),
        }
    }

    fn plan<C: SelectionContract>(
        &self,
        source: SelectionSnapshot,
        cost: Cost,
    ) -> Result<Option<Vec<u8>>, ProofError> {
        let width = source.width;
        let mut target = reserved(cost.work)?;
        // At most half the leaves at each level require a rotation.
        let mut proof = reserved((width / 2) * cost.depth)?;
        balance(0, width, &mut target, &mut proof);
        let lemma = encode_lemma_width::<C>(width, &source.program, &target, &proof)?;
        let digest = sha256(&lemma);
        let (kind, frame) = if let Some(index) = self.lemmas.iter().position(|d| *d == digest) {
            let id = u16::try_from(index).map_err(|_| TooLarge)?;
            let call = Rewrite::ApplyLemma {
                id,
                slot: 0,
                offset: 0,
            };
            (
                Kind::Upgrade,
                encode_upgrade_width::<C>(width, self.head.revision, &target, &[call])?,
            )
        } else if self.lemmas.len() < MAX_LEMMAS {
            (Kind::Lemma, lemma)
        } else {
            return Ok(None);
        };
        if frame.len() > self.max_bytes || frame.len() + 1 > self.max_verify {
            return Ok(None);
        }
        encode_reply(self.head, kind, &frame).map(Some)
    }
}

// Rotate the last merges of the left fold to produce two adjacent folds.
// Recurse on their contiguous slots, then merge the two roots. No rule
// permutes leaves, so tied sheep retain the same priority for any width.
fn balance(base: usize, width: usize, target: &mut Vec<Merge>, proof: &mut Vec<Rewrite>) {
    if width <= 1 {
        return;
    }
    let left = width.div_ceil(2);
    let slot = target.len();
    proof.extend((slot + left - 1..slot + width - 2).map(Rewrite::AssocRight));
    balance(base, left, target, proof);
    balance(base + left, width - left, target, proof);
    target.push(Merge(base, base + left));
}

/// Wrap the bytes without certifying them. Kind tags match the NLG1 tags.
pub fn encode_reply(head: GraphHead, kind: Kind, frame: &[u8]) -> Result<Vec<u8>, ProofError> {
    if frame.len() > wire::MAX_FRAME {
        return Err(TooLarge);
    }
    let mut out = reserved(REPLY_HEADER + frame.len())?;
    out.extend(b"PSR1");
    put_head(&mut out, head);
    out.push(match kind {
        Kind::Upgrade => 1,
        Kind::Lemma => 3,
    });
    out.extend(frame);
    Ok(out)
}

/// The caller enforces its own byte and verification limits before submitting
/// the returned bytes to the appropriate proof checker.
pub fn decode_reply(mut bytes: &[u8], expected: GraphHead) -> Result<(Kind, &[u8]), ProofError> {
    if bytes.len() > REPLY_HEADER + wire::MAX_FRAME {
        return Err(TooLarge);
    }
    if &take::<4>(&mut bytes)? != b"PSR1" {
        return Err(InvalidFrame);
    }
    if read_head(&mut bytes)? != expected {
        return Err(StaleRevision);
    }
    let [tag] = take(&mut bytes)?;
    let kind = match tag {
        1 => Kind::Upgrade,
        3 => Kind::Lemma,
        _ => return Err(InvalidFrame),
    };
    if bytes.len() < wire::HEADER || !bytes.starts_with(b"NLG1") || bytes.get(4) != Some(&tag) {
        return Err(InvalidFrame);
    }
    Ok((kind, bytes))
}

fn invalid(reason: ProofError) -> io::Error {
    if reason == ProofError::AllocationFailed {
        return io::ErrorKind::OutOfMemory.into();
    }
    io::Error::new(
        io::ErrorKind::InvalidData,
        format!("invalid selection message ({reason:?})"),
    )
}

/// Run the deterministic selection proposer. Each transport message starts
/// with its byte length as a little-endian u32. A zero reply finishes.
pub fn serve(mut reader: impl Read, mut writer: impl Write) -> io::Result<()> {
    loop {
        let mut first = [0; 1];
        match reader.read_exact(&mut first) {
            Err(e) if e.kind() == io::ErrorKind::UnexpectedEof => return Ok(()),
            result => result?,
        }
        let mut rest = [0; 3];
        reader.read_exact(&mut rest)?;
        let [a] = first;
        let [b, c, d] = rest;
        let size =
            usize::try_from(u32::from_le_bytes([a, b, c, d])).map_err(|_| invalid(TooLarge))?;
        if !(REQUEST_HEADER + wire::HEADER..=MAX_REQUEST).contains(&size) {
            return Err(invalid(InvalidFrame));
        }
        let mut bytes = reserved(size).map_err(invalid)?;
        bytes.resize(size, 0);
        reader.read_exact(&mut bytes)?;
        let request = Request::decode(&bytes).map_err(invalid)?;
        let Some(reply) = request.propose().map_err(invalid)? else {
            writer.write_all(&[0; 4])?;
            return writer.flush();
        };
        let reply_len = u32::try_from(reply.len()).map_err(|_| invalid(TooLarge))?;
        writer.write_all(&reply_len.to_le_bytes())?;
        writer.write_all(&reply)?;
        writer.flush()?;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::evolution::{ProofLimits, ProofService};
    use crate::proof::{MAX_WIDTH, VerifyFuel};

    fn deploy<C: SelectionContract>(width: usize) -> ProofService<C, 0> {
        let scan: Vec<_> = (1..width).map(|i| Merge(0, i)).collect();
        ProofService::deploy_runtime(
            width,
            &scan,
            scan.len(),
            CostImprovement::Pareto,
            ProofLimits::default(),
            &mut VerifyFuel::new(2 * width),
        )
        .unwrap()
    }

    fn request<C: SelectionContract>(host: &ProofService<C, 0>) -> Request {
        Request {
            previous: if host.revision() == 1 {
                Decision::Initial
            } else {
                Decision::Accepted
            },
            objective: CostImprovement::Pareto,
            cost: host.cost(),
            max_verify: 2_000,
            max_bytes: 8_192,
            head: GraphHead {
                revision: host.revision(),
                digest: host.head_digest(),
            },
            snapshot: encode_upgrade_width::<C>(host.width(), host.revision(), host.program(), &[])
                .unwrap(),
            lemmas: host.lemma_digests().collect(),
        }
    }

    fn roundtrip(request: Request) -> Option<Vec<u8>> {
        let body = request.encode().unwrap();
        assert_eq!(Request::decode(&body).unwrap(), request);
        let mut input = (body.len() as u32).to_le_bytes().to_vec();
        input.extend(body);
        let mut output = Vec::new();
        serve(&input[..], &mut output).unwrap();
        let (len, reply) = output.split_first_chunk().unwrap();
        assert_eq!(u32::from_le_bytes(*len) as usize, reply.len());
        (!reply.is_empty()).then(|| reply.to_vec())
    }

    fn improve<C: SelectionContract>(width: usize) {
        let mut host = deploy::<C>(width);
        let first = request(&host);
        let declaration = roundtrip(first.clone()).unwrap();
        let (kind, lemma) = decode_reply(&declaration, first.head).unwrap();
        assert_eq!(kind, Kind::Lemma);
        let mut fuel = VerifyFuel::new(first.max_verify);
        let id = host.register_lemma_bytes(lemma, &mut fuel).unwrap();
        assert_eq!(host.revision(), 2);
        assert_eq!(host.cost(), first.cost);

        let second = request(&host);
        assert_eq!(second.lemmas, [sha256(lemma)]);
        let candidate = roundtrip(second.clone()).unwrap();
        let (kind, frame) = decode_reply(&candidate, second.head).unwrap();
        assert_eq!(kind, Kind::Upgrade);
        assert_eq!(decode_reply(&candidate, first.head), Err(StaleRevision));
        host.auto_upgrade(&mut VerifyFuel::new(second.max_verify))
            .try_upgrade(frame)
            .unwrap();
        assert_eq!(host.revision(), 3);
        assert_eq!(host.cost().work, width - 1);
        assert_eq!(
            host.cost().depth,
            width.next_power_of_two().ilog2() as usize
        );
        // The accepted proof is exactly one reference to the registered rule.
        let call = Rewrite::ApplyLemma {
            id,
            slot: 0,
            offset: 0,
        };
        assert_eq!(
            frame,
            encode_upgrade_width::<C>(width, 2, host.program(), &[call]).unwrap()
        );
        assert!(roundtrip(request(&host)).is_none());
        assert!(host.verify_chain());

        host.rollback_handle().rollback().unwrap();
        let restored = request(&host);
        let retry = roundtrip(restored.clone()).unwrap();
        assert_eq!(
            decode_reply(&retry, restored.head).unwrap().0,
            Kind::Upgrade
        );
    }

    #[test]
    fn public_lemma_then_one_application_for_even_and_odd_widths() {
        improve::<MinSheepIndependent>(16);
        improve::<MinSheepCanonical>(13);
        improve::<MinWeight>(5);
        improve::<MinSheepAny>(4);
    }

    #[test]
    fn stop_on_no_improvement_refusal_full_table_or_tight_budget() {
        for width in [1, 2, 3, MAX_WIDTH] {
            assert_eq!(
                roundtrip(request(&deploy::<MinSheepCanonical>(width))),
                None
            );
        }
        let initial = request(&deploy::<MinSheepIndependent>(16));
        for blocked in [
            Request {
                previous: Decision::Declined,
                ..initial.clone()
            },
            Request {
                objective: CostImprovement::Work,
                ..initial.clone()
            },
            Request {
                lemmas: vec![Digest::ZERO; MAX_LEMMAS],
                ..initial.clone()
            },
            Request {
                max_verify: 1,
                ..initial.clone()
            },
            Request {
                max_bytes: 1,
                ..initial
            },
        ] {
            assert!(roundtrip(blocked).is_none());
        }
    }

    #[test]
    fn framing_and_head_checks_precede_proof_submission() {
        let request = request(&deploy::<MinSheepIndependent>(8));
        let body = request.encode().unwrap();
        assert_eq!(body.get(..6), Some(&b"PSQ1\x00\x03"[..]));
        for end in 0..body.len() {
            assert!(Request::decode(&body[..end]).is_err());
        }
        let mut wrong = request.clone();
        wrong.head.revision += 1;
        assert_eq!(wrong.encode(), Err(StaleRevision));
        let mut reply = request.propose().unwrap().unwrap();
        let other = GraphHead {
            digest: Digest::ZERO,
            ..request.head
        };
        assert_eq!(decode_reply(&reply, other), Err(StaleRevision));
        assert_eq!(&reply[REPLY_HEADER..REPLY_HEADER + 5], b"NLG1\x03");
        reply[REPLY_HEADER - 1] = 1;
        assert_eq!(decode_reply(&reply, request.head), Err(InvalidFrame));

        for stream in [&[0; 3][..], &[255; 4], &(MAX_REQUEST as u32).to_le_bytes()] {
            assert!(serve(stream, Vec::new()).is_err());
        }
        assert_eq!(
            invalid(ProofError::AllocationFailed).kind(),
            io::ErrorKind::OutOfMemory
        );
    }

    #[test]
    fn selection_request_and_reply_reject_bounds_and_kind_mismatches() {
        let req = request(&deploy::<MinSheepIndependent>(8));
        // Over MAX_LEMMAS fails encode and decode.
        let mut too_many = req.clone();
        too_many.lemmas = vec![Digest::ZERO; MAX_LEMMAS + 1];
        assert_eq!(too_many.encode(), Err(TooLarge));

        // Corrupt lemma count byte to MAX_LEMMAS + 1 on the wire.
        let mut wire_over = req.encode().unwrap();
        wire_over[REQUEST_HEADER - 1] = (MAX_LEMMAS + 1) as u8;
        assert_eq!(Request::decode(&wire_over), Err(TooLarge));

        // Corrupt inner snapshot kind byte from Upgrade(1) to Lemma(3).
        let mut wrong_snap = req.encode().unwrap();
        wrong_snap[REQUEST_HEADER + 4] = 3;
        assert_eq!(Request::decode(&wrong_snap), Err(InvalidFrame));

        // Oversized reply frame fails encode_reply and decode_reply.
        assert_eq!(
            encode_reply(req.head, Kind::Upgrade, &vec![0; wire::MAX_FRAME + 1]),
            Err(TooLarge)
        );
        assert_eq!(
            decode_reply(&vec![0; REPLY_HEADER + wire::MAX_FRAME + 1], req.head),
            Err(TooLarge)
        );
        // Truncated inner NLG1 header in PSR1 fails cleanly.
        let short = encode_reply(req.head, Kind::Upgrade, b"NLG1\x01").unwrap();
        assert_eq!(decode_reply(&short, req.head), Err(InvalidFrame));
    }
}

#[cfg(kani)]
mod proofs {
    use super::*;

    #[kani::proof]
    fn psr1_reply_envelope_preflight() {
        let magic: [u8; 4] = kani::any();
        let revision: u64 = kani::any();
        let expected_rev: u64 = kani::any();
        let digest_byte: u8 = kani::any();
        let expected_byte: u8 = kani::any();
        let outer_tag: u8 = kani::any();
        let inner_magic: [u8; 4] = kani::any();
        let inner_tag: u8 = kani::any();
        let short: bool = kani::any();

        let mut buf = [0u8; REPLY_HEADER + wire::HEADER];
        buf[..4].copy_from_slice(&magic);
        buf[4..12].copy_from_slice(&revision.to_le_bytes());
        buf[12] = digest_byte;
        buf[44] = outer_tag;
        buf[45..49].copy_from_slice(&inner_magic);
        buf[49] = inner_tag;

        let mut expected_digest = [0u8; 32];
        expected_digest[0] = expected_byte;
        let expected = GraphHead {
            revision: expected_rev,
            digest: Digest::from_bytes(expected_digest),
        };
        let slice = if short {
            &buf[..REPLY_HEADER + wire::HEADER - 1]
        } else {
            &buf[..]
        };
        let decoded = decode_reply(slice, expected);
        let valid_magic = u32::from_le_bytes(magic) == u32::from_le_bytes(*b"PSR1");
        let valid_head = revision == expected_rev && digest_byte == expected_byte;
        let valid_tag = outer_tag == 1 || outer_tag == 3;
        let valid_inner = !short
            && u32::from_le_bytes(inner_magic) == u32::from_le_bytes(*b"NLG1")
            && inner_tag == outer_tag;
        assert!(decoded.is_ok() == (valid_magic && valid_head && valid_tag && valid_inner));
        if let Ok((kind, inner)) = decoded {
            assert!(inner.len() == wire::HEADER);
            assert!((kind == Kind::Upgrade) == (outer_tag == 1));
            assert!((kind == Kind::Lemma) == (outer_tag == 3));
        }
    }
}
