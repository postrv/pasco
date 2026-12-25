//! Public proposer protocol. A PGQ1 request carries a policy summary, the
//! preceding decision and a PGR1 snapshot. Replies are PGR1 proposals.
//! The transport prefixes each message with its little-endian u32 length.

use std::io::{self, Read, Write};

use crate::evolution::{Cost, CostImprovement};
use crate::graph::proposer::{Strategy, propose_width};
use crate::graph::wire::{self, GraphHead, GraphPlan, MAX_FRAME};
use crate::proof::{ProofError, reserved};
use ProofError::{InvalidFrame, TooLarge};

const MAGIC: &[u8; 4] = b"PGQ1";
const HEADER: usize = 34;
/// Maximum raw request size, excluding the stream length prefix.
pub const MAX_REQUEST: usize = HEADER + MAX_FRAME;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Decision {
    Initial,
    Accepted,
    Declined,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Request {
    pub previous: Decision,
    pub objective: CostImprovement,
    pub cost: Cost,
    pub max_verify: usize,
    /// Cap on a reply. The current plan can be larger than this.
    pub max_bytes: usize,
    pub width: usize,
    pub head: GraphHead,
    pub plan: GraphPlan,
}

fn take<const N: usize>(bytes: &mut &[u8]) -> Result<[u8; N], ProofError> {
    let (field, rest) = bytes.split_first_chunk().ok_or(InvalidFrame)?;
    *bytes = rest;
    Ok(*field)
}

fn units(bytes: &mut &[u8]) -> Result<usize, ProofError> {
    usize::try_from(u64::from_le_bytes(take(bytes)?)).map_err(|_| TooLarge)
}

struct HeaderFields {
    previous: Decision,
    objective: CostImprovement,
    cost: Cost,
    max_verify: usize,
    max_bytes: usize,
}

fn decode_header(bytes: &mut &[u8]) -> Result<HeaderFields, ProofError> {
    if bytes.len() > MAX_REQUEST {
        return Err(TooLarge);
    }
    if &take::<4>(bytes)? != MAGIC {
        return Err(InvalidFrame);
    }
    let [status, rule] = take(bytes)?;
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
        work: units(bytes)?,
        depth: units(bytes)?,
    };
    let max_verify = units(bytes)?;
    let max_bytes = usize::try_from(u32::from_le_bytes(take(bytes)?)).map_err(|_| TooLarge)?;
    if max_bytes > MAX_FRAME {
        return Err(TooLarge);
    }
    Ok(HeaderFields {
        previous,
        objective,
        cost,
        max_verify,
        max_bytes,
    })
}

impl Request {
    pub fn encode(&self) -> Result<Vec<u8>, ProofError> {
        if self.max_bytes > MAX_FRAME {
            return Err(TooLarge);
        }
        let plan = self.plan.encode_width(self.width, self.head)?;
        let mut bytes = reserved(HEADER + plan.len())?;
        bytes.extend(MAGIC);
        bytes.push(match self.previous {
            Decision::Initial => 0,
            Decision::Accepted => 1,
            Decision::Declined => 2,
        });
        bytes.push(match self.objective {
            CostImprovement::Work => 1,
            CostImprovement::Depth => 2,
            CostImprovement::Pareto => 3,
        });
        for n in [self.cost.work, self.cost.depth, self.max_verify] {
            bytes.extend((n as u64).to_le_bytes());
        }
        let max_bytes = u32::try_from(self.max_bytes).map_err(|_| TooLarge)?;
        bytes.extend(max_bytes.to_le_bytes());
        bytes.extend_from_slice(&plan);
        Ok(bytes)
    }

    pub fn decode(mut bytes: &[u8]) -> Result<Self, ProofError> {
        let header = decode_header(&mut bytes)?;
        let (width, head, plan) = wire::decode_snapshot(bytes)?;
        Ok(Self {
            previous: header.previous,
            objective: header.objective,
            cost: header.cost,
            max_verify: header.max_verify,
            max_bytes: header.max_bytes,
            width,
            head,
            plan,
        })
    }

    /// Try rewrites in order, skipping plans that exceed the reply cap or
    /// cannot fund even the initial decoding. The host checks the full cost.
    pub fn first_candidate(
        &self,
        strategies: impl IntoIterator<Item = Strategy>,
    ) -> Result<Option<GraphPlan>, ProofError> {
        for strategy in strategies {
            let candidate = match propose_width(self.width, &self.plan, strategy) {
                Ok(Some(plan)) => plan,
                Ok(None) | Err(TooLarge) => continue,
                Err(error) => return Err(error),
            };
            let size = candidate.encoded_len(self.width)?;
            // Even before nested proofs the host must fund this much ingress.
            // Only the host decides admissibility and actual improvement.
            let ingress = 1 + size + candidate.nodes.len() + candidate.outputs.len();
            if size <= self.max_bytes && ingress <= self.max_verify {
                return Ok(Some(candidate));
            }
        }
        Ok(None)
    }
}

fn protocol_error(reason: ProofError) -> io::Error {
    if reason == ProofError::AllocationFailed {
        return io::ErrorKind::OutOfMemory.into();
    }
    io::Error::new(
        io::ErrorKind::InvalidData,
        format!("invalid proposer message ({reason:?})"),
    )
}

fn read_request(reader: &mut impl Read) -> io::Result<Option<Request>> {
    let mut prefix = [0; 4];
    // EOF is clean only between messages, never inside a length prefix.
    loop {
        match reader.read(&mut prefix) {
            Ok(0) => return Ok(None),
            Ok(n) => {
                reader.read_exact(prefix.get_mut(n..).ok_or(io::ErrorKind::InvalidData)?)?;
                break;
            }
            Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
            Err(error) => return Err(error),
        }
    }
    let len = usize::try_from(u32::from_le_bytes(prefix)).map_err(|_| protocol_error(TooLarge))?;
    if !(HEADER + wire::HEADER..=MAX_REQUEST).contains(&len) {
        return Err(io::ErrorKind::InvalidData.into());
    }
    let mut bytes = reserved(len).map_err(protocol_error)?;
    bytes.resize(len, 0);
    reader.read_exact(&mut bytes)?;
    Request::decode(&bytes).map(Some).map_err(protocol_error)
}

/// Respond to one public snapshot at a time. A refusal advances to the next
/// strategy. An acceptance restarts the search using the host's new head and
/// plan. A zero-length reply ends the session when no strategies remain.
pub fn serve(reader: impl Read, writer: impl Write) -> io::Result<()> {
    let mut strategies = Strategy::ALL.into_iter();
    serve_with(reader, writer, |request| {
        if request.previous != Decision::Declined {
            strategies = Strategy::ALL.into_iter();
        }
        request.first_candidate(&mut strategies)
    })
}

/// Run a custom proposer on the child side of the protocol. Return a proposed
/// plan or `Ok(None)` to stop. Each reply is bound to the request's width and
/// head. The host independently verifies the reply and enforces its policy.
pub fn serve_with(
    mut reader: impl Read,
    mut writer: impl Write,
    mut respond: impl FnMut(&Request) -> Result<Option<GraphPlan>, ProofError>,
) -> io::Result<()> {
    while let Some(request) = read_request(&mut reader)? {
        let Some(plan) = respond(&request).map_err(protocol_error)? else {
            writer.write_all(&[0; 4])?;
            return writer.flush();
        };
        let frame = plan
            .encode_width(request.width, request.head)
            .map_err(protocol_error)?;
        if frame.len() > request.max_bytes {
            return Err(protocol_error(TooLarge));
        }
        let frame_len = u32::try_from(frame.len()).map_err(|_| protocol_error(TooLarge))?;
        writer.write_all(&frame_len.to_le_bytes())?;
        writer.write_all(&frame)?;
        writer.flush()?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::digest::Digest;
    use crate::frontend::compile;
    use std::io::ErrorKind;

    fn farm() -> Request {
        let source = compile(include_str!("../examples/farm.pasco")).unwrap();
        Request {
            previous: Decision::Initial,
            objective: source.policy().objective,
            cost: source.cost(),
            max_verify: source.policy().max_verify,
            max_bytes: 8192,
            width: source.width(),
            head: GraphHead {
                revision: 1,
                digest: Digest::from_bytes([0x5a; 32]),
            },
            plan: source.plan(),
        }
    }

    fn packet(body: &[u8]) -> Vec<u8> {
        let mut out = (body.len() as u32).to_le_bytes().to_vec();
        out.extend_from_slice(body);
        out
    }

    #[test]
    fn request_header_and_snapshot_are_canonical() {
        let mut request = farm();
        for (decision, status, objective, rule) in [
            (Decision::Initial, 0, CostImprovement::Pareto, 3),
            (Decision::Accepted, 1, CostImprovement::Work, 1),
            (Decision::Declined, 2, CostImprovement::Depth, 2),
        ] {
            request.previous = decision;
            request.objective = objective;
            let bytes = request.encode().unwrap();
            let mut golden = b"PGQ1".to_vec();
            golden.extend([status, rule]);
            golden.extend(46u64.to_le_bytes());
            golden.extend(17u64.to_le_bytes());
            golden.extend(2000u64.to_le_bytes());
            golden.extend(8192u32.to_le_bytes());
            golden.extend(request.plan.encode::<16>(request.head).unwrap());
            assert_eq!(bytes, golden);
            assert_eq!(Request::decode(&bytes).unwrap(), request);
        }
    }

    #[test]
    fn malformed_headers_and_snapshots_never_produce_a_request() {
        let mut request = farm();
        let bytes = request.encode().unwrap();
        for end in 0..bytes.len() {
            assert!(Request::decode(&bytes[..end]).is_err());
        }
        for (offset, value) in [
            (0, 0),
            (4, 3),
            (5, 0),
            (5, 4),
            (33, 1),
            (34, 0),
            (38, 0),
            (86, 9),
        ] {
            let mut bad = bytes.clone();
            bad[offset] = value;
            assert!(Request::decode(&bad).is_err(), "offset {offset}");
        }
        let mut trailing = bytes;
        trailing.push(0);
        assert_eq!(Request::decode(&trailing), Err(InvalidFrame));
        request.max_bytes = MAX_FRAME + 1;
        assert_eq!(request.encode(), Err(TooLarge));
        assert_eq!(Request::decode(&vec![0; MAX_REQUEST + 1]), Err(TooLarge));
    }

    #[test]
    fn accepted_proposals_use_fresh_heads_and_declines_advance_the_search() {
        for decision in [Decision::Accepted, Decision::Declined] {
            let mut request = farm();
            let mut input = Vec::new();
            let mut expected = Vec::new();
            for strategy in [Strategy::Bypass, Strategy::Endpoints] {
                input.extend(packet(&request.encode().unwrap()));
                let plan = propose_width(request.width, &request.plan, strategy)
                    .unwrap()
                    .unwrap();
                expected.extend(packet(&plan.encode::<16>(request.head).unwrap()));
                request.previous = decision;
                if decision == Decision::Accepted {
                    request.plan = plan;
                    request.head.revision += 1;
                    request.head.digest = Digest::from_bytes([request.head.revision as u8; 32]);
                }
            }
            input.extend(packet(&request.encode().unwrap()));
            expected.extend([0; 4]);
            let mut replies = Vec::new();
            serve(input.as_slice(), &mut replies).unwrap();
            assert_eq!(replies, expected);
        }
    }

    #[test]
    fn acceptance_makes_the_same_strategy_available_for_the_next_scan() {
        let mut request = farm();
        request.plan = GraphPlan {
            nodes: vec![wire::GraphNode::Scan; 2],
            outputs: vec![0, 1],
        };
        let mut input = Vec::new();
        let mut expected = Vec::new();
        for (decision, strategy) in [
            (Decision::Initial, Strategy::Share),
            (Decision::Declined, Strategy::Endpoints),
            (Decision::Accepted, Strategy::Endpoints),
        ] {
            request.previous = decision;
            input.extend(packet(&request.encode().unwrap()));
            let plan = propose_width(request.width, &request.plan, strategy)
                .unwrap()
                .unwrap();
            expected.extend(packet(&plan.encode::<16>(request.head).unwrap()));
            if strategy == Strategy::Endpoints {
                request.plan = plan;
                request.head.revision += 1;
            }
        }
        let mut replies = Vec::new();
        // Split the first length prefix across two reads.
        serve(input[..1].chain(&input[1..]), &mut replies).unwrap();
        assert_eq!(replies, expected);
    }

    #[test]
    fn custom_proposer_binds_the_head_and_cannot_write_an_oversized_frame() {
        let mut request = farm();
        let plan = &request.plan;
        let mut output = Vec::new();
        let input = packet(&request.encode().unwrap());
        serve_with(input.as_slice(), &mut output, |_| Ok(Some(plan.clone()))).unwrap();
        let expected = packet(&plan.encode::<16>(request.head).unwrap());
        assert_eq!(output, expected);
        request.max_bytes = expected.len() - 5;
        let input = packet(&request.encode().unwrap());
        output.clear();
        let result = serve_with(input.as_slice(), &mut output, |_| Ok(Some(plan.clone())));
        assert_eq!(result.unwrap_err().kind(), ErrorKind::InvalidData);
        assert!(output.is_empty());
    }

    #[test]
    fn reply_limits_do_not_truncate_a_larger_snapshot() {
        for (bytes, verify) in [(78, 2000), (8192, 90)] {
            let mut request = farm();
            request.max_bytes = bytes;
            request.max_verify = verify;
            let mut output = Vec::new();
            serve(packet(&request.encode().unwrap()).as_slice(), &mut output).unwrap();
            assert_eq!(output, [0; 4]);
        }
    }

    #[test]
    fn eof_is_clean_only_between_complete_requests() {
        let bytes = packet(&farm().encode().unwrap());
        let mut output = Vec::new();
        for n in [1, 2, 3, 4, bytes.len() - 1] {
            assert_eq!(
                serve(&bytes[..n], &mut output).unwrap_err().kind(),
                ErrorKind::UnexpectedEof
            );
        }
        for bad in [vec![0; 4], vec![255; 4], packet(&vec![0; bytes.len()])] {
            assert_eq!(
                serve(bad.as_slice(), &mut output).unwrap_err().kind(),
                ErrorKind::InvalidData
            );
        }
        serve(&[][..], &mut output).unwrap();
        assert!(output.is_empty());
        serve(bytes.as_slice(), &mut output).unwrap();
        assert_eq!(&output[..4], &79u32.to_le_bytes());
        assert_eq!(output.len(), 83);
        assert_eq!(
            protocol_error(ProofError::AllocationFailed).kind(),
            ErrorKind::OutOfMemory
        );
    }

    #[test]
    fn request_bounds_reject_max_frame_plus_one_and_oversized_length_prefix() {
        let mut request = farm();
        request.max_bytes = MAX_FRAME;
        let encoded = request.encode().unwrap();
        assert_eq!(Request::decode(&encoded).unwrap().max_bytes, MAX_FRAME);

        // Mutate max_bytes to MAX_FRAME + 1 in the wire header.
        let mut over = encoded.clone();
        over[30..34].copy_from_slice(&((MAX_FRAME as u32) + 1).to_le_bytes());
        assert_eq!(Request::decode(&over), Err(TooLarge));

        // Stream length prefix just below minimum (HEADER + wire::HEADER - 1) and above MAX_REQUEST.
        for len in [(HEADER + wire::HEADER - 1) as u32, (MAX_REQUEST as u32) + 1] {
            let mut framed = len.to_le_bytes().to_vec();
            framed.extend_from_slice(&encoded);
            let err = serve(framed.as_slice(), &mut Vec::new()).unwrap_err();
            assert_eq!(err.kind(), ErrorKind::InvalidData);
        }
    }
}

#[cfg(kani)]
mod proofs {
    use super::*;

    #[kani::proof]
    fn pgq1_header_decode_preflight() {
        let magic: [u8; 4] = kani::any();
        let status: u8 = kani::any();
        let rule: u8 = kani::any();
        let work: u64 = kani::any();
        let depth: u64 = kani::any();
        let max_verify: u64 = kani::any();
        let max_bytes: u32 = kani::any();
        let short: bool = kani::any();
        let mut frame = [0u8; HEADER];
        frame[..4].copy_from_slice(&magic);
        frame[4] = status;
        frame[5] = rule;
        frame[6..14].copy_from_slice(&work.to_le_bytes());
        frame[14..22].copy_from_slice(&depth.to_le_bytes());
        frame[22..30].copy_from_slice(&max_verify.to_le_bytes());
        frame[30..34].copy_from_slice(&max_bytes.to_le_bytes());

        let mut slice = if short {
            &frame[..HEADER - 1]
        } else {
            &frame[..]
        };
        let decoded = decode_header(&mut slice);
        let valid_units = usize::try_from(work).is_ok()
            && usize::try_from(depth).is_ok()
            && usize::try_from(max_verify).is_ok()
            && usize::try_from(max_bytes).is_ok_and(|n| n <= MAX_FRAME);
        let valid = !short
            && u32::from_le_bytes(magic) == u32::from_le_bytes(*MAGIC)
            && status <= 2
            && (1..=3).contains(&rule)
            && valid_units;
        assert!(decoded.is_ok() == valid);
        if let Ok(hdr) = decoded {
            assert!(slice.is_empty());
            assert!(hdr.cost.work == work as usize);
            assert!(hdr.cost.depth == depth as usize);
            assert!(hdr.max_verify == max_verify as usize);
            assert!(hdr.max_bytes == max_bytes as usize);
        }
    }
}
