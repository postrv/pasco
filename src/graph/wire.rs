//! PGR1 construction proofs. All multibyte integers are little endian.
//! The host supplies the frozen output slots and separately verifies the
//! endpoint certificates and embedded spread frames.

use super::{MAX_NODES, MAX_OUTPUTS};
use crate::contract::{Projection, Scalar};
use crate::digest::Digest;
use crate::proof::spread::{Claim, Step};
use crate::proof::wire::{HEADER as FLAG_HEADER, SPREAD_STEP_BYTES};
use crate::proof::{MAX_STEPS, MAX_WIDTH, ProofError, VerifyFuel, reserved};
use ProofError::{InvalidFrame, TooLarge};

pub use crate::proof::wire::MAX_FRAME;

const MAGIC: &[u8; 4] = b"PGR1";
pub(crate) const HEADER: usize = 52;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GraphHead {
    pub revision: u64,
    pub digest: Digest,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GraphPlan {
    pub nodes: Vec<GraphNode>,
    pub outputs: Vec<usize>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GraphNode {
    Scan,
    OrderStatistic(u16),
    CountAtLeast(u16),
    SumClamped,
    Project {
        parent: usize,
        projection: Projection,
    },
    Flag {
        frame: Vec<u8>,
    },
    Endpoints {
        program: Vec<Step>,
        claims: Vec<Claim>,
    },
}

fn limits(width: usize, nodes: usize, outputs: usize) -> Result<(), ProofError> {
    if !(1..=MAX_WIDTH).contains(&width) {
        return Err(ProofError::InvalidWidth);
    }
    if nodes > MAX_NODES || outputs > MAX_OUTPUTS {
        return Err(TooLarge);
    }
    Ok(())
}

// An NLG1 spread frame has a 21-byte header and exactly nine bytes per
// instruction and claim. The nested verifier checks its contents separately.
fn flag_size(len: usize) -> Result<(), ProofError> {
    let payload = len.checked_sub(FLAG_HEADER).ok_or(InvalidFrame)?;
    if payload > SPREAD_STEP_BYTES * MAX_STEPS {
        return Err(TooLarge);
    }
    if !payload.is_multiple_of(SPREAD_STEP_BYTES) {
        return Err(InvalidFrame);
    }
    Ok(())
}

fn index(value: usize, bound: usize) -> Result<u8, ProofError> {
    if value >= bound {
        return Err(InvalidFrame);
    }
    u8::try_from(value).map_err(|_| InvalidFrame)
}

fn scalar_tag(scalar: Scalar) -> u8 {
    match scalar {
        Scalar::Min => 0,
        Scalar::Max => 1,
        Scalar::Diff => 2,
    }
}

fn check_literal(projection: Projection) -> Result<(), ProofError> {
    match projection {
        Projection::Bucket(0) => Err(InvalidFrame),
        Projection::And { at_least, below } if at_least >= below => Err(InvalidFrame),
        _ => Ok(()),
    }
}

fn check_pair(i: usize, j: usize, width: usize) -> Result<(), ProofError> {
    if i >= j || j >= width {
        return Err(InvalidFrame);
    }
    Ok(())
}

fn check_rank(rank: u16, width: usize) -> Result<(), ProofError> {
    if usize::from(rank) >= width {
        return Err(InvalidFrame);
    }
    Ok(())
}

impl GraphPlan {
    // Use the same encoding for sizing and writing. A frame fits in one
    // fallibly reserved buffer, even with multiple embedded networks.
    fn body(&self, width: usize, mut emit: impl FnMut(&[u8])) -> Result<(), ProofError> {
        use Projection::*;
        for (i, node) in self.nodes.iter().enumerate() {
            match node {
                GraphNode::Scan => emit(&[0]),
                GraphNode::OrderStatistic(rank) => {
                    check_rank(*rank, width)?;
                    emit(&[4]);
                    emit(&rank.to_le_bytes());
                }
                GraphNode::CountAtLeast(k) => {
                    emit(&[5]);
                    emit(&k.to_le_bytes());
                }
                GraphNode::SumClamped => emit(&[6]),
                GraphNode::Project { parent, projection } => {
                    emit(&[1, index(*parent, i)?]);
                    check_literal(*projection)?;
                    match *projection {
                        Identity => emit(&[0]),
                        Min => emit(&[1]),
                        Max => emit(&[2]),
                        Diff => emit(&[3]),
                        Threshold(k) => {
                            emit(&[4]);
                            emit(&k.to_le_bytes());
                        }
                        Bucket(width) => {
                            emit(&[5]);
                            emit(&width.to_le_bytes());
                        }
                        Not => emit(&[6]),
                        And { at_least, below } => {
                            emit(&[7]);
                            emit(&at_least.to_le_bytes());
                            emit(&below.to_le_bytes());
                        }
                        Pair(a, b) => emit(&[8, scalar_tag(a), scalar_tag(b)]),
                        First => emit(&[9]),
                        Second => emit(&[10]),
                    }
                }
                GraphNode::Flag { frame } => {
                    flag_size(frame.len())?;
                    emit(&[2]);
                    emit(
                        &u32::try_from(frame.len())
                            .map_err(|_| TooLarge)?
                            .to_le_bytes(),
                    );
                    emit(frame);
                }
                GraphNode::Endpoints { program, claims } => {
                    if program.len().max(claims.len()) > MAX_STEPS {
                        return Err(TooLarge);
                    }
                    if program.len() != claims.len() {
                        return Err(InvalidFrame);
                    }
                    emit(&[3]);
                    let count = u16::try_from(program.len()).map_err(|_| TooLarge)?;
                    emit(&count.to_le_bytes());
                    for (&step, &Claim { min, max }) in program.iter().zip(claims) {
                        let Step::Compare(i, j) = step else {
                            return Err(InvalidFrame);
                        };
                        check_pair(i, j, width)?;
                        for n in [i, j, min, max] {
                            emit(&u16::try_from(n).map_err(|_| InvalidFrame)?.to_le_bytes());
                        }
                    }
                }
            }
        }
        for &output in &self.outputs {
            emit(&[index(output, self.nodes.len())?]);
        }
        Ok(())
    }

    pub(crate) fn encoded_len(&self, width: usize) -> Result<usize, ProofError> {
        limits(width, self.nodes.len(), self.outputs.len())?;
        let mut length = Some(HEADER);
        self.body(width, |part| {
            length = length.and_then(|n| n.checked_add(part.len()))
        })?;
        let length = length.ok_or(ProofError::SizeOverflow)?;
        if length > MAX_FRAME {
            return Err(TooLarge);
        }
        Ok(length)
    }

    pub fn encode<const N: usize>(&self, head: GraphHead) -> Result<Vec<u8>, ProofError> {
        self.encode_width(N, head)
    }

    pub fn encode_width(&self, width: usize, head: GraphHead) -> Result<Vec<u8>, ProofError> {
        let length = self.encoded_len(width)?;
        let mut bytes = reserved(length)?;
        bytes.extend(MAGIC);
        bytes.extend((width as u16).to_le_bytes());
        bytes.extend(head.revision.to_le_bytes());
        bytes.extend(head.digest.as_bytes());
        bytes.push(self.nodes.len() as u8);
        bytes.push(self.outputs.len() as u8);
        bytes.extend(((length - HEADER) as u32).to_le_bytes());
        self.body(width, |part| bytes.extend_from_slice(part))?;
        Ok(bytes)
    }
}

fn take<const N: usize>(bytes: &mut &[u8]) -> Result<[u8; N], ProofError> {
    let (field, rest) = bytes.split_first_chunk().ok_or(InvalidFrame)?;
    *bytes = rest;
    Ok(*field)
}

fn byte(bytes: &mut &[u8]) -> Result<u8, ProofError> {
    let [n] = take(bytes)?;
    Ok(n)
}

fn word(bytes: &mut &[u8]) -> Result<usize, ProofError> {
    Ok(usize::from(u16::from_le_bytes(take(bytes)?)))
}

fn length(bytes: &mut &[u8]) -> Result<usize, ProofError> {
    usize::try_from(u32::from_le_bytes(take(bytes)?)).map_err(|_| TooLarge)
}

fn scalar(bytes: &mut &[u8]) -> Result<Scalar, ProofError> {
    match byte(bytes)? {
        0 => Ok(Scalar::Min),
        1 => Ok(Scalar::Max),
        2 => Ok(Scalar::Diff),
        _ => Err(InvalidFrame),
    }
}

fn projection(bytes: &mut &[u8]) -> Result<Projection, ProofError> {
    use Projection::*;
    let op = match byte(bytes)? {
        0 => Identity,
        1 => Min,
        2 => Max,
        3 => Diff,
        4 => Threshold(u16::from_le_bytes(take(bytes)?)),
        5 => Bucket(u16::from_le_bytes(take(bytes)?)),
        6 => Not,
        7 => And {
            at_least: u16::from_le_bytes(take(bytes)?),
            below: u16::from_le_bytes(take(bytes)?),
        },
        8 => Pair(scalar(bytes)?, scalar(bytes)?),
        9 => First,
        10 => Second,
        _ => return Err(InvalidFrame),
    };
    check_literal(op)?;
    Ok(op)
}

// Preflight the complete body without allocating. A second pass fills the
// exact-sized buffers only after the node and output charges are funded.
fn parse_body(
    width: usize,
    mut bytes: &[u8],
    nodes: usize,
    outputs: usize,
    mut plan: Option<&mut GraphPlan>,
) -> Result<(), ProofError> {
    for i in 0..nodes {
        let node = match byte(&mut bytes)? {
            0 => GraphNode::Scan,
            1 => {
                let parent = usize::from(byte(&mut bytes)?);
                index(parent, i)?;
                GraphNode::Project {
                    parent,
                    projection: projection(&mut bytes)?,
                }
            }
            2 => {
                let len = length(&mut bytes)?;
                flag_size(len)?;
                let (nested, rest) = bytes.split_at_checked(len).ok_or(InvalidFrame)?;
                bytes = rest;
                if plan.is_none() {
                    continue;
                }
                let mut frame = reserved(len)?;
                frame.extend_from_slice(nested);
                GraphNode::Flag { frame }
            }
            3 => {
                let count = word(&mut bytes)?;
                if count > MAX_STEPS {
                    return Err(TooLarge);
                }
                let capacity = if plan.is_some() { count } else { 0 };
                let mut program = reserved(capacity)?;
                let mut claims = reserved(capacity)?;
                for _ in 0..count {
                    let i = word(&mut bytes)?;
                    let j = word(&mut bytes)?;
                    check_pair(i, j, width)?;
                    let min = word(&mut bytes)?;
                    let max = word(&mut bytes)?;
                    if plan.is_some() {
                        program.push(Step::Compare(i, j));
                        claims.push(Claim { min, max });
                    }
                }
                GraphNode::Endpoints { program, claims }
            }
            4 => {
                let rank = u16::from_le_bytes(take(&mut bytes)?);
                check_rank(rank, width)?;
                GraphNode::OrderStatistic(rank)
            }
            5 => GraphNode::CountAtLeast(u16::from_le_bytes(take(&mut bytes)?)),
            6 => GraphNode::SumClamped,
            _ => return Err(InvalidFrame),
        };
        if let Some(target) = &mut plan {
            target.nodes.push(node);
        }
    }
    if bytes.len() != outputs {
        return Err(InvalidFrame);
    }
    for &slot in bytes {
        let id = usize::from(slot);
        index(id, nodes)?;
        if let Some(target) = &mut plan {
            target.outputs.push(id);
        }
    }
    Ok(())
}

struct Header {
    width: usize,
    head: GraphHead,
    nodes: usize,
    slots: usize,
    body_bytes: usize,
}

impl Header {
    fn read(
        frame: &mut &[u8],
        max_bytes: usize,
        fuel: &mut VerifyFuel,
    ) -> Result<Self, ProofError> {
        fuel.reserve(&[1])?;
        if frame.len() > max_bytes.min(MAX_FRAME) {
            return Err(TooLarge);
        }
        fuel.reserve(&[HEADER.min(frame.len())])?;
        if &take::<4>(frame)? != MAGIC {
            return Err(InvalidFrame);
        }
        let width = word(frame)?;
        let head = GraphHead {
            revision: u64::from_le_bytes(take(frame)?),
            digest: Digest::from_bytes(take(frame)?),
        };
        let nodes = usize::from(byte(frame)?);
        let slots = usize::from(byte(frame)?);
        let body_bytes = length(frame)?;
        limits(width, nodes, slots)?;
        Ok(Self {
            width,
            head,
            nodes,
            slots,
            body_bytes,
        })
    }

    fn plan(&self, body: &[u8], fuel: &mut VerifyFuel) -> Result<GraphPlan, ProofError> {
        if self.body_bytes != body.len() {
            return Err(InvalidFrame);
        }
        fuel.reserve(&[self.body_bytes])?;
        parse_body(self.width, body, self.nodes, self.slots, None)?;
        fuel.reserve(&[self.nodes, self.slots])?;
        let mut plan = GraphPlan {
            nodes: reserved(self.nodes)?,
            outputs: reserved(self.slots)?,
        };
        parse_body(self.width, body, self.nodes, self.slots, Some(&mut plan))?;
        Ok(plan)
    }
}

/// Read a public PGR1 snapshot for a proposer. The width and head are claims
/// from the frame. This checks syntax only and grants no execution authority.
pub fn decode_snapshot(mut frame: &[u8]) -> Result<(usize, GraphHead, GraphPlan), ProofError> {
    let mut fuel = VerifyFuel::new(1 + MAX_FRAME + MAX_NODES + MAX_OUTPUTS);
    let header = Header::read(&mut frame, MAX_FRAME, &mut fuel)?;
    Ok((header.width, header.head, header.plan(frame, &mut fuel)?))
}

pub(crate) fn decode(
    expected_width: usize,
    mut frame: &[u8],
    head: GraphHead,
    outputs: usize,
    max_bytes: usize,
    fuel: &mut VerifyFuel,
) -> Result<GraphPlan, ProofError> {
    let header = Header::read(&mut frame, max_bytes, fuel)?;
    if header.width != expected_width || header.slots != outputs {
        return Err(ProofError::WrongContract);
    }
    if header.head != head {
        return Err(ProofError::StaleRevision);
    }
    header.plan(frame, fuel)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::proof::{spread::propose, wire::encode_spread};
    use GraphNode::{Endpoints, Flag, Project, Scan};
    use Projection::*;

    const HEAD: GraphHead = GraphHead {
        revision: 0x0807_0605_0403_0201,
        digest: Digest::ZERO,
    };

    fn example() -> GraphPlan {
        let mut nodes = vec![Scan];
        nodes.extend(
            [
                Diff,
                Min,
                Max,
                And {
                    at_least: 10,
                    below: 20,
                },
                Threshold(10),
            ]
            .map(|projection| Project {
                parent: 0,
                projection,
            }),
        );
        GraphPlan {
            nodes,
            outputs: vec![2, 3, 1, 4, 5],
        }
    }

    #[test]
    fn six_node_fixture_spends_exactly_91_units() {
        let plan = example();
        let bytes = plan.encode::<16>(HEAD).unwrap();
        let mut golden = b"PGR1\x10\x00\x01\x02\x03\x04\x05\x06\x07\x08".to_vec();
        golden.extend([0; 32]);
        golden.extend([6, 5, 27, 0, 0, 0]);
        golden.extend([
            0, 1, 0, 3, 1, 0, 1, 1, 0, 2, 1, 0, 7, 10, 0, 20, 0, 1, 0, 4, 10, 0, 2, 3, 1, 4, 5,
        ]);
        assert_eq!(bytes, golden);
        let mut short = VerifyFuel::new(90);
        assert_eq!(
            decode(16, &bytes, HEAD, 5, MAX_FRAME, &mut short),
            Err(ProofError::Exhausted)
        );
        assert_eq!(short.remaining(), 10);
        let mut exact = VerifyFuel::new(91);
        assert_eq!(
            decode(16, &bytes, HEAD, 5, bytes.len(), &mut exact),
            Ok(plan)
        );
        assert_eq!(exact.remaining(), 0);
    }

    #[test]
    fn projection_and_scalar_tags_have_stable_bytes() {
        let mut nodes = vec![Scan];
        nodes.extend(
            [
                (0, Identity),
                (0, Bucket(258)),
                (0, Threshold(513)),
                (3, Not),
                (0, Pair(Scalar::Min, Scalar::Diff)),
                (5, First),
                (5, Second),
                (0, Pair(Scalar::Max, Scalar::Min)),
            ]
            .map(|(parent, projection)| Project { parent, projection }),
        );
        let plan = GraphPlan {
            nodes,
            outputs: vec![5, 5],
        };
        let bytes = plan.encode::<4>(HEAD).unwrap();
        assert_eq!(
            &bytes[HEADER..],
            &[
                0, 1, 0, 0, 1, 0, 5, 2, 1, 1, 0, 4, 1, 2, 1, 3, 6, 1, 0, 8, 0, 2, 1, 5, 9, 1, 5,
                10, 1, 0, 8, 1, 0, 5, 5,
            ]
        );
        assert_eq!(
            decode(4, &bytes, HEAD, 2, MAX_FRAME, &mut VerifyFuel::new(200)),
            Ok(plan)
        );
    }

    #[test]
    fn limits_and_head_mismatches_stop_before_the_body() {
        let bytes = example().encode::<16>(HEAD).unwrap();
        let mut fuel = VerifyFuel::new(1);
        assert_eq!(
            decode(16, &bytes, HEAD, 5, bytes.len() - 1, &mut fuel),
            Err(TooLarge)
        );
        assert_eq!(fuel.remaining(), 0);
        for (offset, error) in [
            (0, InvalidFrame),
            (4, ProofError::WrongContract),
            (6, ProofError::StaleRevision),
            (14, ProofError::StaleRevision),
            (46, TooLarge),
            (47, ProofError::WrongContract),
            (48, InvalidFrame),
        ] {
            let mut bad = bytes.clone();
            bad[offset] ^= if offset == 46 { 64 } else { 1 };
            let mut fuel = VerifyFuel::new(53);
            assert_eq!(decode(16, &bad, HEAD, 5, MAX_FRAME, &mut fuel), Err(error));
            assert_eq!(fuel.remaining(), 0);
        }
        for end in 0..HEADER {
            let mut fuel = VerifyFuel::new(1 + end);
            assert_eq!(
                decode(16, &bytes[..end], HEAD, 5, MAX_FRAME, &mut fuel),
                Err(InvalidFrame)
            );
            assert_eq!(fuel.remaining(), 0);
        }
    }

    #[test]
    fn invalid_body_never_charges_graph_construction() {
        let bytes = example().encode::<16>(HEAD).unwrap();
        for (offset, value) in [(0, 255), (2, 1), (3, 11), (14, 25), (26, 6)] {
            let mut bad = bytes.clone();
            bad[HEADER + offset] = value;
            let mut fuel = VerifyFuel::new(1 + bad.len());
            assert_eq!(
                decode(16, &bad, HEAD, 5, MAX_FRAME, &mut fuel),
                Err(InvalidFrame)
            );
            assert_eq!(fuel.remaining(), 0);
        }
        let mut trailing = bytes;
        trailing.push(0);
        trailing[48] += 1;
        assert_eq!(
            decode(16, &trailing, HEAD, 5, MAX_FRAME, &mut VerifyFuel::new(100)),
            Err(InvalidFrame)
        );
    }

    #[test]
    fn flag_framing_checks_the_network_size_before_copying() {
        let frame =
            encode_spread::<2, 10>(&[Step::Compare(0, 1)], &[Claim { min: 2, max: 2 }]).unwrap();
        let plan = GraphPlan {
            nodes: vec![Flag { frame }],
            outputs: vec![0],
        };
        let mut bytes = plan.encode::<2>(HEAD).unwrap();
        assert_eq!(&bytes[HEADER..HEADER + 5], &[2, 30, 0, 0, 0]);
        let mut fuel = VerifyFuel::new(1 + bytes.len() + 2);
        assert_eq!(decode(2, &bytes, HEAD, 1, MAX_FRAME, &mut fuel), Ok(plan));
        assert_eq!(fuel.remaining(), 0);
        for (len, error) in [
            (20u32, InvalidFrame),
            (29, InvalidFrame),
            (39, InvalidFrame),
            (u32::MAX, TooLarge),
        ] {
            bytes[HEADER + 1..HEADER + 5].copy_from_slice(&len.to_le_bytes());
            assert_eq!(
                decode(2, &bytes, HEAD, 1, MAX_FRAME, &mut VerifyFuel::new(100)),
                Err(error)
            );
        }
    }

    #[test]
    fn endpoint_fixture_spends_269_units_before_certification() {
        let mut program: Vec<_> = (0..16)
            .step_by(2)
            .map(|i| Step::Compare(i, i + 1))
            .collect();
        for h in [2, 4, 8] {
            for b in (0..16).step_by(2 * h) {
                program.push(Step::Compare(b, b + h));
                program.push(Step::Compare(b + h - 1, b + 2 * h - 1));
            }
        }
        let mut plan = example();
        plan.nodes[0] = Endpoints {
            claims: propose::<16>(&program).unwrap(),
            program,
        };
        let bytes = plan.encode::<16>(HEAD).unwrap();
        assert_eq!(bytes.len(), HEADER + 205);
        assert_eq!(
            &bytes[HEADER..HEADER + 11],
            &[3, 22, 0, 0, 0, 1, 0, 2, 0, 2, 0]
        );
        // The first reduction of two minima distinguishes the two claim fields.
        let ninth = HEADER + 3 + 8 * 8;
        assert_eq!(&bytes[ninth..ninth + 8], &[0, 0, 2, 0, 4, 0, 0, 0]);
        let mut short = VerifyFuel::new(268);
        assert_eq!(
            decode(16, &bytes, HEAD, 5, MAX_FRAME, &mut short),
            Err(ProofError::Exhausted)
        );
        assert_eq!(short.remaining(), 10);
        let mut exact = VerifyFuel::new(269);
        assert_eq!(decode(16, &bytes, HEAD, 5, MAX_FRAME, &mut exact), Ok(plan));
        assert_eq!(exact.remaining(), 0);
    }

    #[test]
    fn endpoint_records_reject_lossy_encodings_and_malformed_bodies() {
        let encode = |step, claims| {
            GraphPlan {
                nodes: vec![Endpoints {
                    program: vec![step],
                    claims,
                }],
                outputs: vec![0],
            }
            .encode::<2>(HEAD)
        };
        let claim = Claim { min: 2, max: 2 };
        for step in [Step::Probe(0, 1), Step::Compare(1, 0), Step::Compare(0, 2)] {
            assert_eq!(encode(step, vec![claim]), Err(InvalidFrame));
        }
        let pair = Step::Compare(0, 1);
        assert_eq!(encode(pair, vec![]), Err(InvalidFrame));
        assert_eq!(
            encode(
                pair,
                vec![Claim {
                    min: usize::MAX,
                    ..claim
                }]
            ),
            Err(InvalidFrame)
        );

        let bytes = encode(pair, vec![claim]).unwrap();
        for (offset, value, error) in [
            (1, 0, InvalidFrame), // trailing record
            (1, 2, InvalidFrame), // truncated record
            (2, 64, TooLarge),    // 16,385 comparisons
            (3, 1, InvalidFrame), // repeated wire
            (5, 2, InvalidFrame), // unknown wire
        ] {
            let mut bad = bytes.clone();
            bad[HEADER + offset] = value;
            let mut fuel = VerifyFuel::new(1 + bad.len());
            assert_eq!(decode(2, &bad, HEAD, 1, MAX_FRAME, &mut fuel), Err(error));
            assert_eq!(fuel.remaining(), 0);
        }
    }
}

#[cfg(kani)]
mod proofs {
    use super::*;

    // Symbolic header ceilings and a two-node body, prior to allocation.
    #[kani::proof]
    #[kani::unwind(5)]
    fn pgr1_projection_preflight() {
        let magic: [u8; 4] = kani::any();
        let width: u16 = kani::any();
        let [nodes, slots, budget, cap] = kani::any::<[u8; 4]>();
        let mut frame = [0u8; 52];
        frame[..4].copy_from_slice(&magic);
        frame[4..6].copy_from_slice(&width.to_le_bytes());
        frame[46] = nodes;
        frame[47] = slots;
        let mut bytes = frame.as_slice();
        let mut fuel = VerifyFuel::new(usize::from(budget));
        let header = Header::read(&mut bytes, usize::from(cap), &mut fuel);
        let funded = cap >= 52 && budget >= 53;
        let spent = if funded { 53 } else { usize::from(budget != 0) };
        let valid = u32::from_le_bytes(magic) == u32::from_le_bytes(*b"PGR1")
            && width > 0
            && width <= 4096
            && nodes <= 64
            && slots <= 64;
        assert!(header.is_ok() == (funded && valid));
        assert!(fuel.remaining() + spent == usize::from(budget));
        kani::cover!(header.is_ok() && width == 4096, "maximum supported width");

        // Only operand-free projection opcodes fit one byte. Observation
        // compatibility is checked separately after syntax admission.
        let [parent, op, output] = kani::any::<[u8; 3]>();
        let body = [0, 1, parent, op, output];
        let parsed = parse_body(4, &body, 2, 1, None);
        let valid = parent == 0 && matches!(op, 0..=3 | 6 | 9 | 10) && output < 2;
        assert!(parsed.is_ok() == valid);
        kani::cover!(parsed.is_ok() && output == 1, "projection selected");
        kani::cover!(parsed.is_err() && parent != 0, "forward reference declined");
    }
}
