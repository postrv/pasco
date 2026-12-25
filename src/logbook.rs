//! A bounded archive of accepted proofs. Loading starts from a fresh trusted
//! deployment and rebuilds every record. A file never supplies live authority.

use crate::digest::{Digest, Hasher, sha256};
use crate::evolution::{Action, COMPACT_RECORD_BYTES, Declined, MAX_RECORDS, Record};
use crate::farm::RuntimeBatch;
use crate::frontend::{CompiledService, HostGrant, RuntimeService};
use crate::graph::wire::GraphHead;
use crate::proof::{VerifyFuel, reserved};

const MAGIC: &[u8; 4] = b"PLB1";
const MAX_EVENT: usize = 8192;
pub const MAX_BYTES: usize = 4 + 32 + 2 + MAX_RECORDS * (COMPACT_RECORD_BYTES + 4 + MAX_EVENT) + 32;
/// Cumulative verification budget cap across all replayed records in one archive.
pub const MAX_REPLAY_VERIFY: usize = 2_000_000;
const BAD: &str = "Invalid logbook format.";
const MISMATCH: &str = "Logbook record differs from replay.";

/// Commit to the compiled public contract. The deployment record includes
/// the policy and the digest of the entire checked anchor snapshot.
pub(crate) fn binding(name: &str, genesis: &Record) -> Digest {
    let mut hash = Hasher::new();
    hash.update(b"Pasco source v1\0");
    hash.update(&(name.len() as u32).to_le_bytes());
    hash.update(name.as_bytes());
    hash.update(genesis.canonical_bytes());
    hash.finalize()
}

fn take<'a>(input: &mut &'a [u8], length: usize) -> Result<&'a [u8], &'static str> {
    let (bytes, tail) = input.split_at_checked(length).ok_or(BAD)?;
    *input = tail;
    Ok(bytes)
}

pub(crate) struct Entry<'a> {
    pub header: &'a [u8],
    pub frame: &'a [u8],
}

/// Perform framing and integrity checks first. The result is still untrusted.
pub(crate) fn parse(bytes: &[u8], expected: Digest) -> Result<Vec<Entry<'_>>, &'static str> {
    if bytes.len() > MAX_BYTES {
        return Err("Logbook exceeds the size limit.");
    }
    let (mut body, checksum) = bytes.split_last_chunk::<32>().ok_or(BAD)?;
    if sha256(body).as_bytes() != checksum {
        return Err("Logbook checksum mismatch.");
    }
    if take(&mut body, 4)? != MAGIC {
        return Err(BAD);
    }
    if take(&mut body, 32)? != expected.as_bytes() {
        return Err("Logbook belongs to a different compiled source.");
    }
    let count = usize::from(u16::from_le_bytes(
        take(&mut body, 2)?.try_into().map_err(|_| BAD)?,
    ));
    if !(1..=MAX_RECORDS).contains(&count) {
        return Err(BAD);
    }
    let mut entries = reserved(count).map_err(|_| BAD)?;
    for _ in 0..count {
        let header = take(&mut body, COMPACT_RECORD_BYTES)?;
        let length = usize::try_from(u32::from_le_bytes(
            take(&mut body, 4)?.try_into().map_err(|_| BAD)?,
        ))
        .map_err(|_| BAD)?;
        if length > MAX_EVENT {
            return Err(BAD);
        }
        entries.push(Entry {
            header,
            frame: take(&mut body, length)?,
        });
    }
    if !body.is_empty() {
        return Err(BAD);
    }
    Ok(entries)
}

pub(crate) struct Archive {
    pub source: Digest,
    pub frames: Vec<Vec<u8>>,
}

impl Archive {
    pub fn encode(&self, records: &[Record]) -> Result<Vec<u8>, &'static str> {
        if records.is_empty() || self.frames.len() != records.len() || records.len() > MAX_RECORDS {
            return Err(MISMATCH);
        }
        let count = u16::try_from(records.len()).map_err(|_| MISMATCH)?;
        let mut bytes = Vec::new();
        bytes.extend(MAGIC);
        bytes.extend(self.source.as_bytes());
        bytes.extend(count.to_le_bytes());
        for (record, frame) in records.iter().zip(&self.frames) {
            if frame.len() > MAX_EVENT || record.canonical_bytes().len() != COMPACT_RECORD_BYTES {
                return Err(BAD);
            }
            let frame_len = u32::try_from(frame.len()).map_err(|_| BAD)?;
            bytes.extend(record.canonical_bytes());
            bytes.extend(frame_len.to_le_bytes());
            bytes.extend(frame);
        }
        bytes.extend(sha256(&bytes).as_bytes());
        Ok(bytes)
    }
}

/// An owner-side session. A failed restore drops all partially replayed state.
pub struct Session<'a> {
    service: RuntimeService<'a>,
    width: usize,
    archive: Archive,
}

impl<'a> Session<'a> {
    pub fn open(
        source: &CompiledService,
        input: &'a RuntimeBatch,
        host: HostGrant<'_>,
        saved: Option<&[u8]>,
    ) -> Result<Self, &'static str> {
        let host_verify = host.max_verify;
        let service = source
            .deploy_runtime(input, host)
            .map_err(|_| "Deployment declined.")?;
        let [genesis] = service.history() else {
            return Err("Expected a fresh deployment.");
        };
        let source_id = binding(source.name(), genesis);
        let anchor = source
            .plan()
            .encode_width(
                source.width(),
                GraphHead {
                    revision: 0,
                    digest: Digest::ZERO,
                },
            )
            .map_err(|_| BAD)?;
        let mut session = Self {
            width: source.width(),
            service,
            archive: Archive {
                source: source_id,
                frames: vec![anchor],
            },
        };
        if let Some(bytes) = saved {
            let entries = parse(bytes, source_id)?;
            let per_entry = source.policy().max_verify.min(host_verify);
            let mut replay_budget =
                VerifyFuel::new(per_entry.saturating_mul(MAX_RECORDS).min(MAX_REPLAY_VERIFY));
            for (index, entry) in entries.into_iter().enumerate() {
                match entry.header.get(4).copied() {
                    Some(x) if x == Action::Deploy as u8 && index == 0 => {
                        if session.archive.frames.first().map(Vec::as_slice) != Some(entry.frame) {
                            return Err("Logbook anchor differs from source.");
                        }
                    }
                    Some(x) if x == Action::Upgrade as u8 && index > 0 => {
                        let allowance = replay_budget.remaining().min(per_entry);
                        let mut budget = VerifyFuel::new(allowance);
                        session
                            .try_upgrade(&mut budget, entry.frame)
                            .map_err(|_| "Logbook upgrade declined.")?;
                        replay_budget
                            .reserve(&[allowance - budget.remaining()])
                            .map_err(|_| "Logbook upgrade declined.")?;
                    }
                    Some(x)
                        if x == Action::Rollback as u8 && index > 0 && entry.frame.is_empty() =>
                    {
                        session
                            .rollback()
                            .map_err(|_| "Logbook rollback declined.")?;
                    }
                    _ => return Err(BAD),
                }
                if session
                    .service
                    .history()
                    .get(index)
                    .map(Record::canonical_bytes)
                    != Some(entry.header)
                {
                    return Err(MISMATCH);
                }
            }
        }
        if !session.service.verify_chain() {
            return Err(MISMATCH);
        }
        Ok(session)
    }

    pub fn width(&self) -> usize {
        self.width
    }

    pub fn service(&self) -> &RuntimeService<'a> {
        &self.service
    }

    pub fn try_upgrade(&mut self, budget: &mut VerifyFuel, frame: &[u8]) -> Result<(), Declined> {
        self.service.auto_upgrade(budget).try_upgrade(frame)?;
        self.archive.frames.push(frame.to_vec());
        Ok(())
    }

    pub fn rollback(&mut self) -> Result<(), &'static str> {
        self.service
            .rollback_handle()
            .rollback()
            .map_err(|_| "No active upgrade to roll back.")?;
        self.archive.frames.push(Vec::new());
        Ok(())
    }

    pub fn encode(&self) -> Result<Vec<u8>, &'static str> {
        self.archive.encode(self.service.history())
    }
}
