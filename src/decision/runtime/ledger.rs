//! A high-water mark, never a log of private readings or decisions.
use super::{PreparedService, WindowError, WindowId};
use crate::digest::{Digest, sha256};
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Seek, Write};
use std::path::Path;

/// A sealed transition request. Only the prepared service constructs one.
/// A custom adapter can inspect the sink and window ID, then apply the
/// transition inside a transaction using [`MemoryLedger::claim`].
pub struct ReleaseClaim<'a> {
    pub(super) service: &'a PreparedService,
    pub(super) id: WindowId,
    pub(super) end: u64,
}

impl ReleaseClaim<'_> {
    pub fn sink_id(&self) -> u64 {
        self.service.grant.sink_id
    }

    pub fn id(&self) -> WindowId {
        self.id
    }
}

/// A trusted host transaction. Commit the transition exactly once or fail.
/// A durable adapter must serialize *all* writers for this physical sink,
/// reload the latest [`MemoryLedger`] state, apply the claim and persist
/// the resulting checkpoint before returning success. An ambiguous commit
/// must return an error. Never retry with a reset ledger.
pub trait ReleaseLedger {
    fn claim(&mut self, claim: ReleaseClaim<'_>) -> Result<(), WindowError>;
}

struct Progress {
    scope: Digest,
    sink_id: u64,
    id: WindowId,
    end: u64,
    spent: u64,
}

/// One monotonic stream per physical destination. Steady-state processing
/// takes constant space and keeps no private data. Dropping this ledger
/// loses the high-water mark. Use [`FileLedger`] to survive restarts.
#[derive(Default)]
pub struct MemoryLedger(Option<Progress>);

impl ReleaseLedger for MemoryLedger {
    #[inline]
    fn claim(&mut self, claim: ReleaseClaim<'_>) -> Result<(), WindowError> {
        let ReleaseClaim { service, id, end } = claim;
        let sink_id = service.grant.sink_id;
        let scope = service.scope;
        let policy = service.window;
        let mut spent = 0;
        let mut scheduled = service.grant.first_tick;
        if let Some(prev) = &self.0 {
            if sink_id != prev.sink_id {
                return Err(WindowError::WrongSink);
            }
            if id.epoch < prev.id.epoch {
                return Err(WindowError::Epoch);
            }
            let same_epoch = id.epoch == prev.id.epoch;
            if same_epoch && scope != prev.scope {
                return Err(WindowError::Policy);
            }
            // Never accept an earlier start, even with overlapping windows.
            // Changing epoch resets the budget but cannot replay old data.
            if id.start <= prev.id.start
                || ((!same_epoch || policy.disjoint) && id.start < prev.end)
            {
                return Err(WindowError::Overlap);
            }
            if id.tick < prev.id.tick {
                return Err(WindowError::Cadence);
            }
            if same_epoch {
                spent = prev.spent;
                if let Some(period) = policy.cadence {
                    scheduled = prev
                        .id
                        .tick
                        .checked_add(period)
                        .ok_or(WindowError::Overflow)?;
                }
            } else if policy.cadence.is_some() && id.tick == prev.id.tick {
                return Err(WindowError::Cadence);
            }
        }
        if policy.cadence.is_some() && id.tick != scheduled {
            return Err(WindowError::Cadence);
        }
        if spent >= service.allowance {
            return Err(WindowError::Exhausted);
        }
        self.0 = Some(Progress {
            scope,
            sink_id,
            id,
            end,
            spent: spent + 1,
        });
        Ok(())
    }
}

const MAGIC: &[u8; 4] = b"PWL1";
const CHECKPOINT_SIZE: usize = 4 + 32 + 6 * 8 + 32;

impl MemoryLedger {
    /// Export a bounded checkpoint. The digest detects damage. Authorization
    /// and protection against replacement or rollback belong to the store.
    pub fn encode(&self) -> Result<[u8; CHECKPOINT_SIZE], WindowError> {
        let mut checkpoint = [0; CHECKPOINT_SIZE];
        let (body, checksum) = checkpoint
            .split_last_chunk_mut::<32>()
            .ok_or(WindowError::CorruptLedger)?;
        let mut dst = &mut *body;
        dst.write_all(MAGIC)?;
        if let Some(p) = &self.0 {
            dst.write_all(p.scope.as_bytes())?;
            for value in [p.sink_id, p.id.epoch, p.id.start, p.id.tick, p.end, p.spent] {
                dst.write_all(&value.to_le_bytes())?;
            }
        }
        *checksum = *sha256(body).as_bytes();
        Ok(checkpoint)
    }

    /// Restore only an exact, intact checkpoint. A missing or damaged
    /// checkpoint must never be interpreted as a new release allowance.
    pub fn decode(bytes: &[u8]) -> Result<Self, WindowError> {
        let bad = WindowError::CorruptLedger;
        if bytes.len() != CHECKPOINT_SIZE {
            return Err(bad);
        }
        let (body, checksum) = bytes
            .split_last_chunk::<32>()
            .ok_or(WindowError::CorruptLedger)?;
        if sha256(body).as_bytes() != checksum {
            return Err(bad);
        }
        let payload = body.strip_prefix(MAGIC).ok_or(WindowError::CorruptLedger)?;
        if payload.iter().all(|&b| b == 0) {
            return Ok(Self::default());
        }
        let (scope, mut fields) = payload
            .split_first_chunk::<32>()
            .ok_or(WindowError::CorruptLedger)?;
        let mut read = || -> Result<u64, WindowError> {
            let mut field = [0; 8];
            fields.read_exact(&mut field)?;
            Ok(u64::from_le_bytes(field))
        };
        let sink_id = read()?;
        let id = WindowId {
            epoch: read()?,
            start: read()?,
            tick: read()?,
        };
        let end = read()?;
        let spent = read()?;
        if spent == 0 || end <= id.start {
            return Err(bad);
        }
        Ok(Self(Some(Progress {
            scope: Digest::from_bytes(*scope),
            sink_id,
            id,
            end,
            spent,
        })))
    }
}

impl From<io::Error> for WindowError {
    fn from(error: io::Error) -> Self {
        Self::Storage(error.kind())
    }
}

/// Durable, single-sink high-water mark for a trusted local filesystem
/// supporting advisory file locks and sync. Each claim locks the same inode,
/// reloads and checks its 116-byte checkpoint, then writes and synchronizes
/// the new state before unlocking. Contention fails closed. A torn write
/// blocks future use until an operator restores a trusted current checkpoint.
///
/// Keep the directory private. Never rename, replace, truncate or unlink
/// this file while the destination is live. A fresh ledger is a fresh grant.
pub struct FileLedger(File);

impl FileLedger {
    /// Provision an unused path once. Refuses to overwrite any existing file.
    pub fn create(path: impl AsRef<Path>) -> Result<Self, WindowError> {
        let path = path.as_ref();
        let parent = path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        let directory = File::open(parent)?;
        let mut options = OpenOptions::new();
        options.create_new(true).read(true).write(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            options.mode(0o600);
        }
        let mut ledger = Self(options.open(path)?);
        ledger.locked(|file| {
            file.write_all(&MemoryLedger::default().encode()?)?;
            file.sync_all()?;
            directory.sync_all()?;
            Ok(())
        })?;
        Ok(ledger)
    }

    /// Resume an existing checkpoint. Never creates or repairs the file.
    pub fn open(path: impl AsRef<Path>) -> Result<Self, WindowError> {
        let path = path.as_ref();
        if !fs::symlink_metadata(path)?.is_file() {
            return Err(WindowError::CorruptLedger);
        }
        let mut ledger = Self(OpenOptions::new().read(true).write(true).open(path)?);
        ledger.locked(|file| Self::read(file).map(|_| ()))?;
        Ok(ledger)
    }

    fn read(file: &mut File) -> Result<MemoryLedger, WindowError> {
        let metadata = file.metadata()?;
        if !metadata.is_file() || metadata.len() != CHECKPOINT_SIZE as u64 {
            return Err(WindowError::CorruptLedger);
        }
        let mut checkpoint = [0; CHECKPOINT_SIZE];
        file.rewind()?;
        file.read_exact(&mut checkpoint)?;
        MemoryLedger::decode(&checkpoint)
    }

    fn locked(
        &mut self,
        update: impl FnOnce(&mut File) -> Result<(), WindowError>,
    ) -> Result<(), WindowError> {
        self.0.try_lock().map_err(io::Error::from)?;
        let result = update(&mut self.0);
        self.0.unlock()?;
        result
    }
}

impl ReleaseLedger for FileLedger {
    fn claim(&mut self, claim: ReleaseClaim<'_>) -> Result<(), WindowError> {
        self.locked(|file| {
            let mut state = Self::read(file)?;
            state.claim(claim)?;
            file.rewind()?;
            file.write_all(&state.encode()?)?;
            file.sync_all()?;
            Ok(())
        })
    }
}
