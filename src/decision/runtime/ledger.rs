//! A high-water mark, never a log of private readings or decisions.
use super::{PreparedService, WindowError, WindowId};
use crate::digest::{Digest, sha256};
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};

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

#[derive(Eq, PartialEq)]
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
pub(crate) const CHECKPOINT_SIZE: usize = 4 + 32 + 6 * 8 + 32;

impl MemoryLedger {
    // Bind an embedded PWL1 checkpoint to the same stage as its enclosing
    // temporal record. The caller reconstructs the last claim and count.
    pub(crate) fn agrees(
        &self,
        service: &PreparedService,
        last: Option<WindowId>,
        spent: u64,
    ) -> bool {
        match (&self.0, last) {
            (None, None) => spent == 0,
            (Some(p), Some(id)) => {
                p.scope == service.scope
                    && p.sink_id == service.grant.sink_id
                    && p.id == id
                    && id.start.checked_add(service.width as u64) == Some(p.end)
                    && p.spent == spent
            }
            _ => false,
        }
    }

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

// Keep the two writes on distinct 4 KiB blocks. Only the two PWL1 records
// carry data. The gap is sparse on filesystems that support sparse files.
const SECOND: u64 = 4096;
const FILE_SIZE: u64 = SECOND + CHECKPOINT_SIZE as u64;

struct Snapshot {
    state: MemoryLedger,
    write_first: u64,
}

impl Snapshot {
    // The checksummed start offset already provides a sequence number.
    // Claims strictly advance it, even across epochs. Empty precedes start 0.
    fn choose(
        left: Option<MemoryLedger>,
        right: Option<MemoryLedger>,
    ) -> Result<Self, WindowError> {
        let (state, write_first) = match (left, right) {
            (None, None) => return Err(WindowError::CorruptLedger),
            (Some(state), None) => (state, SECOND),
            (None, Some(state)) => (state, 0),
            (Some(left), Some(right)) => {
                let a = left.0.as_ref();
                let b = right.0.as_ref();
                match a.map(|p| p.id.start).cmp(&b.map(|p| p.id.start)) {
                    std::cmp::Ordering::Equal => {
                        if a != b {
                            return Err(WindowError::CorruptLedger);
                        }
                        // Alternate which copy is updated first on a healthy ledger.
                        let offset = if a.is_some_and(|p| p.spent % 2 == 1) {
                            0
                        } else {
                            SECOND
                        };
                        (left, offset)
                    }
                    std::cmp::Ordering::Less => {
                        Self::check_successor(a, b)?;
                        (right, 0)
                    }
                    std::cmp::Ordering::Greater => {
                        Self::check_successor(b, a)?;
                        (left, SECOND)
                    }
                }
            }
        };
        Ok(Self { state, write_first })
    }

    // Two valid but different slots can only straddle one interrupted claim.
    fn check_successor(
        older: Option<&Progress>,
        newer: Option<&Progress>,
    ) -> Result<(), WindowError> {
        let next = newer.ok_or(WindowError::CorruptLedger)?;
        let valid = match older {
            None => next.spent == 1,
            Some(prev) => {
                prev.sink_id == next.sink_id
                    && prev.id.tick <= next.id.tick
                    && if prev.id.epoch == next.id.epoch {
                        prev.scope == next.scope && prev.spent.checked_add(1) == Some(next.spent)
                    } else {
                        prev.id.epoch < next.id.epoch
                            && prev.end <= next.id.start
                            && next.spent == 1
                    }
            }
        };
        if valid {
            Ok(())
        } else {
            Err(WindowError::CorruptLedger)
        }
    }

    fn load(file: &mut File) -> Result<Self, WindowError> {
        let len = file.metadata()?.len();
        // The old single-slot file stays readable. The first successful
        // claim extends it by writing the second copy before touching it.
        if len != CHECKPOINT_SIZE as u64 && !(SECOND..=FILE_SIZE).contains(&len) {
            return Err(WindowError::CorruptLedger);
        }
        let mut read = |offset| {
            file.seek(SeekFrom::Start(offset))?;
            let mut buf = [0; CHECKPOINT_SIZE];
            file.read_exact(&mut buf)?;
            match MemoryLedger::decode(&buf) {
                Ok(state) => Ok(Some(state)),
                Err(WindowError::CorruptLedger) => Ok(None),
                Err(e) => Err(e),
            }
        };
        let first = read(0)?;
        let second = if len == FILE_SIZE {
            read(SECOND)?
        } else {
            None
        };
        Self::choose(first, second)
    }

    fn store(&self, file: &mut File) -> Result<(), WindowError> {
        let bytes = self.state.encode()?;
        // Update the missing or older copy first. Never overwrite the
        // newest good copy until its successor is synced. Mirror before
        // returning a payload so loss of one slot cannot undo a release.
        for offset in [self.write_first, SECOND - self.write_first] {
            file.seek(SeekFrom::Start(offset))?;
            file.write_all(&bytes)?;
            file.sync_all()?;
        }
        Ok(())
    }
}

/// Durable, single-sink high-water mark for a trusted local filesystem.
/// Each successful claim leaves two synchronized copies on the same locked
/// inode. Contention, I/O failure and loss of both copies fail closed.
///
/// Keep the directory private. Never replace, truncate or unlink the file
/// while the destination is live. A fresh ledger is a fresh grant.
pub struct FileLedger(LockedFile);

impl FileLedger {
    /// Provision an unused path once. Refuses to overwrite any existing file.
    pub fn create(path: impl AsRef<Path>) -> Result<Self, WindowError> {
        LockedFile::create(path.as_ref(), |file| {
            Snapshot {
                state: MemoryLedger::default(),
                write_first: 0,
            }
            .store(file)
        })
        .map(Self)
    }

    /// Resume an existing checkpoint. Never creates or repairs the file.
    pub fn open(path: impl AsRef<Path>) -> Result<Self, WindowError> {
        let mut file = LockedFile::open(path.as_ref())?;
        file.locked(|file| Snapshot::load(file).map(drop))?;
        Ok(Self(file))
    }
}

// Both the release ledger and the temporal journal serialize by physical
// file, checking that the name still points to the locked inode. Callers
// keep all decoding, mutation and re-synchronization inside the lock.
pub(in crate::decision) struct LockedFile {
    file: File,
    path: PathBuf,
}

// A trusted host callback (e.g. a temporal selector) can unwind while the
// application keeps this handle alive. Never leave its peers locked out.
struct UnlockOnDrop<'a> {
    file: &'a mut File,
    armed: bool,
}

impl Drop for UnlockOnDrop<'_> {
    fn drop(&mut self) {
        if self.armed {
            let _ = self.file.unlock();
        }
    }
}

fn same_file(a: &fs::Metadata, b: &fs::Metadata) -> bool {
    if !a.is_file() || !b.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        a.dev() == b.dev() && a.ino() == b.ino()
    }
    #[cfg(not(unix))]
    {
        true
    }
}

impl LockedFile {
    pub(in crate::decision) fn create(
        path: &Path,
        initialize: impl FnOnce(&mut File) -> Result<(), WindowError>,
    ) -> Result<Self, WindowError> {
        let path = std::path::absolute(path)?;
        let directory = File::open(path.parent().ok_or(WindowError::CorruptLedger)?)?;
        let mut options = OpenOptions::new();
        options.create_new(true).read(true).write(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            options.mode(0o600);
        }
        let mut ledger = Self {
            file: options.open(&path)?,
            path,
        };
        ledger.locked(|file| -> Result<(), WindowError> {
            initialize(file)?;
            Ok(directory.sync_all()?)
        })?;
        Ok(ledger)
    }

    pub(in crate::decision) fn open(path: &Path) -> Result<Self, WindowError> {
        let path = std::path::absolute(path)?;
        let before = fs::symlink_metadata(&path)?;
        if !before.is_file() {
            return Err(WindowError::CorruptLedger);
        }
        let file = OpenOptions::new().read(true).write(true).open(&path)?;
        if !same_file(&before, &file.metadata()?) {
            return Err(WindowError::CorruptLedger);
        }
        Ok(Self { file, path })
    }

    fn validate_path(path: &Path, file: &File) -> Result<(), WindowError> {
        if !same_file(&fs::symlink_metadata(path)?, &file.metadata()?) {
            return Err(WindowError::CorruptLedger);
        }
        Ok(())
    }

    pub(in crate::decision) fn locked<T, E: From<WindowError>>(
        &mut self,
        update: impl FnOnce(&mut File) -> Result<T, E>,
    ) -> Result<T, E> {
        self.file
            .try_lock()
            .map_err(io::Error::from)
            .map_err(WindowError::from)?;
        let mut guard = UnlockOnDrop {
            file: &mut self.file,
            armed: true,
        };
        let result = (|| {
            Self::validate_path(&self.path, guard.file)?;
            let value = update(guard.file)?;
            Self::validate_path(&self.path, guard.file)?;
            Ok::<T, E>(value)
        })();
        // Always attempt unlock. Preserve the original error if both fail.
        let unlocked = guard.file.unlock();
        guard.armed = false;
        let value = result?;
        unlocked.map_err(WindowError::from)?;
        Ok(value)
    }
}

impl ReleaseLedger for FileLedger {
    fn claim(&mut self, claim: ReleaseClaim<'_>) -> Result<(), WindowError> {
        self.0.locked(|file| {
            let mut snapshot = Snapshot::load(file)?;
            snapshot.state.claim(claim)?;
            snapshot.store(file)
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unwinding_a_transaction_unlocks_a_still_live_handle() {
        let nonce = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let path = std::env::temp_dir().join(format!("pasco-lock-{}-{nonce}", std::process::id()));
        let mut handle = FileLedger::create(&path).unwrap();
        let panic = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            handle
                .0
                .locked::<(), WindowError>(|_| panic!("host callback"))
        }));
        assert!(panic.is_err());
        // Open through an independent file description before releasing
        // the original handle. Then check the original remains usable.
        FileLedger::open(&path).unwrap();
        handle.0.locked(|f| Snapshot::load(f).map(drop)).unwrap();
        drop(handle);
        fs::remove_file(path).unwrap();
    }

    fn checkpoint(start: u64, spent: u64) -> [u8; CHECKPOINT_SIZE] {
        MemoryLedger(Some(Progress {
            scope: Digest::ZERO,
            sink_id: 42,
            id: WindowId {
                epoch: 1,
                start,
                tick: spent,
            },
            end: start + 100,
            spent,
        }))
        .encode()
        .unwrap()
    }

    #[test]
    fn every_interrupted_write_keeps_the_latest_intact_claim() {
        let old = checkpoint(0, 1);
        let new = checkpoint(100, 2);
        for cut in 0..=CHECKPOINT_SIZE {
            let mut torn = old;
            torn[..cut].copy_from_slice(&new[..cut]);
            for intact in [old, new] {
                // Before the first sync we may still see the old state.
                // During the mirror write we must always see the new one.
                let expected = if intact == new || torn == new {
                    new
                } else {
                    old
                };
                for (left, right, repair) in [(torn, intact, 0), (intact, torn, SECOND)] {
                    let selected = Snapshot::choose(
                        MemoryLedger::decode(&left).ok(),
                        MemoryLedger::decode(&right).ok(),
                    )
                    .unwrap();
                    assert_eq!(selected.state.encode().unwrap(), expected, "cut {cut}");
                    if torn != intact {
                        // A subsequent claim must leave the newest good
                        // copy alone until its replacement has been synced.
                        let first = if torn == new { SECOND - repair } else { repair };
                        assert_eq!(selected.write_first, first);
                    }
                }
            }
        }
    }
}
