//! Mirrored temporal checkpoint. Each transaction reads under the same
//! inode lock as FileLedger. The payload includes the staged release claim,
//! so a tick and its delivery intent share exactly one commit point.
//!
//! Recovery assumes a trusted local filesystem, truthful synchronization
//! and independent slot writes. A checksum can detect a torn write, not
//! rollback of the whole file by a privileged party.

use crate::decision::runtime::{WindowError, ledger::LockedFile};
use crate::digest::{Digest, sha256};
use std::fs::File;
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::Path;

pub(super) const CAPACITY: usize = 1024;
const MAGIC: &[u8; 4] = b"PTL1";
const SLOT_SIZE: usize = 4 + 32 + 8 + CAPACITY + 32;
const SECOND: u64 = 4096;
type Slot = [u8; SLOT_SIZE];
type Payload = [u8; CAPACITY];

pub(super) struct Journal {
    file: LockedFile,
    scope: Digest,
}

impl Journal {
    pub(super) fn create(
        path: &Path,
        scope: Digest,
        initial: &Payload,
    ) -> Result<Self, WindowError> {
        let file = LockedFile::create(path, |f| store(f, scope, 0, initial))?;
        Ok(Self { file, scope })
    }

    pub(super) fn open(path: &Path, scope: Digest) -> Result<Self, WindowError> {
        let path = std::path::absolute(path)?;
        let directory = File::open(path.parent().ok_or(WindowError::CorruptLedger)?)?;
        let mut file = LockedFile::open(&path)?;
        file.locked(|f| -> Result<(), WindowError> {
            recover(f, scope)?;
            // Provisioning may have stopped between the last slot sync
            // and the directory sync. Make the recovered name durable too.
            directory.sync_all()?;
            Ok(())
        })?;
        Ok(Self { file, scope })
    }

    // No state is cached across calls. Never expose a proposed reply to
    // the caller until both copies are durable and the lock is released.
    pub(super) fn transact_versioned<T, E: From<WindowError>>(
        &mut self,
        change: impl FnOnce(u64, &Payload) -> Result<(Option<Payload>, T), E>,
    ) -> Result<T, E> {
        self.file.locked(|f| transaction(f, self.scope, change))
    }
}

fn transaction<T, E: From<WindowError>>(
    file: &mut impl Medium,
    scope: Digest,
    change: impl FnOnce(u64, &Payload) -> Result<(Option<Payload>, T), E>,
) -> Result<T, E> {
    let record = recover(file, scope)?;
    let (next, value) = change(record.generation, &record.payload)?;
    if let Some(payload) = next {
        let generation = record
            .generation
            .checked_add(1)
            .ok_or(WindowError::Overflow)?;
        store(file, scope, generation, &payload)?;
    }
    Ok(value)
}

#[derive(PartialEq, Eq)]
struct Record {
    generation: u64,
    payload: Payload,
}

fn encode(scope: Digest, generation: u64, payload: &Payload) -> Result<Slot, WindowError> {
    let mut slot = [0; SLOT_SIZE];
    let (body, checksum) = slot
        .split_last_chunk_mut::<32>()
        .ok_or(WindowError::CorruptLedger)?;
    let mut dst = &mut *body;
    dst.write_all(MAGIC)?;
    dst.write_all(scope.as_bytes())?;
    dst.write_all(&generation.to_le_bytes())?;
    dst.write_all(payload)?;
    *checksum = *sha256(body).as_bytes();
    Ok(slot)
}

fn decode(scope: Digest, slot: &Slot) -> Result<Option<Record>, WindowError> {
    let (body, checksum) = slot
        .split_last_chunk::<32>()
        .ok_or(WindowError::CorruptLedger)?;
    if sha256(body).as_bytes() != checksum {
        return Ok(None);
    }
    // A well-formed record from another stage or version must fail closed,
    // even if the other copy would have been usable.
    let bytes = body
        .strip_prefix(MAGIC)
        .and_then(|rest| rest.strip_prefix(scope.as_bytes()))
        .ok_or(WindowError::CorruptLedger)?;
    let (generation, payload) = bytes
        .split_first_chunk::<8>()
        .ok_or(WindowError::CorruptLedger)?;
    Ok(Some(Record {
        generation: u64::from_le_bytes(*generation),
        payload: payload.try_into().map_err(|_| WindowError::CorruptLedger)?,
    }))
}

// Recovery.recover in proofs/Recovery.lean. If one slot needs repair,
// identify its offset so we never overwrite the sole good copy.
fn choose(
    left: Option<Record>,
    right: Option<Record>,
) -> Result<(Record, Option<u64>), WindowError> {
    match (left, right) {
        (Some(a), None) => Ok((a, Some(SECOND))),
        (None, Some(b)) => Ok((b, Some(0))),
        (Some(a), Some(b)) if a == b => Ok((a, None)),
        (Some(a), Some(b)) if a.generation.checked_add(1) == Some(b.generation) => Ok((b, Some(0))),
        (Some(a), Some(b)) if b.generation.checked_add(1) == Some(a.generation) => {
            Ok((a, Some(SECOND)))
        }
        _ => Err(WindowError::CorruptLedger),
    }
}

fn recover(file: &mut impl Medium, scope: Digest) -> Result<Record, WindowError> {
    let (left, right) = file.read_pair()?;
    let (record, repair) = choose(decode(scope, &left)?, decode(scope, &right)?)?;
    // Another writer may have died after write but before sync. A complete
    // image in the page cache is insufficient, even if both copies agree.
    // Make the winner durable before touching its predecessor or retrying.
    file.sync()?;
    if let Some(offset) = repair {
        let slot = encode(scope, record.generation, &record.payload)?;
        file.write_slot(offset, &slot)?;
        file.sync()?;
    }
    Ok(record)
}

fn store(
    file: &mut impl Medium,
    scope: Digest,
    generation: u64,
    payload: &Payload,
) -> Result<(), WindowError> {
    let slot = encode(scope, generation, payload)?;
    let first = if generation.is_multiple_of(2) {
        0
    } else {
        SECOND
    };
    for offset in [first, SECOND - first] {
        file.write_slot(offset, &slot)?;
        file.sync()?;
    }
    Ok(())
}

// Keep every fallible boundary in the testable protocol, including the
// recovery sync and the mirror write following the first durable copy.
trait Medium {
    fn read_pair(&mut self) -> Result<(Slot, Slot), WindowError>;
    fn write_slot(&mut self, offset: u64, slot: &Slot) -> Result<(), WindowError>;
    fn sync(&mut self) -> Result<(), WindowError>;
}

impl Medium for File {
    fn read_pair(&mut self) -> Result<(Slot, Slot), WindowError> {
        if self.metadata()?.len() != SECOND + SLOT_SIZE as u64 {
            return Err(WindowError::CorruptLedger);
        }
        let mut read = |offset| {
            self.seek(SeekFrom::Start(offset))?;
            let mut slot = [0; SLOT_SIZE];
            self.read_exact(&mut slot)?;
            Ok::<_, WindowError>(slot)
        };
        Ok((read(0)?, read(SECOND)?))
    }

    fn write_slot(&mut self, offset: u64, slot: &Slot) -> Result<(), WindowError> {
        self.seek(SeekFrom::Start(offset))?;
        Ok(self.write_all(slot)?)
    }

    fn sync(&mut self) -> Result<(), WindowError> {
        Ok(self.sync_all()?)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    use std::io::ErrorKind;

    const OWNER: Digest = Digest::ZERO;
    const OPEN: Payload = [1; CAPACITY];
    const PENDING: Payload = [2; CAPACITY];

    #[test]
    fn every_write_prefix_recovers_in_either_slot() {
        let old = encode(OWNER, 41, &OPEN).unwrap();
        let new = encode(OWNER, 42, &PENDING).unwrap();
        for cut in 0..=SLOT_SIZE {
            let mut torn = old;
            torn[..cut].copy_from_slice(&new[..cut]);
            let partial = decode(OWNER, &torn).unwrap();
            for intact in [old, new] {
                let expected = if intact == new || torn == new {
                    new
                } else {
                    old
                };
                for (a, b, damaged) in [(torn, intact, 0), (intact, torn, SECOND)] {
                    let (record, repair) =
                        choose(decode(OWNER, &a).unwrap(), decode(OWNER, &b).unwrap()).unwrap();
                    assert_eq!(
                        encode(OWNER, record.generation, &record.payload).unwrap(),
                        expected,
                        "cut {cut}"
                    );
                    assert_eq!(
                        repair,
                        if torn == intact {
                            None
                        } else if torn == expected {
                            Some(SECOND - damaged)
                        } else {
                            Some(damaged)
                        }
                    );
                }
            }
            assert_eq!(partial.is_some(), torn == new || torn == old);
        }
    }

    // Only successful syncs move cached writes to durable storage.
    // A dead process can leave either the cache or the disk visible.
    struct Disk {
        cached: (Slot, Slot),
        durable: (Slot, Slot),
        operations: Vec<&'static str>,
        fault: usize,
    }

    impl Disk {
        fn new(left: Slot, right: Slot, fault: usize) -> Self {
            Self {
                cached: (left, right),
                durable: (left, right),
                operations: Vec::new(),
                fault,
            }
        }

        fn attempt(&mut self, op: &'static str) -> Result<(), WindowError> {
            self.operations.push(op);
            if self.operations.len() == self.fault {
                return Err(WindowError::Storage(ErrorKind::Other));
            }
            Ok(())
        }
    }

    impl Medium for Disk {
        fn read_pair(&mut self) -> Result<(Slot, Slot), WindowError> {
            self.attempt("read")?;
            Ok(self.cached)
        }
        fn write_slot(&mut self, offset: u64, slot: &Slot) -> Result<(), WindowError> {
            match offset {
                0 => {
                    self.attempt("left")?;
                    self.cached.0 = *slot;
                }
                SECOND => {
                    self.attempt("right")?;
                    self.cached.1 = *slot;
                }
                _ => panic!("invalid offset"),
            }
            Ok(())
        }
        fn sync(&mut self) -> Result<(), WindowError> {
            self.attempt("sync")?;
            self.durable = self.cached;
            Ok(())
        }
    }

    #[test]
    fn failure_never_publishes_an_unmirrored_result() {
        let old = encode(OWNER, 0, &OPEN).unwrap();
        let new = encode(OWNER, 1, &PENDING).unwrap();
        let sequence = ["read", "sync", "right", "sync", "left", "sync"];
        for fault in 0..=sequence.len() {
            let mut d = Disk::new(old, old, fault);
            let result = transaction(&mut d, OWNER, |_, p| {
                assert_eq!(p, &OPEN);
                Ok::<_, WindowError>((Some(PENDING), "offer"))
            });
            if fault == 0 {
                assert_eq!(result, Ok("offer"));
                assert_eq!(d.operations, sequence);
                assert_eq!(d.durable, (new, new));
            } else {
                assert_eq!(result, Err(WindowError::Storage(ErrorKind::Other)));
                assert_eq!(d.operations, sequence[..fault]);
            }
            for (left, right) in [d.durable, d.cached] {
                let mut resumed = Disk::new(left, right, 0);
                let expected = if right == new { new } else { old };
                let state = recover(&mut resumed, OWNER).unwrap();
                assert_eq!(resumed.durable, (expected, expected));
                assert_eq!(state.payload, if expected == new { PENDING } else { OPEN });
                if fault == 0 || fault > 4 {
                    assert_eq!(state.payload, PENDING);
                }
            }
        }
    }

    #[test]
    fn recovery_syncs_even_on_read_and_refuses_ambiguous_repairs() {
        let old = encode(OWNER, 4, &OPEN).unwrap();
        let pending = encode(OWNER, 5, &PENDING).unwrap();
        for damaged in [old, [0; SLOT_SIZE], pending] {
            let sequence: &[_] = if damaged == pending {
                &["read", "sync"]
            } else {
                &["read", "sync", "left", "sync"]
            };
            for fault in 0..=sequence.len() {
                let mut d = Disk::new(damaged, pending, fault);
                let result = transaction(&mut d, OWNER, |_, p| Ok::<_, WindowError>((None, *p)));
                if fault == 0 {
                    assert_eq!(result.unwrap(), PENDING);
                    assert_eq!(d.operations, sequence);
                    assert_eq!(d.durable, (pending, pending));
                } else {
                    assert!(result.is_err());
                    assert_eq!(d.operations, sequence[..fault]);
                    assert_eq!(d.durable.1, pending);
                }
            }
        }
    }

    #[test]
    fn damaged_conflicting_foreign_and_exhausted_records_fail_closed() {
        let a = encode(OWNER, 0, &OPEN).unwrap();
        let b = encode(OWNER, 0, &PENDING).unwrap();
        let distant = encode(OWNER, 2, &PENDING).unwrap();
        let other = encode(sha256(b"another scope"), 1, &PENDING).unwrap();
        let last = encode(OWNER, u64::MAX, &OPEN).unwrap();
        let bad = [0; SLOT_SIZE];
        for (left, right) in [
            (bad, bad),
            (a, b),
            (a, distant),
            (a, other),
            (other, bad),
            (a, last),
        ] {
            for mut d in [Disk::new(left, right, 0), Disk::new(right, left, 0)] {
                assert!(matches!(
                    recover(&mut d, OWNER),
                    Err(WindowError::CorruptLedger)
                ));
                assert_eq!(d.operations, ["read"]);
            }
        }
        let mut d = Disk::new(last, last, 0);
        assert_eq!(
            transaction(&mut d, OWNER, |_, _| Ok((Some(PENDING), ()))),
            Err(WindowError::Overflow)
        );
        assert_eq!(d.operations, ["read", "sync"]);
    }

    #[test]
    fn locked_writers_reload_and_refuse_wrong_scope_or_file_identity() {
        let nonce = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("pasco-ptl1-{}-{nonce}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let path = dir.join("stage");
        assert!(Journal::open(&path, OWNER).is_err());
        let mut writer = Journal::create(&path, OWNER, &OPEN).unwrap();
        assert!(Journal::create(&path, OWNER, &OPEN).is_err());
        assert!(Journal::open(&path, sha256(b"another stage")).is_err());
        let mut peer = Journal::open(&path, OWNER).unwrap();
        let read = |j: &mut Journal| j.transact_versioned(|_, p| Ok::<_, WindowError>((None, *p)));
        let file = File::options().read(true).write(true).open(&path).unwrap();
        file.try_lock().unwrap();
        assert!(matches!(read(&mut writer), Err(WindowError::Storage(_))));
        file.unlock().unwrap();
        writer
            .transact_versioned(|_, _| Ok::<_, WindowError>((Some(PENDING), ())))
            .unwrap();
        assert_eq!(read(&mut peer).unwrap(), PENDING);
        assert_eq!(
            peer.transact_versioned::<(), _>(|_, _| Err(WindowError::Policy)),
            Err(WindowError::Policy)
        );
        assert_eq!(read(&mut writer).unwrap(), PENDING);
        let mut bytes = fs::read(&path).unwrap();
        assert_eq!(bytes.len(), SECOND as usize + SLOT_SIZE);
        let good = bytes.clone();
        bytes[0] ^= 1;
        fs::write(&path, &bytes).unwrap();
        assert_eq!(read(&mut peer).unwrap(), PENDING);
        assert_eq!(fs::read(&path).unwrap(), good);
        bytes[SECOND as usize] ^= 1;
        fs::write(&path, &bytes).unwrap();
        assert_eq!(read(&mut writer), Err(WindowError::CorruptLedger));
        fs::write(&path, &good[..good.len() - 1]).unwrap();
        assert!(Journal::open(&path, OWNER).is_err());
        #[cfg(unix)]
        {
            let stale = dir.join("moved");
            fs::rename(&path, &stale).unwrap();
            fs::write(&path, &good).unwrap();
            fs::write(&stale, &good).unwrap();
            assert_eq!(read(&mut writer), Err(WindowError::CorruptLedger));
            fs::remove_file(&path).unwrap();
            std::os::unix::fs::symlink(&stale, &path).unwrap();
            assert!(Journal::open(&path, OWNER).is_err());
            assert_eq!(read(&mut peer), Err(WindowError::CorruptLedger));
        }
        drop((peer, writer, file));
        fs::remove_dir_all(dir).unwrap();
    }
}
