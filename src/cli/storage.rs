//! Logbook snapshots. Readers see a complete version. Writers stage privately,
//! then compare against the opened version under a short advisory lock.

use pasco::logbook::MAX_BYTES;
use std::fs::{self, File, OpenOptions, TryLockError};
use std::io::{self, ErrorKind, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

pub(super) struct Storage {
    path: PathBuf,
    bytes: Option<Vec<u8>>,
}

impl Storage {
    /// Publish a new artifact without loading an existing destination.
    pub(super) fn create_new(path: &Path, bytes: &[u8]) -> io::Result<()> {
        publish(path, None, bytes)
    }

    pub(super) fn open(path: &Path, create: bool) -> Result<Self, String> {
        let bytes =
            read(path).map_err(|e| format!("Cannot read logbook {}: {e}", path.display()))?;
        if !create && bytes.is_none() {
            return Err(format!("Logbook {} does not exist.", path.display()));
        }
        Ok(Self {
            path: path.to_owned(),
            bytes,
        })
    }

    pub(super) fn bytes(&self) -> Option<&[u8]> {
        self.bytes.as_deref()
    }

    pub(super) fn save(&mut self, bytes: &[u8]) -> Result<(), String> {
        if bytes.len() > MAX_BYTES {
            return Err("Logbook exceeds the size limit.".into());
        }
        let mut next = Vec::new();
        next.try_reserve_exact(bytes.len())
            .map_err(|_| "Cannot allocate logbook.")?;
        publish(&self.path, self.bytes(), bytes)
            .map_err(|e| format!("Cannot save logbook {}: {e}", self.path.display()))?;
        next.extend_from_slice(bytes);
        self.bytes = Some(next);
        Ok(())
    }
}

fn read(path: &Path) -> io::Result<Option<Vec<u8>>> {
    let meta = match fs::symlink_metadata(path) {
        Err(e) if e.kind() == ErrorKind::NotFound => return Ok(None),
        result => result?,
    };
    // Reject symlinks and special files, including FIFOs, before open.
    if !meta.is_file() {
        return Err(io::Error::other("expected a regular file"));
    }
    let file = File::open(path)?;
    let opened = file.metadata()?;
    if !opened.is_file() || opened.len() > MAX_BYTES as u64 {
        return Err(io::Error::other(
            "expected a regular file within the size limit",
        ));
    }
    // A simultaneous edit can increase the size after the metadata check.
    let mut bytes = Vec::new();
    file.take(MAX_BYTES as u64 + 1).read_to_end(&mut bytes)?;
    if bytes.len() > MAX_BYTES {
        return Err(io::Error::other("logbook exceeds the size limit"));
    }
    Ok(Some(bytes))
}

// A lock on the destination inode would stay behind when that inode is
// replaced. The directory survives a rename and needs no lock file cleanup.
fn lock_directory(parent: &Path) -> io::Result<File> {
    let directory = File::open(parent)?;
    let start = Instant::now();
    loop {
        match directory.try_lock() {
            Ok(()) => return Ok(directory),
            // Give simultaneous commits to unrelated files time to finish.
            Err(TryLockError::WouldBlock) if start.elapsed() < Duration::from_secs(1) => {
                std::thread::sleep(Duration::from_millis(5));
            }
            Err(e) => return Err(e.into()),
        }
    }
}

static NEXT: AtomicUsize = AtomicUsize::new(0);

fn temporary(parent: &Path, dest: &Path) -> io::Result<(PathBuf, File)> {
    let mut options = OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.mode(0o600);
    }
    for _ in 0..32 {
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let path = parent.join(format!(".pasco-{}-{id}.tmp", std::process::id()));
        if path == dest {
            continue;
        }
        match options.open(&path) {
            Err(e) if e.kind() == ErrorKind::AlreadyExists => continue,
            result => return Ok((path, result?)),
        }
    }
    Err(io::Error::other("cannot reserve a temporary file"))
}

fn publish(path: &Path, original: Option<&[u8]>, bytes: &[u8]) -> io::Result<()> {
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let (temp, mut file) = temporary(parent, path)?;
    let result = (|| {
        file.write_all(bytes)?;
        file.sync_all()?;
        drop(file);
        let directory = lock_directory(parent)?;
        if let Some(expected) = original {
            if read(path)?.as_deref() != Some(expected) {
                return Err(io::Error::other("logbook changed since it was opened"));
            }
            fs::rename(&temp, path)?;
        } else {
            // A hard link atomically publishes a new file only if still absent.
            fs::hard_link(&temp, path)?;
            let _ = fs::remove_file(&temp);
        }
        // Once committed, a directory sync failure cannot undo the rename.
        let _ = directory.sync_all();
        Ok(())
    })();
    if result.is_err() {
        let _ = fs::remove_file(temp);
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Directory(PathBuf);

    impl Directory {
        fn new() -> Self {
            let id = NEXT.fetch_add(1, Ordering::Relaxed);
            let dir =
                std::env::temp_dir().join(format!("pasco-storage-{}-{id}", std::process::id()));
            fs::create_dir(&dir).unwrap();
            Self(dir)
        }
    }

    impl Drop for Directory {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn missing_is_distinct_from_empty_and_a_stale_creator_cannot_replace_it() {
        let dir = Directory::new();
        let path = dir.0.join("farm");
        assert!(Storage::open(&path, false).is_err());
        let mut a = Storage::open(&path, true).unwrap();
        let mut b = Storage::open(&path, true).unwrap();
        assert_eq!(a.bytes(), None);
        assert!(!path.exists());
        a.save(b"").unwrap();
        assert!(b.save(b"stale").is_err());
        assert_eq!(Storage::open(&path, false).unwrap().bytes(), Some(&b""[..]));
        a.save(b"next").unwrap();
        assert_eq!(a.bytes(), Some(&b"next"[..]));
        assert_eq!(fs::read(&path).unwrap(), b"next");
        assert_eq!(fs::read_dir(&dir.0).unwrap().count(), 1);
    }

    #[test]
    fn parallel_writers_have_one_winner_and_leave_no_temporary_files() {
        let dir = Directory::new();
        let path = dir.0.join("farm");
        fs::write(&path, b"base").unwrap();
        let mut a = Storage::open(&path, false).unwrap();
        let mut b = Storage::open(&path, false).unwrap();
        let result = std::thread::scope(|s| {
            let first = s.spawn(|| a.save(b"one"));
            let second = b.save(b"two");
            (first.join().unwrap().is_ok(), second.is_ok())
        });
        assert_ne!(result.0, result.1);
        assert_eq!(
            fs::read(&path).unwrap(),
            if result.0 { b"one" } else { b"two" }
        );
        assert_eq!(fs::read_dir(&dir.0).unwrap().count(), 1);
    }

    #[test]
    fn reject_non_files_oversize_and_external_edits() {
        let dir = Directory::new();
        assert!(Storage::open(&dir.0, true).is_err());
        let path = dir.0.join("farm");
        fs::write(&path, b"before").unwrap();
        let mut book = Storage::open(&path, false).unwrap();
        fs::write(&path, b"edited").unwrap();
        assert!(book.save(b"replacement").is_err());
        assert_eq!(book.bytes(), Some(&b"before"[..]));
        assert_eq!(fs::read(&path).unwrap(), b"edited");
        #[cfg(unix)]
        {
            let link = dir.0.join("link");
            std::os::unix::fs::symlink(&path, &link).unwrap();
            assert!(Storage::open(&link, true).is_err());
        }
        File::create(&path)
            .unwrap()
            .set_len(MAX_BYTES as u64 + 1)
            .unwrap();
        assert!(Storage::open(&path, true).is_err());
    }
}
