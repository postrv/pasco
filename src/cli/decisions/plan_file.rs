//! Open one bounded snapshot for both pin verification and execution.
use pasco::decision::plan::MAX_PLAN_BYTES;
use std::fs::{self, File, Metadata};
use std::io::{self, Read};
use std::path::Path;

// A FIFO substituted after preflight must not stall open() before we can
// inspect the handle. std exposes custom_flags but not the fcntl.h constants.
// Use the target ABI's O_NONBLOCK and O_NOFOLLOW, never the build host's.
// Values follow rust-lang/libc src/unix and the Linux UAPI fcntl.h headers.
#[cfg(unix)]
fn open_flags() -> i32 {
    use std::env::consts::{ARCH, OS};
    let (nonblock, nofollow) = match OS {
        _ if cfg!(target_vendor = "apple") => (0x4, 0x100),
        "freebsd" | "dragonfly" | "openbsd" | "netbsd" => (0x4, 0x100),
        "linux" | "android" => match ARCH {
            "arm" | "aarch64" | "powerpc" | "powerpc64" | "m68k" => (0x800, 0x8000),
            "mips" | "mips64" | "mips32r6" | "mips64r6" => (0x80, 0x20000),
            "sparc" | "sparc64" => (0x4000, 0x20000),
            _ => (0x800, 0x20000),
        },
        "illumos" | "solaris" => (0x80, 0x20000),
        "aix" => (0x4, 0x1000000),
        "haiku" => (0x80, 0x80000),
        "hurd" => (0x8, 0x100000),
        "nto" => (0x80, 0x1000),
        // Other Unix targets retain identity checks. Use a stable, trusted
        // directory there, since open itself may wait for a FIFO writer.
        _ => return 0,
    };
    nonblock | nofollow
}

fn open_checked(path: &Path, before: &Metadata, limit: usize, kind: &str) -> io::Result<File> {
    if !before.is_file() || before.len() > limit as u64 {
        return Err(io::Error::other(format!(
            "expected a regular {kind} file of at most {} KiB",
            limit / 1024
        )));
    }
    let mut options = File::options();
    options.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.custom_flags(open_flags());
    }
    let file = options.open(path)?;
    check_handle(path, before, &file)?;
    Ok(file)
}

fn check_handle(path: &Path, before: &Metadata, file: &File) -> io::Result<()> {
    let opened = file.metadata()?;
    let after = fs::symlink_metadata(path)?;
    for named in [before, &after] {
        if !opened.is_file() || !named.is_file() || named.len() != opened.len() {
            return Err(io::Error::other("file changed during open"));
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            if (named.dev(), named.ino()) != (opened.dev(), opened.ino()) {
                return Err(io::Error::other("file identity changed during open"));
            }
        }
    }
    Ok(())
}

pub(super) fn read(path: &Path) -> io::Result<Vec<u8>> {
    snapshot(path, MAX_PLAN_BYTES, "plan")
}

pub(super) fn text(path: &str) -> Result<String, String> {
    let bytes = snapshot(Path::new(path), pasco::frontend::MAX_SOURCE, "source")
        .map_err(|e| format!("{path}: {e}"))?;
    String::from_utf8(bytes).map_err(|_| format!("{path}: expected UTF-8"))
}

fn snapshot(path: &Path, limit: usize, kind: &str) -> io::Result<Vec<u8>> {
    let before = fs::symlink_metadata(path)?;
    let file = open_checked(path, &before, limit, kind)?;
    // A writer can still modify the opened inode. Bound reads independently
    // of metadata, then check any expected digest over these exact bytes.
    let mut bytes = Vec::new();
    file.take(limit as u64 + 1).read_to_end(&mut bytes)?;
    if bytes.len() > limit {
        return Err(io::Error::other("file exceeds limit"));
    }
    Ok(bytes)
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    use std::os::unix::fs::symlink;
    use std::process::Command;
    use std::sync::mpsc;
    use std::time::Duration;

    #[test]
    fn reject_replacements_before_and_after_open() {
        let dir = std::env::temp_dir().join(format!("pasco-plan-open-{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let path = dir.join("plan");
        let original = dir.join("original");
        fs::write(&path, b"same bytes").unwrap();
        let before = fs::symlink_metadata(&path).unwrap();
        let file = open_checked(&path, &before, MAX_PLAN_BYTES, "plan").unwrap();
        fs::rename(&path, &original).unwrap();
        fs::write(&path, b"same bytes").unwrap();
        // The first call opens the replacement. The second still holds
        // the original file but the path has changed since opening it.
        assert!(open_checked(&path, &before, MAX_PLAN_BYTES, "plan").is_err());
        assert!(check_handle(&path, &before, &file).is_err());
        fs::remove_file(&path).unwrap();
        symlink(&original, &path).unwrap();
        assert!(open_checked(&path, &before, MAX_PLAN_BYTES, "plan").is_err());
        fs::remove_file(&path).unwrap();
        if open_flags() != 0 {
            assert!(
                Command::new("mkfifo")
                    .arg(&path)
                    .status()
                    .unwrap()
                    .success()
            );
            // No writer. A blocking open would otherwise hang this test.
            let (tx, rx) = mpsc::channel();
            let worker = std::thread::spawn(move || {
                tx.send(open_checked(&path, &before, MAX_PLAN_BYTES, "plan"))
                    .unwrap()
            });
            assert!(rx.recv_timeout(Duration::from_secs(5)).unwrap().is_err());
            worker.join().unwrap();
            fs::remove_file(dir.join("plan")).unwrap();
        }
        fs::remove_file(original).unwrap();
        fs::remove_dir(dir).unwrap();
    }
}
