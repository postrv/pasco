//! One outstanding exchange per proposer. A single worker owns both pipes,
//! so the host can enforce a deadline even while a write is blocked.

use std::io::{ErrorKind, Read, Write};
use std::path::Path;
use std::process::{Child, Command, Stdio};
use std::sync::mpsc::{Receiver, RecvTimeoutError, SyncSender, sync_channel};
use std::thread;
use std::time::{Duration, Instant};

pub(super) const TIMEOUT: &str = "Proposer timed out.";
const CLOSED: &str = "Proposer transport closed.";
type Reply = Result<Option<Vec<u8>>, &'static str>;

enum Request {
    Exchange(Vec<u8>),
    Finish,
}

pub(super) struct Transport {
    child: Child,
    requests: Option<SyncSender<Request>>,
    replies: Receiver<Reply>,
    timeout: Duration,
}

impl Transport {
    /// Use the runner sealed into the binary and a host-controlled
    /// interpreter. The guest path is always data, never a command.
    pub(super) fn sandbox(
        module: &Path,
        timeout: Duration,
        max_reply: usize,
        strategy: bool,
    ) -> Result<Self, String> {
        let python = Path::new(env!("CARGO_MANIFEST_DIR")).join("target/sandbox-env/bin/python3");
        if !python.is_file() {
            return Err("Missing Wasmtime environment. See docs/sandbox.md for setup.".into());
        }
        let mut cmd = Command::new(python);
        cmd.env_clear()
            .args(["-I", "-B", "-c", include_str!("../../tools/sandbox.py")]);
        if strategy {
            cmd.arg("--strategy");
        }
        Self::spawn(cmd.arg(module), timeout, max_reply)
    }

    pub(super) fn spawn(
        command: &mut Command,
        timeout: Duration,
        max_reply: usize,
    ) -> Result<Self, String> {
        let (requests, incoming) = sync_channel(1);
        let (outgoing, replies) = sync_channel(1);
        let child = command
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .map_err(|error| format!("Cannot start proposer: {error}"))?;
        // Install the cleanup guard before taking the pipes or starting the worker.
        let mut transport = Self {
            child,
            requests: Some(requests),
            replies,
            timeout,
        };
        let mut input = transport.child.stdin.take().ok_or(CLOSED)?;
        let mut output = transport.child.stdout.take().ok_or(CLOSED)?;
        thread::Builder::new()
            .name("proposer-io".into())
            .spawn(move || {
                while let Ok(request) = incoming.recv() {
                    match request {
                        Request::Exchange(bytes) => {
                            let reply = exchange_frame(&mut input, &mut output, &bytes, max_reply);
                            let failed = reply.is_err();
                            if outgoing.send(reply).is_err() || failed {
                                break;
                            }
                        }
                        Request::Finish => {
                            drop(input);
                            let _ = outgoing.send(expect_eof(&mut output));
                            break;
                        }
                    }
                }
            })
            .map_err(|_| "Cannot start proposer I/O.")?;
        Ok(transport)
    }

    fn request(&self, request: Request, start: Instant) -> Result<Option<Vec<u8>>, String> {
        self.requests
            .as_ref()
            .ok_or(CLOSED)?
            .try_send(request)
            .map_err(|_| CLOSED)?;
        self.replies
            .recv_timeout(self.timeout.saturating_sub(start.elapsed()))
            .map_err(|error| match error {
                RecvTimeoutError::Timeout => TIMEOUT,
                RecvTimeoutError::Disconnected => CLOSED,
            })?
            .map_err(String::from)
    }

    pub(super) fn cap_timeout(&mut self, remaining: Duration) {
        self.timeout = self.timeout.min(remaining);
    }

    pub(super) fn exchange(&mut self, request: Vec<u8>) -> Result<Option<Vec<u8>>, String> {
        let result = self.request(Request::Exchange(request), Instant::now());
        if result.is_err() {
            self.abort();
        }
        result
    }

    pub(super) fn finish(mut self) -> Result<(), String> {
        let start = Instant::now();
        self.request(Request::Finish, start)?;
        // Closing stdout does not imply a successful process exit. Both must
        // happen within the same deadline, including the final EOF check.
        loop {
            if let Some(status) = self
                .child
                .try_wait()
                .map_err(|_| "Cannot wait for proposer.")?
            {
                self.requests.take();
                return if status.success() {
                    Ok(())
                } else {
                    Err("Proposer exited unsuccessfully.".into())
                };
            }
            let remaining = self.timeout.saturating_sub(start.elapsed());
            if remaining.is_zero() {
                return Err(TIMEOUT.into());
            }
            thread::sleep(remaining.min(Duration::from_millis(2)));
        }
    }

    fn abort(&mut self) {
        if self.requests.take().is_some() {
            // Reap only the direct child. Never join a pipe worker here:
            // a descendant could keep either end open after this child exits.
            let _ = self.child.kill();
            let _ = self.child.wait();
        }
    }
}

impl Drop for Transport {
    fn drop(&mut self) {
        self.abort();
    }
}

fn exchange_frame(
    input: &mut impl Write,
    output: &mut impl Read,
    request: &[u8],
    max_reply: usize,
) -> Reply {
    let size = u32::try_from(request.len()).map_err(|_| "Proposer request too large.")?;
    input
        .write_all(&size.to_le_bytes())
        .and_then(|()| input.write_all(request))
        .and_then(|()| input.flush())
        .map_err(|_| "Cannot write proposer request.")?;
    let mut prefix = [0; 4];
    output
        .read_exact(&mut prefix)
        .map_err(|_| "Truncated proposer reply header.")?;
    let len =
        usize::try_from(u32::from_le_bytes(prefix)).map_err(|_| "Proposer reply too large.")?;
    if len == 0 {
        return Ok(None);
    }
    if len > max_reply {
        return Err("Proposer reply too large.");
    }
    let mut body = Vec::new();
    body.try_reserve_exact(len)
        .map_err(|_| "Cannot allocate proposer reply.")?;
    body.resize(len, 0);
    output
        .read_exact(&mut body)
        .map_err(|_| "Truncated proposer reply body.")?;
    Ok(Some(body))
}

fn expect_eof(output: &mut impl Read) -> Reply {
    match output.read_exact(&mut [0]) {
        Err(error) if error.kind() == ErrorKind::UnexpectedEof => Ok(None),
        Err(_) => Err("Cannot read proposer output."),
        Ok(()) => Err("Unexpected extra output from proposer."),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn each_exchange_consumes_one_little_endian_frame() {
        let mut input = Vec::new();
        let mut output = &b"\x03\0\0\0abc\0\0\0\0"[..];
        assert_eq!(
            exchange_frame(&mut input, &mut output, b"PGQ1", 3),
            Ok(Some(b"abc".to_vec()))
        );
        assert_eq!(input, b"\x04\0\0\0PGQ1");
        assert_eq!(
            exchange_frame(&mut input, &mut output, b"next", 3),
            Ok(None)
        );
        assert_eq!(expect_eof(&mut output), Ok(None));
    }

    #[test]
    fn reject_oversized_prefix_before_reading_the_body_and_fail_on_truncation() {
        let mut oversized = &b"\xff\xff\xff\xffunused"[..];
        assert!(exchange_frame(&mut Vec::new(), &mut oversized, b"request", 3).is_err());
        assert_eq!(oversized, b"unused");
        assert!(expect_eof(&mut oversized).is_err());
        for mut reply in [&b""[..], b"\x01\0\0", b"\x03\0\0\0ab"] {
            assert!(exchange_frame(&mut Vec::new(), &mut reply, b"request", 3).is_err());
        }
    }

    #[cfg(unix)]
    #[test]
    fn an_unread_request_times_out_and_reaps_the_child_before_returning() {
        let mut child = Command::new("/bin/sleep");
        child.arg("2");
        let mut transport = Transport::spawn(&mut child, Duration::from_millis(100), 8).unwrap();
        // Large enough to block on a full pipe before reaching the reply read.
        assert_eq!(transport.exchange(vec![0; 1 << 20]), Err(TIMEOUT.into()));
        assert!(transport.child.try_wait().unwrap().is_some());
        assert_eq!(transport.finish(), Err(CLOSED.into()));
    }
}
