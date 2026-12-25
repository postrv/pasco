"""Delegate a bounded graph choice to an explicitly configured JSON model command."""

import argparse
import json
import os
import signal
import subprocess
import sys
import threading
import time

MAX_REPLY = 8192
MAX_REQUEST = 34 + MAX_REPLY
MAX_MENU = 512 * 1024


def _terminate_tree(proc):
    if hasattr(os, "killpg"):
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except (ProcessLookupError, PermissionError, OSError):
            pass
    try:
        proc.kill()
    except OSError:
        pass


def invoke(argv, payload, limit, timeout):
    # The commands are trusted local programs. Bound stdout directly in RAM
    # without writing temporary files, inherit no environment, and never pass
    # child stdout straight to the host.
    deadline = time.monotonic() + timeout
    proc = subprocess.Popen(
        argv,
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.DEVNULL,
        env={},
        start_new_session=hasattr(os, "killpg"),
    )
    chunks = []
    exceeded = False
    read_error = None

    def write_input():
        try:
            proc.stdin.write(payload)
        except OSError:
            pass
        finally:
            try:
                proc.stdin.close()
            except OSError:
                pass

    def read_output():
        nonlocal exceeded, read_error
        total = 0
        try:
            while True:
                want = min(8192, limit + 1 - total)
                chunk = proc.stdout.read(want)
                if not chunk:
                    break
                chunks.append(chunk)
                total += len(chunk)
                if total > limit:
                    exceeded = True
                    break
        except OSError as error:
            read_error = error
        finally:
            try:
                proc.stdout.close()
            except OSError:
                pass

    writer = threading.Thread(target=write_input, daemon=True)
    reader = threading.Thread(target=read_output, daemon=True)
    try:
        writer.start()
        reader.start()
        reader.join(max(0.0, deadline - time.monotonic()))
        if reader.is_alive():
            _terminate_tree(proc)
            proc.wait()
            reader.join(0.2)
            raise subprocess.TimeoutExpired(argv, timeout)
        if exceeded:
            _terminate_tree(proc)
            proc.wait()
            reader.join(0.2)
            raise ValueError("command output exceeds limit")
        if read_error is not None:
            raise read_error
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            _terminate_tree(proc)
            proc.wait()
            raise subprocess.TimeoutExpired(argv, timeout)
        returncode = proc.wait(timeout=remaining)
        if returncode != 0:
            raise subprocess.CalledProcessError(returncode, argv)
    finally:
        if proc.poll() is None:
            _terminate_tree(proc)
            try:
                proc.wait(timeout=1)
            except subprocess.TimeoutExpired:
                pass
        reader.join(0.2)
        writer.join(0.2)
        for pipe in (proc.stdin, proc.stdout):
            if pipe is not None:
                try:
                    pipe.close()
                except OSError:
                    pass
    raw = b"".join(chunks)
    if len(raw) > limit:
        raise ValueError("command output exceeds limit")
    return json.loads(raw)


def read_exact(stream, size):
    chunks = []
    remaining = size
    while remaining > 0:
        chunk = stream.read(remaining)
        if not chunk:
            break
        chunks.append(chunk)
        remaining -= len(chunk)
    return b"".join(chunks)


def choose(request, helper, model, timeout):
    # Only the local helper constructs proofs. Retain their bytes here, so
    # even an arbitrary model response cannot introduce a new action.
    public = invoke([helper, "--menu"], request, MAX_MENU, 1)
    if not isinstance(public, dict) or "choices" not in public:
        raise ValueError("helper returned an invalid menu")
    choices = public.pop("choices")
    if not isinstance(choices, list):
        raise ValueError("helper returned an invalid choices list")
    if not choices:
        return b""
    frames = {}
    for choice in choices:
        if not isinstance(choice, dict):
            raise ValueError("helper returned a non-object choice")
        cid = choice["id"]
        if type(cid) is not int or cid <= 0 or cid in frames:
            raise ValueError("helper returned an invalid choice id")
        raw_frame = choice.pop("frame")
        if not isinstance(raw_frame, str):
            raise ValueError("helper returned a non-hex frame")
        frames[cid] = raw_frame
    prompt = {
        "task": (
            "Choose a rewrite of the public graph. Work and depth are minimized. "
            "Respect the objective and prefer lower verification cost on ties. "
            'Return only {"choice": INTEGER} using an offered id or 0 to stop.'
        ),
        "graph": public,
        "choices": choices,
    }
    answer = invoke(model, json.dumps(prompt).encode() + b"\n", 1024, timeout)
    if not isinstance(answer, dict) or list(answer) != ["choice"]:
        raise ValueError("expected one choice")
    choice = answer["choice"]
    if type(choice) is not int:
        raise ValueError("expected an integer")
    if choice == 0:
        return b""
    frame = bytes.fromhex(frames[choice])
    cap = min(MAX_REPLY, int.from_bytes(request[30:34], "little"))
    # The first 46 PGR1 bytes are the magic, width, revision and head digest.
    if not 52 <= len(frame) <= cap or frame[:46] != request[34:80]:
        raise ValueError("helper returned an unrelated frame")
    return frame


def serve(source, sink, helper, model, timeout):
    while prefix := read_exact(source, 4):
        length = int.from_bytes(prefix, "little")
        if len(prefix) != 4 or not 86 <= length <= MAX_REQUEST:
            raise ValueError("invalid request length")
        request = read_exact(source, length)
        if (
            len(request) != length
            or not request.startswith(b"PGQ1")
            or request[34:38] != b"PGR1"
        ):
            raise ValueError("invalid request")
        frame = choose(request, helper, model, timeout)
        sink.write(len(frame).to_bytes(4, "little") + frame)
        sink.flush()
        if not frame:
            return


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--helper", required=True, help="path to the native search_proposer")
    parser.add_argument("--model-timeout", type=float, default=3, help="seconds per model call")
    parser.add_argument("command", nargs=argparse.REMAINDER, help="-- PROGRAM [ARG ...]")
    args = parser.parse_args()
    if args.command[:1] != ["--"] or len(args.command) < 2:
        parser.error("supply -- PROGRAM [ARG ...] for the model command")
    if not 0 < args.model_timeout <= 3600:
        parser.error("use a positive model timeout of at most 3600 seconds")
    serve(sys.stdin.buffer, sys.stdout.buffer, args.helper, args.command[1:], args.model_timeout)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, TypeError, RecursionError, subprocess.SubprocessError):
        sys.exit("Could not complete the proposer exchange.")
