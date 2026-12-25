"""Delegate a bounded graph choice to an explicitly configured JSON model command."""

import argparse
import json
import subprocess
import sys
import tempfile

MAX_REPLY = 8192
MAX_REQUEST = 34 + MAX_REPLY
MAX_MENU = 512 * 1024


def invoke(argv, payload, limit, timeout):
    # The commands are trusted local programs. Keep verbose output out of RAM,
    # inherit no environment, and never pass their stdout straight to the host.
    with tempfile.TemporaryFile() as output:
        subprocess.run(
            argv, input=payload, stdout=output, stderr=subprocess.DEVNULL,
            env={}, check=True, timeout=timeout,
        )
        output.seek(0)
        raw = output.read(limit + 1)
    if len(raw) > limit:
        raise ValueError("command output exceeds limit")
    return json.loads(raw)


def choose(request, helper, model, timeout):
    # Only the local helper constructs proofs. Retain their bytes here, so
    # even an arbitrary model response cannot introduce a new action.
    public = invoke([helper, "--menu"], request, MAX_MENU, 1)
    choices = public.pop("choices")
    if not choices:
        return b""
    frames = {choice["id"]: choice.pop("frame") for choice in choices}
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
    while prefix := source.read(4):
        length = int.from_bytes(prefix, "little")
        if len(prefix) != 4 or not 86 <= length <= MAX_REQUEST:
            raise ValueError("invalid request length")
        request = source.read(length)
        if len(request) != length or not request.startswith(b"PGQ1"):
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
