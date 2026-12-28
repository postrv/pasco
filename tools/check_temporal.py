"""Compare all six-tick histories from the Lean canary and the Rust monitor."""

from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parents[1]
TICKS = 6
INPUTS = tuple(f"{controller}/{signal}" for controller in ("fast", "slow")
               for signal in ("healthy", "failed", "missing"))
COUNT = len(INPUTS) ** TICKS


def history(index):
    digits = []
    for _ in range(TICKS):
        index, digit = divmod(index, len(INPUTS))
        digits.append(INPUTS[digit])
    return ", ".join(reversed(digits))


def traces(name, command):
    data = subprocess.check_output(command, cwd=ROOT, timeout=180, stdin=subprocess.DEVNULL)
    lines = data.count(b"\n")
    if lines != COUNT or not data.endswith(b"\n"):
        raise ValueError(f"{name} expected {COUNT} complete traces, got {lines} line breaks")
    rows = data[:-1].split(b"\n")
    for index, row in enumerate(rows):
        if len(row) != TICKS or not re.fullmatch(rb"H*[ARP]-*", row):
            raise ValueError(f"{name} malformed trace {row!r} for {history(index)}")
    return rows


def main():
    expected = traces("Lean", ["sh", "proofs/check_temporal.sh"])
    actual = traces("Rust", ["cargo", "run", "--release", "--locked", "--offline", "--quiet",
                             "--example", "temporal_traces"])
    for index, (oracle, proposal) in enumerate(zip(expected, actual)):
        if proposal != oracle:
            raise ValueError(f"Trace {index} ({history(index)}) "
                             f"Lean {oracle.decode()}, Rust {proposal.decode()}")
    print(f"Lean and Rust agree on {COUNT:,} six-tick observation and controller histories.")


if __name__ == "__main__":
    main()
