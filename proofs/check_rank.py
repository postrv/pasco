"""Compare the Lean model to Pasco's Rust decisions and Rust and Wasm graph outputs.

From the repository root, build with cargo build --locked --release --bin pasco
then run python3 -I proofs/check_rank.py. Requires Node and Lean 4.10 via elan.
All cases are synthetic. No private input or publication capability is used.
"""

import json
import random
import re
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
PASCO = HERE.parent / "target/release/pasco"

# Both raw observations are available only to the test host.
SERVICE = """service LatencyProbe<100> {
    grant {
        fuel <= 1716
        cost oblivious
        domain owner { observe Sorted; quota 0 }
    }
    graph {
        emit owner <- OrderStatistic(batch, 94), CountAtLeast(batch, 201)
    }
    evolve {
        preserves exact_output
        improves pareto(work, depth)
        verify <= 2000
    }
}
"""

# Append a driver to a temporary copy of the actual model.
DRIVER = r"""
open RankThreshold
def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let xs := (line.trim.splitOn " ").map (fun x => x.toNat!)
    IO.println s!"oracle {(sortAsc xs).get! 94} {hits 201 xs}"
"""

WASM = """
const fs = require("node:fs");
const cases = JSON.parse(fs.readFileSync(0, "utf8"));
for (const file of process.argv.slice(1)) {
    const mod = new WebAssembly.Module(fs.readFileSync(file));
    const kernel = new WebAssembly.Instance(mod).exports;
    const {memory, input, output, width, slots, run, clear} = kernel;
    if (width.value !== 100 || slots.value !== 2) throw Error("unexpected ABI");
    const bytes = Buffer.from(memory.buffer);
    for (const [index, [xs, rank, count]] of cases.entries()) {
        xs.forEach((x, i) => bytes.writeUInt16LE(x, input.value + 2*i));
        const offset = run();
        if (offset !== output.value || bytes.readUInt16LE(offset) !== rank ||
            bytes.readUInt16LE(offset + 4) !== count)
            throw Error(file + " disagrees on case " + index);
        clear();
    }
}
"""


def windows():
    for m in range(101):
        values = [201] * m + [200] * (100 - m)
        yield values
        yield values[::-1]
    rng = random.Random(94)
    for m in range(100):
        values = [rng.randint(0, 200) for _ in range(100 - m)]
        values.extend(rng.randint(201, 65535) for _ in range(m))
        rng.shuffle(values)
        yield values
    for _ in range(100):
        yield rng.choices([0, 1, 199, 200, 201, 202, 255, 256, 65535], k=100)
    yield [0] * 100
    yield [65535] * 100


def check(folder):
    source = folder / "probe.pasco"
    source.write_text(SERVICE)
    model = folder / "Probe.lean"
    model.write_text((HERE / "RankThreshold.lean").read_text() + DRIVER)
    samples = list(windows())
    rows = [" ".join(map(str, xs)) + "\n" for xs in samples]
    output = subprocess.check_output(
        ["elan", "run", "leanprover/lean4:v4.10.0", "lean",
         "-DwarningAsError=true", "--run", model],
        text=True, input="".join(rows), timeout=60,
    )
    oracle = re.findall(r"^oracle (\d+) (\d+)$", output, re.MULTILINE)
    if len(oracle) != len(samples):
        raise ValueError("incomplete Lean output")
    law = HERE.parent / "examples/latency.law.pasco"
    plan = HERE.parent / "examples/latency.impl.pasco"
    cases = []
    for i, (xs, line, expected) in enumerate(zip(samples, rows, oracle)):
        rank, count = map(int, expected)
        if (rank > 200) != (count >= 6):
            raise ValueError(f"reference decisions differ on case {i}")
        raw = subprocess.check_output(
            [PASCO, "run", source, "--batch", "-"], input=line, text=True, timeout=10,
        )
        if re.findall(r"owner .*? = (\d+)", raw) != list(expected):
            raise ValueError(f"Rust disagrees on case {i}: {raw}")
        for flags in ([], ["--impl", plan]):
            preview = subprocess.check_output(
                [PASCO, "run", law, *flags, "--batch", "-"],
                input=line, text=True, timeout=10,
            )
            bits = re.findall(r"release +breach = (true|false)$", preview, re.MULTILINE)
            if bits != [str(rank > 200).lower()]:
                raise ValueError(f"decision disagrees on case {i} ({flags}): {preview}")
        cases.append([xs, rank, count])

    simd, scalar = folder / "simd.wasm", folder / "scalar.wasm"
    subprocess.run([PASCO, "emit", source, "--wasm", simd], check=True, timeout=10)
    subprocess.run([PASCO, "emit", source, "--wasm", scalar, "--scalar"],
                   check=True, timeout=10)
    subprocess.run(["node", "-e", WASM, simd, scalar], text=True,
                   input=json.dumps(cases), check=True, timeout=30)
    print(f"Lean, Rust, Wasm SIMD and scalar Wasm agree on {len(cases)} windows.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory))
