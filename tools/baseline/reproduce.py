"""Run with Python 3 from any directory. Pass the original 7002daf checkout as an argument."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
if len(sys.argv) != 2:
    raise SystemExit("usage: reproduce.py PATH_TO_7002DAF")
root = Path(sys.argv[1]).resolve()

def run(*args, cwd=root):
    subprocess.run(args, check=True, cwd=cwd)

run("git", "rev-parse", "HEAD")
run("cargo", "build", "--locked", "--offline", "--release", "--bin", "pasco")
pasco = root / "target/release/pasco"
law = root / "examples/latency.law.pasco"
with tempfile.TemporaryDirectory(prefix="pasco-roadmap-") as path:
    tmp = Path(path)
    evidence = []
    for impl in [here / "reference.impl.pasco", root / "examples/latency.impl.pasco"]:
        pdc = tmp / (impl.name + ".pdc")
        run(pasco, "diff", "--law", law, "--impl", impl, "--json")
        run(pasco, "certify", "--law", law, "--impl", impl, "--out", pdc)
        evidence.append(pdc)
    a, b = (p.read_bytes() for p in evidence)
    if len(a) != 50 or a != b:
        raise ValueError("Expected identical 50-byte PDC1 evidence at 7002daf")
    print("Identical 50-byte PDC1 evidence", flush=True)
    run("sh", "proofs/check.sh", *evidence)
    run("elan", "run", "leanprover/lean4:v4.10.0", "lean", "-DwarningAsError=true",
        here.parents[1] / "proofs/Canary.lean", cwd=tmp)
    run(sys.executable, "-I", here / "scale.py", pasco, cwd=tmp)
    if json.loads((tmp / "scale.json").read_text()) != json.loads((here / "scale.json").read_text()):
        raise ValueError("Observed outcomes differ from 7002daf. Inspect verifier changes.")
    print("Matched all scale fixtures.")
