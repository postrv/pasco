"""Reproduce the 7002daf fixtures or export current regression proofs for CI."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile


def fixture(n, workload):
    # Rising thresholds and decreasing required counts are independent.
    # With fixed rank, the last condition implies all preceding conditions.
    # Preserve the 7002daf inputs, including the original fuel ceiling.
    first = 80 if n <= 17 else 100 - n
    query = [(first + i if workload == "independent" else 94, 100 + 10*i)
             for i in range(n)]
    body = " && ".join(f"OrderStatistic(batch, {rank}) >= {t}ms" for rank, t in query)
    law = f"""service Review {{
  input batch: Batch<Milliseconds:u32,100>
  law flag = {body}
  grant {{ fuel <= {max(60000, 3232 * n)} cost oblivious domain out {{ observe flag; quota 1 }} }}
  emit out <- flag
  evolve {{ preserves exact_output improves work verify <= 256000 }}
}}"""
    tests = [f"CountAtLeast(batch, {t}ms) >= {100-rank}" for rank, t in query]
    return law, "implement flag = " + " && ".join(tests)


def review(binary, root, law, impl, expected, certificate=None):
    lf = root / "gate.law.pasco"
    pf = root / "gate.impl.pasco"
    lf.write_text(law)
    pf.write_text(impl)
    args = ["--law", lf, "--impl", pf]
    result = subprocess.run([binary, "diff", *args, "--json"], capture_output=True, text=True)
    row = json.loads(result.stdout)
    if row["code"] not in expected or row["code"] != result.returncode or row["verify_used"] > 256000:
        raise ValueError(row)
    if certificate and row["code"] == 0:
        subprocess.run([binary, "certify", *args, "--out", certificate], check=True)
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pasco", type=Path)
    parser.add_argument("--check", type=Path, metavar="NEW_DIRECTORY",
                        help="check today's acceptance criteria and export proofs")
    args = parser.parse_args()
    output = args.check
    if output:
        output.mkdir()
    data = []
    with tempfile.TemporaryDirectory() as work:
        root = Path(work)
        counts = [3, 5, 8, 10, 11, 12, 13, 14, 15, 16, 17]
        if output:
            counts.extend([32, 64])
        for n in counts:
            for workload in ["independent", "nested"]:
                law, impl = fixture(n, workload)
                expected = {0} if output else {0, 4}
                cert = output / f"{workload}-{n}.pdc" if output else None
                row = review(args.pasco, root, law, impl, expected, cert)
                if output and n > 16:
                    if row["verify_used"] != 42 * n + 13 or not cert.read_bytes().startswith(b"PDC3"):
                        raise ValueError(f"unexpected PDC3 schedule for {n} {workload} clauses")
                    # Even a late change must block admission without starting a search.
                    last = 100 + 10 * (n - 1)
                    changed = impl.replace(f"{last}ms", f"{last + 1}ms")
                    denied = review(args.pasco, root, law, changed, {4})
                    if denied["witness"] is not None or denied["second_witness"] is not None:
                        raise ValueError("unproved comparison returned a witness")
                print(n, workload, row["status"], row["verify_used"])
                data.append([n, workload, row["status"], row["verify_used"]])
        if output:
            # Different normalized formulas force the implication search.
            law, _ = fixture(16, "nested")
            review(args.pasco, root, law, "implement flag = CountAtLeast(batch, 250ms) >= 6",
                   {0}, output / "implication.pdc")
            # Equality is insufficient. One constituent of the release flag
            # can distinguish two windows where the combined gate is false.
            for shape in ["independent", "nested"]:
                law, _ = fixture(15, shape)
                rank = 80 if shape == "independent" else 94
                atom = f"OrderStatistic(batch, {rank}) >= 100ms"
                leak = law.replace("  grant", f"  law hidden = {atom}\n  grant")
                leak = leak.replace("emit out <- flag", "emit out <- hidden")
                row = review(args.pasco, root, leak, "implement hidden = hidden", {3})
                if not row["witness"] or not row["second_witness"]:
                    raise ValueError("expected two windows proving excess disclosure")
        else:
            Path("scale.json").write_text(json.dumps(data, indent=2))


if __name__ == "__main__":
    main()
