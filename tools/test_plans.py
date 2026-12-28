"""Compare PDP1 admission in Rust and Lean using one batched Lean run.

Run python3 -I tools/test_plans.py after cargo build --locked --bin pasco.
All files are synthetic. Each mutation gets a fresh, correct plan pin so
that a digest mismatch cannot conceal an omission in the Rust checker.
"""

from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
from struct import pack
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
PASCO = ROOT / "target/debug/pasco"
IMPL_MAGIC = b"Pasco decision implementation v1\0"

ROUTING = """service Routing {
  input batch: Batch<u16,3>
  law small = Min(batch) >= 7
  law large = Max(batch) >= 9
  grant {
    fuel <= 9 cost oblivious
    domain owner { observe small, large; quota 0 }
    domain release { observe small, large; quota 2 }
  }
  emit release <- small
  emit owner <- small
  emit release <- large
  evolve { preserves exact_output improves work verify <= 4000 }
}"""
ROUTING_IMPL = """implement small = CountAtLeast(batch,7) >= 3
implement large = CountAtLeast(batch,9) >= 1"""

EDGES = """service Edges {
  input batch: Batch<u64,3>
  law impossible = Max(batch) > 18446744073709551615 || Min(batch) < 0
  law tied = CountBelow(batch,18446744073709551615) == 1
  law another = CountAtLeast(batch,0) <= 18446744073709551615
                && OrderStatistic(batch,0) != 18446744073709551615
  grant { fuel <= 1000 cost oblivious domain release { observe impossible, tied, another; quota 3 } }
  emit release <- impossible, tied, another
  evolve { preserves exact_output improves work verify <= 4000 }
}"""
EDGES_IMPL = """implement impossible = false
implement tied = CountAtLeast(batch,18446744073709551615) == 2
implement another = Min(batch) < 18446744073709551615"""


def pasco(*args, success=True):
    result = subprocess.run([PASCO, *args], cwd=ROOT, text=True, capture_output=True, timeout=15)
    allowed = {0} if success else {1, 2, 3, 4}
    if result.returncode not in allowed:
        raise RuntimeError(f"Unexpected Pasco result: {result}")
    return result.stdout.splitlines()


def replace_once(data, before, after):
    if data.count(before) != 1:
        raise ValueError(f"Expected exactly one occurrence of {before!r}")
    return data.replace(before, after)


def example(name, kind):
    return (ROOT / f"examples/{name}.{kind}.pasco").read_text(encoding="utf-8")


def count(threshold, needed):
    return pack("<HBQBQ", 1, 8, threshold, 0, needed)


def atom(threshold, needed):
    return pack("<HBQH", 1, 5, threshold, needed)


@dataclass(frozen=True)
class Fixture:
    law: Path
    owner: bytes
    plan: bytes
    evidence: bytes

    @property
    def price(self):
        return 8 + len(self.owner)

    @property
    def code(self):
        return self.price + 16 + len(IMPL_MAGIC) + 4

    def with_code(self, physical):
        return self.plan[:self.code] + physical + self.evidence

    def with_evidence(self, evidence):
        return self.plan[:-len(self.evidence)] + evidence

    def check_pins(self, output):
        sections = {
            "contract_id": self.owner,
            "impl_id": self.plan[self.price + 16:-len(self.evidence)],
            "plan_digest": self.plan,
        }
        for name, data in sections.items():
            if f"{name} {sha256(data).hexdigest()}" not in output:
                raise ValueError(f"Expected {name} to identify the exact {self.law} bytes")


class Suite:
    def __init__(self, root):
        self.root = root
        self.checks = []

    def check(self, name, fixture, plan, status, owner=None):
        """Verify the exact same bytes, including the mutated plan's own pin."""
        artifact = self.root / f"{name}.pdp"
        approval = self.root / f"{name}.pdo"
        with artifact.open("xb") as f:
            f.write(plan)
        with approval.open("xb") as f:
            f.write(fixture.owner if owner is None else owner)
        output = pasco("verify-plan", "--law", fixture.law, "--plan", artifact,
                       "--expect-plan", sha256(plan).hexdigest(), success=status == 0)
        if status == 0:
            fixture.check_pins(output)
        self.checks.append(f"{status}\t{approval}\t{artifact}\n")

    def emit(self, name, law, implementation):
        base = self.root / f"source-{name}"
        source = base.with_suffix(".law.pasco")
        candidate = base.with_suffix(".impl.pasco")
        source.write_text(law, encoding="utf-8")
        candidate.write_text(implementation, encoding="utf-8")
        owner = base.with_suffix(".pdo")
        plan = base.with_suffix(".pdp")
        cert = base.with_suffix(".pdc")
        pasco("owner", source, "--out", owner)
        args = ["--law", source, "--impl", candidate]
        output = pasco("plan", *args, "--out", plan)
        pasco("certify", *args, "--out", cert)
        f = Fixture(source, owner.read_bytes(), plan.read_bytes(), cert.read_bytes())
        if (not f.plan.startswith(b"PDP1" + pack("<I", len(f.owner)) + f.owner)
                or not f.plan.startswith(IMPL_MAGIC, f.price + 16)
                or not f.plan.endswith(f.evidence)):
            raise ValueError(f"{name} does not contain the exported contract and certificate")
        f.check_pins(output)
        self.check(name, f, f.plan, 0)
        return f

    def replay(self):
        manifest = self.root / "plans.tsv"
        manifest.write_text("".join(self.checks), encoding="utf-8")
        subprocess.run(["sh", "proofs/test_plans.sh", manifest],
                       cwd=ROOT, check=True, timeout=300)
        print(f"Compared Rust and Lean on {len(self.checks)} plan cases.")


def latency_cases(suite):
    law = example("latency", "law")
    impl = "implement breach = CountAtLeast(batch, 201ms) >= 6"
    f = suite.emit("latency", law, impl)
    rank = suite.emit("reference", law, "implement breach = breach")
    if f.evidence != rank.evidence or f.owner != rank.owner or f.plan == rank.plan:
        raise ValueError("Expected distinct physical plans sharing normalized evidence")
    # The rank plan is admissible on its own, but the count plan's approval
    # must never authorize it. Lean checks admissibility, the host checks pins.
    pasco("verify-plan", "--law", f.law, "--plan", suite.root / "reference.pdp",
          "--expect-plan", sha256(f.plan).hexdigest(), success=False)
    later = suite.emit("later", law.replace("budget 3", "budget 4"), impl)
    suite.check("stale-owner", later, f.plan, "reject")

    if f.plan[f.code:-len(f.evidence)] != count(201, 6):
        raise ValueError("Unexpected physical latency plan")
    for name, work, depth in [("work", 99, 101), ("depth", 100, 100), ("overflow", 2**64-1, 101)]:
        bad = f.plan[:f.price] + pack("<QQ", work, depth) + f.plan[f.price + 16:]
        suite.check(name, f, bad, 2)
    cheap_rank = f.plan[:f.code] + rank.plan[rank.code:]
    suite.check("swapped-code-at-old-price", f, cheap_rank, 2)
    # Here the physical rank and its price both match. Only the separately
    # approved fuel limit prevents switching from a count to a rank.
    low = law.replace("OrderStatistic(batch, 94) >= 201ms", impl.split(" = ")[1].strip())
    cheap = suite.emit("count-only", low.replace("3232", "100"), impl)
    suite.check("over-fuel", cheap, cheap.plan[:cheap.price] + rank.plan[rank.price:], 2)

    # Change both physical code and evidence to challenge semantic replay,
    # then change each side separately to challenge correspondence.
    bad_code = f.with_code(count(201, 5))
    bad_proof = f.evidence[:-len(atom(201, 6))] + atom(201, 5)
    suite.check("wrong-cutoff", f, bad_code, 2)
    suite.check("wrong-evidence", f, f.with_evidence(bad_proof), 2)
    suite.check("consistent-but-false", f, bad_code[:-len(f.evidence)] + bad_proof, 2)
    suite.check("other-decision", f, f.with_evidence(f.evidence.replace(atom(201, 6), atom(201, 5))), 2)
    suite.check("other-width", f, f.with_evidence(f.evidence[:5] + pack("<H", 101) + f.evidence[7:]), 2)
    suite.check("other-type", f, f.with_evidence(f.evidence[:4] + bytes([16]) + f.evidence[5:]), 2)
    suite.check("wrong-schedule", f, f.with_evidence(b"PDC2" + f.evidence[4:]), 2)

    for name, code in [
        ("invalid-rank", pack("<HBHBQ", 1, 5, 100, 0, 201)),
        ("invalid-threshold", count(2**32, 6)),
        ("missing-operand", bytes([1, 0, 2])),
        ("extra-operand", bytes([2, 0, 0, 1])),
        ("bad-opcode", bytes([1, 0, 255])),
        ("bad-comparator", pack("<HBQBQ", 1, 8, 201, 4, 6)),
        ("instruction-cap", pack("<H", 129) + bytes(129)),
    ]:
        suite.check(name, f, f.with_code(code), 1)
    suite.check("truncated", f, f.plan[:f.code], 1)
    suite.check("trailing", f, f.plan + bytes(1), "reject")
    suite.check("evidence-cap", f, f.with_evidence(bytes(65537)), 1)
    suite.check("artifact-cap", f, bytes(524289), 1)
    owner = bytes(393217)
    oversized = b"PDP1" + pack("<I", len(owner)) + owner + f.plan[f.price:]
    suite.check("owner-cap", f, oversized, 1, owner)

    # Use a matching approval on both inputs so malformed owner records
    # reach the Lean decoder instead of failing the outer comparison.
    for name, old, new in [
        ("reserved", b"breach", b"theory"),
        ("quota", b"release\x01\x01", b"release\x00\x01"),
        ("identifier", b"Latency", b"0atency"),
    ]:
        owner = f.owner.replace(old, new)
        suite.check(name, f, replace_once(f.plan, f.owner, owner), 1, owner)

    # PDC1 uses exactly 62 units for the latency certificate. Lower the
    # grant in both owner inputs, preserving every other byte.
    exact = suite.emit("exact-budget", law.replace("2000", "62"), impl)
    owner = replace_once(exact.owner, pack("<Q", 62), pack("<Q", 61))
    source = suite.root / "exhausted.law.pasco"
    source.write_text(law.replace("2000", "61"), encoding="utf-8")
    tight = Fixture(source, owner, replace_once(exact.plan, exact.owner, owner), exact.evidence)
    suite.check("exhausted", tight, tight.plan, 4)

    # A 200 ms observation cannot reveal whether 201 ms was reached.
    # The new evidence and physical plan still agree on every decision.
    source = suite.root / "disclosure.law.pasco"
    view = "observe OrderStatistic(batch, 94) >= 200ms"
    source.write_text(law.replace("observe breach", view), encoding="utf-8")
    before = b"release\x01\x01" + pack("<HBHBQ", 1, 5, 94, 0, 201)
    owner = replace_once(f.owner, before, before[:-8] + pack("<Q", 200))
    cert = f.evidence.replace(atom(201, 6), atom(200, 6), 1)
    plan = replace_once(f.with_evidence(cert), f.owner, owner)
    leak = Fixture(source, owner, plan, cert)
    suite.check("disclosure", leak, plan, 2)


def owner_cases(suite):
    """Even a matching owner prefix must pass the independent owner checks."""
    def rebind(label, f, source, before, after, status):
        owner = replace_once(f.owner, before, after)
        path = suite.root / f"{label}.law.pasco"
        path.write_text(source, encoding="utf-8")
        plan = b"PDP1" + pack("<I", len(owner)) + owner + f.plan[f.price:]
        changed = Fixture(path, owner, plan, f.evidence)
        suite.check(label, changed, changed.plan, status)

    # The candidate alone costs 110 units, the owner's own check needs 128.
    law = """service Ref { input batch: Batch<u16,2>
      law flag = Min(batch) >= 1 && Max(batch) >= 1
      grant { fuel <= 4 cost oblivious domain release { observe flag; quota 1 } }
      emit release <- flag evolve { preserves exact_output improves work verify <= 128 }
    }"""
    f = suite.emit("anchor-limit", law, "implement flag = Min(batch) >= 1")
    rebind("anchor-short", f, law.replace("128", "110"), pack("<Q", 128), pack("<Q", 110), 4)

    # Two unused theories spend 62 units each. Neither is referenced by the
    # constant output, so changes cannot be caught by the output check alone.
    law = """service Derived { input batch: Batch<u16,2>
      theory A { law = OrderStatistic(batch,0) >= 7 implement = CountAtLeast(batch, 7) >= 2 }
      theory B { law = Min(batch) >= 8 implement = CountAtLeast(batch, 8) >= 2 }
      law flag = true
      grant { fuel <= 100 cost oblivious domain release { observe flag; quota 1 } }
      emit release <- flag evolve { preserves exact_output improves pareto(work, depth) verify <= 124 }
    }"""
    f = suite.emit("theories-exact", law, "implement flag = true")
    rebind("theories-short", f, law.replace("124", "123"), pack("<Q", 124), pack("<Q", 123), 4)
    law = law.replace("124", "4000")
    f = suite.emit("theories", law, "implement flag = true")
    body = "CountAtLeast(batch, 8) >= 2"
    rebind("bad-theory", f, law.replace(body, "CountAtLeast(batch, 8) >= 1"),
           count(8, 2), count(8, 1), 2)
    rebind("expensive-theory", f, law.replace(body, "OrderStatistic(batch,0) >= 8"),
           count(8, 2), pack("<HBHBQ", 1, 5, 0, 0, 8), 2)


    # A PDC2 projection plus a pruned search spend 367 + 643 units.
    tests = " && ".join(f"Min(batch) >= {i}" for i in range(1, 9))
    law = f"""service LargeRules {{ input batch: Batch<u16,2>
      theory A {{ law = {tests} implement = {tests} }}
      theory B {{ law = {tests} implement = Min(batch) >= 8 }}
      law flag = true
      grant {{ fuel <= 100 cost oblivious domain release {{ observe flag; quota 1 }} }}
      emit release <- flag evolve {{ preserves exact_output improves work verify <= 1010 }}
    }}"""
    f = suite.emit("large-theories", law, "implement flag = true")
    rebind("large-theories-short", f, law.replace("1010", "1009"),
           pack("<Q", 1010), pack("<Q", 1009), 4)


def routing_cases(suite):
    f = suite.emit("routing", ROUTING, ROUTING_IMPL)
    first, second = count(7, 3), count(9, 1)
    suite.check("inconsistent-repeated-name", f, f.with_code(first + second + second), 1)
    suite.check("reordered-code", f, f.with_code(second + second + first), 2)

    # Each moved block is valid on its own. Interleaving the first two
    # changes only global destination order, not either domain's vector.
    a, b = atom(7, 3), atom(9, 1)
    x, y, z = b"\x01" + a + a, b"\x00" + a + a, b"\x01" + b + b
    for name, order in [("domain-order", y + x + z), ("slot-order", z + y + x)]:
        cert = replace_once(f.evidence, x + y + z, order)
        suite.check(name, f, f.with_evidence(cert), 2)


def scaled_cases(suite):
    # Eight nested thresholds select PDC2, with two different proof paths.
    tests = " && ".join(f"Min(batch) >= {i}" for i in range(1, 9))
    nested = f"""service Nested {{
      input batch: Batch<u32,3>
      law flag = {tests}
      grant {{ fuel <= 24 cost oblivious domain release {{ observe flag; quota 1 }} }}
      emit release <- flag
      evolve {{ preserves exact_output improves work verify <= 4000 }}
    }}"""
    projection = suite.emit("projection", nested, "implement flag = flag")
    f = suite.emit("implication", nested, "implement flag = CountAtLeast(batch,8) >= 3")
    if not all(p.evidence.startswith(b"PDC2") for p in (projection, f)):
        raise ValueError("Expected PDC2 for eight tests")
    suite.check("premature-pdc3", projection, projection.with_evidence(b"PDC3" + projection.evidence[4:]), 1)
    # The revised physical test agrees with its revised certificate but
    # accepts two large readings. The minimum requires all three.
    code = f.with_code(count(8, 2))
    cert = f.evidence[:-len(atom(8, 3))] + atom(8, 2)
    suite.check("false-implication", f, code[:-len(f.evidence)] + cert, 2)


def wide_cases(suite):
    # Each of the theory, reference and replacement checks independently
    # spends 2318 bytes + 1 slot + 3 * 127 instructions + 1 domain.
    minimum = " && ".join(f"Min(batch) >= {i}" for i in range(1, 65))
    counts = " && ".join(f"CountAtLeast(batch,{i}) >= 3" for i in range(1, 65))
    law = f"""service Wide {{ input batch: Batch<u16,3>
      theory All {{ law = {minimum} implement = {counts} }}
      law flag = All
      grant {{ fuel <= 192 cost oblivious domain release {{ observe flag; quota 1 }} }}
      emit release <- flag
      evolve {{ preserves exact_output improves work verify <= 2701 }}
    }}"""
    f = suite.emit("wide-exact", law, "implement flag = All")
    if not f.evidence.startswith(b"PDC3") or len(f.evidence) != 2318:
        raise ValueError("Unexpected PDC3 statement for 64 tests")
    short = suite.root / "wide-short.law.pasco"
    short.write_text(law.replace("2701", "2700"), encoding="utf-8")
    owner = replace_once(f.owner, pack("<Q", 2701), pack("<Q", 2700))
    tight = Fixture(short, owner, replace_once(f.plan, f.owner, owner), f.evidence)
    suite.check("wide-short", tight, tight.plan, 4)
    for version in (b"PDC1", b"PDC2", b"PDC4"):
        suite.check(f"wide-{version.decode()}", f, f.with_evidence(version + f.evidence[4:]), 1)

    # The version is determined after 17 distinct atoms. Still check the
    # very last physical query and its normalized counterpart in full.
    code = replace_once(f.plan[f.code:-len(f.evidence)], count(64, 3)[2:], count(65, 3)[2:])
    tail = atom(64, 3)[2:] + b"\x03"
    if not f.evidence.endswith(tail):
        raise ValueError("Expected the last count followed by a conjunction")
    head = f.evidence[:-len(tail)]
    changed = head + atom(65, 3)[2:] + b"\x03"
    suite.check("wide-malformed", f, f.with_evidence(head + atom(64, 4)[2:] + b"\x03"), 1)
    suite.check("wide-code", f, f.with_code(code), 2)
    suite.check("wide-evidence", f, f.with_evidence(changed), 2)
    suite.check("wide-both", f, f.with_code(code)[:-len(f.evidence)] + changed, 4)

    # verify-plan reports a generic failure. Check the corresponding Rust
    # review verdict too. Failed projection supplies no counterexample.
    candidate = suite.root / "wide-both.impl.pasco"
    candidate.write_text("implement flag = " + counts.replace(",64)", ",65)"), encoding="utf-8")
    report = json.loads("\n".join(pasco("diff", "--law", f.law, "--impl", candidate,
                                        "--json", success=False)))
    if (report["code"] != 4 or report["verify_used"] != 2701
            or report["witness"] is not None or report["second_witness"] is not None):
        raise ValueError(report)

    # Across domains the atom count can exceed one expression's limit.
    # Revise only audit's view. Release's authority cannot justify audit's
    # output, even when every law still equals its implementation.
    split = f"""service Split {{ input batch: Batch<u16,3>
      law flag = {minimum}
      law tail = Min(batch) >= 65
      grant {{ fuel <= 195 cost oblivious
        domain audit {{ observe tail; quota 1 }}
        domain release {{ observe flag, tail; quota 1 }}
      }}
      emit audit <- tail
      emit release <- flag
      evolve {{ preserves exact_output improves work verify <= 4000 }}
    }}"""
    f = suite.emit("wide-split", split, "implement flag = flag implement tail = tail")
    source = suite.root / "wide-disclosure.law.pasco"
    source.write_text(split.replace("observe tail", "observe Min(batch) >= 66"), encoding="utf-8")
    view = b"audit\x01\x01" + pack("<HBBQ", 1, 6, 0, 65)
    owner = replace_once(f.owner, view, view[:-8] + pack("<Q", 66))
    evidence = f.evidence.replace(atom(65, 3), atom(66, 3), 1)
    plan = replace_once(f.with_evidence(evidence), f.owner, owner)
    suite.check("wide-disclosure", Fixture(source, owner, plan, evidence), plan, 4)


def main():
    with tempfile.TemporaryDirectory(prefix="pasco-plans-") as tmp:
        suite = Suite(Path(tmp).resolve())
        for name in ("evaluation", "quality"):
            suite.emit(name, example(name, "law"), example(name, "impl"))
        suite.emit("edges", EDGES, EDGES_IMPL)
        latency_cases(suite)
        routing_cases(suite)
        owner_cases(suite)
        scaled_cases(suite)
        wide_cases(suite)
        suite.replay()


if __name__ == "__main__":
    main()
