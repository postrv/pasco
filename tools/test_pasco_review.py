"""Exercise the reusable review from unrelated Git repositories, without a remote.

Run python3 -I tools/test_pasco_review.py after building the CLI or set PASCO.
"""
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile
import textwrap
import unittest


ROOT = Path(__file__).resolve().parents[1]
REVIEW = ROOT / "tools/pasco_review.py"
EXAMPLES = ROOT / "examples"
PASCO = Path(os.environ.get("PASCO", ROOT / "target/debug/pasco")).resolve()
LAW = "gate.law.pasco"
IMPL = "gate.impl.pasco"
STRATEGY = "two.strategy.pasco"
EFFECTS = "evaluation.effects"
MANIFEST = ".pasco.json"
GOOD = (EXAMPLES / "evaluation.impl.pasco").read_text(encoding="utf-8")
WRONG = GOOD.replace("40Score", "39Score")
# Equivalent to the law, but 300 work per tick exceeds the stage's 800 over four ticks.
EXPENSIVE = ("implement pass = CountAtLeast(batch, 80Score) >= 95 "
             "&& CountAtLeast(batch, 40Score) == 100\n")
ALL = ("cases", "sensor", "controller", "composition")


def manifest(*required, **changes):
    gate = dict(name="evaluation", law=LAW, recipient="release", required=required)
    if "sensor" in required:
        gate["implementation"] = IMPL
    if "controller" in required:
        gate["strategy"] = STRATEGY
    if "composition" in required:
        gate["effects"] = EFFECTS
    gate.update(changes)
    return json.dumps({"schema": "pasco.review/v1", "gates": [gate]})


class Review(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory(prefix="pasco review ")
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        self.repo = self.root / "consumer"
        self.repo.mkdir()
        # Avoid personal identity, signing, hooks and inherited Git directory settings.
        self.env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
        self.env.update(GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull)
        self.git("init", "-q")
        self.git("config", "user.name", "Pasco test")
        self.git("config", "user.email", "test@example.invalid")

    def git(self, *args):
        return subprocess.run(["git", *args], cwd=self.repo, env=self.env, check=True,
                              text=True, stdout=subprocess.PIPE, timeout=10).stdout.strip()

    def commit(self, files):
        for path, data in files.items():
            dest = self.repo / path
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_text(data, encoding="utf-8")
        self.git("add", "-A")
        self.git("commit", "-q", "--allow-empty", "-m", "Local review fixture")
        return self.git("rev-parse", "HEAD")

    def owner(self, *required, path=MANIFEST, extra=None):
        book = EXAMPLES / "signalbook"
        src = book if "controller" in required else EXAMPLES
        files = {
            path: manifest(*required),
            LAW: (src / "evaluation.law.pasco").read_text(encoding="utf-8"),
            IMPL: GOOD,
        }
        if "controller" in required:
            for name in (EFFECTS, STRATEGY):
                files[name] = (book / name).read_text(encoding="utf-8")
        return self.commit({**files, **(extra or {})})

    def review(self, base, candidate, *, passed=False, path=None, pasco=PASCO):
        cmd = [sys.executable, "-I", REVIEW, "--pasco", pasco,
               "--base", base, "--candidate", candidate]
        if path:
            cmd.extend(["--manifest", path])
        result = subprocess.run(cmd, cwd=self.repo, env=self.env, capture_output=True,
                                text=True, timeout=30)
        self.assertEqual(result.returncode == 0, passed, result)
        self.assertTrue(result.stdout, result.stderr)
        report = json.loads(result.stdout)
        self.assertEqual(report["schema"], "pasco.review-result/v1")
        self.assertEqual(report["status"], "passed" if passed else "blocked", report)
        if passed:
            self.assertEqual((report["base"], report["candidate"]), (base, candidate))
        return report

    def expect_scopes(self, report, *scopes):
        self.assertCountEqual(
            [(c["gate"], c["scope"], c["status"]) for c in report["checks"]],
            [("evaluation", s, "passed") for s in scopes],
        )

    def expect_blocked(self, report, scope):
        self.assertIn((scope, "blocked"), [(c["scope"], c["status"]) for c in report["checks"]])

    def proxy(self, command, stream, code=0):
        # Substitute a single command's output. Delegate --version and
        # everything else to the trusted binary used by the passing test.
        proxy = self.root / "pasco"
        proxy.write_text(
            f'#!/bin/sh\nif [ "$1" = {command} ]; then\n'
            f'  /bin/cat {shlex.quote(str(stream))}\n  exit {code}\nfi\n'
            f'exec {shlex.quote(str(PASCO))} "$@"\n'
        )
        proxy.chmod(0o700)
        return proxy

    def test_uses_named_commits_even_with_different_worktree(self):
        base = self.owner("cases", "sensor")
        good = self.commit({IMPL: EXPENSIVE})
        bad = self.commit({IMPL: WRONG})
        self.expect_scopes(self.review(base, good, passed=True), "cases", "sensor")
        (self.repo / IMPL).write_text(GOOD, encoding="utf-8")
        self.review(base, bad)
        self.review("HEAD", good)
        self.review(base, good[:8])

    def test_bare_merge_snapshot_matches_the_workflow(self):
        base = self.owner(*ALL)
        self.git("checkout", "-qb", "proposal")
        head = self.commit({IMPL: WRONG})
        self.git("checkout", "-q", "--detach", base)
        self.git("merge", "-q", "--no-ff", "-m", "Synthetic merge", head)
        merge = self.git("rev-parse", "HEAD")
        self.git("update-ref", "refs/pull/1/merge", merge)
        remote = self.repo.as_uri()
        self.git("init", "-q", "--bare", str(self.root / "snapshots.git"))
        self.repo = self.root / "snapshots.git"
        self.git("fetch", "--no-tags", "--depth=2", "--no-recurse-submodules",
                 remote, "refs/pull/1/merge")
        self.assertEqual(self.git("rev-parse", "FETCH_HEAD"), merge)
        self.assertEqual(self.git("rev-parse", "FETCH_HEAD^1"), base)
        self.assertEqual(self.git("rev-parse", "FETCH_HEAD^2"), head)
        self.expect_blocked(self.review(base, merge), "sensor")
        self.expect_scopes(self.review(base, base, passed=True), *ALL)

    def test_workflow_summary_and_owner_selected_manifest(self):
        # Run the actual workflow step, including its final exit/status checks.
        workflow = (ROOT / ".github/workflows/review.yml").read_text()
        self.assertIn("default: .pasco.json", workflow)
        self.assertIn("MANIFEST: ${{ inputs.manifest }}", workflow)
        step = textwrap.dedent(workflow.rsplit("        run: |\n", 1)[1])
        version = subprocess.check_output([PASCO, "--version"], text=True).split()[1]
        bundle = self.root / f"pasco-{version}-x86_64-unknown-linux-gnu"
        bundle.mkdir()
        (bundle / "tools").symlink_to(REVIEW.parent)
        (bundle / "bin").mkdir()
        cli = bundle / "bin/pasco"
        cli.symlink_to(PASCO)
        path = "approved/release.json"
        base = self.owner("cases", "sensor", path=path)
        bad = self.commit({IMPL: WRONG})
        self.git("clone", "-q", "--bare", ".", str(self.root / "snapshots.git"))
        summary = self.root / "summary.md"

        def run(candidate, success=False, manifest=path):
            summary.write_text("")
            result = subprocess.run(
                ["bash", "-c", step], capture_output=True, text=True, cwd=self.root, timeout=30,
                env={**self.env, "RUNNER_TEMP": str(self.root), "GITHUB_STEP_SUMMARY": str(summary),
                     "BASE": base, "GITHUB_SHA": candidate, "MANIFEST": manifest},
            )
            self.assertEqual(result.returncode == 0, success, result)
            return summary.read_text()

        passed = run(base, True)
        self.assertIn("| evaluation | release | sensor | passed |", passed)
        self.assertNotIn("Review details", passed)
        self.assertIn("must be a regular", run(base, manifest=MANIFEST))
        blocked = run(bad)
        self.assertIn("sensor disproved", blocked)
        self.assertIn("Synthetic input [5 x 39, 95 x 80]", blocked)
        self.assertIn("Second input [100 x 38]", blocked)

        raw = self.root / "diagnostic.json"
        raw.write_text(json.dumps(dict(schema="pasco.diff/v1", scope="sensor", code=1,
                                       status="invalid", message="Bad input\n```\n<img>\n# Title")))
        cli.unlink()
        cli.symlink_to(self.proxy("diff", raw, 1))
        escaped = run(bad)
        self.assertIn("Bad input", escaped)
        self.assertEqual(escaped.count("```"), 2)
        self.assertNotIn("<img>", escaped)
        self.assertTrue(escaped.endswith("```\n"))

    def test_controller_and_composition_are_distinct_checks(self):
        base = self.owner(*ALL)
        three = (EXAMPLES / "signalbook/three.strategy.pasco").read_text(encoding="utf-8")
        good = self.commit({STRATEGY: three})
        passed = self.review(base, good, passed=True)
        self.expect_scopes(passed, *ALL)
        self.assertEqual(len({c["monitor_id"] for c in passed["checks"]}), 1)
        self.assertEqual(len({c["contract_id"] for c in passed["checks"]}), 1)
        unsafe = self.commit({STRATEGY: "strategy Five { advance after 5 }"})
        self.expect_blocked(self.review(base, unsafe), "controller")
        costly = self.commit({STRATEGY: three, IMPL: EXPENSIVE})
        self.expect_blocked(self.review(base, costly), "composition")
        widened = (self.repo / EFFECTS).read_text().replace("allow advance", "allow advance rollback")
        self.review(base, self.commit({IMPL: GOOD, EFFECTS: widened}))

    def test_sensor_report_cannot_satisfy_a_controller_requirement(self):
        base = self.owner("sensor", "controller")
        candidate = self.commit({"notes": "unrelated"})
        self.expect_scopes(self.review(base, candidate, passed=True), "sensor", "controller")
        sensor = subprocess.run(
            [PASCO, "diff", "--law", self.repo / LAW, "--impl", self.repo / IMPL, "--json"],
            text=True, capture_output=True, check=True, timeout=10,
        )
        stream = self.root / "sensor.json"
        stream.write_text(sensor.stdout)
        proxy = self.proxy("monitor", stream)
        self.expect_blocked(self.review(base, candidate, pasco=proxy), "controller")

        # Even a syntactically valid report must match the scope, status,
        # exit code and exact bindings of the other checks in this gate.
        controller = subprocess.run(
            [PASCO, "monitor", "--law", self.repo / LAW, "--strategy", self.repo / STRATEGY,
             "--json"], text=True, capture_output=True, check=True, timeout=10,
        )
        stream.write_text(controller.stdout)
        self.review(base, candidate, pasco=proxy, passed=True)
        for field, value in (("scope", None), ("status", "unknown"), ("code", 4),
                             ("monitor_id", "0" * 64), ("contract_id", "1" * 64)):
            with self.subTest(field=field):
                record = json.loads(controller.stdout)
                if value is None:
                    del record[field]
                else:
                    record[field] = value
                stream.write_text(json.dumps(record) + "\n")
                self.expect_blocked(self.review(base, candidate, pasco=proxy), "controller")

    def test_all_gates_must_pass(self):
        spec = json.loads(manifest("cases"))
        second = manifest("sensor", name="second", law="second.law.pasco")
        spec["gates"].extend(json.loads(second)["gates"])
        base = self.owner("cases", extra={
            MANIFEST: json.dumps(spec),
            "second.law.pasco": (EXAMPLES / "evaluation.law.pasco").read_text(),
        })
        passed = self.review(base, self.commit({IMPL: EXPENSIVE}), passed=True)
        self.assertCountEqual([c["gate"] for c in passed["checks"]], ["evaluation", "second"])
        self.review(base, self.commit({IMPL: WRONG}))

    def test_candidate_cannot_waive_review(self):
        base = self.owner("cases", "sensor")
        law = (self.repo / LAW).read_text()
        self.review(base, self.commit({LAW: law.replace("budget 1", "budget 2")}))
        self.review(base, self.commit({LAW: law, MANIFEST: manifest("cases")}))
        self.review(base, self.commit({IMPL: WRONG}))

    def test_unknown_proof_and_invalid_candidates_block(self):
        law = (EXAMPLES / "evaluation.law.pasco").read_text()
        limited = law.replace("verify <= 4000", "verify <= 1")
        base = self.owner("sensor", extra={LAW: limited})
        self.review(base, self.commit({IMPL: EXPENSIVE}))
        base = self.owner("sensor")
        self.review(base, self.commit({IMPL: "implement pass ="}))
        self.review(base, self.commit({IMPL: GOOD + " " * 65536}))
        impl = self.repo / IMPL
        impl.write_text(GOOD)
        impl.chmod(0o755)
        self.review(base, self.commit({}))
        impl.chmod(0o644)
        impl.rename(self.repo / "regular.pasco")
        impl.symlink_to("regular.pasco")
        self.review(base, self.commit({}))

    def test_invalid_owner_requirements(self):
        for malformed in (
            manifest(), manifest("other"), manifest("controller"), manifest("sensor", "composition"),
            manifest("cases", recipient="absent"), manifest("sensor", implementation="../other"),
            manifest("sensor", "sensor"), manifest("cases").replace('"gates":', '"gates": [], "gates":'),
        ):
            with self.subTest(manifest=malformed):
                base = self.owner("cases", extra={MANIFEST: malformed})
                self.review(base, self.commit({"notes": "update"}))

    def test_ordinary_python_job_is_separate(self):
        path = "review/manifest.json"
        base = self.owner("cases", path=path)
        script = (EXAMPLES / "test_evaluation.py").read_text()
        marker = self.root / "ran-python"
        script = f"from pathlib import Path\nPath({str(marker)!r}).touch()\n" + script
        candidate = self.commit({
            "test_gate.py": script,
            "evaluation.law.pasco": (self.repo / LAW).read_text(),
        })
        self.expect_scopes(self.review(base, candidate, path=path, passed=True), "cases")
        self.assertFalse(marker.exists())
        # This separate job deliberately runs our own synthetic example.
        for flags, expected in ((["--floor", "39"], 1), ([], 0)):
            result = subprocess.run([sys.executable, "-I", "test_gate.py", *flags],
                                    cwd=self.repo, env={**self.env, "PASCO": str(PASCO)},
                                    capture_output=True, text=True, timeout=30)
            self.assertEqual(result.returncode, expected, result)
            if expected:
                self.assertIn("release.pass failed", result.stderr)
        self.assertTrue(marker.exists())

    def test_rejects_incomplete_case_stream_even_on_exit_zero(self):
        base = self.owner("cases")
        candidate = self.commit({"notes": "unrelated"})
        records = subprocess.run([PASCO, "cases", self.repo / LAW, "--recipient", "release",
                                  "--jsonl"], text=True, capture_output=True, check=True, timeout=10)
        rows = [json.loads(line) for line in records.stdout.splitlines()]
        stream = self.root / "stream.jsonl"
        stream.write_text(records.stdout)
        self.review(base, candidate, pasco=self.proxy("cases", stream, code=4))
        proxy = self.proxy("cases", stream)
        self.review(base, candidate, pasco=proxy, passed=True)
        stream.write_text(records.stdout + "{")
        self.review(base, candidate, pasco=proxy)
        for label, damaged in (
            ("empty", []), ("short", rows[:-1]), ("reordered", rows[::-1]),
            ("truncated", [dict(r, truncated=True) for r in rows]),
            ("duplicate", [*rows[:-1], dict(rows[0], index=len(rows) - 1)]),
            ("unexpected recipient", [dict(rows[0], recipient="other"), *rows[1:]]),
            ("wrong scope", [dict(rows[0], scope="controller"), *rows[1:]]),
            ("inconsistent ID", [dict(rows[0], id="0" * 64), *rows[1:]]),
            ("invalid answer", [dict(rows[0], expected=[0]), *rows[1:]]),
        ):
            with self.subTest(label=label):
                stream.write_text("".join(json.dumps(r) + "\n" for r in damaged))
                self.review(base, candidate, pasco=proxy)


if __name__ == "__main__":
    unittest.main()
