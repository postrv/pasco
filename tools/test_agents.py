"""Offline process tests. See docs/agents.md for the build commands."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PASCO = ROOT / "target/debug/pasco"
SEARCH = ROOT / "target/debug/examples/search_proposer"
ADAPTER = ROOT / "tools/llm_proposer.py"
GUEST = ROOT / "target/search-wasm/wasm32-unknown-unknown/release/pasco_search.wasm"
PYTHON = ROOT / "target/sandbox-env/bin/python3"
RUNNER = ROOT / "tools/sandbox.py"

# Stand in for a command that consumes the model prompt and returns JSON.
SELECT = """
import json, sys
task = json.load(sys.stdin)
graph, choices = task["graph"], task["choices"]
assert graph["width"] == 16 and graph["outputs"] == [2, 3, 1, 4, 5]
assert len(graph["nodes"]) == 6
assert all("frame" not in choice for choice in choices)
assert "head" not in graph and "batch" not in graph
match = next(c for c in choices if c["steps"] == sys.argv[1:])
print(json.dumps({"choice": match["id"]}))
"""


def evolve(*proposer):
    return subprocess.run(
        [PASCO, "evolve", ROOT / "examples/farm.pasco", "--attempts", "1",
         "--proposer", *proposer],
        capture_output=True, timeout=10, text=True,
    )


def model(script, *args):
    return evolve(sys.executable, "-I", ADAPTER, "--helper", SEARCH,
                  "--", sys.executable, "-I", "-c", script, *args)


class Agents(unittest.TestCase):
    def test_model_can_choose_the_joint_rewrite_or_just_the_bypass(self):
        search = evolve(SEARCH)
        self.assertEqual(search.returncode, 0, search.stderr)
        self.assertIn("revision 2  work 38  depth 5  verify 307", search.stdout)
        joint = model(SELECT, "bypass", "endpoints")
        self.assertEqual(joint.returncode, 0, joint.stderr)
        self.assertEqual(joint.stdout, search.stdout)
        single = model(SELECT, "bypass")
        self.assertEqual(single.returncode, 0, single.stderr)
        self.assertIn("revision 2  work 46  depth 16  verify 91", single.stdout)

    def test_stop_and_invalid_choices(self):
        done = model("""print('{"choice":0}')""")
        self.assertEqual(done.returncode, 0, done.stderr)
        self.assertIn("attempts 0", done.stdout)
        for reply in [
            '{"choice":42}',
            '{"choice":true}',
            '{"choice":-1}',
            '{"choice":1.0}',
            '{"choice":"1"}',
            '{"choice":null}',
            "{}",
            '{"choice":1,"frame":"00"}',
            "PGR1",
        ]:
            result = model("import sys; print(sys.argv[1])", reply)
            self.assertNotEqual(result.returncode, 0, result)
            self.assertNotIn("revision 2", result.stdout)

    def test_adapter_bounds_helper_model_floods_and_bad_args(self):
        # Flood stdout from model: bounded pipe kills child without writing /tmp or traceback.
        flood = subprocess.run(
            [
                sys.executable, "-I", ADAPTER, "--helper", SEARCH,
                "--model-timeout", "2", "--",
                sys.executable, "-I", "-c", "import sys; sys.stdout.write('x' * 50000)",
            ],
            input=b"", capture_output=True, timeout=5,
        )
        self.assertEqual(flood.returncode, 0)  # empty stdin exits cleanly without invoking model
        flood_evolve = model("import sys; sys.stdout.write('x' * 50000)")
        self.assertNotEqual(flood_evolve.returncode, 0, flood_evolve)
        self.assertNotIn("revision 2", flood_evolve.stdout)

        # Model timeout stops cleanly without traceback, even if the child
        # spawns a descendant holding stdout/stdin open.
        import time
        t0 = time.monotonic()
        slow = evolve(
            sys.executable, "-I", ADAPTER, "--helper", SEARCH,
            "--model-timeout", "0.2", "--",
            "/bin/sh", "-c", "sleep 4 & exec sleep 4",
        )
        elapsed = time.monotonic() - t0
        self.assertNotEqual(slow.returncode, 0, slow)
        self.assertNotIn("revision 2", slow.stdout)
        self.assertLess(elapsed, 2.0, f"timeout waited on descendant ({elapsed:.2f}s)")

        # Malformed helper JSON (null, list, non-dict choice, duplicate id, id=0, bad hex, wrong head)
        # must fail cleanly without a Python traceback.
        import struct
        plan = struct.pack("<4sHQ32sBBI", b"PGR1", 1, 1, bytes(32), 0, 0, 0)
        req = struct.pack("<4sBBQQQI", b"PGQ1", 0, 3, 1, 0, 2000, 8192) + plan
        framed = len(req).to_bytes(4, "little") + req
        bad_menus = [
            "null",
            "[]",
            "123",
            '{"choices":"nope"}',
            '{"choices":[123]}',
            '{"choices":[{"id":0,"frame":"00"}]}',
            '{"choices":[{"id":1,"frame":"00"},{"id":1,"frame":"00"}]}',
            '{"choices":[{"id":1,"frame":"not-hex"}]}',
            '{"choices":[{"id":1,"frame":"' + ("00" * 52) + '"}]}',
        ]
        for menu in bad_menus:
            helper_cmd = (
                f"import sys; sys.stdin.buffer.read(); sys.stdout.write({menu!r})"
            )
            # Invoke adapter directly using a fake helper script via temp executable.
            import os, tempfile
            with tempfile.TemporaryDirectory() as td:
                fake_helper = Path(td) / "helper.py"
                fake_helper.write_text(f"#!{sys.executable}\n{helper_cmd}\n")
                os.chmod(fake_helper, 0o700)
                proc = subprocess.run(
                    [
                        sys.executable, "-I", ADAPTER, "--helper", str(fake_helper), "--",
                        sys.executable, "-I", "-c", 'print(\'{"choice":1}\')',
                    ],
                    input=framed, capture_output=True, timeout=5,
                )
                self.assertEqual(proc.returncode, 1, (menu, proc))
                self.assertEqual(proc.stdout, b"")
                self.assertNotIn(b"Traceback", proc.stderr)

        # Invalid CLI arguments to adapter.
        for bad_args in [
            ["--helper", str(SEARCH)],
            ["--helper", str(SEARCH), "--model-timeout", "0", "--", sys.executable],
            ["--helper", str(SEARCH), "--model-timeout", "nan", "--", sys.executable],
            ["--helper", str(SEARCH), "--model-timeout", "3601", "--", sys.executable],
        ]:
            proc = subprocess.run(
                [sys.executable, "-I", ADAPTER, *bad_args],
                input=b"", capture_output=True, timeout=5,
            )
            self.assertNotEqual(proc.returncode, 0, bad_args)
            self.assertNotIn(b"Traceback", proc.stderr)

    @unittest.skipUnless(GUEST.exists() and PYTHON.exists(), "build the sandbox guest first")
    def test_guest_reaches_the_native_head(self):
        native = evolve(SEARCH)
        guest = evolve(PYTHON, "-I", RUNNER, GUEST)
        self.assertEqual(guest.returncode, 0, guest.stderr)
        self.assertEqual(guest.stdout, native.stdout)
        isolated = subprocess.run(
            [PASCO, "evolve", ROOT / "examples/farm.pasco", "--attempts", "1",
             "--sandbox", GUEST],
            capture_output=True, timeout=10, text=True,
        )
        self.assertEqual(isolated.returncode, 0, isolated.stderr)
        self.assertEqual(isolated.stdout, native.stdout)


if __name__ == "__main__":
    unittest.main()
