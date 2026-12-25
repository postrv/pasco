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
        for reply in ['{"choice":42}', '{"choice":true}', '{"choice":1,"frame":"00"}', "PGR1"]:
            result = model("import sys; print(sys.argv[1])", reply)
            self.assertNotEqual(result.returncode, 0, result)
            self.assertNotIn("revision 2", result.stdout)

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
