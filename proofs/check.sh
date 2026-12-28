#!/bin/sh
# Type-check every proof using local sources, then replay evidence and physical artifacts.
set -eu
. "$(dirname -- "$0")/build.sh"
run_lean --run "$src/DecisionTests.lean"
run_lean --run "$src/CheckDecision.lean" -- "$@"
