#!/bin/sh
# Regression driver for the trusted fixture manifest from tools/test_plans.py.
set -eu
. "$(dirname -- "$0")/build.sh"
run_lean --run "$src/PlanTests.lean" -- "$@"
