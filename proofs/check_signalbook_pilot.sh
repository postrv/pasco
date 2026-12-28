#!/bin/sh
# Build from the checked-in Lean sources. Only the four data files vary.
set -eu
. "$(dirname -- "$0")/build.sh" >&2
run_lean --run "$src/SignalbookPilot.lean" -- "$@"
