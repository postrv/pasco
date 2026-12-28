#!/bin/sh
# Keep the proof build diagnostics separate from the trace stream.
set -eu
. "$(dirname -- "$0")/build.sh" >&2
run_lean --run "$src/CheckTemporal.lean"
