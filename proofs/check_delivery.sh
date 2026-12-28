#!/bin/sh
# Keep diagnostics out of the frame stream.
set -eu
. "$(dirname -- "$0")/build.sh" >&2
run_lean --run "$src/CheckDelivery.lean"
