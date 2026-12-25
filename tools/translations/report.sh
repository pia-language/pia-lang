#!/usr/bin/env bash
# Runs the compiled functions that `compare.py write` wrote a harness for, and
# reports whether they and Lean agree with Z3 (translations.bzl).
set -uo pipefail
compare="$1" harness="$2" calls="$3" said="$4" at_least="$5"
# It exits 1 when a case failed, which the report says more of.
"$harness" >"$TEST_TMPDIR/ran"
exec "$compare" report --out="${calls%.json}" --ran="$TEST_TMPDIR/ran" \
  --lean-said="$said" --at-least="$at_least"
