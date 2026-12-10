#!/usr/bin/env bash
# #1177: erasing a dead quantifier before the dead ops in its body made
# piac read freed memory, which aborted only at random. Under valgrind
# (when the host has it) any invalid read or free fails the test; without
# it, the test still checks that the module compiles and no contract op
# is left.
set -euo pipefail
piac="$1"
src="$2"
out="${TEST_TMPDIR:-$(mktemp -d)}"
# Bash 3.2 (macOS) calls an empty array unbound under `set -u`, so it
# is expanded only when set.
run=()
if command -v valgrind > /dev/null; then
  run=(valgrind -q --error-exitcode=99)
else
  echo "note: no valgrind on this host; checking output only"
fi
${run[@]+"${run[@]}"} "$piac" --emit=core -o "$out/m.core" --no-lint "$src"
${run[@]+"${run[@]}"} "$piac" --emit=obj -o "$out/m.o" --no-lint "$src"
if grep -q "pia_contract" "$out/m.core"; then
  echo "a contract op survived erasure:" >&2
  cat "$out/m.core" >&2
  exit 1
fi
