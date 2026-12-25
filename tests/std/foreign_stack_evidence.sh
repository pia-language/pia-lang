#!/usr/bin/env bash
# Runs the walk over the C stack of tests/std/Inputs/foreign_stack.pia and
# writes what it found with `piac --test --evidence=FILE`.
#   foreign_stack_evidence.sh RUN PIAC FILE.pia FILE.c OUT INTERFACES...
# piac builds its harness with $CC, which copies RUN, built already.
set -euo pipefail
export HARNESS="$PWD/$1"
piac="$2" src="$3" c="$4" out="$5"
shift 5
paths=()
for d in "$@"; do paths+=("--iface-path=$d"); done
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cat >"$tmp/cc" <<'CC'
#!/usr/bin/env bash
cp "$HARNESS" "$2" && chmod +x "$2"
CC
chmod +x "$tmp/cc"
CC="$tmp/cc" "$piac" --test --no-lint --trust-report "--evidence=$out" \
  "--test-link=$c" "${paths[@]}" "$src"
