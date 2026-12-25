#!/usr/bin/env bash
# Runs the harness piac --test wrote for tests/std/exec_contracts.pia, linked
# with Inputs/exec_contracts.c (ADR 0101, section 3), and compares each
# case's verdict. The harness exits 1, since some cases fail on purpose.
set -uo pipefail
out="$("$1")"
status=$?
set -e
echo "$out"
[ "$status" -eq 1 ]
diff - <(cut -d' ' -f2- <<<"$out") <<'EXPECTED'
pass 5050 tri_c case 1
fail 0 tri_c case 2
overflow 20100 tri_c case 3
fail 1 is_prime case 1
pass 1 is_prime case 2
pass - bump case 1
fail - bump case 2
pass 4 pick case 1
fail 1 pick case 2
pass 9000 same case 1
unfinished 20000 same case 2
pass-unfinished 100000 same case 3
fail 7 same case 4
pass 7 same case 5
pass 100 cap case 1
fail 101 cap case 2
fail 102 capped case 1
EXPECTED
