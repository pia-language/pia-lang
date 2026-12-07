#!/usr/bin/env bash
# Runs the harness piac --test wrote for tests/std/test_gen_laws_foreign.pia,
# linked with Inputs/test_gen_laws_foreign.c (#766). Each line is
# `i verdict values T.axiom law k`, the values what each call of the model
# returned. empty_depth holds; push_depth fails exactly at x = 255, where
# the C push forgets to count, in each of the five stacks it is pushed on,
# and the harness exits 1, since a case failed.
set -uo pipefail
out="$("$1")"
status=$?
set -e
echo "$out"
[ "$status" -eq 1 ]
[ "$(grep -c '^[0-9]* pass [0-9]* Stack.empty_depth law 1$' <<<"$out")" -eq 1 ]
[ "$(grep -c '^[0-9]* pass [0-9,]* Stack.push_depth law ' <<<"$out")" -eq 15 ]
[ "$(grep -c '^[0-9]* fail [0-9,]* Stack.push_depth law ' <<<"$out")" -eq 5 ]
for k in 4 8 12 16 20; do
  grep -q "^[0-9]* fail [0-9,]* Stack.push_depth law $k\$" <<<"$out"
done
! grep -q ' overflow ' <<<"$out"
