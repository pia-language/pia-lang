#!/bin/sh
# Checks that every language's micro benchmark cases do the same work
# (ADR 0117, section 1): each program's `--check <n>` output, one line per
# case with what it returned, must be the same.
# Usage: same_output_test.sh <n> <program>...
set -eu
n=$1
shift
first=$1
want=$("$first" --check "$n")
echo "$first:"
echo "$want"
for p in "$@"; do
  got=$("$p" --check "$n")
  if [ "$got" != "$want" ]; then
    echo "FAIL: $p differs from $first at n = $n:"
    echo "$got"
    exit 1
  fi
done
echo "PASS: $# programs agree at n = $n"
