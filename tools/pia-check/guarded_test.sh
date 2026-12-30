#!/bin/sh
# pia-check on a theory whose step has a guard (ADR 0144): the core file states
# the guard as the step's `requires`, so a call of the step with no proved goal
# for it is refused, of a value and of what memory held before.
set -eu
. "$1"
piac=$2
check=$3
src=$4
core=$tmp/good.core

"$piac" --verify --no-lint --core-file="$core" "$src" >"$tmp/report" || fail "piac"
[ "$(grep -c "proved: the precondition of 'Stack.pop' holds" "$tmp/report")" -ge 5 ] ||
  fail "the steps have no goals"
expect 0 "$core" "coverage checked"
expect 0 "$core" "order checked"

fns=$(word 1)
ops=$(word 2)
goals=$(word 3)
kind=$((9 + 6 * fns + 7 * ops))
# Each precondition goal in turn is said not to be proved.
tried=0
g=0
while [ "$g" -lt "$goals" ]; do
  if [ "$(word $((kind + g)))" = 0 ]; then
    cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
    put "$tmp/bad.core" $((kind + goals + g)) 1
    expect 1 "$tmp/bad.core" "is missing or not proved"
    case $out in *"func.call Stack.pop: a goal"*) tried=$((tried + 1)) ;; esac
  fi
  g=$((g + 1))
done
[ "$tried" = 7 ] || fail "$tried goals of a step were tried, not 7"

# Where nothing shows the second step's guard, its goal fails and the file is refused.
sed 's/requires Stack.count s > 1/requires Stack.count s > 0/' "$src" >"$tmp/weak.pia"
! "$piac" --verify --no-lint --core-file="$tmp/weak.core" "$tmp/weak.pia" >/dev/null || fail "weak"
expect 1 "$tmp/weak.core" "twice: func.call Stack.pop: a goal the rules ask for is missing or not proved"
echo PASS
