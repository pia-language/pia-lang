#!/bin/sh
# That pia-check finds the invariant of a module's state to hold where a
# function opens it, and no longer says so when what that rests on is changed in
# the core file.
set -eu
. "$1"
piac=$2
check=$3
opened=$4
full=$5

core=$tmp/opened.core
"$piac" --verify --no-lint --core-file="$core" "$opened" >/dev/null ||
  fail "piac, on opened"
expect 0 "$core" "3 more are the invariant of a module's state"
expect 0 "$core" "0 more are taken on the compiler's word"

# laid_out: where the tables of $core are.
laid_out() {
  fns=$(word 1)
  ops=$(word 2)
  named=$((9 + 6 * fns))
  callee=$((named + 2 * ops))
  detail=$((named + 7 * ops + 5 * $(word 3) + 3 * $(word 4) + $(word 5) + 4 * $(word 6) + 3 * fns))
  uses=$((detail + 8 * ops))
  strings=$((uses + $(word 7) + 4 * $(word 8)))
  text=$((8 + 4 * (strings + $(word 0))))
}
laid_out

# broken <file>: the functions that assume an invariant which may not hold.
broken() {
  status=0
  out=$("$check" --require-facts "$1") || status=$?
  over=$(printf '%s\n' "$out" |
    sed -n "s/: pia_contract.assume: a goal assumes a fact on the compiler's word$//p" | tr '\n' ' ')
  over=${over% }
  echo "${over:--}" | tr ' ' '+'
}
[ "$(broken "$core")" = - ] || fail "as it is"

# each <first> <old> <new>: what is broken by each word of that column of the
# operations that is <old>, once it is <new>.
each() {
  seen=
  i=$1
  for v in $(words "$1" "$ops"); do
    if [ "$v" = "$2" ]; then
      cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
      put "$tmp/bad.core" "$i" "$3"
      seen="$seen $(broken "$tmp/bad.core")"
    fi
    i=$((i + 1))
  done
  echo "$seen"
}
# is <what> <seen> <want>
is() { [ "$2" = "$3" ] || fail "$1:$2"; }

count=$(string __pia_init_count)
span=$(string __pia_init_span)
low=$(string 'init=[1] symbol="__pia_state_Opened$span$0"')
high=$(string 'init=[2] symbol="__pia_state_Opened$span$1"')
step=$(string __pia_stateful_step)
# What a state starts as is given by a function that promises another
# invariant, or by none.
is "another start" "$(each "$callee" "$count" "$span")" " step"
is "no start" "$(each "$callee" "$count" "$(string '')")" " step"
is "another start of a record" "$(each "$callee" "$span" "$count")" " spread_of spread_of widen widen"
# A function passes a state to a call that promises nothing of it, and so may
# leave anything to whoever opens the state next.
is "another call" "$(each "$callee" "$step" "$count")" " step"
# The fields of the record are taken for each other.
is "low for high" "$(each "$detail" "$high" "$low")" " spread_of+widen spread_of+widen"
is "high for low" "$(each "$detail" "$low" "$high")" " spread_of+widen spread_of+widen"
# A call that is passed a state under two names may leave anything in it by the
# one that its contract says nothing of.
widen=$(string __pia_stateful_widen)
at=0
for v in $(words "$callee" "$ops"); do
  [ "$v" = "$widen" ] && break
  at=$((at + 1))
done
first=$((uses + $(word $((detail + 4 * ops + at - 1)))))
cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
put "$tmp/bad.core" "$first" "$(word $((first + 1)))"
is "one state twice" "$(broken "$tmp/bad.core")" "spread_of+widen"

# A state that owns what it holds is full at the start and after each use.
core=$tmp/full.core
"$piac" --verify --no-lint --core-file="$core" "$full" >/dev/null || fail "piac, on full_state"
expect 0 "$core" "2 more are the invariant of a module's state"
expect 0 "$core" "0 more are taken on the compiler's word"
laid_out
swap=$(string __pia_stateful_swap)
bump=$(string __pia_stateful_bump)
is "a call that leaves the state by another contract" "$(each "$callee" "$swap" "$bump")" " bump+swap"
echo PASS
