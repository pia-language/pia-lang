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
entered=$6
slices=$7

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

# Code that a function is given may open the state while that function runs.
core=$tmp/entered.core
"$piac" --verify --no-lint --core-file="$core" "$entered" >/dev/null || fail "piac, on entered"
expect 0 "$core" "6 more are the invariant of a module's state"
expect 0 "$core" "0 more are taken on the compiler's word"
laid_out
# Without a goal right before the call nobody who opens the state then may rely
# on the invariant, nor the function itself after the call.
compare=$(string pia.cmp)
is "no goal before" "$(each "$named" "$(string pia_contract.obligation)" "$compare")" \
  " __pia_stateful_run+__pia_stateful_run_if+get+plain+run+run_if __pia_stateful_run+__pia_stateful_run_if+get+plain+run+run_if"
# A call in a function that shows no such goal runs code that may open the state.
is "a call that may open it" "$(each "$callee" "$(string raised)" "$(string 'hook.f@entered.pia:14:23')")" \
  " __pia_stateful_run+__pia_stateful_run_if+get+plain+run+run_if"
# After the call the state is the one of before, or some of it is.
is "nothing forgotten" "$(each "$named" "$(string pia_contract.havoc_others)" "$compare")" " __pia_stateful_run __pia_stateful_run_if"
is "only a part forgotten" "$(each "$detail" "$(string 'operandSegmentSizes=array<i32: 1, 1, 0, 0, 0, 0>')" "$(string 'kind=4 : i32')")" \
  " __pia_stateful_run __pia_stateful_run_if"

# A state that such code may change has to be forgotten after it, also where
# no invariant is assumed of it. stale: how many operations do not.
stale() {
  seen=
  i=$named
  for v in $(words "$named" "$ops"); do
    if [ "$v" = "$1" ]; then
      cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
      put "$tmp/bad.core" "$i" "$2"
      said "$tmp/bad.core" " more operations may change a module's state"
      seen="$seen ${n:-0}"
    fi
    i=$((i + 1))
  done
  echo "$seen"
}
is "a state that is not forgotten" "$(stale "$(string pia_contract.havoc_others)" "$compare")" " 1 1"
said "$core" " more operations may change a module's state"
is "all forgotten" " ${n:-0}" " 0"

# The state holds a slice. What is in it and how long it is have no operation,
# only names that a goal reads.
core=$tmp/slices.core
"$piac" --verify --no-lint --core-file="$core" "$slices" >/dev/null || fail "piac, on state_slices"
expect 0 "$core" "2 more are the invariant of a module's state"
expect 0 "$core" "0 more are taken on the compiler's word"
laid_out
# unsaid <column>: how many of the terms that the file gives its values in that
# column both functions need, to be right about the state.
unsaid() {
  seen=0
  i=$((uses + $(word 7) + $1 * $(word 8)))
  for v in $(words "$i" "$(word 8)"); do
    if [ "$v" != 0 ]; then
      cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
      put "$tmp/bad.core" "$i" 0
      [ "$(broken "$tmp/bad.core")" = - ] || seen=$((seen + 1))
    fi
    i=$((i + 1))
  done
  echo "$seen"
}
is "what a value is" " $(unsaid 1)" " 9"
is "how long a slice is" " $(unsaid 2)" " 1"
is "how long the slices in a buffer are" " $(unsaid 3)" " 2"
echo PASS
