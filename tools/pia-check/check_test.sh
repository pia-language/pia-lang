#!/bin/sh
# pia-check on the core files piac writes: a proved module is covered; a goal
# that failed, was not raised or was raised for another rule is noticed, as is
# a function that rests on what proves nothing and a goal that assumes what
# comes later; what a call promises, what the function's own contract asks for,
# what a goal proved and what a loop's goals prove of each iteration are
# counted, and are not where the file does not bear them out; and a file that
# is cut short or is not one is refused. facts_test.sh and loops_test.sh hold
# the rest, since one test of all of them took over a minute on macOS (#2453).
set -eu
. "$1"
piac=$2
check=$3
src=$4
theory=$5
core=$tmp/good.core

"$piac" --verify --core-file="$core" "$src" >"$tmp/report" || fail "piac"
expect 0 "$core" "coverage checked"
expect 0 "$core" "order checked"
expect 0 "$core" "5 facts that goals assume are what the contract of a function called promises"
expect 0 "$core" "10 more say nothing, name a value, or say what a function in a specification means"
expect 0 "$core" "4 more say what a goal of the same operation, or of one in it, proved"
expect 0 "$core" "6 more are a loop's invariant, what its variable is after it, or what an abort gives"
expect 0 "$core" "11 more say what the function's own contract asks of its callers"
expect 0 "$core" "4 functions by their own goals"
expect 0 "$core" "1 by the proof of the generic they come from"

# A theory over types is searched for a one-point model, which is a question
# about it and no function's goal.
"$piac" --verify --core-file="$tmp/theory.core" "$theory" >"$tmp/report" ||
  fail "piac, on the theory"
expect 0 "$tmp/theory.core" "coverage checked"

# The lemma assumes the theory's two axioms, and the file states each once.
# One that is stated by the name of no axiom bears no fact out, nor does one
# that says something else.
laws() {
  expect 0 "$1" "$2 more are axioms"
}
core=$tmp/theory.core
laws "$core" 2
fns=$(word 1)
facts=$(word 6)
terms=$((9 + 6 * fns + 7 * $(word 2) + 5 * $(word 3)))
term=$((terms + 3 * $(word 4) + $(word 5) + facts))
axiom=$((term + 2 * facts))
f=0
while [ "$(word $((9 + fns + f)))" != 9 ]; do f=$((f + 1)); done
e=$(word $((9 + 5 * fns + f - 1)))
for x in "$e" $((e + 1)); do
  cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
  put "$tmp/bad.core" $((axiom + x)) "$(word 9)"
  laws "$tmp/bad.core" 1
  cp "$core" "$tmp/bad.core"
  put "$tmp/bad.core" $((term + x)) "$(word $((term + 2 * e + 1 - x)))"
  laws "$tmp/bad.core" 1
done
core=$tmp/good.core

fns=$(word 1)
ops=$(word 2)
goals=$(word 3)
[ "$goals" -gt 0 ] || fail "no goals"
terms=$(word 4)
args=$(word 5)
facts=$(word 6)
kind=$((9 + 6 * fns + 7 * ops))
proved=$((kind + goals))

# Each contract goal in turn: not proved, and raised for a rule there is
# none of, which is as if it had not been raised.
tried=0
g=0
while [ "$g" -lt "$goals" ]; do
  if [ "$(word $((kind + g)))" -le 4 ]; then
    cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
    put "$tmp/bad.core" $((proved + g)) 1
    expect 1 "$tmp/bad.core" "is missing or not proved"
    cp "$core" "$tmp/bad.core"
    put "$tmp/bad.core" $((kind + g)) 77
    expect 1 "$tmp/bad.core" "is missing or not proved"
    tried=$((tried + 1))
  fi
  g=$((g + 1))
done
[ "$tried" = 6 ] || fail "$tried contract goals, not 6"

# How a function is settled: an instance whose proof did not hold, a call of
# a function that proves nothing, and a way there are no rules for.
how=$((9 + fns))
why=$((9 + 2 * fns))
f=0
instances=0
while [ "$f" -lt "$fns" ]; do
  if [ "$(word $((how + f)))" = 1 ]; then
    d=0
    while [ "$(word $((9 + d)))" != "$(word $((why + f)))" ]; do d=$((d + 1)); done
    cp "$core" "$tmp/bad.core"
    put "$tmp/bad.core" $((how + d)) 5
    expect 1 "$tmp/bad.core" "total: func.call size<u8>: nothing proves"
    cp "$core" "$tmp/bad.core"
    put "$tmp/bad.core" $((how + f)) 5
    expect 1 "$tmp/bad.core" "total: func.call size<u8>: nothing proves"
    instances=$((instances + 1))
  fi
  cp "$core" "$tmp/bad.core"
  put "$tmp/bad.core" $((how + f)) 12
  expect 1 "$tmp/bad.core" ": "
  if [ "$f" = 0 ]; then
    expect 1 "$tmp/bad.core" "settled in a way the rules do not know"
    # It names no proof, so it cannot rest on one.
    put "$tmp/bad.core" "$how" 1
    expect 1 "$tmp/bad.core" "the proof it rests on is not in the file"
  fi
  f=$((f + 1))
done
[ "$instances" = 1 ] || fail "$instances instances, not 1"

# What goals assume. Each fact in turn said to be from an operation after
# any the function has is refused, and from its last operation is noticed
# where a goal before that one assumes it.
sort=$((kind + 5 * goals + terms))
before=$((kind + 5 * goals + 3 * terms + args))
from=$((before + 2 * facts))
[ "$facts" -gt 0 ] || fail "no facts"
f=0
x=0
start=0
later=0
while [ "$f" -lt "$fns" ]; do
  end=$(word $((9 + 3 * fns + f)))
  xend=$(word $((9 + 5 * fns + f)))
  # No goal assumes the facts of a contract, or of what a function means:
  # calls are held to them.
  [ "$(word $((how + f)))" -lt 7 ] || x=$xend
  while [ "$x" -lt "$xend" ]; do
    cp "$core" "$tmp/bad.core"
    put "$tmp/bad.core" $((from + x)) 200
    expect 1 "$tmp/bad.core" "a goal assumes a fact from a later operation"
    cp "$core" "$tmp/bad.core"
    put "$tmp/bad.core" $((from + x)) $((end - start))
    if ! "$check" "$tmp/bad.core" >/dev/null; then
      expect 1 "$tmp/bad.core" "a goal assumes a fact from a later operation"
      later=$((later + 1))
    fi
    x=$((x + 1))
  done
  start=$end
  f=$((f + 1))
done
[ "$later" -gt 0 ] || fail "no fact moved to a later operation was noticed"

# What a call promises. `clip` has the first contracts in the file, at the
# width of its own integers and at that total reads it at: what its three
# parameters' types say, what it asks for, its result's range and value, what it ensures, and that its
# result is new. One that asks for what the caller did not prove bears out
# one fact fewer of its call, and so does one that does not say another.
promises() {
  expect 0 "$tmp/bad.core" "$1 facts that goals assume are what the contract"
}
term=$((before + facts))
axiom=$((before + 3 * facts))
none=$(word "$axiom")
f=0
while [ "$(word $((how + f)))" != 7 ]; do f=$((f + 1)); done
f=$((f + 1))
base=$(word $((9 + 5 * fns + f - 1)))
xend=$(word $((9 + 5 * fns + f)))
clauses=
x=$base
while [ "$x" -lt "$xend" ]; do
  [ "$(word $((axiom + x)))" = "$none" ] || clauses="$clauses $x"
  x=$((x + 1))
done
# shellcheck disable=SC2086
set -- $clauses
[ $# = 8 ] || fail "$# clauses in the contract of clip, not 8"
shift 3
cp "$core" "$tmp/bad.core"
put "$tmp/bad.core" $((term + $1)) "$(word $((term + $5)))"
promises 4
for x in "$2" "$3" "$4"; do
  cp "$core" "$tmp/bad.core"
  put "$tmp/bad.core" $((axiom + x)) "$none"
  promises 4
done

# `total` is the last function with goals of its own, and calls clip. When the
# goal of clip's precondition assumes what the call promises, or a fact before
# the call reads its result, no promise of that call is borne out, and only
# those of the call of size are left.
total=0
while [ "$(word $((how + total + 1)))" = 0 ]; do total=$((total + 1)); done
xs=$(word $((9 + 5 * fns + total - 1)))
g=0
while [ "$(word $((kind + g)))" != 0 ] || [ "$(word $((kind + 3 * goals + g)))" = 0 ] ||
  [ "$g" -lt "$(word $((9 + 6 * fns + 3 * ops + $(word $((9 + 3 * fns + total - 1))))))" ]; do
  g=$((g + 1))
done
last=$(word $((kind + 3 * goals + g)))
call=$(word $((from + xs + last)))
x=$((xs + last))
while [ "$(word $((from + x + 1)))" = "$call" ]; do x=$((x + 1)); done
cp "$core" "$tmp/bad.core"
put "$tmp/bad.core" $((kind + 3 * goals + g)) $((x + 1 - xs))
promises 2
cp "$core" "$tmp/bad.core"
put "$tmp/bad.core" $((term + xs + last - 1)) "$(word $((term + x)))"
promises 2

# The first facts that leave the chain total's others are in name what the
# goal of a load reads: the array's length, after the index. Two values for
# one name are not both borne out.
names() {
  expect 0 "$tmp/bad.core" "$1 more say nothing, name a value"
}
x=$xs
while [ "$(word $((before + x)))" = $((x - xs)) ]; do x=$((x + 1)); done
cp "$core" "$tmp/bad.core"
put "$tmp/bad.core" $((term + x + 1)) "$(word $((term + x)))"
names 9

# What total may assume where it starts is what its contract, the last row
# but the ten on what a division gives, five at each of two widths,
# says of its length: that it is one, and that it is at most 1000. A clause
# that is not there, or says it of the result, bears out one fact fewer.
own() {
  expect 0 "$tmp/bad.core" "$1 more say what the function's own contract asks"
}
x=$(word $((9 + 6 * fns - 12)))
for e in "$x" $((x + 1)); do
  cp "$core" "$tmp/bad.core"
  put "$tmp/bad.core" $((axiom + e)) "$none"
  own 10
  cp "$core" "$tmp/bad.core"
  put "$tmp/bad.core" $((term + e)) "$(word $((term + x + 2)))"
  own 10
done

# Its two loads read elements that are in the range the contract says any
# element of the buffer is in: not when it says so of the length, or of
# what the call makes, the last clause.
e=$(($(word $((9 + 6 * fns - 11))) - 2))
for t in $((x + 1)) $((e + 1)); do
  cp "$core" "$tmp/bad.core"
  put "$tmp/bad.core" $((term + e)) "$(word $((term + t)))"
  own 9
done
cp "$core" "$tmp/bad.core"
put "$tmp/bad.core" $((axiom + e)) "$none"
own 9

# What the goals that a sum does not overflow and that an index is in bounds
# proved are facts after them, and one is on the compiler's word when its goal
# was not proved. The other two are
# what the loop's invariant says of the values it starts with.
tried=0
g=0
while [ "$g" -lt "$goals" ]; do
  if [ "$(word $((kind + g)))" -gt 4 ]; then
    cp "$core" "$tmp/bad.core"
    put "$tmp/bad.core" $((proved + g)) 1
    expect 0 "$tmp/bad.core" "coverage checked"
    case $out in *"3 more say what a goal of the same"*) tried=$((tried + 1)) ;; esac
  fi
  g=$((g + 1))
done
[ "$tried" = 2 ] || fail "$tried goals of another kind proved a fact, not 2"

# The invariant is a fact in the loop and after it, since its goal on entry
# asks for it of the first values and its other goal of the ones an iteration
# leaves. It is not when either asks for nothing, or the first for the second's:
# what is left is what the loop's variable is after it, and the ranges of the
# value in it, which the file says what the loop does to.
rounds() {
  expect 0 "$tmp/bad.core" "${1:-4} more are a loop's invariant"
}
asks=$((kind + 4 * goals))
g=0
while [ "$(word $((kind + g)))" != 2 ]; do g=$((g + 1)); done
[ "$(word $((kind + g + 1)))" = 2 ] || fail "the invariant has one goal"
for e in "$g" $((g + 1)); do
  cp "$core" "$tmp/bad.core"
  put "$tmp/bad.core" $((asks + e)) 0
  rounds
done
cp "$core" "$tmp/bad.core"
put "$tmp/bad.core" $((asks + g)) "$(word $((asks + g + 1)))"
rounds

# After the loop its variable is where it ends, or where it starts if that is
# no less. Those are the third and second facts from the last of the loop's:
# neither with steps of no length, nor when the fact before them reads the
# variable, as the one after them does. With steps of four some number is as
# they say, so they count, and with either the invariant does not: an iteration
# of the code goes one further.
x=$(($(word $((9 + 5 * fns + total))) - 1))
while [ "$(word $((from + x)))" != "$(word $((from + x - 1)))" ]; do x=$((x - 1)); done
one="smt.bv.constant value=#smt.bv<1> : !smt.bv<132>"
as_other "$one" "$(echo "$one" | sed 's/<1>/<0>/')"
rounds 3
expect 0 "$tmp/bad.core" "3 more are taken on the compiler's word"
LC_ALL=C sed "s/<1>/<4>/g" "$core" >"$tmp/bad.core"
rounds
expect 0 "$tmp/bad.core" "2 more are taken on the compiler's word"
cp "$core" "$tmp/bad.core"
put "$tmp/bad.core" $((term + x - 3)) "$(word $((term + x)))"
expect 0 "$tmp/bad.core" "2 more are taken on the compiler's word"

# A fact that follows itself, and a term of no sort.
cp "$core" "$tmp/bad.core"
put "$tmp/bad.core" "$before" 1
expect 1 "$tmp/bad.core" "a goal assumes a fact from a later operation"
cp "$core" "$tmp/bad.core"
put "$tmp/bad.core" "$sort" 9999
expect 2 "$tmp/bad.core" "not a core file"

# An index out of range, a file cut short, and other files.
cp "$core" "$tmp/bad.core"
put "$tmp/bad.core" 9 9999
expect 2 "$tmp/bad.core" "not a core file"

# The code: an operand is a value made before its operation, and what the
# operations of a function make are its values.
code=$((before + 4 * facts))
row=$((code + 3 * fns))
operands=$((row + 8 * ops))
o=0
while [ "$(word $((row + 4 * ops + o)))" = 0 ]; do o=$((o + 1)); done
there=$(word "$code")
[ "$o" = 0 ] || there=$(word $((row + 3 * ops + o - 1)))
code_with() {
  cp "$core" "$tmp/bad.core"
  put "$tmp/bad.core" "$1" "$2"
  expect "$3" "$tmp/bad.core" "$4"
}
code_with "$operands" $((there - 1)) 0 "coverage checked"
code_with "$operands" "$there" 2 "not a core file"
code_with "$code" $(($(word "$code") + 1)) 2 "not a core file"
code_with $((code + fns)) $(($(word $((code + fns))) + 1)) 2 "not a core file"
code_with $((row + 2 * ops)) $(($(word $((row + 2 * ops))) + 1)) 2 "not a core file"
code_with $((row + 3 * ops)) $(($(word $((row + 3 * ops))) + 1)) 2 "not a core file"
code_with "$row" 9999 2 "not a core file"
code_with $((operands + $(word 7))) 9999 2 "not a core file"
head -c 100 "$core" >"$tmp/short.core"
expect 2 "$tmp/short.core" "not a core file"
expect 2 "$src" "not a core file"
expect 2 "$tmp/none.core" "cannot be read"

# The file needs every goal, decided.
if "$piac" --verify --verify-only=total --core-file="$tmp/x" "$src" 2>/dev/null; then
  fail "--core-file with --verify-only"
fi
echo PASS
