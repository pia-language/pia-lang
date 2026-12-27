#!/bin/sh
# pia-check on the core files piac writes: a proved module is covered; a
# goal that failed, was not raised or was raised for another rule is
# noticed, as is a function that rests on what proves nothing and a goal that
# assumes what comes later; what a call promises is counted, and is not where
# the contract, the path or the proof before it does not bear it out, as is
# what a function in a specification means, where that and what it asks for
# say so, under a quantifier too, a name that is given one value or a range, what a goal proved, what a loop's
# goals prove of each iteration, by the names it has for what a call in it
# gives, the ranges it keeps values in, with an invariant or none, what its
# variable is after it, or that its condition is false there, what an `abort` gives, what the
# values stored in a buffer give, or the buffer it is a part of, what the function's own contract asks for, by
# the names its goals have for parts of it, and which of two numbers is the
# greater, and how great a number that is worked out may be; goals are proved
# again by its own solver where they follow by logic, equality, sums and instances; and a file that is
# cut short or is not one is refused; and which goals ask what the code says is
# counted, in loops and of bounds too, but not where a term, a length, an operand
# or a question is another's.
set -eu
piac=$1
check=$2
src=$3
theory=$4
meaning=$5
cells=$6
calls=$7
ranges=$8
elements=$9
division=${10}
names=${11}
nested=${12}
sizes=${13}
told=${14}
whiles=${15}
carried=${16}
slices=${17}
inner=${18}
aborts=${19}
made=${20}
reread=${21}
held=${22}
asked=${23}
views=${24}
counted=${25}
assumed=${26}
solved=${27}
summed=${28}
quantified=${29}
worked=${30}
indexed=${31}
followed=${32}
raised=${33}
reached=${34}
called=${35}
kept=${36}
tmp=${TEST_TMPDIR:-$(mktemp -d)}
core=$tmp/good.core

fail() {
  echo "FAIL: $1" >&2
  exit 1
}
# judge <file>: what the rules say of it. A fact that no rule bears out counts
# as taken on the compiler's word here, though the solver may prove it from the
# facts before it, which has a test of its own at the end.
judge() {
  status=0
  out=$("$check" "$1") || status=$?
  out=$(printf '%s\n' "$out" | awk '
    / more follow from the facts before them/ { n = $1; next }
    / more are taken on the compiler/ { $1 += n }
    { print }')
}
# expect <status> <file> <words of the output>
expect() {
  judge "$2"
  [ "$status" = "$1" ] || fail "$2: status $status, not $1: $out"
  case $out in *"$3"*) ;; *) fail "$2: no '$3' in: $out" ;; esac
}
# word <n>: the file's nth big-endian word, after its first 8 bytes.
word() {
  od -An -v -tu1 -j $((8 + 4 * $1)) -N 4 "$core" |
    awk 'NF { print (($1 * 256 + $2) * 256 + $3) * 256 + $4 }'
}
# put <file> <n> <value>: sets that word.
put() {
  # shellcheck disable=SC2059
  printf "$(printf '\\%03o' $(($3 >> 24 & 255)) $(($3 >> 16 & 255)) \
    $(($3 >> 8 & 255)) $(($3 & 255)))" |
    dd of="$1" bs=1 seek=$((8 + 4 * $2)) conv=notrunc 2>/dev/null
}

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
  put "$tmp/bad.core" $((how + f)) 10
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
# value in it, which the file says what the loop does to. The last case gives
# that value another start, so one of the two ranges does not stand.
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
rounds 3

# After the loop its variable is where it ends, or where it starts if that is
# no less. Those are the third and second facts from the last of the loop's:
# not the one with steps of another length, or of none, nor either when the
# fact before them reads the variable, as the one after them does.
x=$(($(word $((9 + 5 * fns + total))) - 1))
while [ "$(word $((from + x)))" != "$(word $((from + x - 1)))" ]; do x=$((x - 1)); done
for n in 0 2; do
  LC_ALL=C sed "s/<1>/<$n>/g" "$core" >"$tmp/bad.core"
  rounds 5
done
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
row=$((code + 2 * fns))
operands=$((row + 5 * ops))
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

# What a function in a specification means: `sum` has a range, six clauses
# with what it asks for, a postcondition and a definition. A fact is counted
# when one says it, so another clause in the place of the definition bears
# out fewer, and so does each thing asked for that no call meets.
core=$tmp/meaning.core
"$piac" --verify --core-file="$core" "$meaning" >"$tmp/report" ||
  fail "piac, on the meaning"
expect 0 "$core" "48 more say nothing, name a value, or say what a function in a specification means"
fns=$(word 1)
how=$((9 + fns))
term=$((9 + 6 * fns + 7 * $(word 2) + 5 * $(word 3) + 3 * $(word 4) + $(word 5) + $(word 6)))
f=0
while [ "$(word $((how + f)))" != 8 ]; do f=$((f + 1)); done
base=$(word $((9 + 5 * fns + f - 1)))
last=$(($(word $((9 + 5 * fns + f))) - 1))
[ $((last - base)) = 8 ] || fail "$((last - base + 1)) clauses in what sum means, not 9"
cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
put "$tmp/bad.core" $((term + last)) "$(word $((term + base)))"
expect 0 "$tmp/bad.core" "facts that goals assume"
case $out in *"48 more say nothing"*) fail "the definition of sum is not read" ;; esac
x=$((base + 1))
while [ "$x" -lt $((last - 1)) ]; do
  cp "$core" "$tmp/bad.core"
  put "$tmp/bad.core" $((term + x)) "$(word $((term + last)))"
  expect 0 "$tmp/bad.core" "facts that goals assume"
  case $out in *"48 more say nothing"*) fail "clause $((x - base)) of sum is not asked for" ;; esac
  x=$((x + 1))
done

# What it asks of a literal, that it is in the range of its type, no fact
# says: it is right in itself. With another number for the range's end it is
# only where that is no less, which one that is below 0 is not known to be.
# One that starts with 0 is read as a number, not compared digit by digit.
ends() {
  LC_ALL=C sed "s/<18446744073709551615>/<$1>/g" "$core" >"$tmp/bad.core"
  expect 0 "$tmp/bad.core" "$2 more say nothing, name a value"
}
ends 98446744073709551615 48
ends 08446744073709551615 48
ends 00000000000000000000 46
ends -8446744073709551615 44

# A formula that calls two functions for every value of a variable says there
# what both mean: one fact, with each of their clauses in it. It is not borne
# out where one of the two does not mean that, where it is under another
# quantifier, or where one asks for what the formula does not have.
"$piac" --verify --no-lint --core-file="$core" "$nested" >/dev/null ||
  fail "piac, on the nested"
expect 0 "$core" "0 more are taken on the compiler's word"
for q in "exists weight=0 : i32 binds=1" "forall weight=0 : i32 binds=2"; do
  LC_ALL=C sed "s/forall weight=0 : i32 binds=1/$q/g" "$core" >"$tmp/bad.core"
  expect 0 "$tmp/bad.core" "
1 more are taken on the compiler's word"
done
fns=$(word 1)
how=$((9 + fns))
term=$((9 + 6 * fns + 7 * $(word 2) + 5 * $(word 3) + 3 * $(word 4) + $(word 5) + $(word 6)))
f=0
tried=0
while [ "$tried" -lt 7 ]; do
  if [ "$(word $((how + f)))" = 8 ]; then
    x=$(word $((9 + 5 * fns + f - 1)))
    last=$(($(word $((9 + 5 * fns + f))) - 1))
    while [ "$x" -lt "$last" ]; do
      cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
      put "$tmp/bad.core" $((term + x)) "$(word $((term + last)))"
      expect 0 "$tmp/bad.core" "facts that goals assume"
      ! echo "$out" | grep -q "^0 more are taken" ||
        fail "clause $x is not read under a quantifier"
      tried=$((tried + 1))
      x=$((x + 1))
    done
  fi
  f=$((f + 1))
done
[ "$tried" = 7 ] || fail "$tried clauses under a quantifier, not 7"

# A definition with a quantifier of its own, at each value of the variables of
# two others: its variable stands apart from both, which its arguments read, so
# not when it is the variable of one of them.
core=$tmp/inner.core
"$piac" --verify --no-lint --core-file="$core" "$inner" >/dev/null ||
  fail "piac, on the inner"
expect 0 "$core" "4 more say nothing, name a value, or say what"
expect 0 "$core" "
0 more are taken on the compiler's word"
terms=$(word 4)
column=$((9 + 6 * $(word 1) + 7 * $(word 2) + 5 * $(word 3)))
strings=$((column + 3 * terms + $(word 5) + 4 * $(word 6)))
strings=$((strings + 2 * $(word 1) + 5 * $(word 2) + $(word 7) + 3 * $(word 8)))
text=$((8 + 4 * (strings + $(word 0))))
# variable <n>: the first term that is the variable `bound <n>`.
variable() {
  from=$(($(LC_ALL=C grep -abo "bound $1" "$core" | head -n 1 | cut -d: -f1) - text))
  s=0
  while [ "$(word $((strings + s)))" -le "$from" ]; do s=$((s + 1)); done
  t=0
  while [ "$(word $((column + t)))" != "$s" ]; do t=$((t + 1)); done
  echo "$t"
}
args=$((column + 3 * terms))
last=$(word $((column + 2 * terms + $(word $((9 + 4 * $(word 1) + 1))) - 1)))
own=$(variable 2)
for other in 0 1; do
  to=$(variable "$other")
  cp "$core" "$tmp/bad.core"
  a=0
  while [ "$a" -lt "$last" ]; do
    [ "$(word $((args + a)))" != "$own" ] || put "$tmp/bad.core" $((args + a)) "$to"
    a=$((a + 1))
  done
  expect 0 "$tmp/bad.core" "3 more say nothing, name a value, or say what"
done

# The definition of a function given a loaded element holds where the element
# is in the parameter's range, which is as wide as the elements' or wider.
"$piac" --verify --no-lint --core-file="$core" "$cells" >/dev/null
range() {
  LC_ALL=C sed "s/<65535>/<$1>/g" "$core" >"$tmp/bad.core"
  expect 0 "$tmp/bad.core" "$2 more say nothing, name a value"
}
range 65535 7
range 10000 7
range 00255 7
range 00254 6
range -9999 6

# Every fact that the calls of calls.pia give is one that the contract or the
# meaning of the function called states, and what its divisions give is stated
# once too: nothing is left.
"$piac" --verify --no-lint --core-file="$core" "$calls" >/dev/null ||
  fail "piac, on the calls"
expect 0 "$core" "25 facts that goals assume are what the contract of a function called promises"
expect 0 "$core" "29 more say nothing, name a value, or say what a function in a specification means"
# Its divisions and loads are by numbers that intervals decide: the file says
# what those goals ask too, so what they proved is no longer left.
expect 0 "$core" "14 more say what a goal of the same operation, or of one in it, proved"
expect 0 "$core" "0 more are taken on the compiler's word"
# That 77 is not 0, and 23 no less than 0 and less than 24, are right as they
# stand, and are not with another number in the place of one of them. What a
# division gives is asked of a divisor that is not negative too.
stand() {
  LC_ALL=C sed "s/<$1>/<$2>/g" "$core" >"$tmp/bad.core"
  expect 0 "$tmp/bad.core" "$3 more say nothing, name a value"
}
stand 77 99 29
stand 77 -1 23
stand 77 00 27
stand 77 -0 21
stand 23 24 28
stand 23 -1 28
stand 24 23 28
# The last five rows that say what a function means say what a division gives:
# of any numbers, that the quotient and the remainder make up the one divided;
# of ones that are not negative, with a divisor over 0, what each comes to; and
# both, where only a condition says that the divisor is not 0. The third says
# all that the first two do, for the divisions here: with those two gone, or
# with that one gone, nothing is left, until a clause of one that stays goes or
# says what another does.
fns=$(word 1)
how=$((9 + fns))
facts=$(word 6)
term=$((9 + 6 * fns + 7 * $(word 2) + 5 * $(word 3) + 3 * $(word 4) + $(word 5) + facts))
axiom=$((term + 2 * facts))
none=$(word "$axiom")
f=$((fns - 1))
while [ "$(word $((how + f)))" != 8 ]; do f=$((f - 1)); done
f=$((9 + 5 * fns + f - 5))
any=$(word "$f")
positive=$(word $((f + 1)))
either=$(word $((f + 2)))
end=$(word $((f + 3)))
[ "$((positive - any)) $((either - positive)) $((end - either))" = "1 4 4" ] ||
  fail "what a division gives has not 1, 4 and 4 clauses"
cp "$core" "$tmp/parts.core" && chmod u+w "$tmp/parts.core"
cp "$tmp/parts.core" "$tmp/whole.core"
x=$any
while [ "$x" != "$end" ]; do
  if [ "$x" -lt "$either" ]; then without=whole; else without=parts; fi
  put "$tmp/$without.core" $((axiom + x)) "$none"
  x=$((x + 1))
done
# read_clause <file> <n> <word> <other>: every fact is taken, until that word of the
# nth clause is another.
read_clause() {
  expect 0 "$tmp/$1.core" "0 more are taken on the compiler's word"
  cp "$tmp/$1.core" "$tmp/bad.core"
  put "$tmp/bad.core" $(($3 + $2)) "$4"
  expect 0 "$tmp/bad.core" "facts that goals assume"
  ! echo "$out" | grep -q "^0 more are taken" ||
    fail "clause $(($2 - any + 1)) of a division is not read"
}
read_clause parts "$any" "$axiom" "$none"
for x in "$positive" $((positive + 1)) $((positive + 2)); do
  read_clause parts "$x" "$term" "$(word $((term + either - 1)))"
done
for x in "$either" $((either + 1)) $((either + 2)); do
  read_clause whole "$x" "$term" "$(word $((term + end - 1)))"
done

# What a division of any other numbers gives is asked of ones that are more
# than the least of the width, which their type's range says, being narrower:
# not when it says no more than what is asked for.
core=$tmp/division.core
"$piac" --verify --no-lint --core-file="$core" "$division" >/dev/null ||
  fail "piac, on division"
least() {
  LC_ALL=C sed "s/<-147573952589676412927>/<$1>/g" "$core" >"$tmp/bad.core"
  expect 0 "$tmp/bad.core" "$2 more say nothing, name a value"
}
least -147573952589676412927 6
least -147573952589676412926 6
least 1475739525896764129270 1

# No goal asks that a loop keeps a number in its type's range. The facts of its
# goals say it of what the loop starts with and of what an iteration leaves:
# not when the first's range is the wider, or the literal is not in it.
core=$tmp/ranges.core
"$piac" --verify --core-file="$core" "$ranges" >"$tmp/report" ||
  fail "piac, on ranges"
expect 0 "$core" "7 more are a loop's invariant"
expect 0 "$core" "0 more are taken on the compiler's word"
kept() {
  LC_ALL=C sed "s/<$1>/<$2>/g" "$core" >"$tmp/bad.core"
  expect 0 "$tmp/bad.core" "$3 more are taken on the compiler's word"
}
kept 17 18 0
kept 4294967290 4294967299 2
kept 17 -7 2

# What a function reads of a buffer that it wrote is in the type's range, by
# each value stored: not when one is not, on whichever path it was stored.
core=$tmp/elements.core
"$piac" --verify --core-file="$core" "$elements" >"$tmp/report" ||
  fail "piac, on elements"
stored() {
  LC_ALL=C sed "s/<$1>/<$2>/g" "$core" >"$tmp/bad.core"
  expect 0 "$tmp/bad.core" "$3 more say of an element of a buffer what each value stored there is"
}
stored 23 99 4
stored 23 -1 3
stored 77 99 4
stored 77 -1 3
stored 41 -1 3
# Nor does the definition of a function in a specification hold of it then.
expect 0 "$core" "28 more say nothing, name a value"
LC_ALL=C sed "s/<55>/<-1>/g" "$core" >"$tmp/bad.core"
expect 0 "$tmp/bad.core" "27 more say nothing, name a value"
# Nor is one of a buffer that a call gave back when the contract of the
# function called, the first in the file, does not say it of that one: its
# last clause but one, after the one on the buffer it is given.
fns=$(word 1)
facts=$(word 6)
term=$((9 + 6 * fns + 7 * $(word 2) + 5 * $(word 3) + 3 * $(word 4) + $(word 5) + facts))
axiom=$((term + 2 * facts))
f=0
while [ "$(word $((9 + fns + f)))" != 7 ]; do f=$((f + 1)); done
x=$(($(word $((9 + 5 * fns + f))) - 2))
for w in $term $axiom; do
  cp "$core" "$tmp/bad.core"
  put "$tmp/bad.core" $((w + x)) "$(word $((w + x - 1)))"
  expect 0 "$tmp/bad.core" "3 more say of an element of a buffer"
done

# How great a number may be that a mask, a shift, a quotient, a remainder, a
# sum or a condition makes, by what it is made of: not where one of those is
# below 0, or gives a number that is too great, nor of a quotient by 0. So is
# a count that a loop keeps at a greatest one: not when it starts below 0, or
# what is added is.
core=$tmp/sizes.core
"$piac" --verify --no-lint --core-file="$core" "$sizes" >"$tmp/report" ||
  fail "piac, on sizes"
expect 0 "$core" "23 more say nothing, name a value"
expect 0 "$core" "3 more are a loop's invariant"
expect 0 "$core" "0 more are taken on the compiler's word"
for change in "63 -1 2" "128 999 2" "11 -1 3" "10 00 3" "87 00 2" "55 56 2" "21 -1 2" "200 201 2" "33 -1 1" "44 -1 1"; do
  left=${change##* } change=${change% *}
  LC_ALL=C sed "s/<${change% *}>/<${change#* }>/g" "$core" >"$tmp/bad.core"
  expect 0 "$tmp/bad.core" "
$left more are taken on the compiler's word"
done
# One that is no better known still fits, where the other of the two does.
LC_ALL=C sed "s/<15>/<-1>/g" "$core" >"$tmp/bad.core"
expect 0 "$tmp/bad.core" "0 more are taken on the compiler's word"
# And the two sums may wrap in a sort that has no bits to spare.
LC_ALL=C sed 's/!smt.bv<68>/!smt.bv<64>/g' "$core" >"$tmp/bad.core"
expect 0 "$tmp/bad.core" "3 more are taken on the compiler's word"

# What a function assumes of its own contract has names for what the calls in
# it return: not when the contract asks for something else, and not when the
# fact that says what the name is says something else.
core=$tmp/names.core
"$piac" --verify --no-lint --core-file="$core" "$names" >/dev/null ||
  fail "piac, on names"
expect 0 "$core" "15 more say what the function's own contract asks of its callers"
expect 0 "$core" "0 more are taken on the compiler's word"
fns=$(word 1)
term=$((9 + 6 * fns + 7 * $(word 2) + 5 * $(word 3) + 3 * $(word 4) + $(word 5) + $(word 6)))
# renamed <how> <n>: gives the nth row from the last of the last function of
# that kind, which is of `both`, the term of the row before it.
renamed() {
  f=$fns
  while f=$((f - 1)) && [ "$(word $((9 + fns + f)))" != "$1" ]; do :; done
  x=$(($(word $((9 + 5 * fns + f))) - $2))
  cp "$core" "$tmp/bad.core"
  put "$tmp/bad.core" $((term + x)) "$(word $((term + x - 1)))"
  expect 0 "$tmp/bad.core" "14 more say what the function's own contract asks of its callers"
}
renamed 7 6
renamed 0 14
# --require-facts refuses a file with a fact that no rule answers for, and
# names the function; it takes the good one, and the wrong flag not at all.
out=$("$check" --require-facts "$core") || fail "--require-facts, on names: $out"
status=0
out=$("$check" --require-facts "$tmp/bad.core") || status=$?
[ "$status" = 1 ] || fail "--require-facts: status $status, not 1: $out"
case $out in
*"both: "*": a goal assumes a fact on the compiler's word"*) ;;
*) fail "--require-facts names no function: $out" ;;
esac
status=0
"$check" --require-fact "$core" >/dev/null || status=$?
[ "$status" = 2 ] || fail "a flag it does not know: status $status, not 2"

# A loop's invariant that calls a function has a name for what the call gives,
# and its goals have the call: not when the fact that says what the name is
# says something else, as that it is itself. The goal on entry asks for the invariant where an
# element is in its type's range: not when the contract does not say that any
# is. Nor does the invariant in the loop stand when a call says what it is of.
core=$tmp/told.core
"$piac" --verify --no-lint --core-file="$core" "$told" >/dev/null ||
  fail "piac, on told"
expect 0 "$core" "6 more are a loop's invariant"
fns=$(word 1)
facts=$(word 6)
term=$((9 + 6 * fns + 7 * $(word 2) + 5 * $(word 3) + 3 * $(word 4) + $(word 5) + facts))
from=$((term + facts))
axiom=$((from + facts))
f=0
while [ "$(word $((9 + fns + f + 1)))" = 0 ]; do f=$((f + 1)); done
base=$(word $((9 + 5 * fns + f - 1)))
x=$((base + 16))
[ "$(word $((from + x)))" = 12 ] || fail "the 17th fact of mixed is not the invariant"
cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
ends=$((9 + 6 * fns + 7 * $(word 2) + 5 * $(word 3) + 2 * $(word 4)))
rows=$(word $((9 + 4 * fns + f - 1)))
# second <term>: where the file has the second argument of a term of mixed.
second() {
  echo $((ends + $(word 4) + $(word $((ends + rows + $1 - 1))) + 1))
}
is=$(second "$(word "$(second "$(word $((term + x - 1)))")")")
put "$tmp/bad.core" "$is" "$(word $((is - 1)))"
expect 0 "$tmp/bad.core" "5 more are a loop's invariant"
cp "$core" "$tmp/bad.core"
put "$tmp/bad.core" $((from + x)) 10
expect 0 "$tmp/bad.core" "5 more are a loop's invariant"
f=$fns
while f=$((f - 1)) && [ "$(word $((9 + fns + f)))" != 7 ]; do :; done
cp "$core" "$tmp/bad.core"
put "$tmp/bad.core" $((axiom + $(word $((9 + 5 * fns + f))) - 2)) "$(word $((axiom + base)))"
expect 0 "$tmp/bad.core" "4 more are a loop's invariant"

# After a `while` loop its condition is false, by what the file says the loop
# does: not when that is on another path, when a constant it reads in an
# iteration or has after the loop is none that the file lists, when an
# iteration leaves another value for one, when what a call in it gives is said
# outside the loop, or when the fact is of an iteration's own constants.
core=$tmp/whiles.core
"$piac" --verify --no-lint --core-file="$core" "$whiles" >/dev/null ||
  fail "piac, on whiles"
expect 0 "$core" "5 more are a loop's invariant"
expect 0 "$core" "0 more are taken on the compiler's word"
fns=$(word 1)
ops=$(word 2)
ends=$((9 + 6 * fns + 7 * ops + 5 * $(word 3) + 2 * $(word 4)))
args=$((ends + $(word 4)))
term=$((args + $(word 5) + $(word 6)))
from=$((term + $(word 6)))
rows=$(word $((9 + 4 * fns)))
o=0
while [ "$(word $((9 + 6 * fns + 4 * ops + o)))" = 0 ]; do o=$((o + 1)); done
said=$(word $((9 + 6 * fns + 4 * ops + o)))
# at <term>: where the file has the first argument of a term of find.
at() {
  echo $((args + $(word $((ends + rows + $1 - 1)))))
}
row=$(at $((said - 1)))
# instead <n> <value>: with that value for word n, the fact does not stand.
instead() {
  cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
  put "$tmp/bad.core" "$1" "$2"
  expect 0 "$tmp/bad.core" "4 more are a loop's invariant"
}
instead "$row" "$(word $((row + 1)))"
instead $((row + 4)) "$(word $((row + 5)))"
instead $((row + 7)) "$(word $((row + 4)))"
instead $((row + 6)) "$(word $((row + 4)))"
x=$(word $((9 + 5 * fns)))
for y in 9 12; do
  is=$(word $((term + x + y)))
  is=$(word $(($(at "$is") + 1)))
  [ "$(word "$(at "$is")")" = "$(word "$(at "$(word $((row + 3)))")")" ] ||
    fail "fact $y of find does not say what the call gives"
done
cp "$core" "$tmp/bad.core"
put "$tmp/bad.core" $((from + x + 9)) 1
put "$tmp/bad.core" $((from + x + 12)) 1
expect 0 "$tmp/bad.core" "4 more are a loop's invariant"
instead "$(at "$(word $((term + x + 24)))")" "$(word $((row + 2)))"

# The range of a value that a loop carries and no invariant names is what the
# file says of the loop gives: not when what the value starts as is out of it,
# or what an iteration leaves.
core=$tmp/carried.core
"$piac" --verify --no-lint --core-file="$core" "$carried" >/dev/null ||
  fail "piac, on carried"
expect 0 "$core" "3 more are a loop's invariant"
expect 0 "$core" "0 more are taken on the compiler's word"
for change in "23 -1" "41 -1" "77 -1" "100 256"; do
  LC_ALL=C sed "s/<${change% *}>/<${change#* }>/g" "$core" >"$tmp/bad.core"
  expect 0 "$tmp/bad.core" "2 more are a loop's invariant"
done
# states <op> <column> <value> <n>: with that value in the loop's last three
# columns, which are the term that says what it does, the last fact before it
# and the last one of an iteration, n of the three facts stand.
fns=$(word 1)
ops=$(word 2)
facts=$(word 6)
column=$((9 + 6 * fns + 4 * ops))
ends=$((9 + 6 * fns + 7 * ops + 5 * $(word 3) + 2 * $(word 4)))
args=$((ends + $(word 4)))
term=$((args + $(word 5) + facts))
states() {
  cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
  put "$tmp/bad.core" $((column + $2 * ops + $1)) "$3"
  expect 0 "$tmp/bad.core" "$4 more are a loop's invariant"
}
o=0
while [ "$(word $((column + o)))" = 0 ]; do o=$((o + 1)); done
again=$(word $((column + 2 * ops + o)))
# What each value starts as is a parameter in the `for` loop and in one of the
# `while` loop's two, whose range the facts before the loop have. An iteration
# leaves an element in the first, which a fact of it is of, and a difference in
# the second. Facts that a goal does not assume before the range give nothing.
states "$o" 0 0 2
states "$o" 1 0 2
states "$o" 1 "$again" 2
states "$o" 2 0 2
w=$((o + 1))
while [ "$(word $((column + w)))" = 0 ]; do w=$((w + 1)); done
states "$w" 0 0 1
states "$w" 1 0 2
states "$w" 1 "$(word $((column + 2 * ops + w)))" 1
states "$w" 2 0 2
# The difference is in range where the loop goes on, by its path and its
# condition: not on another path, or without the condition.
rows=$(word $((9 + 4 * fns)))
said=$(word $((column + w)))
row=$((args + $(word $((ends + rows + said - 2)))))
for a in 1 2; do
  cp "$core" "$tmp/bad.core"
  put "$tmp/bad.core" $((row + a)) "$(word $((row + 3)))"
  expect 0 "$tmp/bad.core" "2 more are a loop's invariant"
done
# The other's range is of a constant that is new there: not when a fact before
# the loop reads it, the only one there is.
x=$(word $((9 + 5 * fns)))
cp "$core" "$tmp/bad.core"
put "$tmp/bad.core" $((term + x)) "$(word $((term + x + 2)))"
expect 0 "$tmp/bad.core" "1 more are a loop's invariant"

# A precondition that is a `forall` asks for it of elements in their type's
# range, which holds of any, so what the call promises after it counts, and
# so does an invariant that the goal on entry asks for in that way; not when
# nothing says what that range is. The lengths of the slices that a call hands
# back and gives a new value are each matched to their own clause.
core=$tmp/slices.core
"$piac" --verify --no-lint --core-file="$core" "$slices" >/dev/null ||
  fail "piac, on slices"
expect 0 "$core" "6 facts that goals assume are what the contract of a function called promises"
expect 0 "$core" "5 more say what a goal of the same operation"
expect 0 "$core" "4 more are a loop's invariant"
expect 0 "$core" "0 more are taken on the compiler's word"
LC_ALL=C sed 's/cells/Cells/' "$core" >"$tmp/bad.core"
expect 0 "$tmp/bad.core" "4 facts that goals assume are what the contract of a function called promises"
expect 0 "$tmp/bad.core" "3 more say what a goal of the same operation"
expect 0 "$tmp/bad.core" "2 more are a loop's invariant"

# A value that an `abort` stands for, and the name a goal has for it, are each
# new, so their range can be met, and what the goal before proved counts: not
# where the range has no number in it, or an earlier fact reads the value.
core=$tmp/aborts.core
"$piac" --verify --no-lint --core-file="$core" "$aborts" >/dev/null ||
  fail "piac, on aborts"
expect 0 "$core" "2 more say nothing, name a value"
expect 0 "$core" "1 more say what a goal of the same operation"
expect 0 "$core" "1 more are a loop's invariant, what its variable is after it, or what an abort gives"
expect 0 "$core" "0 more are taken on the compiler's word"
LC_ALL=C sed 's/<0>/<99>/g;s/<255>/<98>/g' "$core" >"$tmp/bad.core"
expect 0 "$tmp/bad.core" "3 more are taken on the compiler's word"
term=$((9 + 6 * $(word 1) + 7 * $(word 2) + 5 * $(word 3) + 3 * $(word 4) + $(word 5) + $(word 6)))
cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
put "$tmp/bad.core" $((term + 3)) $(($(word $((term + 4))) - 1))
expect 0 "$tmp/bad.core" "0 more are a loop's invariant"
expect 0 "$tmp/bad.core" "2 more are taken on the compiler's word"

# What a function in a specification means is stated for each way that the
# goals have made its arguments, whatever they are where that needs no range,
# and so are the constants of the one target that a function is for.
core=$tmp/made.core
"$piac" --verify --no-lint --core-file="$core" "$made" >/dev/null ||
  fail "piac, on made"
expect 0 "$core" "0 more are taken on the compiler's word"
for clause in always ensures typed; do
  LC_ALL=C sed "s/$clause/x${clause#?}/" "$core" >"$tmp/bad.core"
  expect 0 "$tmp/bad.core" "facts that goals assume"
  ! echo "$out" | grep -q "^0 more are taken" ||
    fail "nothing on made rests on its '$clause' clauses"
done

# The elements of a buffer that a call gave are in their type's range too, and
# piac says twice that an index is within bounds, which the second time is
# borne out by the first: not when the first says something else.
core=$tmp/again.core
"$piac" --verify --no-lint --core-file="$core" "$reread" >/dev/null ||
  fail "piac, on again"
expect 0 "$core" "0 more are taken on the compiler's word"
LC_ALL=C sed 's/cells/xells/' "$core" >"$tmp/bad.core"
expect 0 "$tmp/bad.core" "7 more are taken on the compiler's word"
fns=$(word 1)
first=$(word $((9 + 5 * fns + 1)))
term=$((9 + 6 * fns + 7 * $(word 2) + 5 * $(word 3) + 3 * $(word 4) + $(word 5) + $(word 6) + first))
cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
put "$tmp/bad.core" $((term + 6)) "$(word $((term + 5)))"
expect 0 "$tmp/bad.core" "1 more are taken on the compiler's word"

# What a value of a recursive type is, and each that it holds: the last three
# rows, which are no more once the operator that says how deep one is is not
# the one that the goals read. Each clause is read, but two of a type with one
# constructor whose values nothing builds: its tag, and what a buffer is that
# is put in one.
core=$tmp/held.core
"$piac" --verify --no-lint --core-file="$core" "$held" >/dev/null ||
  fail "piac, on held"
expect 0 "$core" "0 more are taken on the compiler's word"
fns=$(word 1)
facts=$(word 6)
axiom=$((9 + 6 * fns + 7 * $(word 2) + 5 * $(word 3) + 3 * $(word 4) + $(word 5) + 3 * facts))
none=$(word "$axiom")
x=$(word $((9 + 5 * fns + fns - 4)))
[ "$((facts - x))" = 21 ] || fail "three recursive types have not 21 clauses"
unread=
while [ "$x" != "$facts" ]; do
  cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
  put "$tmp/bad.core" $((axiom + x)) "$none"
  judge "$tmp/bad.core"
  [ "$status" = 0 ] || fail "a clause of a recursive type gone"
  ! echo "$out" | grep -q "^0 more are taken" || unread="$unread $((facts - x))"
  x=$((x + 1))
done
[ "$unread" = " 14 9" ] || fail "clauses of recursive types not read:$unread"

# A function called in a contract with a number that might be out of its type
# promises what it does where that is in it, and what it asks for is known
# anywhere; and a definition may name others before the function it is of.
core=$tmp/asked.core
"$piac" --verify --no-lint --core-file="$core" "$asked" >/dev/null ||
  fail "piac, on asked"
expect 0 "$core" "0 more are taken on the compiler's word"

# A slice of a buffer has the elements it is a part of: not when what they are
# reads the slice, or when an earlier fact does.
core=$tmp/views.core
"$piac" --verify --no-lint --core-file="$core" "$views" >/dev/null ||
  fail "piac, on views"
expect 0 "$core" "2 more say of an element of a buffer"
expect 0 "$core" "0 more are taken on the compiler's word"
args=$((9 + 6 * $(word 1) + 7 * $(word 2) + 5 * $(word 3) + 3 * $(word 4)))
term=$((args + $(word 5) + $(word 6)))
cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
put "$tmp/bad.core" $((args + 74)) 29
expect 0 "$tmp/bad.core" "1 more say of an element of a buffer"
cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
put "$tmp/bad.core" $((term + 13)) 47
expect 0 "$tmp/bad.core" "1 more say of an element of a buffer"

# After a loop from 0 its variable is its end: not when no fact before says
# what it is where the loop does not run, that it met its end, or that this is
# no less than 0. That last, on entry, is the function's first fact.
core=$tmp/counted.core
"$piac" --verify --no-lint --core-file="$core" "$counted" >/dev/null ||
  fail "piac, on counted"
expect 0 "$core" "0 more are taken on the compiler's word"
have=$("$check" "$core" | sed -n "s/ more are a loop's invariant.*//p")
term=$((9 + 6 * $(word 1) + 7 * $(word 2) + 5 * $(word 3) + 3 * $(word 4) + $(word 5) + $(word 6)))
for x in 0 6 7; do
  cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
  put "$tmp/bad.core" $((term + x)) "$(word $((term + 1)))"
  got=$("$check" "$tmp/bad.core" | sed -n "s/ more are a loop's invariant.*//p")
  # The last two are themselves counted here.
  [ "$x" = 0 ] || got=$((got + 1))
  [ "$got" -lt "$have" ] || fail "a loop's end without fact $x: $got, not under $have"
done

# What an `assume` in the program says is counted apart from the compiler's
# word, and is no reason to refuse the file. It is the compiler's word when
# the fact has no name, or is from another operation than an assume.
core=$tmp/assumed.core
"$piac" --verify --no-lint --core-file="$core" "$assumed" >/dev/null ||
  fail "piac, on assumed"
expect 0 "$core" "1 more are what an assume in the program says, which nothing proves
0 more are taken on the compiler's word"
"$check" --require-facts "$core" >/dev/null || fail "--require-facts refuses an assume"
term=$((9 + 6 * $(word 1) + 7 * $(word 2) + 5 * $(word 3) + 3 * $(word 4) + $(word 5) + $(word 6)))
facts=$(word 6)
at=0
while [ "$(word $((term + facts + at)))" -eq 0 ] || [ "$(word $((term + 2 * facts + at)))" -eq "$(word $((term + 2 * facts)))" ]; do
  at=$((at + 1))
  [ "$at" -lt "$facts" ] || fail "no assume among the facts"
done
cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
put "$tmp/bad.core" $((term + 2 * facts + at)) "$(word $((term + 2 * facts)))"
expect 0 "$tmp/bad.core" "1 more are taken on the compiler's word"
"$check" --require-facts "$tmp/bad.core" >/dev/null && fail "--require-facts takes a fact with no name"

# Five goals follow by logic and equality, one of them by the size of a small
# number doubled, and are proved here again: not when their operators are others,
# nor that one without the fact that says how small, nor the goal about `twice`
# without the fact that its two arguments are the same or without what names each
# result.
core=$tmp/solved.core
"$piac" --verify --no-lint --core-file="$core" "$solved" >/dev/null ||
  fail "piac, on solved"
solves() {
  "$check" --solve "$1" | sed -n 's/ goals proved here again.*//p'
}
[ "$(solves "$core")" = 5 ] || fail "--solve proves $(solves "$core") goals, not 5"
# How many the graph solver proves: $2 of those of the core file $1, and with an
# operator that it does not know in the place of one that they need, as many as
# is said after the operator's name in each of the others.
graphs() {
  "$check" --solve "$1" | sed -n 's/ of all these goals proved by the graph solver.*//p'
}
graphed() {
  file=$1
  [ "$(graphs "$file")" = "$2" ] || fail "the graph solver proves $(graphs "$file") goals of $file, not $2"
  shift 2
  for op in "$@"; do
    LC_ALL=C sed "s/${op% *}/xxx$(echo "${op% *}" | cut -c4-)/g" "$file" >"$tmp/bad.core"
    [ "$(graphs "$tmp/bad.core")" = "${op#* }" ] ||
      fail "the graph solver proves $(graphs "$tmp/bad.core") goals without ${op% *}, not ${op#* }"
  done
}
graphed "$core" 4 "smt.not 0" "smt.eq 1"
expect 0 "$core" "coverage checked"
case $out in *"proved here again"*) fail "goals tried with no --solve" ;; esac
for op in "smt.not 0" "smt.eq 1"; do
  LC_ALL=C sed "s/${op% *}/xxx$(echo "${op% *}" | cut -c4-)/g" "$core" >"$tmp/bad.core"
  [ "$(solves "$tmp/bad.core")" = "${op#* }" ] ||
    fail "$(solves "$tmp/bad.core") goals proved without ${op% *}, not ${op#* }"
done
term=$((9 + 6 * $(word 1) + 7 * $(word 2) + 5 * $(word 3) + 3 * $(word 4) + $(word 5) + $(word 6)))
needed=0
x=0
while [ "$x" -lt "$(word 6)" ]; do
  cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
  put "$tmp/bad.core" $((term + x)) 0
  got=$(solves "$tmp/bad.core")
  [ "$got" = 5 ] || needed=$((needed + 1))
  x=$((x + 1))
done
[ "$needed" = 4 ] || fail "$needed facts are needed, not 4"

# Five goals follow by sums of what is known of numbers. Each of the operators
# that make them is needed: with one that the solver does not know, fewer are
# proved, and with no numbers or comparisons hardly any.
core=$tmp/summed.core
"$piac" --verify --no-lint --core-file="$core" "$summed" >/dev/null ||
  fail "piac, on summed"
[ "$(solves "$core")" = 5 ] || fail "--solve proves $(solves "$core") sums, not 5"
graphed "$core" 5 "smt.bv.cmp 0" "smt.bv.constant 1" "smt.bv.add 1" "smt.bv.neg 3" "smt.bv.mul 4"
for op in "smt.bv.cmp 0" "smt.bv.constant 1" "smt.bv.add 1" "smt.bv.neg 3" "smt.bv.mul 4"; do
  LC_ALL=C sed "s/${op% *}/xxx$(echo "${op% *}" | cut -c4-)/g" "$core" >"$tmp/bad.core"
  [ "$(solves "$tmp/bad.core")" = "${op#* }" ] ||
    fail "$(solves "$tmp/bad.core") goals proved without ${op% *}, not ${op#* }"
done

# Seven goals follow by instances of quantifiers, or by what a store gives. Each
# of the operators that make them is needed.
core=$tmp/quantified.core
"$piac" --verify --no-lint --core-file="$core" "$quantified" >/dev/null ||
  fail "piac, on quantified"
[ "$(solves "$core")" = 7 ] || fail "--solve proves $(solves "$core") instances, not 7"
graphed "$core" 7 "smt.forall 3" "smt.exists 5" "smt.array.select 1" "smt.array.store 6" "smt.implies 3" "smt.or 3"
for op in "smt.forall 3" "smt.exists 5" "smt.array.select 1" "smt.array.store 6" "smt.implies 3" "smt.or 3"; do
  LC_ALL=C sed "s/${op% *}/xxx$(echo "${op% *}" | cut -c4-)/g" "$core" >"$tmp/bad.core"
  [ "$(solves "$tmp/bad.core")" = "${op#* }" ] ||
    fail "$(solves "$tmp/bad.core") goals proved without ${op% *}, not ${op#* }"
done

# Eight functions of masks, shifts, quotients and products of two unknowns, with
# each of their goals.
core=$tmp/worked.core
"$piac" --verify --no-lint --core-file="$core" "$worked" >/dev/null ||
  fail "piac, on worked"
[ "$(solves "$core")" = 24 ] || fail "--solve proves $(solves "$core") of what operators make, not 24"
graphed "$core" 21 "smt.bv.and 18" "smt.bv.or 19" "smt.bv.xor 19" "smt.bv.shl 19" "smt.bv.ashr 18" "smt.bv.mul 18"
for op in "smt.bv.and 21" "smt.bv.or 22" "smt.bv.xor 22" "smt.bv.shl 22" "smt.bv.ashr 21" "smt.bv.mul 18"; do
  LC_ALL=C sed "s/${op% *}/xxx$(echo "${op% *}" | cut -c4-)/g" "$core" >"$tmp/bad.core"
  [ "$(solves "$tmp/bad.core")" = "${op#* }" ] ||
    fail "$(solves "$tmp/bad.core") goals proved without ${op% *}, not ${op#* }"
done

# Two indexes that are one number, remainders, products turned round and
# products that take more than 68 bits, with each of their goals.
core=$tmp/indexed.core
"$piac" --verify --no-lint --core-file="$core" "$indexed" >/dev/null ||
  fail "piac, on indexed"
[ "$(solves "$core")" = 14 ] || fail "--solve proves $(solves "$core") by whole numbers, not 14"
graphed "$core" 8 "smt.bv.mul 6" "smt.array.select 7"
for op in "smt.bv.sdiv 12" "smt.bv.mul 6" "smt.array.select 13" "smt.bv.add 10"; do
  LC_ALL=C sed "s/${op% *}/xxx$(echo "${op% *}" | cut -c4-)/g" "$core" >"$tmp/bad.core"
  [ "$(solves "$tmp/bad.core")" = "${op#* }" ] ||
    fail "$(solves "$tmp/bad.core") goals proved without ${op% *}, not ${op#* }"
done

# What Euclid's algorithm leaves is in its type's range, as a remainder: no rule
# says it, but the solver proves it from the facts before it and from what a
# division is made of. Each of the operators of that is needed, and so are facts
# before it.
core=$tmp/followed.core
"$piac" --verify --no-lint --core-file="$core" "$followed" >/dev/null ||
  fail "piac, on followed"
follows() {
  "$check" "$1" | sed -n 's/ more follow from the facts before them.*//p'
}
expect 0 "$core" "1 more are taken on the compiler's word"
[ "$(follows "$core")" = 1 ] || fail "$(follows "$core") facts follow, not 1"
"$check" --require-facts "$core" >/dev/null || fail "--require-facts refuses what follows"
for op in sdiv srem mul add; do
  LC_ALL=C sed "s/smt.bv.$op/xxx.bv.$op/g" "$core" >"$tmp/bad.core"
  [ "$(follows "$tmp/bad.core")" = 0 ] || fail "a fact follows without smt.bv.$op"
done
term=$((9 + 6 * $(word 1) + 7 * $(word 2) + 5 * $(word 3) + 3 * $(word 4) + $(word 5) + $(word 6)))
needed=0
x=0
while [ "$x" -lt "$(word 6)" ]; do
  cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
  put "$tmp/bad.core" $((term + x)) 0
  [ "$(follows "$tmp/bad.core")" = 1 ] || needed=$((needed + 1))
  x=$((x + 1))
done
[ "$needed" = 6 ] || fail "$needed facts are needed for what follows, not 6"

# Fourteen goals ask what the code says, and one of a product that its term may
# have no room for does not. Each stops counting when it asks for something else,
# and some do when an operation or an operator that makes them is renamed.
asks() {
  "$check" "$1" | sed -n 's/ goals ask what the rules here say.*//p'
}
# renamed <name and goals>...: how many goals count without each name.
renamed() {
  for op in "$@"; do
    LC_ALL=C sed "s/${op% *}/xxx$(echo "${op% *}" | cut -c4-)/g" "$core" >"$tmp/bad.core"
    [ "$(asks "$tmp/bad.core")" = "${op#* }" ] ||
      fail "$(asks "$tmp/bad.core") goals ask what the code says without ${op% *}, not ${op#* }"
  done
}
# needed <goals> <first> <words> <needed>: how many of the words, each a term or
# an operand, have a goal count no more when they are another.
needed() {
  lost=0
  i=0
  while [ "$i" -lt "$3" ]; do
    cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
    old=$(word $(($2 + i)))
    put "$tmp/bad.core" $(($2 + i)) $((old == 1 ? 2 : 1))
    [ "$(asks "$tmp/bad.core")" = "$1" ] || lost=$((lost + 1))
    i=$((i + 1))
  done
  [ "$lost" = "$4" ] || fail "$lost of $3 words of the code are needed, not $4"
}
core=$tmp/raised.core
"$piac" --verify --no-lint --core-file="$core" "$raised" >/dev/null ||
  fail "piac, on raised"
expect 0 "$core" "1 more ask for something that no rule here says yet"
[ "$(asks "$core")" = 14 ] || fail "$(asks "$core") goals ask what the code says, not 14"
renamed "pia.constant 2" "arith.constant 13" "pia.cmp 6" "arith.xori 13" \
  "arith.andi 11" "arith.ori 10" "pia.add 12" "pia.sub 10" "pia.mul 10" \
  "pia.div 8" "pia.rem 10" "pia.convert 6" "pia.from_index 12" "scf.if 5" \
  "scf.yield 10" "pia.len 12" "overflow=0 2" \
  "predicate=1 13" "pia_contract.ensures 10" "pia_contract.assert 13" \
  "smt.eq 6" "smt.ite 10" "smt.bv.neg 10"
asked=$((9 + 6 * $(word 1) + 7 * $(word 2) + 4 * $(word 3)))
lost=0
g=0
while [ "$g" -lt "$(word 3)" ]; do
  cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
  put "$tmp/bad.core" $((asked + g)) 1
  [ "$(asks "$tmp/bad.core")" = 14 ] || lost=$((lost + 1))
  g=$((g + 1))
done
[ "$lost" = 14 ] || fail "$lost goals have to ask what they do, not 14"
# So do some when the term of a value, the length of one or an operand is
# another, but for those that only the product, a `requires` or a `return`
# reads.
code() {
  uses=$((9 + 6 * $(word 1) + 7 * $(word 2) + 5 * $(word 3) + 3 * $(word 4) + $(word 5) + 4 * $(word 6) + 2 * $(word 1) + 5 * $(word 2)))
  terms=$((uses + $(word 7) + $(word 8)))
  needed "$1" "$terms" "$(word 8)" "$2"
  needed "$1" $((terms + $(word 8))) "$(word 8)" "$3"
  needed "$1" "$uses" "$(word 7)" "$4"
}
code 14 77 1 91

# The same of bounds, lengths and what is so in an iteration of a loop. The
# length of a buffer that has it from another, no rule says yet.
core=$tmp/reached.core
"$piac" --verify --no-lint --core-file="$core" "$reached" >/dev/null ||
  fail "piac, on reached"
expect 0 "$core" "1 more ask for something that no rule here says yet"
[ "$(asks "$core")" = 14 ] || fail "$(asks "$core") goals in loops ask what the code says, not 14"
renamed "scf.for 9" "scf.while 8" "scf.condition 9" "pia.load 12" \
  "pia.store 12" "pia.slice 9" "pia.len 2" "pia.array 13" "pred=0 5" "pred=3 4" \
  "smt.bv.neg 8" "pia.to_index 4"
code 14 46 9 71

# The same of what a call asks for, which is read from the code of the function
# called. Which of two `requires` a goal is for is the order of the goals.
core=$tmp/called.core
"$piac" --verify --no-lint --core-file="$core" "$called" >/dev/null ||
  fail "piac, on called"
expect 0 "$core" "1 more ask for something that no rule here says yet"
[ "$(asks "$core")" = 13 ] || fail "$(asks "$core") goals of calls ask what the code says, not 13"
renamed "func.call 7" "pia_contract.requires 7" "pia.len 9" "pia.constant 1" \
  "pia.add 8" "pia.sub 7" "pia.mul 11" "pia.div 9" "pia.rem 12" "pia.cmp 7" \
  "predicate=1 11" "arith.andi 11" "arith.ori 10" "arith.cmpi 12" \
  "arith.constant 12" "pia.slice 11"
code 13 25 3 74

# The same of what a loop keeps, on entry and after an iteration, and of its
# measure. An invariant that calls a function, no rule reads yet, and a sum that
# is only returned has no term.
core=$tmp/kept.core
"$piac" --verify --no-lint --core-file="$core" "$kept" >/dev/null ||
  fail "piac, on kept"
expect 0 "$core" "3 more ask for something that no rule here says yet"
[ "$(asks "$core")" = 16 ] || fail "$(asks "$core") goals of what loops keep ask what the code says, not 16"
renamed "scf.for 9" "scf.while 7" "scf.condition 9" "scf.yield 12" \
  "pia.sub 8" "pia.add 11" "pia.cmp 4" "pia.mul 14" "arith.andi 14" \
  "scf.if 14" "pia.to_index 10" "pia.from_index 13" "pia.convert 14"
code 16 36 0 68

# The file needs every goal, decided.
if "$piac" --verify --verify-only=total --core-file="$tmp/x" "$src" 2>/dev/null; then
  fail "--core-file with --verify-only"
fi
echo PASS
