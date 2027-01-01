#!/bin/sh
# What pia-check says of the facts that goals assume: what a function in a
# specification means, under a quantifier too, a name that is given one value or
# a range, what a division gives, what the values stored in a buffer give, how
# great a number that is worked out may be, and what the function's own contract
# asks for, by the names its goals have for parts of it. Each is counted, and is
# not where the file is changed so that it does not bear it out.
set -eu
. "$1"
piac=$2
check=$3
meaning=$4
nested=$5
inner=$6
cells=$7
calls=$8
division=$9
ranges=${10}
elements=${11}
sizes=${12}
names=${13}
chosen=${14}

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
# One that starts with 0 is read as a number, not compared digit by digit, and
# 2 facts say of a loop's variable what its type does not, but none does with a
# greater end. No length is below 0, so with
# such an end the facts say what cannot be and the rest follows from them: some
# of the 48 by that alone, and 4 as the solver proves.
ends() {
  LC_ALL=C sed "s/<18446744073709551615>/<$1>/g" "$core" >"$tmp/bad.core"
  expect 0 "$tmp/bad.core" "48 more say nothing, name a value"
  expect 0 "$tmp/bad.core" "$2 more are taken on the compiler's word"
}
ends 98446744073709551615 0
ends 08446744073709551615 2
ends 00000000000000000000 2
ends -8446744073709551615 4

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
strings=$((strings + 3 * $(word 1) + 8 * $(word 2) + $(word 7) + 4 * $(word 8)))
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
stand 77 98 29
stand 77 -2 23
stand 77 00 27
stand 77 -0 21
stand 23 25 28
stand 23 -2 28
stand 24 22 28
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
# not when the first's range is the wider. Then the number's type still says it,
# since all that the loop hands on has that type. The literal may be another
# only if it is so in the code too: a goal that says an iteration leaves what the
# code does not is no goal of this loop.
core=$tmp/ranges.core
"$piac" --verify --core-file="$core" "$ranges" >"$tmp/report" ||
  fail "piac, on ranges"
expect 0 "$core" "7 more are a loop's invariant"
expect 0 "$core" "0 more are taken on the compiler's word"
kept() {
  LC_ALL=C sed "s/<$1>/<$2>/g" "$core" >"$tmp/bad.core"
  expect 0 "$tmp/bad.core" "$3 more follow from the range that the type"
  expect 0 "$tmp/bad.core" "0 more are taken on the compiler's word"
}
LC_ALL=C sed "s/value=17/value=18/" "$core" >"$tmp/worse.core"
expect 0 "$tmp/worse.core" "3 more are taken on the compiler's word"
for n in 18 -7; do
  LC_ALL=C sed "s/<17>/<$n>/g" "$core" >"$tmp/worse.core"
  expect 0 "$tmp/worse.core" "3 more are taken on the compiler's word"
done
LC_ALL=C sed "s/<17>/<18>/g; s/value=17/value=18/" "$core" >"$tmp/worse.core"
expect 0 "$tmp/worse.core" "7 more are a loop's invariant"
expect 0 "$tmp/worse.core" "0 more are taken on the compiler's word"
kept 4294967290 4294967299 2

# It does not when the code has a constant that its type has no room for, or
# when one of the 14 values that the loop and the `if` in it hand on has another
# type than the rest: the other 15 values can have any.
LC_ALL=C sed "s/<17>/<-7>/g; s/value=17/value=-7/" "$core" >"$tmp/worse.core"
expect 0 "$tmp/worse.core" "2 more are taken on the compiler's word"
core=$tmp/bad.core
types=$((9 + 9 * $(word 1) + 15 * $(word 2) + 5 * $(word 3) + 3 * $(word 4) + $(word 5) + 4 * $(word 6) + $(word 7)))
bit=$(word $((types + 2)))
wide=$(word $((types + 3)))
i=0
lost=0
for old in $(words "$types" "$(word 8)"); do
  cp "$core" "$tmp/worse.core"
  put "$tmp/worse.core" $((types + i)) "$([ "$old" = "$wide" ] && echo "$bit" || echo "$wide")"
  expect 0 "$tmp/worse.core" "more are taken on the compiler's word"
  echo "$out" | grep -q "^0 more are taken" || lost=$((lost + 1))
  i=$((i + 1))
done
[ "$lost of $i" = "14 of 29" ] || fail "$lost of $i values have to keep their type, not 14 of 29"

# What a function reads of a buffer that it wrote is in the type's range, by
# each value stored: not when one is not, on whichever path it was stored.
core=$tmp/elements.core
"$piac" --verify --core-file="$core" "$elements" >"$tmp/report" ||
  fail "piac, on elements"
stored() {
  LC_ALL=C sed "s/<$1>/<$2>/g" "$core" >"$tmp/bad.core"
  expect 0 "$tmp/bad.core" "$3 more say of an element of a buffer what each value stored there is"
  expect 0 "$tmp/bad.core" "$([ "$2" = 98 ] && echo 0 || echo 1) more are taken on the compiler's word"
}
stored 23 98 3
stored 23 -2 3
stored 77 98 3
stored 77 -2 3
stored 41 -2 2
# Nor does the definition of a function in a specification hold of it then.
expect 0 "$core" "29 more say nothing, name a value"
LC_ALL=C sed "s/<55>/<-1>/g" "$core" >"$tmp/bad.core"
expect 0 "$tmp/bad.core" "28 more say nothing, name a value"
# Nor is one of a buffer that a call gave back when the contract of the
# function called, the first in the file, does not say it of that one: its
# last clause but one, after the one on the buffer it is given. The type of the
# buffer says it then, with that of the number stored.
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
  expect 0 "$tmp/bad.core" "2 more say of an element of a buffer"
  expect 0 "$tmp/bad.core" "1 more follow from the range that the type of a number, a length or an element has"
done

# How great a number may be that a mask, a shift, a quotient, a remainder, a
# sum or a condition makes, by what it is made of: not where one of those is
# below 0, or gives a number that is too great, nor of a quotient by 0 or by a
# number that may be 0. So is a count that a loop keeps at a greatest one: when
# it starts below 0, or what is added is, only by its type, and not at all when
# the code has that number.
core=$tmp/sizes.core
"$piac" --verify --no-lint --core-file="$core" "$sizes" >"$tmp/report" ||
  fail "piac, on sizes"
expect 0 "$core" "29 more say nothing, name a value"
expect 0 "$core" "3 more are a loop's invariant"
expect 0 "$core" "0 more are taken on the compiler's word"
for change in "63 -2 2" "128 999 2" "11 -2 3" "10 00 3" "87 00 2" "55 56 2" "21 -2 2" "12 16 2"; do
  left=${change##* } change=${change% *}
  LC_ALL=C sed "s/<${change% *}>/<${change#* }>/g" "$core" >"$tmp/bad.core"
  expect 0 "$tmp/bad.core" "
$left more are taken on the compiler's word"
done
# Where the types of what it is made of say enough, no fact need: both have to be
# other ones.
both() {
  LC_ALL=C sed "s/<$1>/<$2>/g" "$core" >"$tmp/bad.core"
  expect 0 "$tmp/bad.core" "
0 more are taken on the compiler's word"
  LC_ALL=C sed "s/<$3>/<$4>/g" "$tmp/bad.core" >"$tmp/worse.core"
  expect 0 "$tmp/worse.core" "
2 more are taken on the compiler's word"
}
both 200 201 "0, 200" "0, 201"
three="smt.bv.constant value=#smt.bv<3> : !smt.bv<68>"
as_other "$three" "$(echo "$three" | sed 's/<3>/<0>/')"
expect 0 "$tmp/bad.core" "
0 more are taken on the compiler's word"
LC_ALL=C sed "s/<3, 36>/<0, 36>/g" "$tmp/bad.core" >"$tmp/worse.core"
expect 0 "$tmp/worse.core" "
2 more are taken on the compiler's word"
both 177 999 "0, 177" "0, 999"
for change in "33 -2" "44 -2"; do
  LC_ALL=C sed "s/<${change% *}>/<${change#* }>/g" "$core" >"$tmp/bad.core"
  expect 0 "$tmp/bad.core" "1 more follow from the range that the type"
  LC_ALL=C sed "s/value=${change% *} /value=${change#* } /g" "$tmp/bad.core" >"$tmp/worse.core"
  expect 0 "$tmp/worse.core" "
1 more are taken on the compiler's word"
done
# One that is no better known still fits, where the other of the two does.
LC_ALL=C sed "s/<15>/<-2>/g" "$core" >"$tmp/bad.core"
expect 0 "$tmp/bad.core" "0 more are taken on the compiler's word"
# And the two sums and what is shifted left may wrap in a sort that has no bits to
# spare, and so may what the loop adds: its two facts are not of what it counts.
LC_ALL=C sed 's/!smt.bv<68>/!smt.bv<64>/g' "$core" >"$tmp/bad.core"
expect 0 "$tmp/bad.core" "7 more are taken on the compiler's word"

# What a function assumes of its own contract has names for what the calls in
# it return: not when the contract asks for something else, and not when the
# fact that says what the name is says something else.
# What a function called promises without naming it is known all the same.
core=$tmp/names.core
"$piac" --verify --no-lint --core-file="$core" "$names" >/dev/null ||
  fail "piac, on names"
expect 0 "$core" "21 more say what the function's own contract asks of its callers"
expect 0 "$core" "0 more are taken on the compiler's word"
fns=$(word 1)
term=$((9 + 6 * fns + 7 * $(word 2) + 5 * $(word 3) + 3 * $(word 4) + $(word 5) + $(word 6)))
# renamed <how> <n> [<m>]: gives the nth row from the last of the last function of
# that kind, which is of `both`, the term of the row before it. Then m facts, or 20,
# say what the function's own contract asks.
renamed() {
  f=$fns
  while f=$((f - 1)) && [ "$(word $((9 + fns + f)))" != "$1" ]; do :; done
  x=$(($(word $((9 + 5 * fns + f))) - $2))
  cp "$core" "$tmp/bad.core"
  put "$tmp/bad.core" $((term + x)) "$(word $((term + x - 1)))"
  expect 0 "$tmp/bad.core" "${3:-20} more say what the function's own contract asks of its callers"
}
renamed 7 6
# The `requires` that has the name says so as well, but not when the file says
# that the fact with it comes from the operation before.
renamed 0 14 21
cp "$tmp/bad.core" "$tmp/worse.core"
put "$tmp/worse.core" $((term + $(word 6) + x + 8)) 13
expect 0 "$tmp/worse.core" "20 more say what the function's own contract asks of its callers"
# --require-facts refuses a file with a fact that no rule answers for, and
# names the function; it takes the good one, and the wrong flag not at all.
out=$("$check" --require-facts "$core") || fail "--require-facts, on names: $out"
status=0
out=$("$check" --require-facts "$tmp/worse.core") || status=$?
[ "$status" = 1 ] || fail "--require-facts: status $status, not 1: $out"
case $out in
*"both: "*": a goal assumes a fact on the compiler's word"*) ;;
*) fail "--require-facts names no function: $out" ;;
esac
status=0
"$check" --require-fact "$core" >/dev/null || status=$?
[ "$status" = 2 ] || fail "a flag it does not know: status $status, not 2"

# A contract that reads an element as a whole number has it where it is in its
# type's range: the goals of the body have the element alone, as an element is in
# that range by its type, whether a fact says so or not, but
# not when the range is another.
core=$tmp/chosen.core
"$piac" --verify --no-lint --core-file="$core" "$chosen" >/dev/null ||
  fail "piac, on chosen"
expect 0 "$core" "10 more say what the function's own contract asks of its callers"
expect 0 "$core" "0 more are taken on the compiler's word"
fns=$(word 1)
term=$((9 + 6 * fns + 7 * $(word 2) + 5 * $(word 3) + 3 * $(word 4) + $(word 5) + $(word 6)))
f=$fns
while f=$((f - 1)) && [ "$(word $((9 + fns + f)))" != 0 ]; do :; done
x=$((term + $(word $((9 + 5 * fns + f - 1))) + 3))
cp "$core" "$tmp/bad.core"
put "$tmp/bad.core" "$x" "$(word $((x + 1)))"
expect 0 "$tmp/bad.core" "10 more say what the function's own contract asks of its callers"
expect 0 "$tmp/bad.core" "0 more are taken on the compiler's word"
LC_ALL=C sed "s/bv<255>/bv<254>/g" "$core" >"$tmp/bad.core"
expect 0 "$tmp/bad.core" "2 more may be more than a call is asked for"

echo PASS
