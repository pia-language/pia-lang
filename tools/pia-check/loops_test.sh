#!/bin/sh
# What pia-check says of the facts that a loop gives, by the names it has for
# what a call in it gives, the ranges it keeps values in, with an invariant or
# none, what its variable is after it, or that its condition is false there; and
# of those that an `abort`, a buffer that a call gave, a value of a recursive
# type, a part of a buffer, where one is in memory and an `assume` give. Each is
# counted, and is not where the file is changed so that it does not bear it out.
set -eu
. "$1"
piac=$2
check=$3
told=$4
whiles=$5
carried=$6
slices=$7
eased=$8
twofold=$9
aborts=${10}
made=${11}
reread=${12}
held=${13}
asked=${14}
views=${15}
counted=${16}
starts=${17}
assumed=${18}
lent_sums=${19}
exacts=${20}
clamped=${21}
left=${22}
shared=${23}

# A loop's invariant that calls a function has a name for what the call gives,
# and its goals have the call: not when the fact that says what the name is
# says something else, as that it is itself. The goal on entry asks for the invariant where an
# element is in its type's range: not when neither the contract nor the buffer's
# type says that any is. It is no less so when the file says that it comes from the call, as h was
# there before that. But what the call gives is no value that the loop changes, so
# the invariant does not stand when no fact says what that is.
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
expect 0 "$tmp/bad.core" "6 more are a loop's invariant"
cp "$core" "$tmp/bad.core"
put "$tmp/bad.core" $((term + x - 1)) "$(word $((term + x - 5)))"
expect 0 "$tmp/bad.core" "5 more are a loop's invariant"
f=$fns
while f=$((f - 1)) && [ "$(word $((9 + fns + f)))" != 7 ]; do :; done
cp "$core" "$tmp/bad.core"
put "$tmp/bad.core" $((axiom + $(word $((9 + 5 * fns + f))) - 2)) "$(word $((axiom + base)))"
expect 0 "$tmp/bad.core" "6 more are a loop's invariant"
LC_ALL=C sed 's/slice<!pia.int<0, 255>/slice<!pia.int<0, 256>/g' "$tmp/bad.core" >"$tmp/worse.core"
expect 0 "$tmp/worse.core" "4 more are a loop's invariant"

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
# nothing says what that range is, neither the file nor the type. The lengths of the slices that a call hands
# back and gives a new value are each matched to their own clause.
core=$tmp/slices.core
"$piac" --verify --no-lint --core-file="$core" "$slices" >/dev/null ||
  fail "piac, on slices"
expect 0 "$core" "6 facts that goals assume are what the contract of a function called promises"
expect 0 "$core" "5 more say what a goal of the same operation"
expect 0 "$core" "4 more are a loop's invariant"
expect 0 "$core" "0 more are taken on the compiler's word"
LC_ALL=C sed 's/cells/Cells/' "$core" >"$tmp/bad.core"
expect 0 "$tmp/bad.core" "0 more are taken on the compiler's word"
LC_ALL=C sed 's/slice<!pia.int<0, 255>/slice<!pia.int<0, 256>/g' "$tmp/bad.core" >"$tmp/worse.core"
expect 0 "$tmp/worse.core" "4 facts that goals assume are what the contract of a function called promises"
expect 0 "$tmp/worse.core" "2 more are a loop's invariant"
expect 0 "$tmp/worse.core" "3 more say what a goal of the same operation"

# A goal on entry may ask for an invariant under several such ranges, one within
# the other or one for each element that a quantifier reads, or under the lower
# half of one: not where the type of the buffer and of what a load
# of it gives says another range. The types are enough to say it, and without them
# one fewer counts, and others are taken on the compiler's word.
core=$tmp/eased.core
"$piac" --verify --no-lint --core-file="$core" "$eased" >/dev/null ||
  fail "piac, on eased"
expect 0 "$core" "3 more are a loop's invariant"
expect 0 "$core" "0 more are taken on the compiler's word"
LC_ALL=C sed 's/cells/Cells/' "$core" >"$tmp/bad.core"
expect 0 "$tmp/bad.core" "3 more are a loop's invariant"
expect 0 "$tmp/bad.core" "0 more are taken on the compiler's word"
LC_ALL=C sed 's/pia.int<0, 4294967295>/pia.int<0, 4294967296>/g' "$tmp/bad.core" >"$tmp/worse.core"
expect 0 "$tmp/worse.core" "6 more are taken on the compiler's word"

# Where an invariant has one quantifier in another, its goals have conditions
# between the two that only say such a range: not where nothing says it. That a
# number is no less than 0 both types still say when each has a greatest one more.
core=$tmp/twofold.core
"$piac" --verify --no-lint --core-file="$core" "$twofold" >/dev/null ||
  fail "piac, on twofold"
expect 0 "$core" "12 more are a loop's invariant"
expect 0 "$core" "0 more are taken on the compiler's word"
LC_ALL=C sed 's/cells/Cells/' "$core" >"$tmp/bad.core"
expect 0 "$tmp/bad.core" "12 more are a loop's invariant"
expect 0 "$tmp/bad.core" "0 more are taken on the compiler's word"
LC_ALL=C sed 's/slice<!pia.int<0, 18446744073709551615>/slice<!pia.int<0, 18446744073709551616>/g; s/slice<!pia.int<0, 65535>/slice<!pia.int<0, 65536>/g' "$tmp/bad.core" >"$tmp/worse.core"
expect 0 "$tmp/worse.core" "6 more are a loop's invariant"
expect 0 "$tmp/worse.core" "16 more are taken on the compiler's word"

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

# The elements of a buffer that a call gave are in their type's range too, which
# the file says and the type does, so it takes both to be another's, and
# piac says twice that an index is within bounds, which the second time is
# borne out by the first: not when the first says something else.
core=$tmp/again.core
"$piac" --verify --no-lint --core-file="$core" "$reread" >/dev/null ||
  fail "piac, on again"
expect 0 "$core" "0 more are taken on the compiler's word"
LC_ALL=C sed 's/cells/xells/' "$core" >"$tmp/bad.core"
expect 0 "$tmp/bad.core" "5 more follow from the range that the type"
expect 0 "$tmp/bad.core" "0 more are taken on the compiler's word"
LC_ALL=C sed 's/cells/xells/;s/slice<!pia.int<0, 255>/slice<!pia.int<0, 256>/g' "$core" >"$tmp/bad.core"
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
# reads the slice. An earlier fact may, as this is so by the code.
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
expect 0 "$tmp/bad.core" "2 more say of an element of a buffer"

# A call that is given a slice leaves the rest of the buffer as it was, and the
# slice has a part of what the buffer has: by the code, so not when any word of
# the terms that say so is another. Nor does it count that a buffer could have
# what a fact says of one that goals read, as after the parallel loop here.
core=$tmp/left.core
"$piac" --verify --no-lint --core-file="$core" "$left" >/dev/null ||
  fail "piac, on left"
expect 0 "$core" "5 more say of an element of a buffer"
expect 0 "$core" "0 more are taken on the compiler's word"
args=$((9 + 6 * $(word 1) + 7 * $(word 2) + 5 * $(word 3) + 3 * $(word 4)))
i=231
while [ "$i" -le 257 ]; do
  cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
  put "$tmp/bad.core" $((args + i)) 1
  got=$("$check" "$tmp/bad.core" | sed -n "s/ more say of an element.*//p")
  [ "$got" -lt 5 ] || fail "what a call leaves, with word $i another: $got"
  i=$((i + 1))
done
# What the slice has before the call is so by the code too, though a fact before says
# something else of it: that one is then what nothing here shows.
cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
put "$tmp/bad.core" $((args + $(word 5) + $(word 6) + 16)) 41
expect 0 "$tmp/bad.core" "5 more say of an element of a buffer"
expect 0 "$tmp/bad.core" "1 more are taken on the compiler's word"

# In a parallel loop an iteration finds in its own cells what it left there, and
# those of no iteration are after the loop what they were: not when a word of
# the tile, of the bounds or of either buffer in such a fact is another. The
# words are those of one fact inside a loop and one after it for a cell of each
# iteration and for so many, and of the one after it for the other two kinds.
core=$tmp/shared.core
"$piac" --verify --no-lint --core-file="$core" "$shared" >/dev/null ||
  fail "piac, on shared"
expect 0 "$core" "24 more say of an element of a buffer"
expect 0 "$core" "0 more are taken on the compiler's word"
args=$((9 + 6 * $(word 1) + 7 * $(word 2) + 5 * $(word 3) + 3 * $(word 4)))
for range in "70 80" "132 140" "323 333" "535 545" "704 714" "785 793"; do
  i=${range% *}
  while [ "$i" -le "${range#* }" ]; do
    cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
    put "$tmp/bad.core" $((args + i)) 0
    said "$tmp/bad.core" " more say of an element of a buffer"
    [ "$n" -lt 24 ] || fail "what a loop leaves, with word $i another: $n"
    i=$((i + 1))
  done
done
# Nor when the loop is not one whose iterations each have a tile, or what the
# operation in it names is not the tile.
for change in "pia.spread/pia.sprexd 10" "1, 1, 0, 0, 0, 0/1, 1, 0, 0, 0, 1 18" \
  "1, 1, 0, 0, 1, 0/1, 1, 0, 1, 0, 0 19" "1, 1, 0, 1, 0, 0/1, 1, 0, 0, 1, 0 23"; do
  LC_ALL=C sed "s/${change% *}/g" "$core" >"$tmp/bad.core"
  expect 0 "$tmp/bad.core" "
${change##* } more say of an element of a buffer"
done
# What the loop ensures of each iteration holds of all after it: not when a word
# of the range, of a buffer or of an index in the fact is another. Words 1064
# and 1340 are the truth, which the 0 put there is too.
for range in "1013 1018" "1022 1023" "1063 1071" "1335 1349"; do
  i=${range% *}
  while [ "$i" -le "${range#* }" ]; do
    if [ "$i" -ne 1064 ] && [ "$i" -ne 1340 ]; then
      cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
      put "$tmp/bad.core" $((args + i)) 0
      said "$tmp/bad.core" " more say of an element of a buffer"
      [ "$n" -lt 24 ] || fail "what a loop ensures, with word $i another: $n"
    fi
    i=$((i + 1))
  done
done
# Nor when what ends the body is no assert, or no end, or the loop takes only
# every other number.
for change in "pia_contract.assert/pia_contract.assorm" "scf.yield/scf.yierd" "value=1 : index/value=2 : index"; do
  LC_ALL=C sed "s/$change/g" "$core" >"$tmp/bad.core"
  expect 0 "$tmp/bad.core" "
22 more say of an element of a buffer"
done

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

# Where a buffer, a part of one or a view is, that all of it is in the address
# space, and that it is aligned for its elements: not when the elements, the
# parts or the address are another's, or the greatest address is, nor of a view
# when what makes it is something else. A goal about an address asks for it.
core=$tmp/starts.core
"$piac" --verify --no-lint --core-file="$core" "$starts" >/dev/null ||
  fail "piac, on starts"
expect 0 "$core" "23 more follow from the range that the type of a number, a length or an element has, or say where a buffer is"
expect 0 "$core" "0 more ask for something that no rule here says yet"
expect 0 "$core" "6 more are taken on the compiler's word"
for change in "slice<!pia.int<0, 65535>/slice<!pia.int<0, 65536> 1 9" \
  "slice<!pia.int<0, 18446744073709551615>/slice<!pia.int<1, 18446744073709551615> 0 9" \
  "slice<!pia.int<0, 4294967295>/slice<!pia.int<0, 1294967295> 1 11" \
  "pia.address/pia.addrexx 3 22" "pia.view/pia.vixw 3 8" "pia.rem/pia.xem 2 10" \
  "bv<18446744073709551615>/bv<18446744073709551614> 8 24"; do
  left=${change##* } change=${change% *}
  LC_ALL=C sed "s/${change% *}/g" "$core" >"$tmp/bad.core"
  expect 0 "$tmp/bad.core" "
${change##* } more ask for something that no rule here says yet"
  expect 0 "$tmp/bad.core" "
$left more are taken on the compiler's word"
done

# A contract that asks to be lent a sum of bytes means the sum itself, so it is
# an address: not when the view is not what a contract asks for, or the fact is
# of another number. What starts on one side of an `if` is said under it.
core=$tmp/lent_sums.core
"$piac" --verify --no-lint --core-file="$core" "$lent_sums" >/dev/null ||
  fail "piac, on lent_sums"
expect 0 "$core" "2 more are taken on the compiler's word"
# The solver here proves the other two from the facts before them.
for change in "pia.asked/pia.askxd 3" "smt.bv.neg/smt.bv.nex 4" "bv<32>/bv<33> 4" \
  "smt.implies/smt.implxes 10" "pia.to_index/pia.to_indxx 5"; do
  LC_ALL=C sed "s/${change% *}/g" "$core" >"$tmp/bad.core"
  expect 0 "$tmp/bad.core" "
${change##* } more are taken on the compiler's word"
done

# A real division asks that its divisor is not 0 and is one of the numbers of a
# contract, a number of 20 digits is as long as its first two say, and a
# function's place in the file does not hide what its code gives: none of it
# holds of another operation or number.
core=$tmp/exacts.core
"$piac" --verify --no-lint --core-file="$core" "$exacts" >/dev/null ||
  fail "piac, on exacts"
asks=" more ask for something that no rule here says yet"
says=" more say something else, such as what a result is of what a call is given"
# left <file>: how many goals and how many of a contract's facts are not known.
left() {
  said "$1" "$asks"
  m=$n
  said "$1" "$says"
  echo "$m,$n"
}
[ "$(left "$core")" = 0,0 ] || fail "$(left "$core") of exacts are not known"
for change in "pia.exact.div,pia.exact.mul 3,0" "const /,const * 1,0" \
  "13787848793156543929,63787848793156543929 0,1" "pia.shr,pia.shx 3,1" \
  "pia.clz,pia.ctz 7,2"; do
  LC_ALL=C sed "s,${change% *},g" "$core" >"$tmp/bad.core"
  [ "$(left "$tmp/bad.core")" = "${change##* }" ] ||
    fail "$(left "$tmp/bad.core") of exacts are not known with ${change% *}"
done

# A contract may have an element of a buffer only where that is in the range of
# its type, as each is, and the goal that proves it the element itself: not when
# the range is not all of the type's, or the choice is of something else.
core=$tmp/clamped.core
"$piac" --verify --no-lint --core-file="$core" "$clamped" >/dev/null ||
  fail "piac, on clamped"
expect 0 "$core" "2 promises that calls rely on are what a goal"
expect 0 "$core" "0 more are of a function whose goals are not known to claim them"
for change in "int<0, 255>/int<0, 256>" "bv<255>/bv<254>" "smt.ite/smt.itx" \
  "smt.and/smt.orr" "pred=1/pred=3"; do
  LC_ALL=C sed "s/$change/g" "$core" >"$tmp/bad.core"
  expect 0 "$tmp/bad.core" "
2 more are of a function whose goals are not known to claim them"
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

echo PASS
