#!/bin/sh
# pia-check's own solvers on core files (--solve): goals are proved again where
# they follow by logic, equality, sums, instances and what operators make, and
# not when an operator or a fact that they need is another; the graph solver goes
# first, and the other proves one that it leaves; and a fact that no rule bears
# out is one that follows from the facts before it.
set -eu
. "$1"
piac=$2
check=$3
solved=$4
summed=$5
quantified=$6
worked=$7
indexed=$8
followed=$9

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
  "$check" --solve "$1" | sed -n 's/ of those proved by the graph solver.*//p'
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
graphed "$core" 5 "smt.not 0" "smt.eq 1"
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

# Ten functions of masks, shifts, quotients and products of two unknowns, with
# each of their goals.
core=$tmp/worked.core
"$piac" --verify --no-lint --core-file="$core" "$worked" >/dev/null ||
  fail "piac, on worked"
[ "$(solves "$core")" = 28 ] || fail "--solve proves $(solves "$core") of what operators make, not 28"
graphed "$core" 28 "smt.bv.and 25" "smt.bv.or 26" "smt.bv.xor 26" "smt.bv.shl 26" "smt.bv.ashr 25" "smt.bv.mul 18"
for op in "smt.bv.and 25" "smt.bv.or 26" "smt.bv.xor 26" "smt.bv.shl 26" "smt.bv.ashr 25" "smt.bv.mul 18"; do
  LC_ALL=C sed "s/${op% *}/xxx$(echo "${op% *}" | cut -c4-)/g" "$core" >"$tmp/bad.core"
  [ "$(solves "$tmp/bad.core")" = "${op#* }" ] ||
    fail "$(solves "$tmp/bad.core") goals proved without ${op% *}, not ${op#* }"
done

# Two indexes that are one number, remainders, products turned round, of more
# than 68 bits and of numbers that may be negative, and a shift by a number that
# is not known, with each of their goals. One goal is left to the second solver.
core=$tmp/indexed.core
"$piac" --verify --no-lint --core-file="$core" "$indexed" >/dev/null ||
  fail "piac, on indexed"
[ "$(solves "$core")" = 20 ] || fail "--solve proves $(solves "$core") by whole numbers, not 20"
graphed "$core" 19 "smt.bv.mul 10" "smt.array.select 18" "smt.bv.add 16" "smt.bv.shl 17"
for op in "smt.bv.mul 10" "smt.array.select 19" "smt.bv.add 17" "smt.bv.shl 18"; do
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
  said "$1" " more follow from the facts before them"
  echo "$n"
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
cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
for old in $(words "$term" "$(word 6)"); do
  put "$tmp/bad.core" $((term + x)) 0
  said "$tmp/bad.core" " more follow from the facts before them"
  [ "$n" = 1 ] || needed=$((needed + 1))
  cp "$core" "$tmp/bad.core"
  x=$((x + 1))
done
[ "$needed" = 6 ] || fail "$needed facts are needed for what follows, not 6"
echo PASS
