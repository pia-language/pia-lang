#!/bin/sh
# Which goals ask what the code says, as pia-check counts them on core files: in
# loops, of bounds and of calls too, but not where a term, a length, an operand
# or a question is another's.
set -eu
. "$1"
piac=$2
check=$3
raised=$4
reached=$5
called=$6
kept=$7

# Fourteen goals ask what the code says, and one of a product that its term may
# have no room for does not. Each stops counting when it asks for something else,
# and some do when an operation or an operator that makes them is renamed.
asks() {
  said "$1" " goals ask what the rules here say"
  echo "$n"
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
  cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
  for old in $(words "$2" "$3"); do
    put "$tmp/bad.core" $(($2 + i)) $((old == 1 ? 2 : 1))
    said "$tmp/bad.core" " goals ask what the rules here say"
    [ "$n" = "$1" ] || lost=$((lost + 1))
    cp "$core" "$tmp/bad.core"
    i=$((i + 1))
  done
  [ "$i" = "$3" ] || fail "$i words read, not $3"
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
cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
for old in $(words "$asked" "$(word 3)"); do
  put "$tmp/bad.core" $((asked + g)) 1
  said "$tmp/bad.core" " goals ask what the rules here say"
  [ "$n" = 14 ] || lost=$((lost + 1))
  cp "$core" "$tmp/bad.core"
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
# called, and applies a specification function's name where that calls one. Which
# of two `requires` a goal is for is the order of the goals.
core=$tmp/called.core
"$piac" --verify --no-lint --core-file="$core" "$called" >/dev/null ||
  fail "piac, on called"
expect 0 "$core" "1 more ask for something that no rule here says yet"
[ "$(asks "$core")" = 15 ] || fail "$(asks "$core") goals of calls ask what the code says, not 15"
renamed "func.call 7" "pia_contract.requires 7" "pia.len 11" "pia.constant 1" \
  "pia.add 10" "pia.sub 8" "pia.mul 13" "pia.div 11" "pia.rem 14" "pia.cmp 8" \
  "predicate=1 13" "arith.andi 13" "arith.ori 12" "arith.cmpi 14" \
  "arith.constant 14" "pia.slice 13" "smt.apply_func 13"
code 15 27 3 89

# The same of what a loop keeps, on entry and after an iteration, and of its
# measure. A sum that is only returned has no term.
core=$tmp/kept.core
"$piac" --verify --no-lint --core-file="$core" "$kept" >/dev/null ||
  fail "piac, on kept"
expect 0 "$core" "1 more ask for something that no rule here says yet"
[ "$(asks "$core")" = 18 ] || fail "$(asks "$core") goals of what loops keep ask what the code says, not 18"
renamed "scf.for 9" "scf.while 9" "scf.condition 11" "scf.yield 13" \
  "pia.sub 10" "pia.add 13" "pia.cmp 6" "pia.mul 16" "arith.andi 16" \
  "scf.if 16" "pia.to_index 11" "pia.from_index 15" "pia.convert 16"
code 18 38 0 72
echo PASS
