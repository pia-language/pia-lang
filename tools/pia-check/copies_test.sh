#!/bin/sh
# That pia-check finds an instance of a generic to run the code that the generic's
# proof proved, at one type put for each that it knows nothing of, and no longer
# says so of one whose operations, operands, types or states are changed in the
# core file.
set -eu
. "$1"
piac=$2
check=$3
instances=$4
wholes=$5
twins=$6
taken=$7

core=$tmp/instances.core
"$piac" --verify --no-lint --core-file="$core" "$instances" >/dev/null ||
  fail "piac, on instances"
expect 0 "$core" "15 instances run the code that their proofs proved"
expect 0 "$core" "1 more do once their types are taken whole"
"$check" --require-copies "$core" >/dev/null || fail "--require-copies"

fns=$(word 1)
ops=$(word 2)
uses=$(word 7)
values=$(word 8)
named=$((9 + 6 * fns))
detail=$((named + 7 * ops + 5 * $(word 3) + 3 * $(word 4) + $(word 5) + 4 * $(word 6) + 3 * fns))
use=$((detail + 8 * ops))
type=$((use + uses))
strings=$((type + 4 * values))
text=$((8 + 4 * (strings + $(word 0))))

# each <first> <n> <old> <new> [<words>]: how many instances are still shown, or
# what the report has before those words, when each of the n words from there on
# that is <old> is <new>.
each() {
  seen=
  i=$1
  for v in $(words "$1" "$2"); do
    if [ "$v" = "$3" ]; then
      cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
      put "$tmp/bad.core" "$i" "$4"
      said "$tmp/bad.core" "${5:- instances run}"
      seen="$seen ${n:--}"
    fi
    i=$((i + 1))
  done
  echo "$seen"
}
# is <what> <seen> <want>
is() { [ "$2" = "$3" ] || fail "$1:$2"; }

# A slice of another type than the values beside it.
is "a slice" "$(each "$type" "$values" "$(string '!pia.slice<!pia.int<0, 255>>')" "$(string '!pia.slice<!pia.int<0, 4294967295>>')")" " 15 15 14 15 14 14"
# Another type for one that the proof knows.
is "a known type" "$(each "$type" "$values" "$(string i1)" "$(string index)")" " 12 12 12 12 12 12 14 14 14 14 14 14 14 14 14 14 14 14 13 14 14 15 13 13 13 13 15 15 15 15 15 15 15 15 15 15 15 15 14 14 15 14 14 14 14 14 14 14 14 14 14 14 14 14 14 14 14 14 14 14 14 15"
# The state of another type is one put for t, and another state of u8 is not.
spelt() {
  cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
  at=$(LC_ALL=C grep -abo 'cell.hits_u8_' "$core" | head -n 1 | cut -d: -f1)
  printf %s "$1" | dd of="$tmp/bad.core" bs=1 seek="$at" conv=notrunc 2>/dev/null
  said "$tmp/bad.core" " instances run"
  echo " ${n:--}"
}
is "a state's type" "$(spelt cell.hits_i8_)" " 15"
is "a state" "$(spelt cell.hats_u8_)" " 14"
# A function that meets a requirement in the place of the requirement: first in the
# row that says who meets it, where the file is refused, then where it is called.
is "a requirement" "$(each $((named + 2 * ops)) "$ops" "$(string 'Same<u>.same')" "$(string same)")" " - 14 14"
# A store that is not made, and another number.
is "an operation" "$(each "$named" "$ops" "$(string pia.store)" "$(string pia.load)")" " 12 14 13 14 14 14 14"
is "a number" "$(each "$detail" "$ops" "$(string 'value=9 : i128')" "$(string 'value=1 : i128')")" " 15 13 13 13 13 15 15 15 15 15 14 14 14 14 14 14 14 14"

# An instance at a record, or at a type whose size is asked for, is compared by
# the second one that piac writes of it: not when that has another name, is of
# another proof, or stores, counts or asks for something else.
core=$tmp/wholes.core
"$piac" --verify --no-lint --core-file="$core" "$wholes" >/dev/null ||
  fail "piac, on wholes"
taken() {
  expect 0 "$1" "$2 more do once their types are taken whole"
  out=$("$check" --require-copies "$1") && fail "--require-copies, $3"
  case $out in
    *"$3: not known to run the code that its proof proved"*) ;;
    *) fail "--require-copies names another, not $3: $out" ;;
  esac
}
expect 0 "$core" "4 more do once their types are taken whole"
expect 0 "$core" "4 by the proof of the generic they come from"
"$check" --require-copies "$core" >/dev/null || fail "--require-copies, on wholes"
for change in "whole choose/wh0le choose" "whole choose<pair>/whole choose<pare>"; do
  LC_ALL=C sed "s/$change/" "$core" >"$tmp/bad.core"
  taken "$tmp/bad.core" 3 "choose<pair>"
done
# Each store and each division in turn, of the proofs, of the instances and of
# what is compared in their place. Not those of the instances: that these are the
# same code is what piac says.
fns=$(word 1)
ops=$(word 2)
named=$((9 + 6 * fns))
strings=$((named + 7 * ops + 5 * $(word 3) + 3 * $(word 4) + $(word 5) + 4 * $(word 6) + 3 * fns + 8 * ops + $(word 7) + 4 * $(word 8)))
text=$((8 + 4 * (strings + $(word 0))))
is "a store" "$(each "$named" "$ops" "$(string pia.store)" "$(string pia.len)" " more do once")" " 3 4 4 3"
is "a division" "$(each "$named" "$ops" "$(string pia.div)" "$(string pia.len)" " more do once")" " 2 4 4 3 3"

# What was made again for the proof of a generic is compared by its code: a
# specification function that calls itself, and one of a function's parameter.
# The two that are left call such a one at a lambda that captures nothing, which
# has no value for it as the one in the proof has.
core=$tmp/twins.core
"$piac" --verify --no-lint --core-file="$core" "$twins" >/dev/null ||
  fail "piac, on twins"
expect 0 "$core" "7 instances run the code that their proofs proved"
expect 0 "$core" "2 more instances are taken to, on the compiler's word"
fns=$(word 1)
ops=$(word 2)
named=$((9 + 6 * fns))
detail=$((named + 7 * ops + 5 * $(word 3) + 3 * $(word 4) + $(word 5) + 4 * $(word 6) + 3 * fns))
strings=$((detail + 8 * ops + $(word 7) + 4 * $(word 8)))
text=$((8 + 4 * (strings + $(word 0))))
is "a comparison" "$(each "$detail" "$ops" "$(string 'predicate=0 : i32')" "$(string 'predicate=2 : i32')")" " 3 3 6 6 6"
is "an operation of one made again" "$(each "$detail" "$ops" "$(string 'predicate=4 : i32')" "$(string 'predicate=3 : i32')")" " 3 3 6 6"
callee=$((named + 2 * ops))
is "a call of itself" "$(each "$callee" "$ops" "$(string 'none_less<t>')" "$(string 'less(u16, u16)')")" " 3 3 5 5"
# Neither of these two has any code to compare.
is "a requirement of another" "$(each "$callee" "$ops" "$(string 'less(u16, u16)')" "$(string "both#rel<both#rel#type, t'>.apply")")" " - - 6 6 -"

# What an instance is made for: a function, where the proof has a value for it
# and the instance none, one that meets a requirement and writes, a sort of a
# theory over types, and the first value of a type where the proof has any.
core=$tmp/taken.core
"$piac" --verify --no-lint --core-file="$core" "$taken" >/dev/null ||
  fail "piac, on taken"
expect 0 "$core" "7 instances run the code that their proofs proved"
expect 0 "$core" "3 more do once their types are taken whole"
"$check" --require-copies "$core" >/dev/null || fail "--require-copies, on taken"
fns=$(word 1)
ops=$(word 2)
uses=$(word 7)
values=$(word 8)
named=$((9 + 6 * fns))
detail=$((named + 7 * ops + 5 * $(word 3) + 3 * $(word 4) + $(word 5) + 4 * $(word 6) + 3 * fns))
type=$((detail + 8 * ops + uses))
strings=$((type + 4 * values))
text=$((8 + 4 * (strings + $(word 0))))
callee=$((named + 2 * ops))
is "a function" "$(each "$callee" "$ops" "$(string small)" "$(string put)" " more do once")" " - - -"
is "one that writes" "$(each "$callee" "$ops" "$(string put)" "$(string small)")" " 6 6"
is "any value" "$(each "$named" "$ops" "$(string pia.arbitrary)" "$(string pia.constant)")" " 7 6"
is "a sort" "$(each "$type" "$values" "$(string '!pia.sort<"Cell.seq<u8>">')" "$(string '!pia.int<0, 255>')")" " 7 7 7 7 7 7 6 6 7 7 7 7 7 7 7 7 7"
is "another sort" "$(each "$type" "$values" "$(string '!pia.sort<"Cell.seq<k>">')" "$(string '!pia.integer')")" " 6 6 7 7 7 7 7 7 7 7 7 7 7 7 7"
echo PASS
