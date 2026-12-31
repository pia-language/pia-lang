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

core=$tmp/instances.core
"$piac" --verify --no-lint --core-file="$core" "$instances" >/dev/null ||
  fail "piac, on instances"
expect 0 "$core" "15 instances run the code that their proofs proved"
expect 0 "$core" "1 more instances are taken to, on the compiler's word"
out=$("$check" --require-copies "$core") && fail "--require-copies"
case $out in
  *"first<pair>: not known to run the code that its proof proved"*) ;;
  *) fail "--require-copies names another: $out" ;;
esac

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

# each <first> <n> <old> <new>: how many instances are still shown when each of
# the n words from there on that is <old> is <new>.
each() {
  seen=
  i=$1
  for v in $(words "$1" "$2"); do
    if [ "$v" = "$3" ]; then
      cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
      put "$tmp/bad.core" "$i" "$4"
      said "$tmp/bad.core" " instances run"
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
is "a known type" "$(each "$type" "$values" "$(string i1)" "$(string index)")" " 12 12 12 12 12 12 14 14 14 14 14 14 14 14 14 14 14 14 13 14 14 15 13 13 13 13 15 15 15 15 15 15 15 15 15 15 15 15 14 14 15 14 14 14 14 14 14 14 14 14 14 14 14 14 14 14 14 14 14 14 14"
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
echo PASS
