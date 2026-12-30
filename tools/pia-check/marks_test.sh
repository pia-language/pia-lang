#!/bin/sh
# Which states that an interface lists a function leaves as they were, where
# its entry has no `@changes` of them (ADR 0144, section 2), as pia-check
# counts them on a core file: not where the file says it of a function that
# changes one, nor where an operation that shows it is another's.
set -eu
. "$1"
piac=$2
check=$3
given=$4
on=$5

# shown <file>: how many are shown, and how many are not.
shown() {
  said "$1" " promises that a call leaves a state as it was hold by the code"
  some=${n:-0}
  said "$1" " more promises of that are taken on the word of the compiler"
  echo "$some ${n:-0}"
}
# places: where the file's words for operations start: their names, what they
# say beside it, and which operands a call may write.
places() {
  ops=$(word 2)
  names=$((9 + 6 * $(word 1)))
  ends=$((9 + 9 * $(word 1) + 15 * ops + 5 * $(word 3) + 3 * $(word 4) + $(word 5) + 4 * $(word 6) + $(word 7) + 4 * $(word 8)))
  details=$((names + 7 * ops + 5 * $(word 3) + 3 * $(word 4) + $(word 5) + 4 * $(word 6) + 3 * $(word 1)))
  writes=$((details + 5 * ops))
}
# number <text>: the number that the file has for the name.
number() {
  many=$(word 0)
  at=$(LC_ALL=C grep -Fabo "$1" "$core" | head -n 1 | cut -d: -f1)
  [ -n "$at" ] || fail "the file has no $1"
  end=$((at + ${#1} - 8 - 4 * (ends + many)))
  words "$ends" "$many" | awk -v end="$end" '$1 == end { print NR - 1; exit }'
}
core=$tmp/given.core
"$piac" --verify --no-lint --core-file="$core" "$given" >/dev/null ||
  fail "piac, on given"
expect 0 "$core" "coverage checked"
[ "$(shown "$core")" = "6 0" ] ||
  fail "$(shown "$core") are shown and not, not 6 0"

# Said of each of the others that get a state, which change it, it is not
# shown, and nothing else is less so.
places
state=$(number pia.state)
mark=$(number pia.unchanged)
i=0
false=0
for op in $(words "$names" "$ops"); do
  if [ "$op" = "$state" ] && [ "$(word $((details + i)))" != "$mark" ]; then
    cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
    put "$tmp/bad.core" $((details + i)) "$mark"
    [ "$(shown "$tmp/bad.core")" = "6 1" ] ||
      fail "$(shown "$tmp/bad.core") are shown and not with a false one, not 6 1"
    status=0
    out=$("$check" --require-facts "$tmp/bad.core") || status=$?
    [ "$status" = 1 ] || fail "--require-facts: status $status, not 1: $out"
    case $out in
    *": importers take it to leave a state as it was, and it may change it"*) ;;
    *) fail "--require-facts names nobody: $out" ;;
    esac
    false=$((false + 1))
  fi
  i=$((i + 1))
done
[ "$false" = 3 ] || fail "$false states are changed, not 3"

# An operation that no rule knows may write what it is given.
for op in "pia.load 0 6" "func.call 0 6"; do
  name=${op%% *}
  LC_ALL=C sed "s/$name/xxx$(echo "$name" | cut -c4-)/g" "$core" >"$tmp/bad.core"
  [ "$(shown "$tmp/bad.core")" = "${op#* }" ] ||
    fail "$(shown "$tmp/bad.core") are shown and not without $name, not ${op#* }"
done

# Of another module's state it rests on what that one's interface says: where
# the file has the call write it, it is not shown.
"$piac" --emit=interface -o "$tmp" "$given" || fail "the interface of given"
core=$tmp/on.core
"$piac" --verify --no-lint --iface-path="$tmp" --core-file="$core" "$on" \
  >/dev/null || fail "piac, on the module between"
[ "$(shown "$core")" = "1 0" ] ||
  fail "$(shown "$core") are shown and not between, not 1 0"
places
call=$(number func.call)
i=0
less=0
for op in $(words "$names" "$ops"); do
  if [ "$op" = "$call" ] && [ "$(word $((writes + i)))" = 0 ]; then
    cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
    put "$tmp/bad.core" $((writes + i)) 1
    [ "$(shown "$tmp/bad.core")" = "1 0" ] || less=$((less + 1))
  fi
  i=$((i + 1))
done
[ "$less" = 1 ] || fail "$less calls between leave the state, not 1"
echo PASS
