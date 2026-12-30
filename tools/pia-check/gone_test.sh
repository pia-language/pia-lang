#!/bin/sh
# After which calls that keep the bytes they were lent nothing uses them, as
# pia-check counts them on a core file. piac refuses a program that does, so
# the test says in the file, of one call at a time that gives the bytes back,
# that it keeps them.
set -eu
. "$1"
piac=$2
check=$3
gone=$4

core=$tmp/gone.core
"$piac" --verify --no-lint --core-file="$core" "$gone" >/dev/null ||
  fail "piac, on gone"
expect 0 "$core" "coverage checked"
expect 0 "$core" "2 calls keep memory that nothing uses after them"
"$check" --require-kept "$core" >/dev/null || fail "--require-kept refuses it"

fns=$(word 1)
ops=$(word 2)
named=$((9 + 6 * fns))
detail=$((named + 7 * ops + 5 * $(word 3) + 3 * $(word 4) + $(word 5) + 4 * $(word 6) + 3 * fns))
strings=$((detail + 8 * ops + $(word 7) + 4 * $(word 8)))
text=$((8 + 4 * (strings + $(word 0))))
# string <text>: which of the file's strings it is.
string() {
  from=$(($(LC_ALL=C grep -abo "$1" "$core" | head -n 1 | cut -d: -f1) - text))
  words "$strings" "$(word 0)" | awk -v from="$from" '$1 > from { print NR - 1; exit }'
}
mark=$(string 'pia\.gone')
forgets=$(string 'pia_contract\.havoc_others')

# After each call of a function that is lent bytes the compiler forgets what
# they hold, and here the file says that the call kept them. In the functions
# whose names start with `no` a use follows. A use may also follow the first of
# two calls: `next` in `yes_last`, `yes_chain` and `yes_while` is one that
# another call comes after, and the last calls of `no_after`, `no_end` and
# `no_choice` have nothing after them.
saw=
o=0
for name in $(words "$named" "$ops"); do
  if [ "$name" = "$forgets" ]; then
    cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
    put "$tmp/bad.core" $((detail + o)) "$mark"
    status=0
    out=$("$check" --require-kept "$tmp/bad.core") || status=$?
    late=$(printf '%s\n' "$out" | sed -n 's/: something may use memory after a call that keeps it$//p')
    [ "$status" = "$([ -z "$late" ] && echo 0 || echo 1)" ] ||
      fail "--require-kept: status $status where '$late' uses what a call kept"
    saw="$saw ${late:--}"
  fi
  o=$((o + 1))
done
want=" - yes_last - - - - - yes_chain - yes_while - no_view no_view no_again"
want="$want no_call no_call no_twice - no_after - no_round no_same"
want="$want no_start no_start no_end no_end - no_part no_choice - no_buffer"
[ "$saw" = "$want" ] || fail "a use follows in$saw, not in$want"
echo PASS
