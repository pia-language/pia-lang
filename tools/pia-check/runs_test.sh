#!/bin/sh
# That pia-check finds the facts of a goal about two runs to be those of each of
# them, or that both are told the same, and no longer says so when what that
# rests on is changed in the core file.
set -eu
. "$1"
piac=$2
check=$3
secrets=$4

core=$tmp/secrets.core
"$piac" --verify --no-lint --core-file="$core" "$secrets" >/dev/null ||
  fail "piac, on secrets"
expect 0 "$core" "20 more say of a second run what one before says of the first"
expect 0 "$core" "0 more are taken on the compiler's word"

fns=$(word 1)
ops=$(word 2)
goals=$(word 3)
terms=$(word 4)
named=$((9 + 6 * fns))
kind=$((named + 7 * ops))
top=$((kind + 5 * goals))
detail=$((top + 3 * terms + $(word 5) + 4 * $(word 6) + 3 * fns))
strings=$((detail + 8 * ops + $(word 7) + 4 * $(word 8)))
text=$((8 + 4 * (strings + $(word 0))))

# broken <file>: the functions that assume what no rule bears out.
broken() {
  out=$("$check" --require-facts "$1") || :
  over=$(printf '%s\n' "$out" |
    sed -n "s/: .*a goal assumes a fact on the compiler's word$//p" | tr '\n' ' ')
  over=${over% }
  echo "${over:--}" | tr ' ' '+'
}
[ "$(broken "$core")" = - ] || fail "as it is"

# each <first> <n> <old> <new>: what is broken by each of the n words from there
# on that is <old>, once it is <new>.
each() {
  seen=
  i=$1
  for v in $(words "$1" "$2"); do
    if [ "$v" = "$3" ]; then
      cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
      put "$tmp/bad.core" "$i" "$4"
      seen="$seen $(broken "$tmp/bad.core")"
    fi
    i=$((i + 1))
  done
  echo "$seen"
}
# is <what> <seen> <want>
is() { [ "$2" = "$3" ] || fail "$1:$2"; }

again=$(string 'again const pia_0')
other=$(string 'again const pia_1')
tells=$(string pia_contract.tells)
# The second run's constant is that of another.
is "another constant" "$(each "$top" "$terms" "$again" "$other")" " shown over passed either"
# What says that both are told the same is not a `tells` clause.
is "no clause" "$(each "$named" "$ops" "$tells" "$(string func.return)")" " shown over passed either either"
# A goal about two runs is taken for one that a call asks for: calls then have
# none about two runs, and the file is refused.
is "another kind" "$(each "$kind" "$goals" 14 0)" " - - - - -"
echo PASS
