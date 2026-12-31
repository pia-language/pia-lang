#!/bin/sh
# That pia-check finds the goals of calls that tell something to ask that all of
# it is the same in two runs, that it no longer says so when a goal is changed to
# ask for less, and that it refuses a file where such a goal is missing.
set -eu
. "$1"
piac=$2
check=$3
telling=$4

core=$tmp/telling.core
"$piac" --verify --no-lint --core-file="$core" "$telling" >/dev/null ||
  fail "piac, on telling"
expect 0 "$core" "8 goals ask what the rules here say of the code"
expect 0 "$core" "1 more ask for something that no rule here says yet"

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

# each <first> <n> <old> <new>: how many goals still ask for enough with each of
# the n words from there on that is <old> once it is <new>, or - where the file is
# refused.
each() {
  seen=
  i=$1
  for v in $(words "$1" "$2"); do
    if [ "$v" = "$3" ]; then
      cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
      put "$tmp/bad.core" "$i" "$4"
      said "$tmp/bad.core" " goals ask what the rules here say of the code"
      seen="$seen ${n:--}"
    fi
    i=$((i + 1))
  done
  echo "$seen"
}
# is <what> <seen> <want>
is() { [ "$2" = "$3" ] || fail "$1:$2"; }

or=$(string smt.or)
again=$(string 'again const pia_0')
# Two runs that differ in all that is told, for ones that differ in some of it.
is "and for or" "$(each "$top" "$terms" "$or" "$(string smt.and)")" " 7 7 7 7 7 7 7"
# The second run has a constant of another. The one that changes nothing
# there is of a goal that no rule here answers for, or of a fact.
is "another constant" "$(each "$top" "$terms" "$again" "$(string 'again const pia_1')")" " 7 8 7 7 7 7 8 7"
# A call has no such goal, or one that is not proved. That a return of what is
# public has one is the compiler's word.
is "another kind" "$(each "$kind" "$goals" 14 0)" " 7 7 7 - - - - -"
is "not proved" "$(each $((kind + goals)) "$goals" 0 1)" " 7 7 7 - - - - 7 -"

# swaps: for each operand that is the second run's constant, its word and the
# term of the first run's, which would say that both runs have one value there.
swaps() {
  words 0 $((top + 3 * terms + $(word 5))) |
    awk -v ends=$((9 + 4 * fns)) -v fns="$fns" -v top="$top" -v terms="$terms" \
      -v again="$again" -v first="$(string 'const pia_0')" '
      { w[NR - 1] = $1 }
      END {
        args = top + 3 * terms
        for (f = 0; f < fns; f++) {
          from = f ? w[ends + f - 1] : 0; to = w[ends + f]; a = c = -1
          for (t = from; t < to; t++) {
            if (w[top + t] == again) a = t - from
            if (w[top + t] == first) c = t - from
          }
          if (a < 0 || c < 0) continue
          lo = from ? w[top + 2 * terms + from - 1] : 0
          for (j = lo; j < w[top + 2 * terms + to - 1]; j++)
            if (w[args + j] == a) print args + j, c
        }
      }'
}
swaps >"$tmp/swaps"
# With each: how many goals still ask for enough, and whether a fact is no longer
# borne out. In the one that changes neither, a fact becomes that a value is
# itself.
seen=
while read -r at to; do
  cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
  put "$tmp/bad.core" "$at" "$to"
  said "$tmp/bad.core" " goals ask what the rules here say of the code"
  asks=$n
  judge "$tmp/bad.core"
  case $out in *"$nl"0" more are taken on the compiler's word"*) facts=0 ;; *) facts=+ ;; esac
  seen="$seen $asks$facts"
done <"$tmp/swaps"
is "one constant for both" "$seen" " 8+ 8+ 70 8+ 8+ 8+ 8+ 80 70 8+ 8+ 70 8+ 8+ 70 8+ 8+ 70 8+ 8+ 8+ 8+ 70"
echo PASS
