#!/bin/sh
# What pia-check has facts from that are so only on a path, or by the condition
# of a goal that asks for more: none in the file is the compiler's word, and
# each is when it says something else.
set -eu
. "$1"
piac=$2
check=$3
counting=$4

core=$tmp/counting.core
"$piac" --verify --no-lint --core-file="$core" "$counting" >/dev/null ||
  fail "piac, on counting"
expect 0 "$core" "coverage checked"
"$check" --require-facts "$core" >/dev/null || fail "--require-facts refuses it"

fns=$(word 1)
facts=$(word 6)
tops=$((9 + 6 * fns + 7 * $(word 2) + 5 * $(word 3)))
args=$((tops + 3 * $(word 4)))
terms=$((args + $(word 5) + facts))
strings=$((terms + 3 * facts + 3 * fns + 8 * $(word 2) + $(word 7) + 4 * $(word 8)))
text=$((8 + 4 * (strings + $(word 0))))
# string <text>: which of the file's strings it is.
string() {
  from=$(($(LC_ALL=C grep -abo "$1" "$core" | head -n 1 | cut -d: -f1) - text))
  words "$strings" "$(word 0)" | awk -v from="$from" '$1 > from { print NR - 1; exit }'
}

# Of each fact that says, on a condition, that f x is something, for the
# values of a variable or not: where it says f x, and x.
words 0 "$strings" | awk -v F="$fns" -v X="$facts" -v T="$tops" -v N="$(word 4)" -v A="$args" -v S="$terms" \
  -v implies="$(string 'smt\.implies')" -v each="$(string 'smt\.forall')" -v same="$(string 'smt\.eq')" '
  { w[NR - 1] = $1 }
  function to(t) { return w[T + 2 * N + t] }
  function from(t) { return t == 0 ? 0 : to(t - 1) }
  END {
    for (x = f = 0; x < X; x++) {
      while (w[9 + 5 * F + f] <= x) f++
      b = f == 0 ? 0 : w[9 + 4 * F + f - 1]
      t = b + w[S + x]
      if (w[9 + F + f] > 6) continue
      for (on = 0; w[T + t] == implies || w[T + t] == each; t = b + w[A + to(t) - 1]) on = 1
      if (on == 0 || w[T + t] != same) continue
      e = b + w[A + from(t)]
      if (to(e) > from(e)) print x, A + from(t), w[A + to(e) - 1]
    }
  }' >"$tmp/said"
[ "$(wc -l <"$tmp/said")" -gt 9 ] || fail "too few facts say what a function gives"
good=$("$check" "$core" | grep -e " more are taken" -e " more ask for")
while read -r fact at other; do
  cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
  put "$tmp/bad.core" "$at" "$other"
  # A goal that asks for the same is then one that the code does not ask for.
  out=$("$check" "$tmp/bad.core" | grep -e " more are taken" -e " more ask for") || :
  [ "$out" != "$good" ] || fail "fact $fact says something else"
done <"$tmp/said"
echo PASS
