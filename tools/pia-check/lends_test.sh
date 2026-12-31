#!/bin/sh
# Which calls lend the bytes that the function asks for, as pia-check counts
# them on a core file, and that it says so of none when what makes the slice
# the right one is changed in the file.
set -eu
. "$1"
piac=$2
check=$3
lends=$4

core=$tmp/lends.core
"$piac" --verify --no-lint --core-file="$core" "$lends" >/dev/null ||
  fail "piac, on lends"
expect 0 "$core" "coverage checked"
expect 0 "$core" "5 times a call lends the bytes that the function asks for"
"$check" --require-kept "$core" >/dev/null || fail "--require-kept refuses it"

fns=$(word 1)
ops=$(word 2)
named=$((9 + 6 * fns))
code=$((named + 7 * ops + 5 * $(word 3) + 3 * $(word 4) + $(word 5) + 4 * $(word 6)))
detail=$((code + 3 * fns))
region=$((detail + ops))
uses=$((detail + 8 * ops))
types=$((uses + $(word 7)))
strings=$((types + 4 * $(word 8)))
text=$((8 + 4 * (strings + $(word 0))))
# string <text>: which of the file's strings it is, whole.
string() {
  words "$strings" "$(word 0)" >"$tmp/ends"
  tail -c +$((text + 1)) "$core" | LC_ALL=C awk -v want="$1" -v ends="$tmp/ends" '
    { all = all (NR > 1 ? "\n" : "") $0 }
    END { while ((getline end < ends) > 0) {
        if (substr(all, from + 1, end - from) == want) { print n + 0; exit }
        from = end; n++ } }'
}
mark=$(string pia.lends)
empty=$(string '')
bytes=$(string '!pia.slice<!pia.int<0, 255>>')
wide=$(string '!pia.slice<!pia.int<0, 18446744073709551615>>')
exact=$(string 'overflow=0 : i32')

# broken <word> <value>: the functions with a call that may lend too few when
# the file has that value there, or -.
broken() {
  cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
  put "$tmp/bad.core" "$1" "$2"
  status=0
  out=$("$check" --require-kept "$tmp/bad.core") || status=$?
  lacks=$(printf '%s\n' "$out" |
    sed -n 's/: the bytes that a call has to lend are not known to be$//p' | tr '\n' ' ')
  # A view of the bytes may be what is wrong instead (within_test.sh).
  want=0
  [ -z "$lacks" ] || want=1
  case $out in *"is known to be there"*) want=1 ;; esac
  [ "$status" = "$want" ] ||
    fail "--require-kept: status $status where '$lacks' may lend too few"
  lacks=${lacks% }
  echo "${lacks:--}"
}

# The slice: its three operands, its mark, its block and what it is a slice of.
callers="at_start further on as_many word"
found=
o=0
for d in $(words "$detail" "$ops"); do
  if [ "$d" = "$mark" ]; then
    name=$(echo "$callers" | cut -d' ' -f1)
    callers=${callers#* }
    found="$found $name"
    at=$((uses + $(word $((detail + 4 * ops + o - 1)))))
    lo=$(word $((at + 1)))
    hi=$(word $((at + 2)))
    for change in "$at $lo" "$((at + 1)) $hi" "$((at + 2)) $lo" "$((detail + o)) $empty" \
      "$((region + o)) $(($(word $((region + o))) + 1))"; do
      # shellcheck disable=SC2086
      out=$(broken $change)
      [ "$out" = "$name" ] || fail "$name, with '$change': '$out'"
    done
  fi
  o=$((o + 1))
done
[ "$found" = " at_start further on as_many word" ] || fail "slices that a call lends:$found"

# After the call the bytes are forgotten, right there and by no other name.
callers="at_start further on as_many word"
range=$(string pia.range)
o=0
for d in $(words "$detail" "$ops"); do
  if [ "$d" = "$range" ]; then
    name=${callers%% *}
    callers=${callers#* }
    at=$((uses + $(word $((detail + 4 * ops + o - 1)))))
    v=$(word "$at")
    for change in "$((detail + o)) $empty" "$at $((v - 1))" "$((at + 1)) $((v - 1))" \
      "$((region + o)) $(($(word $((region + o))) + 1))"; do
      # shellcheck disable=SC2086
      out=$(broken $change)
      [ "$out" = "$name" ] || fail "$name, forgetting with '$change': '$out'"
    done
  fi
  o=$((o + 1))
done
[ "$callers" = word ] || fail "calls after which bytes are forgotten, left: $callers"

# each <first> <n> <old> <new>: what is broken by each word there that is
# <old>, once it is <new>.
each() {
  seen=
  i=$1
  for v in $(words "$1" "$2"); do
    [ "$v" != "$3" ] || seen="$seen $(broken "$i" "$4" | tr ' ' '+')"
    i=$((i + 1))
  done
}
# A buffer of wider elements, of which 8 are not 8 bytes. The parameters and
# the slices themselves are of bytes too, and no rule asks for that.
each "$types" "$(word 8)" "$bytes" "$wide"
[ "$seen" = " - - - - at_start - further - on - as_many - word - - - - -" ] || fail "of wider elements:$seen"
# A number that may have wrapped, or that another width has no room for. The
# sum and the product in what `some` asks for are exact by what a contract
# means. Its two widths are asked about, but not what no slice is made of.
each "$detail" "$ops" "$exact" "$empty"
[ "$seen" = " - - - - - as_many as_many - - - - - at_start - further - - further further further further - on on on - - as_many as_many as_many as_many as_many - - word word word" ] || fail "with sums that may wrap:$seen"
# Another constant, 4 for 8: in `one` it is what every call has to lend. What
# the file says of a view has the same text, and is nothing to a call.
each "$detail" "$ops" "$(string 'value=8 : i128')" "$(string 'value=4 : i128')"
[ "$seen" = " - at_start+further+on+word - - - as_many - at_start - - - further - - on - as_many - - - word - - word" ] || fail "with another constant:$seen"
echo PASS
