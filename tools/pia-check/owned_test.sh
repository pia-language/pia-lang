#!/bin/sh
# Which uses of memory in parallel loops no other iteration can be in the way
# of, as pia-check counts them on a core file, and that it says so of none when
# what shows it is changed in the file.
set -eu
. "$1"
piac=$2
check=$3
owned=$4

core=$tmp/owned.core
"$piac" --verify --no-lint --core-file="$core" "$owned" >/dev/null ||
  fail "piac, on owned"
said="uses of memory in parallel loops are ones that no other iteration can be in the way of"
expect 0 "$core" "coverage checked"
expect 0 "$core" "18 $said"
"$check" --require-kept "$core" >/dev/null || fail "--require-kept refuses it"

fns=$(word 1)
ops=$(word 2)
named=$((9 + 6 * fns))
code=$((named + 7 * ops + 5 * $(word 3) + 3 * $(word 4) + $(word 5) + 4 * $(word 6)))
detail=$((code + 3 * fns))
region=$((detail + ops))
strings=$((detail + 8 * ops + $(word 7) + 4 * $(word 8)))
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

# broken <word> <value>: the functions with a loop whose iterations may be in
# each other's way when the file has that value there, or -.
broken() {
  cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
  put "$tmp/bad.core" "$1" "$2"
  status=0
  out=$("$check" --require-kept "$tmp/bad.core") || status=$?
  mixed=$(printf '%s\n' "$out" |
    sed -n 's/: iterations of a parallel loop may use the same memory$//p' | tr '\n' ' ')
  want=0
  [ -z "$mixed" ] || want=1
  [ "$status" = "$want" ] ||
    fail "--require-kept: status $status where '$mixed' may share memory"
  mixed=${mixed% }
  echo "${mixed:--}"
}
# each <first> <n> <old> <by> <new>: what is broken by each word there whose
# row has <old> in the column <by>, once it is <new>, or 1 more for +.
each() {
  seen=
  i=0
  for v in $(words "$4" "$2"); do
    if [ "$v" = "$3" ]; then
      to=$5
      [ "$to" != + ] || to=$(($(word $(($1 + i))) + 1))
      seen="$seen $(broken $(($1 + i)) "$to" | tr ' ' '+')"
    fi
    i=$((i + 1))
  done
}

# Without its mark a loop is any loop, so this is piac's to say.
seen=
i=$detail
for v in $(words "$detail" "$ops"); do
  if [ "$v" = "$(string pia.spread)" ]; then
    cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
    put "$tmp/bad.core" "$i" "$(string '')"
    said "$tmp/bad.core" " $said"
    seen="$seen ${n:--}"
  fi
  i=$((i + 1))
done
[ "$seen" = " 15 16 16 16 14 16 15" ] || fail "without the mark:$seen"
# A condition that is asked in another block.
each "$region" "$ops" "$(string pia_contract.assert)" "$named" +
[ "$seen" = " own after further several labelled lent within within" ] || fail "with conditions elsewhere:$seen"
# At most for less, less for at most, and at most for the same.
each "$detail" "$ops" "$(string 'predicate=2 : i32')" "$detail" "$(string 'predicate=3 : i32')"
[ "$seen" = " several within within" ] || fail "with at most for less:$seen"
each "$detail" "$ops" "$(string 'predicate=0 : i32')" "$detail" "$(string 'predicate=3 : i32')"
[ "$seen" = " own after further - - labelled lent lent lent -" ] || fail "with at most for the same:$seen"
# Other constants, for what says that a slice has 0 cells or 1. The rest are
# where the loops start and how far they step.
each "$detail" "$ops" "$(string 'value=0 : index')" "$detail" "$(string 'value=1 : index')"
[ "$seen" = " lent" ] || fail "with 1 for 0:$seen"
each "$detail" "$ops" "$(string 'value=1 : index')" "$detail" "$(string 'value=0 : index')"
[ "$seen" = " - - - - - - - - lent -" ] || fail "with 0 for 1:$seen"
# Before an iteration uses its cells, what others did to them is forgotten, and
# the operation that does so names the same cells: not other values for them.
for change in "0, 0, 0, 0/1, 1, 0, 0, 0, 1:own lent" "0, 0, 0, 1/1, 1, 0, 0, 0, 0:after" \
  "0, 0, 1, 0/1, 1, 0, 1, 0, 0:several within" "0, 1, 0, 0/1, 1, 0, 0, 1, 0:further" \
  "1, 0, 0, 0/1, 1, 0, 1, 0, 0:labelled"; do
  LC_ALL=C sed "s/1, 1, ${change%:*}/g" "$core" >"$tmp/other.core"
  out=$("$check" --require-kept "$tmp/other.core") && fail "--require-kept takes ${change%:*}"
  seen=$(printf '%s\n' "$out" |
    sed -n 's/: iterations of a parallel loop may use the same memory$//p' | tr '\n' ' ')
  [ "$seen" = "${change#*:} " ] || fail "with ${change%:*}: $seen"
done
echo PASS
