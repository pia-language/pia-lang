#!/bin/sh
# Which operands that a call may keep nobody else may hold where it matters, as
# pia-check counts them on a core file: not where an operation that shows it is
# another's, or a call may keep more than the file said.
set -eu
. "$1"
piac=$2
check=$3
given=$4
parts=$5

# shown <file>: how many are shown, and how many are not.
shown() {
  said "$1" " operands that a call may keep are used by nobody else where that matters"
  some=${n:-0}
  said "$1" " more may be, for all that the rules here show"
  echo "$some ${n:-0}"
}
core=$tmp/given.core
"$piac" --verify --no-lint --core-file="$core" "$given" >/dev/null ||
  fail "piac, on given"
expect 0 "$core" "coverage checked"
[ "$(shown "$core")" = "6 2" ] || fail "$(shown "$core") kept operands are shown and not, not 6 2"

# --require-kept refuses a file with one that is not shown, and names both
# functions that have one.
status=0
out=$("$check" --require-kept "$core") || status=$?
[ "$status" = 1 ] || fail "--require-kept: status $status, not 1: $out"
for f in several shared; do
  case $out in
  *"$f: a call may keep memory that somebody else may hold"*) ;;
  *) fail "--require-kept does not name $f: $out" ;;
  esac
done

# An operation that no rule knows may do anything with what it is given, and an
# `if` that is none has no arms that leave each other alone.
for op in "pia.store 4 4" "pia.load 5 3" "func.call 0 8" "scf.if 3 5" \
  "pia.len 1 7" "index 1 7"; do
  name=${op%% *}
  LC_ALL=C sed "s/$name/xxx$(echo "$name" | cut -c4-)/g" "$core" >"$tmp/bad.core"
  [ "$(shown "$tmp/bad.core")" = "${op#* }" ] ||
    fail "$(shown "$tmp/bad.core") are shown and not without $name, not ${op#* }"
done

# The columns of what a call may write, may keep and may keep to write come
# last of those of the operations.
ops=$(word 2)
made=$((9 + 6 * $(word 1) + 7 * ops + 5 * $(word 3) + 3 * $(word 4) + $(word 5) + 4 * $(word 6) + 3 * $(word 1)))
keeps=$((made + 6 * ops))
lends=$((keeps + ops))
# Where the file says of a call that it keeps nothing, there is one less to
# show, and nothing else changes.
i=0
less=0
for old in $(words "$keeps" "$ops"); do
  if [ "$old" != 0 ]; then
    cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
    put "$tmp/bad.core" $((keeps + i)) 0
    [ "$old" = 1 ] || fail "a call keeps $old, not its first operand"
    case $(shown "$tmp/bad.core") in
    "5 2" | "6 1") less=$((less + 1)) ;;
    *) fail "$(shown "$tmp/bad.core") are shown and not where a call keeps nothing" ;;
    esac
    # What it may keep to write, it may not keep only to read: the one that
    # is read after is not shown any more.
    put "$tmp/bad.core" $((keeps + i)) "$old"
    put "$tmp/bad.core" $((lends + i)) "$old"
    [ "$(shown "$tmp/bad.core")" = "6 2" ] || lent=$i
  fi
  i=$((i + 1))
done
[ "$less" = 8 ] || fail "$less calls keep something, not 8"
[ -n "${lent:-}" ] || fail "a call that keeps to write is as one that keeps to read"

# After a record, it is the memory that a call may keep, not one of its fields.
"$piac" --verify --no-lint --core-file="$tmp/parts.core" "$parts" >/dev/null ||
  fail "piac, on parts"
[ "$(shown "$tmp/parts.core")" = "0 1" ] ||
  fail "$(shown "$tmp/parts.core") kept operands are shown and not after a record, not 0 1"
echo PASS
