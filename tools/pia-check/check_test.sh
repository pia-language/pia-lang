#!/bin/sh
# pia-check on the core files piac writes: a proved module is covered; a
# goal that failed, was not raised or was raised for another rule is
# noticed; and a file that is cut short or is not one is refused.
set -eu
piac=$1
check=$2
src=$3
tmp=${TEST_TMPDIR:-$(mktemp -d)}
core=$tmp/good.core

fail() {
  echo "FAIL: $1" >&2
  exit 1
}
# expect <status> <file> <words of the output>
expect() {
  status=0
  out=$("$check" "$2") || status=$?
  [ "$status" = "$1" ] || fail "$2: status $status, not $1: $out"
  case $out in *"$3"*) ;; *) fail "$2: no '$3' in: $out" ;; esac
}
# word <n>: the file's nth big-endian word, after its first 8 bytes.
word() {
  od -An -v -tu1 -j $((8 + 4 * $1)) -N 4 "$core" |
    awk '{ print (($1 * 256 + $2) * 256 + $3) * 256 + $4 }'
}
# put <file> <n> <value>: sets that word, to a value under 256.
put() {
  printf '\0\0\0' | dd of="$1" bs=1 seek=$((8 + 4 * $2)) conv=notrunc 2>/dev/null
  # shellcheck disable=SC2059
  printf "\\$(printf %03o "$3")" |
    dd of="$1" bs=1 seek=$((11 + 4 * $2)) conv=notrunc 2>/dev/null
}

"$piac" --verify --core-file="$core" "$src" >"$tmp/report" || fail "piac"
expect 0 "$core" "coverage checked"
expect 0 "$core" "3 functions by their own goals"

fns=$(word 1)
ops=$(word 2)
goals=$(word 3)
[ "$goals" -gt 0 ] || fail "no goals"
kind=$((4 + 4 * fns + 4 * ops))
proved=$((kind + goals))

# Each contract goal in turn: not proved, and raised for a rule there is
# none of, which is as if it had not been raised.
tried=0
g=0
while [ "$g" -lt "$goals" ]; do
  if [ "$(word $((kind + g)))" -le 4 ]; then
    cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
    put "$tmp/bad.core" $((proved + g)) 1
    expect 1 "$tmp/bad.core" "is missing or not proved"
    cp "$core" "$tmp/bad.core"
    put "$tmp/bad.core" $((kind + g)) 77
    expect 1 "$tmp/bad.core" "is missing or not proved"
    tried=$((tried + 1))
  fi
  g=$((g + 1))
done
[ "$tried" = 5 ] || fail "$tried contract goals, not 5"

# An index out of range, a file cut short, and other files.
cp "$core" "$tmp/bad.core"
put "$tmp/bad.core" 4 255
expect 2 "$tmp/bad.core" "not a core file"
head -c 100 "$core" >"$tmp/short.core"
expect 2 "$tmp/short.core" "not a core file"
expect 2 "$src" "not a core file"
expect 2 "$tmp/none.core" "cannot be read"

# The file needs every goal, decided.
if "$piac" --verify --verify-only=total --core-file="$tmp/x" "$src" 2>/dev/null; then
  fail "--core-file with --verify-only"
fi
echo PASS
