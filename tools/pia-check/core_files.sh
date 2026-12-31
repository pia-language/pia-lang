# What the tests of pia-check on core files share, read by check_test.sh,
# counting_test.sh, gone_test.sh, lends_test.sh, held_test.sh, marks_test.sh,
# solve_test.sh, guarded_test.sh and raised_test.sh once they have set `check`,
# the checker, and `core`, the file whose words they read. They are nine tests as
# the many small programs that they start are slow to start on macOS (#2157).
# shellcheck shell=sh
tmp=${TEST_TMPDIR:-$(mktemp -d)}

fail() {
  echo "FAIL: $1" >&2
  exit 1
}
# judge <file>: what the rules say of it. A fact that no rule bears out counts
# as taken on the compiler's word here, though the solver may prove it from the
# facts before it, which has a test of its own at the end.
judge() {
  status=0
  out=$("$check" "$1") || status=$?
  out=$(printf '%s\n' "$out" | awk '
    / more follow from the facts before them/ { n = $1; next }
    / more are taken on the compiler/ { $1 += n }
    { print }')
}
# expect <status> <file> <words of the output>
expect() {
  judge "$2"
  [ "$status" = "$1" ] || fail "$2: status $status, not $1: $out"
  case $out in *"$3"*) ;; *) fail "$2: no '$3' in: $out" ;; esac
}
# word <n>: the file's nth big-endian word, after its first 8 bytes.
word() {
  od -An -v -tu1 -j $((8 + 4 * $1)) -N 4 "$core" |
    awk 'NF { print (($1 * 256 + $2) * 256 + $3) * 256 + $4 }'
}
# words <first> <n>: that many words of the file from there on, read at once.
words() {
  od -An -v -tu1 -j $((8 + 4 * $1)) -N $((4 * $2)) "$core" |
    awk '{ for (k = 1; k <= NF; k++) { x = x * 256 + $k; if (++b == 4) { print x; x = 0; b = 0 } } }'
}
# said <file> <words>: sets n to the number before the words in what pia-check
# says of the file, or to nothing. It starts no other program, as the loops
# that try each word of a file call it over a thousand times, and starting one
# is slow on macOS.
nl='
'
said() {
  out=$("$check" "$1") || :
  n=
  case $out in *"$2"*) n=${out%%"$2"*} n=${n##*"$nl"} ;; esac
}
# put <file> <n> <value>: sets that word.
put() {
  # shellcheck disable=SC2059
  printf "$(printf '\\%03o' $(($3 >> 24 & 255)) $(($3 >> 16 & 255)) \
    $(($3 >> 8 & 255)) $(($3 & 255)))" |
    dd of="$1" bs=1 seek=$((8 + 4 * $2)) conv=notrunc 2>/dev/null
}
