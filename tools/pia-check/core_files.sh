# What the tests of pia-check on core files share, read by check_test.sh,
# facts_test.sh, loops_test.sh,
# counting_test.sh, gone_test.sh, lasting_test.sh, lends_test.sh, held_test.sh,
# marks_test.sh, owned_test.sh, runs_test.sh, telling_test.sh, copies_test.sh, solve_test.sh, guarded_test.sh, raised_test.sh,
# within_test.sh and yielded_test.sh once they have set `check`, the checker, and `core`, the file whose words they
# read. They are tests apart as the many small programs that they start are slow
# to start on macOS (#2157).
# shellcheck shell=sh
tmp=${TEST_TMPDIR:-$(mktemp -d)}

nl='
'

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
  # Most say 0 there, and need no other program.
  case $out in *"$nl"0" more follow from the facts before them"*) return ;; esac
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
  # shellcheck disable=SC2046
  set -- $(od -An -v -tu1 -j $((8 + 4 * $1)) -N 4 "$core")
  [ $# != 4 ] || echo $(((($1 * 256 + $2) * 256 + $3) * 256 + $4))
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
# string <text>: which of the file's strings it is, whole. `strings` is the word
# that their ends start at and `text` the byte that they do.
string() {
  words "$strings" "$(word 0)" >"$tmp/ends"
  tail -c +$((text + 1)) "$core" | LC_ALL=C awk -v want="$1" -v ends="$tmp/ends" '
    { all = all (NR > 1 ? "\n" : "") $0 }
    END { while ((getline end < ends) > 0) {
        if (substr(all, from + 1, end - from) == want) { print n + 0; exit }
        from = end; n++ } }'
}

# as_other <name> <other>: the file with the second name, which it lists too, for
# each term that has the first.
as_other() {
  terms=$((9 + 6 * $(word 1) + 7 * $(word 2) + 5 * $(word 3)))
  strings=$((terms + 3 * $(word 4) + $(word 5) + 4 * $(word 6) + 3 * $(word 1) + 8 * $(word 2) + $(word 7) + 4 * $(word 8)))
  text=$((8 + 4 * (strings + $(word 0))))
  was=$(string "$1") now=$(string "$2")
  [ -n "$was" ] && [ -n "$now" ] || fail "no name $1, or no $2"
  cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
  n=0
  for t in $(words "$terms" "$(word 4)"); do
    [ "$t" != "$was" ] || put "$tmp/bad.core" $((terms + n)) "$now"
    n=$((n + 1))
  done
}
# swapped <name> <other>: the file with each of the two names in place of the other.
# A file where the other is none has the first changed into it, and no more.
swapped() {
  LC_ALL=C sed "s/$1/@swap@/g;s/$2/$1/g;s/@swap@/$2/g" "$core" >"$tmp/bad.core"
}
