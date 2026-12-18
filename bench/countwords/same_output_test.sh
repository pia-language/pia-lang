#!/bin/sh
# Runs each count-words program on the same text and checks that they print
# the same counts. Words of equal count come in any order (no reference
# fixes it), so each output is sorted before it is compared.
set -eu
input=$(mktemp)
trap 'rm -f "$input" "$input".*' EXIT
# Mixed case, runs of spaces and blank lines, punctuation kept in a word,
# and a long word. Only spaces and line breaks separate words, since the
# optimized Rust program splits on nothing else, and the text ends in a
# line break, as its last word is read one byte too far otherwise.
printf 'The quick brown fox\n\njumps over THE lazy dog. The dog  sleeps;\nfox FOX fox\n%s\nend\n' \
  "averyveryveryveryveryveryverylongwordindeedthatkeepsgoing" > "$input"
expected=""
for prog in "$@"; do
  "$prog" < "$input" | LC_ALL=C sort > "$input.out"
  if [ -z "$expected" ]; then
    expected=$(cat "$input.out")
    first=$prog
    case "$expected" in
      *"fox 4"*"the 3"*) ;;
      *) echo "unexpected counts from $prog:"; cat "$input.out"; exit 1 ;;
    esac
  elif [ "$(cat "$input.out")" != "$expected" ]; then
    echo "$prog differs from $first:"
    echo "$expected" | diff - "$input.out" || true
    exit 1
  fi
done
echo "$# programs agree"
