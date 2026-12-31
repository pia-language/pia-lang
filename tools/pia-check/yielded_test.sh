#!/bin/sh
# What pia-check says of a loop over a generator, whose functions call each
# other in their contracts, and of what a contract asks of a call: not that it
# asks for what the function needs once the file has it ask for less.
set -eu
. "$1"
piac=$2
check=$3
yielded=$4

core=$tmp/yielded.core
"$piac" --verify --no-lint --core-file="$core" "$yielded" >/dev/null ||
  fail "piac, on yielded"
expect 0 "$core" "0 more are taken on the compiler's word"
expect 0 "$core" "0 more are not known to"
expect 0 "$core" "2 preconditions of functions proved another way"
expect 0 "$core" "0 more may ask for less"

fns=$(word 1)
facts=$(word 6)
hows=$((9 + fns))
ends=$((9 + 5 * fns))
terms=$((9 + 6 * fns + 7 * $(word 2) + 5 * $(word 3) + 3 * $(word 4) + $(word 5) + facts))
strings=$((9 + 6 * fns + 7 * $(word 2) + 5 * $(word 3) + 3 * $(word 4) + $(word 5) + 4 * facts + 3 * fns))
strings=$((strings + 8 * $(word 2) + $(word 7) + 4 * $(word 8)))
text=$((8 + 4 * (strings + $(word 0))))
asks=$(string requires)

# open <file>: how much of it is taken on the compiler's word.
open() {
  "$check" "$1" | sed -n -e "s/^\([0-9]*\) more are taken on the compiler's word$/\1/p" \
    -e 's/^\([0-9]*\) more follow from the facts before them.*/\1/p' \
    -e 's/^\([0-9]*\) more may ask for less$/\1/p' |
    awk '{ n += $1 } END { print n + 0 }'
}
[ "$(open "$core")" = 0 ] || fail "something is open in yielded"

# Each contract that asks for something asks for what its first fact says
# instead: a range.
seen=0
other=0
f=0
while [ "$f" -lt "$fns" ]; do
  lo=0
  [ "$f" = 0 ] || lo=$(word $((ends + f - 1)))
  hi=$(word $((ends + f)))
  x=$lo
  while [ "$(word $((hows + f)))" = 7 ] && [ "$x" -lt "$hi" ]; do
    if [ "$(word $((terms + 2 * facts + x)))" = "$asks" ]; then
      cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
      put "$tmp/bad.core" $((terms + x)) "$(word $((terms + lo)))"
      [ "$(open "$tmp/bad.core")" != 0 ] || fail "contract $f may ask for less"
      case $("$check" "$tmp/bad.core") in *"${nl}1 more may ask for less"*) other=$((other + 1)) ;; esac
      seen=$((seen + 1))
    fi
    x=$((x + 1))
  done
  f=$((f + 1))
done
[ "$seen" = 7 ] || fail "$seen contracts ask for something, not 7"
[ "$other" = 2 ] || fail "$other are of a function proved another way, not 2"

# A call in the loop promises something on the condition that the iteration is
# reached, which is what its precondition asks. With no condition nothing says
# that the precondition holds.
f=0
while [ "$(string last)" != "$(word $((9 + f)))" ] || [ "$(word $((hows + f)))" != 0 ]; do
  f=$((f + 1))
done
lo=0
[ "$f" = 0 ] || lo=$(word $((ends + f - 1)))
base=$(word $((9 + 4 * fns + f - 1)))
tops=$((terms - facts - $(word 5) - 3 * $(word 4)))
stops=$((tops + 2 * $(word 4)))
args=$((stops + $(word 4)))
implies=$(string smt.implies)
true=$(string 'smt.constant value=true')
yes=0
while [ "$(word $((tops + base + yes)))" != "$true" ]; do yes=$((yes + 1)); done
lost=0
x=$lo
while [ "$x" -lt "$(word $((ends + f)))" ]; do
  t=$((base + $(word $((terms + x)))))
  a=$((args + $(word $((stops + t - 1)))))
  if [ "$(word $((tops + t)))" = "$implies" ] && [ "$(word "$a")" != "$yes" ]; then
    cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
    put "$tmp/bad.core" "$a" "$yes"
    [ "$(open "$tmp/bad.core")" = 0 ] || lost=$((lost + 1))
  fi
  x=$((x + 1))
done
[ "$lost" = 17 ] || fail "$lost promises are lost with their conditions, not 17"
echo PASS
