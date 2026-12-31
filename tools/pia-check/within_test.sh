#!/bin/sh
# Which views of a buffer as another type stay in it, as pia-check counts them
# on a core file, and that it says so of none when what makes the view fit is
# changed in the file.
set -eu
. "$1"
piac=$2
check=$3
casts=$4

core=$tmp/casts.core
"$piac" --verify --no-lint --core-file="$core" "$casts" >/dev/null ||
  fail "piac, on casts"
expect 0 "$core" "coverage checked"
expect 0 "$core" "8 casts stay within the buffer that they are made of"
expect 0 "$core" "1 views are of memory that nothing vouches for"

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
empty=$(string '')
bytes=$(string '!pia.slice<!pia.int<0, 255>>')
wide=$(string '!pia.slice<!pia.int<0, 18446744073709551615>>')
half=$(string '!pia.slice<!pia.int<0, 4294967295>>')
exact=$(string 'overflow=0 : i32')

# broken <word> <value>: the functions with a view that may be of more memory
# than there is when the file has that value there, but for free, or -.
broken() {
  cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
  put "$tmp/bad.core" "$1" "$2"
  status=0
  out=$("$check" --require-kept "$tmp/bad.core") || status=$?
  [ "$status" = 1 ] || fail "--require-kept: status $status"
  over=$(printf '%s\n' "$out" |
    sed -n 's/: a view may be of more memory than is known to be there$//p' | tr '\n' ' ')
  case $over in
    *"free ") over=${over%free } ;;
    *) fail "free is not named" ;;
  esac
  over=${over% }
  echo "${over:--}" | tr ' ' '+'
}
[ "$(broken "$detail" "$(word "$detail")")" = - ] || fail "as it is"

# each <first> <n> <old> <new>: what is broken by each word there that is
# <old>, once it is <new>, but where nothing is.
each() {
  seen=
  i=$1
  for v in $(words "$1" "$2"); do
    if [ "$v" = "$3" ]; then
      now=$(broken "$i" "$4")
      [ "$now" = - ] || seen="$seen $now"
    fi
    i=$((i + 1))
  done
  echo "$seen"
}
# is <what> <seen> <want>
is() { [ "$2" = "$3" ] || fail "$1:$2"; }

# Of wider elements than bytes, either the buffer that a view is made of or the
# view of one's bytes.
is "bytes for wider elements" "$(each "$types" "$(word 8)" "$bytes" "$wide")" \
  " definition+of+some first further words octets pairs"
# A view of elements that are larger than the file says.
is "a view of larger elements" "$(each "$types" "$(word 8)" "$half" "$wide")" " words"
# The end of a slice that may have wrapped. Where a view is of the bytes of some
# elements, a product that wraps gives fewer.
is "sums that may wrap" "$(each "$detail" "$ops" "$exact" "$empty")" " first first further further"
# Another number for the bytes of an element, in the code or in what the file
# says of the view.
eight=$(string 'value=8 : i128')
four=$(string 'value=4 : i128')
is "4 for 8" "$(each "$detail" "$ops" "$eight" "$four")" " first first further further pairs pairs"
is "8 for 4" "$(each "$detail" "$ops" "$four" "$eight")" " words words octets octets"
# The views of a record's other fields.
is "fields" "$(each "$detail" "$ops" "$(string pia.part)" "$empty")" " pairs pairs"
echo PASS
