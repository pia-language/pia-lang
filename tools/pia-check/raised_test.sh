#!/bin/sh
# Which goals ask what the code says, as pia-check counts them on core files: in
# loops, of bounds and of calls too, but not where a term, a length, an operand
# or a question is another's.
set -eu
. "$1"
piac=$2
check=$3
raised=$4
reached=$5
called=$6
kept=$7
shifted=$8
quiet=$9
bound=${10}
own=${11}
written=${12}
tally=${13}
under=${14}
always=${15}
distances=${16}
stopped=${17}
ended=${18}
kinds=${19}
ranged=${20}
promised=${21}
given=${22}
passed=${23}
returned=${24}
emptied=${25}
repeated=${26}
arrays=${27}
inside=${28}
met=${29}
lent=${30}
borrowing=${31}
lemmas=${32}
reading=${33}
bytes=${34}
tables=${35}
whole=${36}
around=${37}
rows=${38}
atomics=${39}
trees=${40}
costs=${41}
capped=${42}
leaving=${43}
back=${44}
reals=${45}
alike=${46}
tiles=${47}
every=${48}
echoed=${49}
restated=${50}
handed=${51}
encoded=${52}
defined=${53}
loose=${54}
vowed=${55}
unknown=${56}
thrice=${57}
leaning=${58}
dearer=${59}
aimed=${60}
parts=${61}
grids=${62}
named=${63}
sided=${64}
anywhere=${65}
begun=${66}
computed=${67}
matched=${68}
fronts=${69}
regained=${70}
before=${71}
widths=${72}
stateful=${73}
measured=${74}
sworn=${75}
unnamed=${76}
doubly=${77}
elsewhere=${78}
earlier=${79}
stacked=${80}
recalled=${81}
hollow=${82}
deep=${83}
factors=${84}
sliced=${85}
handed_on=${86}
relaid=${87}
either_cut=${88}
asked_of_part=${89}
cut_when_called=${90}
chained=${91}
joined=${92}
turned=${93}
each_of_slice=${94}
unread=${95}
like_shaped=${96}
typed_sums=${97}
by_round=${98}
by_steps=${99}
signed_index=${100}
squares=${101}
floats=${102}
floated=${103}
dividends=${104}
shift_kept=${105}
inner_while=${106}
sieve=${107}
vector_push=${108}
given_slice=${109}
called_under=${110}
below_zero=${111}
called_in_loop=${112}
called_in_spec=${113}
evened=${114}
remainders=${115}
passed_rows=${116}
kept_rows=${117}
put_last=${118}
held_slices=${119}
places=${120}

asks() {
  said "$1" "$line"
  echo "$n"
}
# renamed <name and goals>...: how many goals count without each name.
renamed() {
  for op in "$@"; do
    LC_ALL=C sed "s/${op% *}/xxx$(echo "${op% *}" | cut -c4-)/g" "$core" >"$tmp/bad.core"
    [ "$(asks "$tmp/bad.core")" = "${op##* }" ] ||
      fail "$(asks "$tmp/bad.core") goals ask what the code says without ${op% *}, not ${op##* }"
  done
}
# wanted <goals> <first> <words> <needed>: how many of the words, each a term or
# an operand, have a goal count no more when they are another.
wanted() {
  lost=0
  i=0
  cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
  for old in $(words "$2" "$3"); do
    put "$tmp/bad.core" $(($2 + i)) $((old == 1 ? 2 : 1))
    said "$tmp/bad.core" "$line"
    [ "$n" = "$1" ] || lost=$((lost + 1))
    cp "$core" "$tmp/bad.core"
    i=$((i + 1))
  done
  [ "$i" = "$3" ] || fail "$i words read, not $3"
  [ "$lost" = "$4" ] || fail "$lost of $3 words of the code are needed, not $4"
}
# code <goals> <terms> <lengths> <operands>: how many of each are needed.
code() {
  uses=$((9 + 6 * $(word 1) + 7 * $(word 2) + 5 * $(word 3) + 3 * $(word 4) + $(word 5) + 4 * $(word 6) + 3 * $(word 1) + 8 * $(word 2)))
  terms=$((uses + $(word 7) + $(word 8)))
  wanted "$1" "$terms" "$(word 8)" "$2"
  wanted "$1" $((terms + $(word 8))) "$(word 8)" "$3"
  wanted "$1" "$uses" "$(word 7)" "$4"
}
# turn: whether the next part of this test is one for this shard to run (macOS
# has time for a few of them only). Each reads a core file of its own.
[ -z "${TEST_SHARD_STATUS_FILE-}" ] || touch "$TEST_SHARD_STATUS_FILE"
part=0
turn() {
  part=$((part + 1))
  line=" goals ask what the rules here say"
  [ $((part % ${TEST_TOTAL_SHARDS:-1})) = "${TEST_SHARD_INDEX:-0}" ]
}

# Fourteen goals ask what the code says, and one of a product that its term may
# have no room for does not. Each stops counting when it asks for something else,
# and some do when an operation or an operator that makes them is renamed.
if turn; then
  core=$tmp/raised.core
  "$piac" --verify --no-lint --core-file="$core" "$raised" >/dev/null ||
    fail "piac, on raised"
  expect 0 "$core" "1 more ask for something that no rule here says yet"
  [ "$(asks "$core")" = 14 ] || fail "$(asks "$core") goals ask what the code says, not 14"
  renamed "pia.constant 2" "arith.constant 13" "pia.cmp 6" "arith.xori 13" \
    "arith.andi 11" "arith.ori 10" "pia.add 12" "pia.sub 10" "pia.mul 10" \
    "pia.div 8" "pia.rem 10" "pia.convert 6" "pia.from_index 12" "scf.if 5" \
    "scf.yield 10" "pia.len 12" "overflow=0 2" \
    "predicate=1 13" "pia_contract.ensures 10" "pia_contract.assert 13" \
    "smt.eq 6" "smt.ite 10" "smt.bv.neg 10"
  asked=$((9 + 6 * $(word 1) + 7 * $(word 2) + 4 * $(word 3)))
  lost=0
  g=0
  cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
  for old in $(words "$asked" "$(word 3)"); do
    put "$tmp/bad.core" $((asked + g)) 1
    said "$tmp/bad.core" " goals ask what the rules here say"
    [ "$n" = 14 ] || lost=$((lost + 1))
    cp "$core" "$tmp/bad.core"
    g=$((g + 1))
  done
  [ "$lost" = 14 ] || fail "$lost goals have to ask what they do, not 14"
  # So do some when the term of a value, the length of one or an operand is
  # another, but for those that only the product, a `requires` or a `return`
  # reads.
  code 14 27 1 91
fi

# The same of bounds, lengths and what is so in an iteration of a loop. The
# length of a buffer that has it from another, no rule says yet.
if turn; then
  core=$tmp/reached.core
  "$piac" --verify --no-lint --core-file="$core" "$reached" >/dev/null ||
    fail "piac, on reached"
  expect 0 "$core" "1 more ask for something that no rule here says yet"
  [ "$(asks "$core")" = 14 ] || fail "$(asks "$core") goals in loops ask what the code says, not 14"
  renamed "scf.for 9" "scf.while 8" "scf.condition 9" "pia.load 12" \
    "pia.store 12" "pia.slice 9" "pia.len 2" "pia.array 13" "pred=0 5" "pred=3 4" \
    "smt.bv.neg 8" "pia.to_index 4"
  code 14 44 9 70

  # Two rows of its contracts are about a buffer as a loop leaves it, which only
  # the function's own goals read. They count while the bounds are its elements'.
  line=" more that calls rely on are what the types of a contract say"
  expect 0 "$core" "0 more say something else, such as what a result is of what a call is given"
  [ "$(asks "$core")" = 16 ] || fail "$(asks "$core") rows are what a type says, not 16"
  renamed "smt.array.select 7" "smt.and 0" "!pia.slice 5"
  line=" goals ask what the rules here say"
fi

# The same of what a call asks for, which is read from the code of the function
# called, and applies a specification function's name where that calls one. An
# array it reads is what the buffer has there, before a write or after, as is
# that of an element that the code loads. Which of two `requires` a goal is for
# is the order of the goals.
if turn; then
  core=$tmp/called.core
  "$piac" --verify --no-lint --core-file="$core" "$called" >/dev/null ||
    fail "piac, on called"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  # Four goals still count when `smt.apply_func` has another name everywhere: the
  # row of the called function's contract then says the same of it, and that row is
  # what no longer counts.
  [ "$(asks "$core")" = 33 ] || fail "$(asks "$core") goals of calls ask what the code says, not 33"
  renamed "func.call 14" "pia_contract.requires 14" "pia.len 22" "pia.constant 2" \
    "pia.add 26" "pia.sub 26" "pia.mul 31" "pia.div 29" "pia.rem 32" "pia.cmp 14" \
    "predicate=1 31" "arith.andi 29" "arith.ori 25" "arith.cmpi 32" \
    "arith.constant 31" "pia.slice 26" "smt.apply_func 30" \
    "pia.load 22" "pia.store 29" "smt.array.select 25"
  code 33 40 10 176
  # In `again`, two calls ask the same of one buffer, which a call writes in
  # between, so each reads an array of its own: the goal of the second does not
  # count when it passes the first one's array.
  args=$((9 + 6 * $(word 1) + 7 * $(word 2) + 5 * $(word 3) + 3 * $(word 4)))
  swap=$(words "$args" "$(word 5)" | awk '{ x[NR] = $1 }
    END { for (q = NR - 2; q > 40; q--) for (p = q - 1; p > q - 40; p--)
      if (x[p] == x[q] && x[p + 1] < x[p] && x[p] < x[q + 1] && x[p + 2] == 1 && x[q + 2] == 1) { print q, x[p + 1]; exit } }')
  [ -n "$swap" ] || fail "no two arrays for what one buffer has"
  cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
  put "$tmp/bad.core" $((args + ${swap% *})) "${swap#* }"
  [ "$(asks "$tmp/bad.core")" = 32 ] || fail "$(asks "$tmp/bad.core") goals count with an array from before a write, not 32"
fi

# The same of what a loop keeps, on entry and after an iteration, and of its
# measure. A sum that is only returned has no term, so its goal has the only one.
if turn; then
  core=$tmp/kept.core
  "$piac" --verify --no-lint --core-file="$core" "$kept" >/dev/null ||
    fail "piac, on kept"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  [ "$(asks "$core")" = 19 ] || fail "$(asks "$core") goals of what loops keep ask what the code says, not 19"
  renamed "scf.for 10" "scf.while 10" "scf.condition 12" "scf.yield 14" \
    "pia.sub 11" "pia.add 13" "pia.cmp 7" "pia.mul 17" "arith.andi 17" \
    "scf.if 17" "pia.to_index 12" "pia.from_index 16" "pia.convert 17"
  code 19 40 0 74
fi

# The same of operators on bits, of how far a shift is, of results that no other
# goal reads and of a recursive call's measure.
if turn; then
  core=$tmp/shifted.core
  "$piac" --verify --no-lint --core-file="$core" "$shifted" >/dev/null ||
    fail "piac, on shifted"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  [ "$(asks "$core")" = 18 ] || fail "$(asks "$core") goals of shifts ask what the code says, not 18"
  renamed "pia.band 15" "pia.bor 16" "pia.bxor 16" "pia.shl 11" "pia.shr 13" \
    "pia.add 17" "pia_contract.decreases 17" "func.call 17" "smt.bv.and 15" \
    "smt.bv.or 16" "smt.bv.xor 16" "smt.bv.shl 13" "smt.bv.ashr 14"
  code 18 25 0 54
fi

# The same of a buffer that a function never writes, whose array is one before a
# write to another and after it. It is not when an operand of what writes, or of
# what gives a buffer, is that one. A call has it for an operand where the
# function called does not write it.
if turn; then
  core=$tmp/quiet.core
  "$piac" --verify --no-lint --core-file="$core" "$quiet" >/dev/null ||
    fail "piac, on quiet"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  [ "$(asks "$core")" = 26 ] || fail "$(asks "$core") goals of buffers ask what the code says, not 26"
  renamed "pia.store 20" "pia.load 15"
  code 26 42 7 118
fi

# The same of a quantifier over one variable, in what a call requires and in what
# a loop keeps, whose body stands in another's and whose range is its type's. It
# may say first that what it reads or calls gives numbers of their types, and it
# may read the variable of one around it, or what a function means of a number
# that is one of its type.
if turn; then
  core=$tmp/bound.core
  "$piac" --verify --no-lint --core-file="$core" "$bound" >/dev/null ||
    fail "piac, on bound"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  [ "$(asks "$core")" = 15 ] || fail "$(asks "$core") goals of quantifiers ask what the code says, not 15"
  renamed "pia_contract.forall 7" "pia_contract.exists 14" "pia_contract.yield 6" \
    "smt.forall 7" "smt.exists 14" "smt.implies 6" "bound 6" "spec.near(u8,.u8) 15"
  code 15 25 7 187
fi

# The same of what a function's own claims say, and a callee's, where no term is
# written down for the parts: `old`, an `if`, a sum that stops at the most its
# type has, the equality of a generic's elements, arithmetic on whole numbers and
# the length of a buffer that an `if` picks.
if turn; then
  core=$tmp/own.core
  "$piac" --verify --no-lint --core-file="$core" "$own" >/dev/null ||
    fail "piac, on own"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  [ "$(asks "$core")" = 17 ] || fail "$(asks "$core") goals of claims ask what the code says, not 17"
  renamed "pia_contract.old 13" "scf.if 15" "scf.yield 15" "pia.add 14" \
    "pia.load 8" "smt.ite 13" "pia_contract.assert 16" "pia.eq<t> 16" \
    "pia.exact.cmp 16" "pia.exact.convert 16" "pia.exact.add 16" "pia.exact.sub 16" \
    "pia.exact.mul 16" "pia.exact.constant 16" "smt.int.sub 16" "const.bv2int 16"
  code 17 20 7 184
fi

# The same of what a buffer has after a write: what was stored, the choice of
# what two branches left, and what it had where a branch, a loop or a call has
# only to do with another. A write through a slice of it is one of the buffer's own.
if turn; then
  core=$tmp/written.core
  "$piac" --verify --no-lint --core-file="$core" "$written" >/dev/null ||
    fail "piac, on written"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  [ "$(asks "$core")" = 17 ] || fail "$(asks "$core") goals of writes ask what the code says, not 17"
  renamed "smt.array.store 13" "pia.store 3" "smt.ite 16" "scf.if 12" "scf.for 15" \
    "scf.yield 15" "func.call 16"
  code 17 40 7 95
fi

# The same of how many bits of a number are 1, and how many are 0 before the
# first 1, which are a ladder of tests and sums of parts in a goal. No rule
# reads yet how many bits of what an `&` gives in a contract are 1.
if turn; then
  core=$tmp/tally.core
  "$piac" --verify --no-lint --core-file="$core" "$tally" >/dev/null ||
    fail "piac, on tally"
  expect 0 "$core" "1 more ask for something that no rule here says yet"
  [ "$(asks "$core")" = 10 ] || fail "$(asks "$core") goals of bits ask what the code says, not 10"
  renamed "pia.clz 8" "pia.ctz 7" "pia.popcount 6" "smt.ite 5" "smt.bv.ashr 1" \
    "value=#smt.bv<6148914691236517205 8" "value=#smt.bv<3855 6" "value=#smt.bv<13 4" "!pia.int<0, 0"
  code 10 24 0 46
fi

# The same of what matters only under a condition: the right side of an `&&`, an
# `||` or a `==>` in a contract or a specification, for each reader of it. A call
# of what a concept asks for leaves a buffer as it was, since it may write none of
# its operands.
if turn; then
  core=$tmp/under.core
  "$piac" --verify --no-lint --core-file="$core" "$under" >/dev/null ||
    fail "piac, on needed"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  [ "$(asks "$core")" = 25 ] || fail "$(asks "$core") goals under a condition ask what the code says, not 25"
  renamed "arith.andi 19" "arith.ori 16" "arith.xori 21" "arith.constant 21" \
    "value=true 0" "pia_contract.ensures 22" "pia_contract.yield 25" "func.call 24"
  code 25 59 2 99
fi

# The same of what a quantifier says first: nothing of a variable of a type that
# a generic takes, and what a function that it calls promises of every call,
# which has to be what that function's own row says.
if turn; then
  core=$tmp/always.core
  "$piac" --verify --no-lint --core-file="$core" "$always" >/dev/null ||
    fail "piac, on always"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  [ "$(asks "$core")" = 20 ] || fail "$(asks "$core") goals of quantifiers ask what the code says, not 20"
  renamed "smt.forall 18" "generic.t 18" "smt.implies 18" "spec.count 20"
  # By another name for what `count` gives the goal still follows from what its
  # contract says, and that is then what nobody has shown.
  expect 0 "$tmp/bad.core" "1 more say something else, such as what a result is of what a call is given"
  code 20 30 3 72
fi

# The same of shifts by a distance that is not known, of numbers that a goal
# says fit their type, and of a quantifier in another.
if turn; then
  core=$tmp/distances.core
  "$piac" --verify --no-lint --core-file="$core" "$distances" >/dev/null ||
    fail "piac, on distances"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  [ "$(asks "$core")" = 15 ] || fail "$(asks "$core") goals of distances ask what the code says, not 15"
  renamed "smt.bv.shl 11" "pia.shl.outside 14" "pia.shr.outside 14" "smt.forall 14" "overflow=0 2" "smt.ite 8" \
    "pia.shl 9" "pia.shr 12"
  code 15 22 2 111
fi

# The same of what a loop's count is, which stops at the most its type has, of
# `old` of a number, and of what a claim says first. The equality of a type that
# a generic takes writes to nothing.
if turn; then
  core=$tmp/stopped.core
  "$piac" --verify --no-lint --core-file="$core" "$stopped" >/dev/null ||
    fail "piac, on stopped"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  [ "$(asks "$core")" = 18 ] || fail "$(asks "$core") goals of sums that stop ask what the code says, not 18"
  renamed "smt.ite 13" "pia_contract.old 13" "smt.implies 16" "overflow=2 17" "smt.eq 11"
  code 18 45 4 122
fi

# The same of what stops at both ends of its type, of a shift of a range's type,
# of a value stored under a condition, which its term need say only there, and of
# what a buffer was on entry.
if turn; then
  core=$tmp/ended.core
  "$piac" --verify --no-lint --core-file="$core" "$ended" >/dev/null ||
    fail "piac, on ended"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  [ "$(asks "$core")" = 14 ] || fail "$(asks "$core") goals of what stops ask what the code says, not 14"
  renamed "smt.ite 11" "pia_contract.old 11" "overflow=2 12" "smt.bv.mul 13" "smt.array.store 11" "smt.bv.sdiv 13"
  code 14 21 3 100
fi

# The same of an obligation, of the bits of a number that a claim makes, of a
# branch that no run takes, of two buffers of a generic that are both written and
# of an empty slice.
if turn; then
  core=$tmp/kinds.core
  "$piac" --verify --no-lint --core-file="$core" "$kinds" >/dev/null ||
    fail "piac, on kinds"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  [ "$(asks "$core")" = 17 ] || fail "$(asks "$core") goals of these kinds ask what the code says, not 17"
  renamed "pia.abort 15" "pia.empty 16" "pia.clz 16" "smt.ite 14" "smt.array.store 15" "pia_contract.obligation 16"
  code 17 32 7 171
fi

# The same of what a quantifier says first of a call that asks for its variable
# to be in range.
if turn; then
  core=$tmp/ranged.core
  "$piac" --verify --no-lint --core-file="$core" "$ranged" >/dev/null ||
    fail "piac, on ranged"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  [ "$(asks "$core")" = 14 ] || fail "$(asks "$core") goals over a range ask what the code says, not 14"
  renamed "smt.bv.neg 6" "smt.ite 12" "smt.implies 11" "smt.array.select 12"
  code 14 27 5 102
fi

# The same of what a lemma promises, which need not name the lemma, and of
# variables of two types, which the file has from the outermost in.
if turn; then
  core=$tmp/lemmas.core
  "$piac" --verify --no-lint --core-file="$core" "$lemmas" >/dev/null ||
    fail "piac, on lemmas"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  [ "$(asks "$core")" = 5 ] || fail "$(asks "$core") goals over what lemmas promise ask what the code says, not 5"
fi

# The same of the range of an array's elements, where a function that the array
# is given to reads them: but not where the type or the goal has another bound.
if turn; then
  core=$tmp/reading.core
  "$piac" --verify --no-lint --core-file="$core" "$reading" >/dev/null ||
    fail "piac, on reading"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  [ "$(asks "$core")" = 12 ] || fail "$(asks "$core") goals over an array's elements ask what the code says, not 12"
  for to in "bv<65535>/bv<65534>" "slice<!pia.int<0, 65535>/slice<!pia.int<0, 65536>"; do
    LC_ALL=C sed "s/$to/g" "$core" >"$tmp/bad.core"
    [ "$(asks "$tmp/bad.core")" = 9 ] || fail "$(asks "$tmp/bad.core") goals ask what the code says with $to, not 9"
  done
fi

# The same where what a function means asks for that range, of an array that a
# goal has a name for, that an `if` chose or that a store put a number in. The type has to be that of the array, with the bounds that are asked for.
if turn; then
  core=$tmp/bytes.core
  "$piac" --verify --no-lint --core-file="$core" "$bytes" >/dev/null ||
    fail "piac, on bytes"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  [ "$(asks "$core")" = 7 ] || fail "$(asks "$core") goals over an array of bytes ask what the code says, not 7"
  renamed "smt.ite 6"
  # So may the facts that goals assume, of the same functions at each element.
  expect 0 "$core" "6 more follow from the range that the type of a number, a length or an element has"
  for to in "slice<!pia.int<0, 255>/slice<!pia.int<0, 256> 3" "bv<255>/bv<254> 1"; do
    LC_ALL=C sed "s/${to% *}/g" "$core" >"$tmp/bad.core"
    expect 0 "$tmp/bad.core" "0 more follow from the range that the type of a number, a length or an element has"
    [ "$(asks "$tmp/bad.core")" = "${to##* }" ] || fail "$(asks "$tmp/bad.core") goals ask what the code says of bytes with ${to% *}, not ${to##* }"
  done
fi

# What is read from a string or a table is one of the numbers that its data
# lists, wherever it is. Two goals read the string's and three the table's, and
# each of those needs every number that is listed.
if turn; then
  core=$tmp/tables.core
  "$piac" --verify --no-lint --core-file="$core" "$tables" >/dev/null ||
    fail "piac, on tables"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  [ "$(asks "$core")" = 11 ] || fail "$(asks "$core") goals over tables ask what the code says, not 11"
  without() {
    LC_ALL=C sed "s/$1 : i128/$2 : i128/g" "$core" >"$tmp/bad.core"
    [ "$(asks "$tmp/bad.core")" = "$3" ] || fail "$(asks "$tmp/bad.core") goals ask what the code says of tables with $2 for $1, not $3"
  }
  without 'values=\[72' 'values=[73' 9
  without 101 100 9
  without 'values=\[-1' 'values=[-2' 8
fi

# Three goals count with whole numbers of any size. Two ask that of a number of
# the machine too, so what its sign takes off has to be right.
if turn; then
  core=$tmp/whole.core
  "$piac" --verify --no-lint --core-file="$core" "$whole" >/dev/null ||
    fail "piac, on whole"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  [ "$(asks "$core")" = 3 ] || fail "$(asks "$core") goals over whole numbers ask what the code says, not 3"
  renamed "bv2int 0" "smt.int.sub 0" "smt.int.add 1" "smt.int.mul 2" \
    "295147905179352825856 0"
  for op in '1 1' '2 1' '3 2'; do
    LC_ALL=C sed "s/int.cmp pred=${op% *}/int.cmp pred=0/g" "$core" >"$tmp/bad.core"
    [ "$(asks "$tmp/bad.core")" = "${op#* }" ] || fail "$(asks "$tmp/bad.core") goals ask what the code says with another comparison than ${op% *}, not ${op#* }"
  done
  LC_ALL=C sed 's/value="3"/value="4"/g' "$core" >"$tmp/bad.core"
  [ "$(asks "$tmp/bad.core")" = 2 ] || fail "$(asks "$tmp/bad.core") goals ask what the code says with 4 for 3, not 2"
fi

# What calls assume that a function `ensures` is what its goals claim, for each
# of the nine clauses. One counts no more when what the contract says, what the
# function returns or what a goal claims is another's.
if turn; then
  core=$tmp/promised.core
  "$piac" --verify --no-lint --core-file="$core" "$promised" >/dev/null ||
    fail "piac, on promised"
  line=" promises that calls rely on are what a goal of the function called claims"
  expect 0 "$core" "0 more are of a function whose goals are not known to claim them"
  expect 0 "$core" "0 more are of one that is proved another way"
  [ "$(asks "$core")" = 9 ] || fail "$(asks "$core") promises are what a goal claims, not 9"
  code 9 26 18 54
  facts=$((9 + 6 * $(word 1) + 7 * $(word 2) + 5 * $(word 3) + 3 * $(word 4) + $(word 5)))
  # A clause that the code of its `ensures` says needs none of the goal's terms.
  wanted 9 $((facts + $(word 6))) "$(word 6)" 9
  wanted 9 $((facts + 3 * $(word 6))) "$(word 6)" 9
fi

# The same of what contracts say of each element of a buffer, where a goal asks
# it only of an element in its type's range: of all, of those before a result,
# behind a condition, and of a buffer that one of two paths writes.
if turn; then
  core=$tmp/every.core
  "$piac" --verify --no-lint --core-file="$core" "$every" >/dev/null ||
    fail "piac, on every"
  line=" promises that calls rely on are what a goal of the function called claims"
  expect 0 "$core" "0 more are of a function whose goals are not known to claim them"
  [ "$(asks "$core")" = 5 ] || fail "$(asks "$core") promises of each element are what a goal claims, not 5"
  renamed "smt.bv.cmp 1" "smt.array.select 1" "smt.ite 3" "smt.implies 1"
  # What the loop leaves in `low` is known from the loop too, so its term is not needed.
  code 5 11 8 14
fi

# The same where there is no goal to look at, as the claim is what the code says,
# and where the contract names a function that this one passes its parameters on
# to and the goal has what that gave.
if turn; then
  core=$tmp/echoed.core
  "$piac" --verify --no-lint --core-file="$core" "$echoed" >/dev/null ||
    fail "piac, on echoed"
  line=" promises that calls rely on are what a goal of the function called claims"
  expect 0 "$core" "0 more are of a function whose goals are not known to claim them"
  [ "$(asks "$core")" = 10 ] || fail "$(asks "$core") promises are what a goal or the code says, not 10"
  renamed "func.call 9" "func.return 10" "smt.apply_func 9"
  code 10 27 16 28
fi

# The same of a contract in more bits than its function's goals have, which are
# read from the code of the `ensures`: of two results, and of a buffer before the
# call and after it.
if turn; then
  core=$tmp/restated.core
  "$piac" --verify --no-lint --core-file="$core" "$restated" >/dev/null ||
    fail "piac, on restated"
  line=" promises that calls rely on are what a goal of the function called claims"
  expect 0 "$core" "0 more are of a function whose goals are not known to claim them"
  [ "$(asks "$core")" = 6 ] || fail "$(asks "$core") promises are what a goal claims, not 6"
  renamed "pia_contract.ensures 0" "smt.array.select 2" "smt.implies 4"
  code 6 24 15 73
  # A row may go by one of the things that the contract says a constant is, so a
  # call has to have it be all of them, as where the contract has the result for
  # what a parameter is after the call.
  line=" calls assume a contract of what they pass and what they get back"
  [ "$(asks "$core")" = 2 ] || fail "$(asks "$core") calls assume a contract of what they pass, not 2"
  code 2 7 11 8
fi

# A buffer that a call gives back where it was passed: the contract may have one
# number for the result and for what the parameter is after the call, which the
# code called has as one value, so it is enough that a call has it be one of them.
# The second call has it so of how long the slices are that a buffer holds.
if turn; then
  core=$tmp/handed.core
  "$piac" --verify --no-lint --core-file="$core" "$handed" >/dev/null ||
    fail "piac, on handed"
  line=" calls assume a contract of what they pass and what they get back"
  expect 0 "$core" "0 more are not known to"
  [ "$(asks "$core")" = 2 ] || fail "$(asks "$core") calls assume a contract of what they are given back, not 2"
  code 2 6 12 10
fi

# The three calls assume a contract of what they pass and what they get back: a
# number, a buffer before the call and after it, and which result is which. One
# counts no more when what the contract or the caller has for one is another's.
if turn; then
  core=$tmp/given.core
  "$piac" --verify --no-lint --core-file="$core" "$given" >/dev/null ||
    fail "piac, on given"
  line=" calls assume a contract of what they pass and what they get back"
  expect 0 "$core" "0 more are not known to"
  [ "$(asks "$core")" = 3 ] || fail "$(asks "$core") calls assume a contract of what they have, not 3"
  code 3 12 10 11
fi

# The same of what a call passes that is no parameter: constant data, which is
# read from the attribute that lists it, a buffer that an `if` chose, what a
# buffer had on entry, numbers that a specification works out, buffers of a
# fixed length, and what a call makes that only its own facts name.
if turn; then
  core=$tmp/passed.core
  "$piac" --verify --no-lint --core-file="$core" "$passed" >/dev/null ||
    fail "piac, on passed"
  line=" calls assume a contract of what they pass and what they get back"
  expect 0 "$core" "0 more are not known to"
  [ "$(asks "$core")" = 12 ] || fail "$(asks "$core") calls assume a contract of what they pass, not 12"
  renamed "values=.109 11" "i128,.97 11" "pia.const_array 11" "pia.slice 11" "scf.if 9" \
    "pia_contract.old 11" "smt.array.store 11" "smt.ite 11" "pia.exact.sub 11" \
    "smt.int.sub 11"
  code 12 24 24 42
  # And the rows of its contracts that say what a type does. Nine more say what a function gives. One counts no more when the type, a bound or
  # the value is another's.
  line=" more that calls rely on are what the types of a contract say"
  expect 0 "$core" "9 more are what a function gives by its own code"
  expect 0 "$core" "0 more say something else, such as what a result is of what a call is given"
  [ "$(asks "$core")" = 44 ] || fail "$(asks "$core") rows are what a type says, not 44"
  renamed "pia.int<0,.255> 10" "smt.and 0" "smt.bv.cmp 0" "value=#smt.bv<255> 10" \
    "value=#smt.bv<18446744073709551615> 34" "!pia.slice 22" "!pia.array 38"
  terms=$((9 + 9 * $(word 1) + 15 * $(word 2) + 5 * $(word 3) + 3 * $(word 4) + $(word 5) + 4 * $(word 6) + $(word 7) + $(word 8)))
  wanted 44 $((terms - $(word 8))) "$(word 8)" 12
  wanted 44 "$terms" "$(word 8)" 17
  wanted 44 $((terms + $(word 8))) "$(word 8)" 2
fi

# The same of what the elements of a buffer have beside their contents: which of
# its slots are full, before and after a store that fills one or moves one out,
# in a branch and in a loop, and how long the slices are that it holds.
if turn; then
  core=$tmp/emptied.core
  "$piac" --verify --no-lint --core-file="$core" "$emptied" >/dev/null ||
    fail "piac, on emptied"
  line=" calls assume a contract of what they pass and what they get back"
  expect 0 "$core" "0 more are not known to"
  [ "$(asks "$core")" = 10 ] || fail "$(asks "$core") calls assume a contract of what slots hold, not 10"
  renamed "pia.fills 9" "pia.moved_out 7" "smt.array.store 6" "smt.ite 9" "!pia.slice 9"
  code 10 20 16 57
  wanted 10 $((terms + 2 * $(word 8))) "$(word 8)" 4

  # What its functions promise of slots and of those lengths, their goals claim.
  line=" promises that calls rely on are what a goal of the function called claims"
  expect 0 "$core" "0 more are of a function whose goals are not known to claim them"
  [ "$(asks "$core")" = 10 ] || fail "$(asks "$core") promises are of what slots hold, not 10"
  renamed "pia.fills 9" "pia.moved_out 8" "smt.array.store 7"
  wanted 10 "$terms" "$(word 8)" 35
  wanted 10 $((terms + 2 * $(word 8))) "$(word 8)" 26

  # And its goals: of a store, that the slot is full or empty, and of what the code
  # says of slots, of the lengths of those slices and of their elements.
  line=" goals ask what the rules here say"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  [ "$(asks "$core")" = 44 ] || fail "$(asks "$core") goals of slots ask what the code says, not 44"
  renamed "pia.moved 21" "pia.fills 40" "pia.moved_out 34" "pia.len 27" "smt.array.select 14" "smt.array.store 36" "smt.eq 17"
  code 44 41 12 216
fi

# What a contract says that a function gives: the term its code makes of the
# parameters, or its own name applied to them, for each thing it returns, and the
# range of its type. One counts no more when the name is another function's or
# another result's, or when the code gives something else. One is a concept's
# requirement, which has no code, and gives the same each time as what meets it
# does.
if turn; then
  core=$tmp/returned.core
  "$piac" --verify --no-lint --core-file="$core" "$returned" >/dev/null ||
    fail "piac, on returned"
  line=" more are what a function gives by its own code"
  expect 0 "$core" "0 more say something else, such as what a result is of what a call is given"
  [ "$(asks "$core")" = 37 ] || fail "$(asks "$core") rows are what a function gives, not 37"
  renamed "spec.near(u8,.u8) 24" "spec.near(u8,.u8)!1 36" "spec.near(u8,.u8)#2!1 35" \
    "spec.total 36" "spec.near_u8_u8_ 32" "smt.apply_func 11" "smt.eq 6" "scf.if 27" \
    "arith.constant 35" "func.return 0"
  code 37 42 6 40
fi

# What gives the same each time though it writes, as only its name says: by the
# operations it is made of, so not when one has another name. Then what the
# results are of sums that go round their type and differences that stop at its
# ends, and the lengths of the slices that a buffer holds, by their type.
if turn; then
  core=$tmp/repeated.core
  "$piac" --verify --no-lint --core-file="$core" "$repeated" >/dev/null ||
    fail "piac, on repeated"
  expect 0 "$core" "0 more say something else, such as what a result is of what a call is given"
  line=" more are what a function gives by its own code"
  [ "$(asks "$core")" = 6 ] || fail "$(asks "$core") rows are what a function gives, not 6"
  renamed "pia.region 4" "pia.store 4" "pia.len 3" "spec.marks 5" "overflow=1 4" "overflow=2 5" \
    "smt.bv.smod 4" "smt.bv<256> 5" "smt.bv<18446744073709551616> 5" "smt.bv.neg 3"
  code 6 19 4 15
  line=" more that calls rely on are what the types of a contract say"
  [ "$(asks "$core")" = 31 ] || fail "$(asks "$core") rows are what a type says, not 31"
  renamed "!pia.slice<!pia.slice 27"
  # And what a claim says of such sums and of how long a held slice is.
  line=" goals ask what the rules here say"
  [ "$(asks "$core")" = 14 ] || fail "$(asks "$core") goals of sums that go round ask what the code says, not 14"
  renamed "overflow=1 13" "overflow=2 13" "smt.bv.smod 13" "smt.bv<65536> 13" "pia.len 6"
  code 14 37 6 91
fi

# What a function has in arrays of its own: zeros, a copy, a table with a name and
# one without, and what a loop leaves alone. And a claim that calls what reads an
# element, whose goal says first that it is in its type's range. One counts no
# more when a table lists another number, or the range is another type's.
if turn; then
  core=$tmp/arrays.core
  "$piac" --verify --no-lint --core-file="$core" "$arrays" >/dev/null ||
    fail "piac, on arrays"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  [ "$(asks "$core")" = 32 ] || fail "$(asks "$core") goals of a function's own arrays ask what the code says, not 32"
  renamed "pia.region 30" "pia.copy 31" "pia.const_array 30" "scf.for 22" "smt.array.broadcast 28" \
    "smt.array.store 26" "smt.implies 30" "smt.bv<255> 30" "!pia.int<0,.255> 27"
  for list in "1 : i128, 2 : i128, 4 31" "label=.table 31" "9 : i128, 7 31"; do
    LC_ALL=C sed "s/${list% *}/$(echo "${list% *}" | sed 's/.$/3/')/" "$core" >"$tmp/bad.core"
    [ "$(asks "$tmp/bad.core")" = "${list##* }" ] ||
      fail "$(asks "$tmp/bad.core") goals ask what the code says with another ${list% *}, not ${list##* }"
  done
  code 32 57 10 116
fi

# What a call asks for of what another function gives, where the goal has that
# function's code and not its name. One counts no more when the code of either
# says something else, or the call passes another number.
if turn; then
  core=$tmp/inside.core
  "$piac" --verify --no-lint --core-file="$core" "$inside" >/dev/null ||
    fail "piac, on inside"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  [ "$(asks "$core")" = 8 ] || fail "$(asks "$core") goals of calls in calls ask what the code says, not 8"
  renamed "func.call 5" "scf.if 5" "pia.cmp 6" "pia.sub 6" "smt.ite 7" "smt.eq 5" "always 5"
  code 8 26 0 46
fi

# What a concept's requirement gives is its name's, as each function that meets it
# at an instance gives the same again: 9 rows are what a function gives, and two
# of them no more where the instance of `sum` calls one that counts. A file is
# refused when it does not say what meets the requirement there.
if turn; then
  core=$tmp/met.core
  "$piac" --verify --no-lint --core-file="$core" "$met" >/dev/null ||
    fail "piac, on met"
  line=" more are what a function gives by its own code"
  [ "$(asks "$core")" = 9 ] || fail "$(asks "$core") rows are what a function gives, not 9"
  renamed "pia.meets 3"
  fns=$(word 1)
  ops=$(word 2)
  callee=$((9 + 6 * fns + 2 * ops))
  f=0
  rows=0
  unmet=0
  while [ "$f" -lt "$fns" ]; do
    if [ "$(word $((9 + fns + f)))" = 10 ]; then
      rows=$((rows + 1))
      from=$(word $((9 + 3 * fns + f - 1)))
      to=$(word $((9 + 3 * fns + f)))
      i=$from
      while [ "$i" -lt "$to" ]; do
        cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
        put "$tmp/bad.core" $((callee + i)) 0
        if ! "$check" "$tmp/bad.core" >"$tmp/said"; then
          grep -q "does not say which function that it calls meets this requirement" "$tmp/said" ||
            fail "another reason than what meets a requirement"
          unmet=$((unmet + 1))
        fi
        i=$((i + 1))
      done
      # What meets `give` is the only one of its row: the next name is that of
      # the one that counts.
      [ $((to - from)) != 1 ] || alone=$(word $((callee + from)))
    fi
    f=$((f + 1))
  done
  [ "$rows" = 2 ] || fail "$rows requirements, not 2"
  [ "$unmet" = 4 ] || fail "$unmet functions that meet a requirement are needed, not 4"
  cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
  i=0
  while [ "$i" -lt "$ops" ]; do
    [ "$(word $((callee + i)))" != "$alone" ] || put "$tmp/bad.core" $((callee + i)) $((alone + 1))
    i=$((i + 1))
  done
  [ "$(asks "$tmp/bad.core")" = 7 ] || fail "$(asks "$tmp/bad.core") rows are what a function gives where one counts its calls, not 7"
fi

# The same of a loop whose bounds may be negative, of calls that are given
# module state, of a shift of a number that a range holds, which is by less than
# the bits of the least type that holds the range, and of a sum that may go round
# its type and does not.
if turn; then
  core=$tmp/around.core
  "$piac" --verify --no-lint --core-file="$core" "$around" >/dev/null ||
    fail "piac, on around"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  [ "$(asks "$core")" = 29 ] || fail "$(asks "$core") goals of sums and states ask what the code says, not 29"
  renamed "loop_bound=unit 26" "pia_contract.assume 29" "overflow=1 28"
  LC_ALL=C sed "s/#smt.bv<32>/#smt.bv<64>/g" "$core" >"$tmp/bad.core"
  [ "$(asks "$tmp/bad.core")" = 28 ] || fail "$(asks "$tmp/bad.core") goals ask what the code says where one lets a shift be too far, not 28"
  code 29 70 6 131
fi

# The same of a slice or an array that the code loads from a buffer of them: how
# long it is, and what it holds.
if turn; then
  core=$tmp/rows.core
  "$piac" --verify --no-lint --core-file="$core" "$rows" >/dev/null ||
    fail "piac, on rows"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  [ "$(asks "$core")" = 16 ] || fail "$(asks "$core") goals of rows ask what the code says, not 16"
  renamed "pia.load 1" "pia.len 9"
  code 16 40 10 76
fi

# A module's atomic cells are as many as its state's type says, and what `old`
# gives of a value of a theory, or of a `bool`, is what the parameter was.
if turn; then
  core=$tmp/atomics.core
  "$piac" --verify --no-lint --core-file="$core" "$atomics" >/dev/null ||
    fail "piac, on atomics"
  [ "$(asks "$core")" = 12 ] || fail "$(asks "$core") goals of atomics ask what the code says, not 12"
  renamed "pia.cells 8" "count=64 8" "!pia.sort< 11"
  code 12 29 3 80
fi

# A value of a recursive type: which constructor it is of, its parts, and what
# its slices hold and how long they are. A call on such a value has to be on one
# with less depth, or with less of the measure that the function states. And what
# the code builds is the constructor of what it is built from.
if turn; then
  core=$tmp/trees.core
  "$piac" --verify --no-lint --core-file="$core" "$trees" >/dev/null ||
    fail "piac, on trees"
  [ "$(asks "$core")" = 7 ] || fail "$(asks "$core") goals of trees ask what the code says, not 7"
  renamed "rec.tree.tag 0" "rec.tree.Node.0 5" "rec.tree.Node.1 4" "rec.tree.Node.3 6" "rec.tree.Leaf 6"
  renamed "rec.buf0.at 4" "rec.buf0.of 6" "rec.tree.depth 6" "rec.tree.size 6" 'kind="size 6' 'ctor="Leaf 6'
  code 7 31 4 60
fi

# What a cost adds up to has the name of a function that the file has, and the
# code of that function is a sum that stops at the most its type has. And an `if`
# that gives two results gives each from what its branches yield in that place.
if turn; then
  "$piac" --no-lint --emit=interface -o "$tmp" "$costs" >/dev/null ||
    fail "piac, on costs"
  core=$tmp/capped.core
  "$piac" --verify --no-lint --iface-path="$tmp" --core-file="$core" "$capped" >/dev/null ||
    fail "piac, on capped"
  [ "$(asks "$core")" = 3 ] || fail "$(asks "$core") goals of capped ask what the code says, not 3"
  renamed "spec.Pia.Math.Cost.sadd 2" "value=18446744073709551615 2" "pia.sub 2" "scf.if 2"
  code 3 7 0 23
  line=" more are what a function gives by its own code"
  [ "$(asks "$core")" = 5 ] || fail "$(asks "$core") facts of capped are what a function gives, not 5"
  renamed "scf.if 2"
fi

# What a `while` loop leaves is what its condition passes on the last time, in the
# names that piac gives to what the loop carries then.
if turn; then
  core=$tmp/leaving.core
  "$piac" --verify --no-lint --core-file="$core" "$leaving" >/dev/null ||
    fail "piac, on leaving"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  [ "$(asks "$core")" = 9 ] || fail "$(asks "$core") goals of leaving ask what the code says, not 9"
  renamed "scf.while 0" "scf.condition 4" "scf.if 3" "scf.yield 4"
  code 9 25 2 49
fi

# What a call gives back as it is holds what the operand holds, where the function
# called returns that parameter.
if turn; then
  core=$tmp/back.core
  "$piac" --verify --no-lint --core-file="$core" "$back" >/dev/null ||
    fail "piac, on back"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  [ "$(asks "$core")" = 7 ] || fail "$(asks "$core") goals of back ask what the code says, not 7"
  renamed "func.return 7" "func.call 5" "scf.while 3"
  code 7 13 1 22
fi

# Real numbers in a specification, and a measure that is a whole number.
if turn; then
  core=$tmp/reals.core
  "$piac" --verify --no-lint --core-file="$core" "$reals" >/dev/null ||
    fail "piac, on reals"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  [ "$(asks "$core")" = 3 ] || fail "$(asks "$core") goals of reals ask what the code says, not 3"
  renamed "const \\* 2" "const + 2" "const - 2" "const < 2" "const <= 2" "const > 2" "const to_real 2" \
    "pia.exact.mul 2" "smt.int.cmp.pred=0.:.i64 2" "smt.int.cmp.pred=3.:.i64 1"
  code 3 7 1 36
fi

# Slices of records, whose fields are slices of one length. That each call bears
# it out is counted beside: `some` gives one of two slices, for which no rule
# says it.
if turn; then
  core=$tmp/alike.core
  "$piac" --verify --no-lint --core-file="$core" "$alike" >/dev/null ||
    fail "piac, on alike"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  expect 0 "$core" "1 more may not, for all that the rules here show"
  [ "$(asks "$core")" = 10 ] || fail "$(asks "$core") goals of slices of records ask what the code says, not 10"
  renamed "pia.slice 1" "func.call 5" "func.return 10"
  code 10 29 10 55
  line=" calls pass, and get back, slices of one length"
  [ "$(asks "$core")" = 3 ] || fail "$(asks "$core") calls pass slices of one length, not 3"
  renamed "pia.slice 0" "func.return 1"
  code 3 0 6 12
fi

# Where a slice ends is its start and its length together, a sum that may go round
# its type and does not.
if turn; then
  core=$tmp/tiles.core
  "$piac" --verify --no-lint --core-file="$core" "$tiles" >/dev/null ||
    fail "piac, on tiles"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  [ "$(asks "$core")" = 6 ] || fail "$(asks "$core") goals of tiles ask what the code says, not 6"
  renamed "pia.slice 4" "pia.len 4" "pia.from_index 0" "overflow=1 5"
  code 6 25 3 44
fi

# What a function of another module gives is its name's where the file says that
# it always gives the same, which it does not of one that counts its calls. And
# each contract of a function is read, not the first alone: `half` has one for
# goals about small numbers and one for goals about large ones.
if turn; then
  "$piac" --no-lint --emit=interface -o "$tmp" "$lent" >/dev/null ||
    fail "piac, on lent"
  core=$tmp/borrowing.core
  "$piac" --verify --no-lint --iface-path="$tmp" --core-file="$core" "$borrowing" >/dev/null ||
    fail "piac, on borrowing"
  line=" more are what a function gives by its own code"
  expect 0 "$core" "0 more say something else, such as what a result is of what a call is given"
  [ "$(asks "$core")" = 6 ] || fail "$(asks "$core") rows are what a function gives, not 6"
  renamed "pia.div 3"
  # The first of the two imports, with what the file says of the second.
  fns=$(word 1)
  f=0
  first=
  while [ "$f" -lt "$fns" ]; do
    if [ "$(word $((9 + fns + f)))" = 4 ]; then
      if [ -z "$first" ]; then first=$f; else second=$f; fi
    fi
    f=$((f + 1))
  done
  cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
  put "$tmp/bad.core" $((9 + 2 * fns + first)) "$(word $((9 + 2 * fns + second)))"
  [ "$(asks "$tmp/bad.core")" = 5 ] || fail "$(asks "$tmp/bad.core") rows are what a function gives where an import may vary, not 5"
fi

# The bits of a float, whose term is that of the float after zeros. Each goal
# stops counting when the operation is another, when what comes before the float
# is not zeros, or when the term does not put the two together.
if turn; then
  core=$tmp/encoded.core
  "$piac" --verify --no-lint --core-file="$core" "$encoded" >/dev/null ||
    fail "piac, on encoded"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  [ "$(asks "$core")" = 5 ] || fail "$(asks "$core") goals of encoded ask what the code says, not 5"
  expect 0 "$core" "0 more are of a function whose goals are not known to claim them"
  renamed "pia.to_bits 2" "smt.bv.concat 2" "smt.bv<0> : !smt.bv<36> 4" \
    "smt.bv<0> : !smt.bv<4> 4" "smt.bv<0> : !smt.bv<100> 4"
  code 5 11 1 55
fi

# What goals take a function of a specification to mean is what its code gives.
# Each definition stops counting when it has another number, asks for less than
# the function does, or reads something else than the code, and one is counted
# whatever its row is called. The `requires` of `head` may go: it gives a `bool`
# and does not call itself, so its row need not ask for anything.
if turn; then
  core=$tmp/defined.core
  "$piac" --verify --no-lint --core-file="$core" "$defined" >/dev/null ||
    fail "piac, on defined"
  line=" facts of what a function in a specification means are what its code gives"
  expect 0 "$core" "0 more are not known to be"
  [ "$(asks "$core")" = 5 ] || fail "$(asks "$core") facts of defined are what the code gives, not 5"
  for change in "7777> 7778> 4" "5555> 5554> 4" "201> 202> 4" "90> 91> 4" "180> 181> 3" "3> 6> 5"; do
    set -- $change
    LC_ALL=C sed "s/#smt.bv<$1/#smt.bv<$2/g" "$core" >"$tmp/bad.core"
    [ "$(asks "$tmp/bad.core")" = "$3" ] ||
      fail "$(asks "$tmp/bad.core") facts are what the code gives with $2 for $1, not $3"
  done
  renamed "pia.load 4" "meaning fall 5"
fi

# A definition may work out an array: each element is stored at its place, over 0
# or, where the type of the elements has no 0, over the first one. A table of such
# a type is its elements over the first one too. So it matters which types have a
# 0, and an operation that no rule knows makes no array.
if turn; then
  core=$tmp/computed.core
  "$piac" --verify --no-lint --core-file="$core" "$computed" >/dev/null ||
    fail "piac, on computed"
  line=" goals ask what the rules here say of the code"
  expect 0 "$core" "0 more are not known to be"
  goals="$(asks "$core")"
  line=" facts of what a function in a specification means are what its code gives"
  [ "$goals $(asks "$core")" = "15 3" ] ||
    fail "$goals $(asks "$core") goals and facts of computed are what the code gives, not 15 3"
  for change in "bv<301/bv<302 12 2" "bv<601/bv<602 10 2" "bv<888/bv<887 15 2" \
    "bv<43/bv<42 14 3" "bv<47/bv<46 14 3" "int<601, 1300/int<000, 1300 13 2" \
    "int<41, 49/int<00, 49 14 3" "int<0, 65535/int<1, 65535 13 1" \
    "pia.array_of/pia.array_if 15 0"; do
    want=${change#"${change% * *}" }
    LC_ALL=C sed "s/${change% * *}/g" "$core" >"$tmp/bad.core"
    line=" goals ask what the rules here say of the code"
    goals="$(asks "$tmp/bad.core")"
    line=" facts of what a function in a specification means are what its code gives"
    [ "$goals $(asks "$tmp/bad.core")" = "$want" ] ||
      fail "$goals $(asks "$tmp/bad.core") goals and facts are what the code gives after ${change% * *}, not $want"
  done
fi

# A definition may go through a value of a recursive type by its tag, its parts and
# the slices in it, hand on constant data, take the real number a float is, or wrap
# with a sign; and a concept's slice has a length. Another part, constructor, float
# type, byte or size is another definition.
if turn; then
  core=$tmp/matched.core
  "$piac" --verify --no-lint --core-file="$core" "$matched" >/dev/null ||
    fail "piac, on matched"
  line=" facts of what a function in a specification means are what its code gives"
  expect 0 "$core" "0 more are not known to be"
  [ "$(asks "$core")" = 10 ] || fail "$(asks "$core") facts of matched are what the code gives, not 10"
  for change in "node.Leaf.0/node.Leaf.1 7" "node.Many.1/node.Many.0 7" \
    "node.tag/node.tog 7" "buf0.at/buf0.of 8" 'ctor="Leaf"/ctor="Many" 7' \
    "f32.to_real/f64.to_real 9" "bv<115>/bv<114> 9" "bv<4294967296>/bv<4294967295> 9" "rest!len/rest!lem 9"; do
    names=${change% *}
    swapped "${names%/*}" "${names#*/}"
    [ "$(asks "$tmp/bad.core")" = "${change##* }" ] ||
      fail "$(asks "$tmp/bad.core") facts are what the code gives after ${change% *}, not ${change##* }"
  done
fi

# A definition that cannot reach itself through its calls, of a `bool` or an `int`,
# holds of any arguments, so its row may ask for nothing. One that calls itself
# stops counting when it asks for less than its `requires`, and one over a `usize`,
# which has a range, when it asks for less than that.
if turn; then
  core=$tmp/loose.core
  "$piac" --verify --no-lint --core-file="$core" "$loose" >/dev/null ||
    fail "piac, on loose"
  line=" facts of what a function in a specification means are what its code gives"
  expect 0 "$core" "0 more are not known to be"
  [ "$(asks "$core")" = 6 ] || fail "$(asks "$core") facts of loose are what the code gives, not 6"
  for change in "int.constant=7777 int.constant=7778 5" "int.constant=5555 int.constant=5554 5" \
    "int.cmp=3 int.cmp=4 5" "bv<40> bv<41> 5" "bv<77> bv<78> 5" \
    "bv<18446744073709551615> bv<18446744073709551614> 4"; do
    set -- $change
    was=$(echo "$1" | sed 's/cmp=/cmp pred=/;s/constant=/constant value=/')
    now=$(echo "$2" | sed 's/cmp=/cmp pred=/;s/constant=/constant value=/')
    LC_ALL=C sed "s/smt\.$was/smt.$now/g" "$core" >"$tmp/bad.core"
    [ "$(asks "$tmp/bad.core")" = "$3" ] ||
      fail "$(asks "$tmp/bad.core") facts are what the code gives with $now for $was, not $3"
  done
  # Each row says `ensures`. It may say `always` of `above`, but not of `climb`, whose
  # result has a range and which calls itself, or of `even`, which calls itself too.
  facts=$((9 + 6 * $(word 1) + 7 * $(word 2) + 5 * $(word 3) + 3 * $(word 4) + $(word 5) + 3 * $(word 6)))
  for at in "61 6" "75 5" "83 5"; do
    set -- $at
    [ "$(word $((facts + $1)))" = 37 ] || fail "loose's row is somewhere else now"
    cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
    put "$tmp/bad.core" $((facts + $1)) 13
    [ "$(asks "$tmp/bad.core")" = "$2" ] ||
      fail "$(asks "$tmp/bad.core") facts are what the code gives where row $1 says it of any call, not $2"
  done
fi

# What each `ensures` of a function in a specification claims is what the row with
# all of them says. The row stops counting when one of its parts says something
# else, and when it holds of arguments that the function may not be called with.
if turn; then
  core=$tmp/vowed.core
  "$piac" --verify --no-lint --core-file="$core" "$vowed" >/dev/null ||
    fail "piac, on vowed"
  line=" facts of what a function in a specification means are what its code gives"
  expect 0 "$core" "0 more are not known to be"
  [ "$(asks "$core")" = 9 ] || fail "$(asks "$core") facts of vowed are what the code gives, not 9"
  for change in "bv<3> bv<4> 8" "bv<40> bv<41> 7" "bv<1000> bv<1001> 7" "bv<5555> bv<5556> 7"; do
    set -- $change
    LC_ALL=C sed "s/smt\.$1/smt.$2/g;s/#$1/#$2/g" "$core" >"$tmp/bad.core"
    [ "$(asks "$tmp/bad.core")" = "$3" ] ||
      fail "$(asks "$tmp/bad.core") facts are what the code gives with $2 for $1, not $3"
  done
  renamed "smt.and 3"
fi

# A value of a type that a generic proof knows nothing of has no range, so a row
# need not ask for one. The rows of a function that takes one stop counting when
# its type is another that the checker does not know, and when they ask for less
# of the other arguments. What a copy of a function promises, which was proved of
# the function it copies, is counted apart, and only as its own `ensures` has it.
if turn; then
  core=$tmp/unknown.core
  "$piac" --verify --no-lint --core-file="$core" "$unknown" >/dev/null ||
    fail "piac, on unknown"
  line=" facts of what a function in a specification means are what its code gives"
  expect 0 "$core" "0 more are not known to be"
  other="more are what one that is proved another way promises"
  expect 0 "$core" "1 $other"
  [ "$(asks "$core")" = 8 ] || fail "$(asks "$core") facts of unknown are what the code gives, not 8"
  for change in 'record<"t"> record<"t"] 3 0' "bv<7> bv<6> 7 1" "bv<5> bv<4> 6 1" "bv<333> bv<334> 6 1" \
    "bv<4444> bv<4445> 6 1" "bv<7777> bv<7776> 8 0" "bv<5555> bv<5556> 7 0"; do
    set -- $change
    LC_ALL=C sed "s/$1/$2/g" "$core" >"$tmp/bad.core"
    "$check" "$tmp/bad.core" >"$tmp/said" 2>&1 || true
    grep -qx "$4 $other" "$tmp/said" || fail "not $4 of a copy with $2 for $1"
    [ "$(asks "$tmp/bad.core")" = "$3" ] ||
      fail "$(asks "$tmp/bad.core") facts are what the code gives with $2 for $1, not $3"
  done
fi

# A definition may have a quantifier in another in a third, and the innermost body
# reads the variables of all three. Its row stops counting when a range is not that
# of a variable's type, when the body says something else, and when the relation is
# on a type that the checker does not know.
if turn; then
  core=$tmp/thrice.core
  "$piac" --verify --no-lint --core-file="$core" "$thrice" >/dev/null ||
    fail "piac, on thrice"
  line=" facts of what a function in a specification means are what its code gives"
  expect 0 "$core" "0 more are not known to be"
  [ "$(asks "$core")" = 2 ] || fail "$(asks "$core") facts of thrice are what the code gives, not 2"
  for change in "bv<11> bv<12>" "bv<13> bv<14>" "bv<17> bv<16>" "bv<3> bv<4>" 'record<"t"> record<"u">'; do
    set -- $change
    LC_ALL=C sed "s/$1/$2/g" "$core" >"$tmp/bad.core"
    [ "$(asks "$tmp/bad.core")" = 1 ] ||
      fail "$(asks "$tmp/bad.core") facts are what the code gives with $2 for $1, not 1"
  done
fi

# What a definition's quantifier says first of the calls in it, their ranges and what
# they mean, is so by functions lower than the one defined. `falling`, whose quantifier
# has a call of itself, is the one left over. A row stops counting when a lower function
# means something else, by name or by number, and so does the range of what a function
# passed in gives when it is said of another name. An argument of `spent` is a choice
# whose condition the row itself asks for. `level` promises just what its code gives,
# which is told with `true` before it. `both` reads an element of a `[u8]` and one of a
# `[u16]`, each told as 0 where it is out of its type's range. `under` promises a
# quantifier with a call in it, whose conditions are held to be so in the same way.
if turn; then
  core=$tmp/leaning.core
  "$piac" --verify --no-lint --core-file="$core" "$leaning" >/dev/null ||
    fail "piac, on leaning"
  line=" facts of what a function in a specification means are what its code gives"
  expect 0 "$core" "1 more are not known to be"
  [ "$(asks "$core")" = 19 ] || fail "$(asks "$core") facts of leaning are what the code gives, not 19"
  for change in "bv<777> bv<776> 18" "spec.inside spec.insidf 16" "spec.capped spec.cappef 17" \
    "spec.falling spec.fallinh 18" "spec.most spec.mosu 16" "spec.level spec.levem 16" "bv<199> bv<198> 17" \
    "bv<65535> bv<65534> 18" "bv<255> bv<254> 15" "spec.both spec.boti 18" "spec.lesser spec.lessen 16" \
    "spec.under spec.undef 17"; do
    set -- $change
    LC_ALL=C sed "s/$1/$2/g" "$core" >"$tmp/bad.core"
    [ "$(asks "$tmp/bad.core")" = "$3" ] ||
      fail "$(asks "$tmp/bad.core") facts are what the code gives with $2 for $1, not $3"
  done
  # `0 <= w` becomes `n = 0`, and the whole condition does. The element of the `[u16]`
  # is asked to be at most 255. `under` is said to promise `a <= len xs`, and its own
  # promise only where that is so.
  args=$((9 + 6 * $(word 1) + 7 * $(word 2) + 5 * $(word 3) + 3 * $(word 4)))
  for at in "1878 10 13" "1880 19 13" "1095 32 20" "2041 26 8" "2037 24 21"; do
    set -- $at
    [ "$(word $((args + $1)))" = "$2" ] || fail "leaning's condition is somewhere else now"
    cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
    put "$tmp/bad.core" $((args + $1)) "$3"
    [ "$(asks "$tmp/bad.core")" = 18 ] ||
      fail "$(asks "$tmp/bad.core") facts are what the code gives with another condition, not 18"
  done
fi

# What `cost of` gives is the larger of two costs, which piac says by bounds: at least
# each, and at most their sum, or at most one of the two where a number may be negative.
# A row stops counting when it says so of other terms or by another comparison, and when
# the code picks the smaller. `spec.mark.cost.calls` has no arguments.
if turn; then
  core=$tmp/dearer.core
  "$piac" --verify --no-lint --core-file="$core" "$dearer" >/dev/null ||
    fail "piac, on dearer"
  line=" facts of what a function in a specification means are what its code gives"
  expect 0 "$core" "0 more are not known to be"
  [ "$(asks "$core")" = 13 ] || fail "$(asks "$core") facts of dearer are what the code gives, not 13"
  for change in "pred=5_:_i64 pred=4_:_i64 11" "smt.or smt.an 11" "predicate=3 predicate=5 9" \
    "spec.mark.cost.calls spec.mark.cost.callz 8" "int.cmp_pred=1 int.cmp_pred=0 12" "bv.add bv.mul 11"; do
    set -- $change
    LC_ALL=C sed "s/$(echo "$1" | tr _ ' ')/$(echo "$2" | tr _ ' ')/g" "$core" >"$tmp/bad.core"
    [ "$(asks "$tmp/bad.core")" = "$3" ] ||
      fail "$(asks "$tmp/bad.core") facts are what the code gives with $2 for $1, not $3"
  done
fi

# A function for one target takes each value of the target to be what the row after it
# in the file says gives it, by name.
if turn; then
  core=$tmp/aimed.core
  "$piac" --verify --no-lint --core-file="$core" "$aimed" >/dev/null ||
    fail "piac, on aimed"
  line=" more are what gives a value of the target that the function is for"
  expect 0 "$core" "0 more say something else"
  [ "$(asks "$core")" = 14 ] || fail "$(asks "$core") facts are what gives a value of the target, not 14"
  for change in "const_Target.page_size const_Target.page_sizf 13" "pia.meets pia.meett 0" \
    "const_spec.x86_64_linux. const_spec.x86_64_linuy. 0" "const_spec.arm64_macos. const_spec.arm64_macot. 0"; do
    set -- $change
    grep -q "$(echo "$1" | sed 's/_/ /')" "$core" || continue
    LC_ALL=C sed "s/$(echo "$1" | sed 's/_/ /')/$(echo "$2" | sed 's/_/ /')/g" "$core" >"$tmp/bad.core"
    [ "$(asks "$tmp/bad.core")" = "$3" ] ||
      fail "$(asks "$tmp/bad.core") facts are what gives a value of the target with $2 for $1, not $3"
  done
fi

# What a function gives as several things: each by its code or by its own name, and in a
# caller by the row for that one. Two calls' flags are one term in `opened`. In
# `whole` only a contract calls `split`, which says so in a row for what it means, as a
# function in a specification does: five facts, that its code bears out.
if turn; then
  core=$tmp/parts.core
  "$piac" --verify --no-lint --core-file="$core" "$parts" >/dev/null ||
    fail "piac, on parts"
  line=" more are what a function gives by its own code"
  expect 0 "$core" "0 more say something else"
  expect 0 "$core" "0 more are taken on the compiler's word"
  [ "$(asks "$core")" = 39 ] || fail "$(asks "$core") facts of parts are what the code gives, not 39"
  for change in "spec.split!1 spec.split!2 37" "bv.sdiv bv.srem 35" "spec.divided!1 spec.divided!0 36" \
    "spec.divided spec.dividee 33" "pia.rem pia.div 35" "bv<10> bv<11> 38" "spec.opened!1 spec.opened!2 35"; do
    set -- $change
    swapped "$1" "$2"
    [ "$(asks "$tmp/bad.core")" = "$3" ] ||
      fail "$(asks "$tmp/bad.core") facts are what the code gives with $2 for $1, not $3"
  done
  line=" facts of what a function in a specification means are"
  [ "$(asks "$core")" = 5 ] || fail "$(asks "$core") facts of what split means are what its code gives, not 5"
  renamed "spec.split!1 2" "smt.bv.sdiv 2" "spec.split 0"
fi

# A number read from an array of arrays is in the range of its type, however deep: by the
# name for the whole, or by what was stored in it and what it started with. Not so when the
# type or the bound is another, or when what was stored is no number of the type.
if turn; then
  core=$tmp/grids.core
  "$piac" --verify --no-lint --core-file="$core" "$grids" >/dev/null ||
    fail "piac, on grids"
  expect 0 "$core" "0 more are taken on the compiler's word"
  for change in "slice<!pia.int<0, 255>/slice<!pia.int<0, 256> 1" "bv<255>/bv<254> 1" "bv<65535>/bv<65534> 3" \
    "bv<200>/bv<256> 1" "array.store/array.stole 1" "array.broadcast/array.broadcase 1" \
    "array<2 x !pia.array<3/array<2 x !pia.arrow<3 3"; do
    LC_ALL=C sed "s/${change% *}/g" "$core" >"$tmp/bad.core"
    expect 0 "$tmp/bad.core" "${change##* } more are taken on the compiler's word"
  done
fi

# What is assigned to the state of one name is what that one's is, another's is as
# it was, and a claim of every name's is one of every integer, whose variable has no
# range. One counts no more when an operation or an array is another, or the
# variable's type is not known to have every integer.
if turn; then
  core=$tmp/named.core
  "$piac" --verify --no-lint --core-file="$core" "$named" >/dev/null ||
    fail "piac, on named"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  [ "$(asks "$core")" = 31 ] || fail "$(asks "$core") goals of states with names ask what the code says, not 31"
  renamed "pia.names.at 23" "pia.names.put 24" "pia.names.fill 30" "smt.array.select 22" \
    "smt.array.store 24" "smt.array.broadcast 30" "!pia.integer 29"
  code 31 74 10 244
fi

# That a name that is `fresh` is one that no state has had is a rule, and is taken
# on the compiler's word when the operation that picks it is another.
if turn; then
  core=$tmp/sided.core
  "$piac" --verify --no-lint --core-file="$core" "$sided" >/dev/null ||
    fail "piac, on sided"
  expect 0 "$core" "0 more are taken on the compiler's word"
  [ "$(asks "$core")" = 58 ] || fail "$(asks "$core") goals of a state that threads share ask what the code says, not 58"
  LC_ALL=C sed "s/pia.names.fresh/xxx.names.fresh/g" "$core" >"$tmp/bad.core"
  expect 0 "$tmp/bad.core" "1 more are taken on the compiler's word"
fi

# A definition may be said of any arguments beside the row that asks for some, and
# only where its own `requires` holds. Both stop counting when they say something
# else. A row that reads which slots of a buffer were moved out of has to read that
# buffer's, and so does a call that passes them on.
if turn; then
  core=$tmp/anywhere.core
  "$piac" --verify --no-lint --core-file="$core" "$anywhere" >/dev/null ||
    fail "piac, on anywhere"
  line=" facts of what a function in a specification means are what its code gives"
  expect 0 "$core" "0 more are not known to be"
  [ "$(asks "$core")" = 9 ] || fail "$(asks "$core") facts of anywhere are what the code gives, not 9"
  for change in "spec.fits spec.fitz 7" "spec.inner spec.innes 6" "spec.ordered spec.orderef 7" \
    "spec.gone_at spec.gone_au 7" "bv<77> bv<76> 8" "bv<1> bv<3> 6" "smt.implies smt.impliet 5"; do
    set -- $change
    LC_ALL=C sed "s/$1/$2/g" "$core" >"$tmp/bad.core"
    [ "$(asks "$tmp/bad.core")" = "$3" ] ||
      fail "$(asks "$tmp/bad.core") facts are what the code gives with $2 for $1, not $3"
  done
  args=$((9 + 6 * $(word 1) + 7 * $(word 2) + 5 * $(word 3) + 3 * $(word 4)))
  for at in "911 15 14" "919 14 13" "919 14 15"; do
    set -- $at
    [ "$(word $((args + $1)))" = "$2" ] || fail "anywhere's slots are somewhere else now"
    cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
    put "$tmp/bad.core" $((args + $1)) "$3"
    [ "$(asks "$tmp/bad.core")" = 8 ] ||
      fail "$(asks "$tmp/bad.core") facts are what the code gives with other slots, not 8"
  done
fi

# The goal on entry of a loop asks for its invariant where an element of the buffer
# is in its type's range, of whatever was written before the loop: that holds there
# anyway, so the goal asks what the invariant says, and the facts of the loop may
# leave it out. No such thing is said of a range that is not the type's. The solver
# has two facts of the address.
if turn; then
  core=$tmp/begun.core
  "$piac" --verify --no-lint --core-file="$core" "$begun" >/dev/null ||
    fail "piac, on begun"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  expect 0 "$core" "16 more are a loop's invariant"
  expect 0 "$core" "2 more are taken on the compiler's word"
  LC_ALL=C sed "s/bv<255>/bv<254>/g" "$core" >"$tmp/bad.core"
  expect 0 "$tmp/bad.core" "5 more ask for something that no rule here says yet"
  expect 0 "$tmp/bad.core" "14 more are a loop's invariant"
  expect 0 "$tmp/bad.core" "5 more are taken on the compiler's word"
fi

# A slice that starts where its buffer does has what the buffer has, before a
# write and after it, and one that starts later is something else.
if turn; then
  core=$tmp/fronts.core
  "$piac" --verify --no-lint --core-file="$core" "$fronts" >/dev/null ||
    fail "piac, on fronts"
  line=" calls assume a contract of what they pass and what they get back"
  expect 0 "$core" "0 more are not known to"
  [ "$(asks "$core")" = 4 ] || fail "$(asks "$core") calls assume a contract of what they pass, not 4"
  renamed "pia.slice 0" "smt.array.store 3"
  code 4 23 5 31
fi
# A slice that a call hands back as it was given it has what the operand has
# after the call, and one that an `if` picks what its branch yields.
if turn; then
  core=$tmp/regained.core
  "$piac" --verify --no-lint --core-file="$core" "$regained" >/dev/null ||
    fail "piac, on regained"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  line=" calls assume a contract of what they pass and what they get back"
  expect 0 "$core" "0 more are not known to"
  [ "$(asks "$core")" = 6 ] || fail "$(asks "$core") calls assume a contract of what they pass, not 6"
  renamed "func.return 2" "scf.yield 3" "scf.if 3" "smt.ite 4"
  code 6 14 17 24
fi
# What `old` is of is read as it was when the function was called, also where a
# goal has what the function that is called in it gives, not a name for that.
if turn; then
  core=$tmp/before.core
  "$piac" --verify --no-lint --core-file="$core" "$before" >/dev/null ||
    fail "piac, on before"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  [ "$(asks "$core")" = 4 ] || fail "$(asks "$core") goals ask what the code says, not 4"
  renamed "pia_contract.old 2" "func.call 2" "pia.add 1"
  code 4 6 0 19
fi
# Contracts that are said at two widths ask for what the functions need: where a
# quantifier calls a function of a specification, whose definition holds of the
# parameters' types, and where the row and the function's loop have one name for
# different things. They do not where the row asks for less, or where it leans on
# a range that is not the type's.
if turn; then
  core=$tmp/widths.core
  "$piac" --verify --no-lint --core-file="$core" "$widths" >/dev/null ||
    fail "piac, on widths"
  expect 0 "$core" "3 preconditions of functions proved another way"
  expect 0 "$core" "0 more may ask for less"
  LC_ALL=C sed "s/bv<9>/bv<8>/g" "$core" >"$tmp/bad.core"
  expect 0 "$tmp/bad.core" "2 more may ask for less"
  LC_ALL=C sed "s/bv<18446744073709551615>/bv<18446744073709551614>/g" "$core" >"$tmp/bad.core"
  expect 0 "$tmp/bad.core" "3 more may ask for less"
fi
# A store to an array in a record that one parameter holds leaves every other
# parameter, and a state that has names gives a fresh one as it gives a number.
if turn; then
  core=$tmp/stateful.core
  "$piac" --verify --no-lint --core-file="$core" "$stateful" >/dev/null ||
    fail "piac, on stateful"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  expect 0 "$core" "0 more are of a function whose goals are not known to claim them"
  [ "$(asks "$core")" = 47 ] || fail "$(asks "$core") goals ask what the code says, not 47"
  renamed "pia.names.fresh 42" "pia.names.at 18" "pia.names.put 28"
fi
# What a function gives by its own code is so though that code assumes something
# on the way, as it does of the size of a type.
if turn; then
  core=$tmp/measured.core
  "$piac" --verify --no-lint --core-file="$core" "$measured" >/dev/null ||
    fail "piac, on measured"
  expect 0 "$core" "12 more are what a function gives by its own code"
  expect 0 "$core" "0 more say something else, such as what a result is"
  LC_ALL=C sed "s/pia_contract.assume/pia_contract.assuma/g" "$core" >"$tmp/bad.core"
  expect 0 "$tmp/bad.core" "4 more say something else, such as what a result is"
fi
# What the goals of a function assume of its parameters is what its code asks of
# a call: not where the contract and the facts ask for more than the code does.
if turn; then
  core=$tmp/sworn.core
  "$piac" --verify --no-lint --core-file="$core" "$sworn" >/dev/null ||
    fail "piac, on sworn"
  expect 0 "$core" "6 preconditions that goals may assume are what the code asks"
  expect 0 "$core" "0 more may be more than a call is asked for"
  for change in "900 500 1" "20 90 1" "10 90 2"; do
    rest=${change#* }
    LC_ALL=C sed "s/bv<${change%% *}>/bv<${rest% *}>/g" "$core" >"$tmp/bad.core"
    expect 0 "$tmp/bad.core" "${rest#* } more may be more than a call is asked for"
  done
  # One that calls a function is as good as what is known of that one: here a
  # contract that says 600 where the code says 700.
  expect 0 "$core" "5 more are what a function gives by its own code"
  LC_ALL=C sed "s/bv<700>/bv<600>/g" "$core" >"$tmp/bad.core"
  expect 0 "$tmp/bad.core" "4 more are what a function gives by its own code"
fi
# One may speak of a number of any size, of a slot that no goal reads, of where
# a buffer starts and of how many elements an array has: each is the code's own too.
if turn; then
  core=$tmp/unnamed.core
  "$piac" --verify --no-lint --core-file="$core" "$unnamed" >/dev/null ||
    fail "piac, on unnamed"
  expect 0 "$core" "7 preconditions that goals may assume are what the code asks"
  expect 0 "$core" "0 more may be more than a call is asked for"
  for change in "s/int.constant value=77 /int.constant value=66 /g" \
    "s/bv<33>/bv<32>/g" "s/bv<44>/bv<45>/g" "s/bv<16>/bv<32>/g" \
    "s/bv<8>/bv<7>/g" "s/bv<3>/bv<7>/g" "s/array<3 x/array<2 x/g" \
    "s/bv<5>/bv<7>/g"; do
    LC_ALL=C sed "$change" "$core" >"$tmp/bad.core"
    expect 0 "$tmp/bad.core" "1 more may be more than a call is asked for"
  done
fi
# And one that reads a buffer where a function of the variables of two or three
# quantifiers, one inside another, says: what that function gives holds of them
# because each has the range that its own quantifier gives it.
if turn; then
  core=$tmp/doubly.core
  "$piac" --verify --no-lint --core-file="$core" "$doubly" >/dev/null ||
    fail "piac, on doubly"
  expect 0 "$core" "4 preconditions that goals may assume are what the code asks"
  expect 0 "$core" "0 more may be more than a call is asked for"
  for change in "1 s/bv<7>/bv<6>/g" "1 s/bv<77>/bv<66>/g" \
    "2 s/bv<65535>/bv<65536>/g" "2 s/bv<255>/bv<256>/g" \
    "2 s/bv<65535>/bv<65534>/g" "2 s/<0, 65535>/<0, 65536>/g" \
    "2 s/<0, 255>/<0, 256>/g"; do
    LC_ALL=C sed "${change#* }" "$core" >"$tmp/bad.core"
    expect 0 "$tmp/bad.core" "${change%% *} more may be more than a call is asked for"
  done
  # What it gives is its own code's, though.
  LC_ALL=C sed "s/bv<5>/bv<6>/g" "$core" >"$tmp/bad.core"
  expect 0 "$tmp/bad.core" "5 facts of what a function in a specification means"
fi
# piac writes a quantifier that calls a function at a sum, `n + i`, over the sum.
# It says the same where the number in place of i is the variable less n.
if turn; then
  core=$tmp/elsewhere.core
  "$piac" --verify --no-lint --core-file="$core" "$elsewhere" >/dev/null ||
    fail "piac, on elsewhere"
  expect 0 "$core" "4 goals ask what the rules here say of the code"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  expect 0 "$core" "0 more may be more than a call is asked for"
  for change in "s/smt.bv.neg/smt.bv.not/g" "s/smt.bv.add/smt.bv.mul/g" \
    "s/bv<18446744073709551615>/bv<18446744073709551614>/g"; do
    LC_ALL=C sed "$change" "$core" >"$tmp/bad.core"
    expect 0 "$tmp/bad.core" "3 more ask for something that no rule here says yet"
  done
fi
# `old` of an element is what the buffer had when the function was called; an `if`
# that calls a function which writes nothing leaves a buffer as it was; and in a
# loop, 300 * i has the bits it needs an iteration on.
if turn; then
  core=$tmp/earlier.core
  "$piac" --verify --no-lint --core-file="$core" "$earlier" >/dev/null ||
    fail "piac, on earlier"
  expect 0 "$core" "20 goals ask what the rules here say of the code"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  expect 0 "$core" "0 more are of a function whose goals are not known to claim them"
  for change in "2 s/bv<300>/bv<301>/g" "2 s/bv<2>/bv<9>/g" \
    "1 s/bv<3>/bv<5>/g" "1 s/value=3 /value=4 /g" "2 s/value=300 /value=301 /g" \
    "5 s/pia_contract.old/pia_contract.odd/g"; do
    LC_ALL=C sed "${change#* }" "$core" >"$tmp/bad.core"
    expect 0 "$tmp/bad.core" "${change%% *} more ask for something that no rule here says yet"
  done
fi
# What a row of an array of arrays, or of slices, has: read under quantifiers,
# written at one element or whole, and made by the function.
if turn; then
  core=$tmp/stacked.core
  "$piac" --verify --no-lint --core-file="$core" "$stacked" >/dev/null ||
    fail "piac, on stacked"
  expect 0 "$core" "17 goals ask what the rules here say of the code"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  expect 0 "$core" "0 more are of a function whose goals are not known to claim them"
  for change in "1 s/bv<5>/bv<6>/g" "2 s/bv<3>/bv<6>/g" "1 s/bv<7>/bv<6>/g" \
    "2 s/value=3 /value=5 /g" "12 s/value=1 /value=5 /g" \
    "4 s/smt.array.store/smt.array.stare/g" "12 s/pia.store/pia.stare/g" \
    "4 s/pia_contract.old/pia_contract.odd/g"; do
    LC_ALL=C sed "${change#* }" "$core" >"$tmp/bad.core"
    expect 0 "$tmp/bad.core" "${change%% *} more ask for something that no rule here says yet"
  done
fi
# `old` of a call is what the function called gives of what its arguments were
# when this one was called, with each in its place.
if turn; then
  core=$tmp/recalled.core
  "$piac" --verify --no-lint --core-file="$core" "$recalled" >/dev/null ||
    fail "piac, on recalled"
  expect 0 "$core" "15 goals ask what the rules here say of the code"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  expect 0 "$core" "0 more are of a function whose goals are not known to claim them"
  for change in "1 s/spec.num/spec.nun/g" "2 s/spec.nth/spec.nti/g" \
    "5 s/bv<2>/bv<4>/g" "5 s/value=2 /value=4 /g" \
    "6 s/pia_contract.old/pia_contract.odd/g"; do
    LC_ALL=C sed "${change#* }" "$core" >"$tmp/bad.core"
    expect 0 "$tmp/bad.core" "${change%% *} more ask for something that no rule here says yet"
  done
fi
# What a `requires` says of which slots are empty through a call, of two buffers,
# of slices that are fields of one and in an instance, which has no goal.
if turn; then
  core=$tmp/hollow.core
  "$piac" --verify --no-lint --core-file="$core" "$hollow" >/dev/null ||
    fail "piac, on hollow"
  expect 0 "$core" "23 goals ask what the rules here say of the code"
  expect 0 "$core" "0 more may ask for less"
  expect 0 "$core" "8 preconditions that goals may assume are what the code asks of a call"
  expect 0 "$core" "0 more may be more than a call is asked for"
  expect 0 "$core" "9 calls pass, and get back, slices of one length where that is taken for so"
  for change in "2 s/spec.empty_at<two>/spec.empty_at<twi>/g" \
    "2 s/spec.empty_at<one>/spec.empty_at<onf>/g" "5 s/predicate=0/predicate=1/g"; do
    LC_ALL=C sed "${change#* }" "$core" >"$tmp/bad.core"
    expect 0 "$tmp/bad.core" "${change%% *} more may be more than a call is asked for"
  done
  # A call that passes the field of another slice of records is not one of them.
  line=" calls pass, and get back, slices of one length"
  code 9 0 6 15
fi

# A `requires` about an element three or four buffers deep, and that of a function for
# one target, which may take each value of the target to be what gives it there. With
# the name of another function for the value, the contract is no longer what is asked.
if turn; then
  core=$tmp/deep.core
  # The function is proved only for its own target, whatever this machine is.
  "$piac" --verify --no-lint --target=x86_64-unknown-linux-gnu --core-file="$core" "$deep" >/dev/null ||
    fail "piac, on deep"
  expect 0 "$core" "13 goals ask what the rules here say of the code"
  expect 0 "$core" "4 preconditions that goals may assume are what the code asks of a call"
  expect 0 "$core" "0 more may be more than a call is asked for"
  LC_ALL=C sed "s/const Target.page_size/const Target.page_sizf/g" "$core" >"$tmp/bad.core"
  expect 0 "$tmp/bad.core" "1 more may be more than a call is asked for"
  line=" preconditions that goals may assume are what the code asks of a call"
  code 4 4 11 95
fi

# A product of numbers so near 0 that it cannot wrap, which a goal reads as a whole
# number factor by factor, also where one factor is a product itself.
if turn; then
  core=$tmp/factors.core
  "$piac" --verify --no-lint --core-file="$core" "$factors" >/dev/null ||
    fail "piac, on factors"
  expect 0 "$core" "5 goals ask what the rules here say of the code"
  expect 0 "$core" "2 promises that calls rely on are what a goal of the function called claims"
  line=" goals ask what the rules here say of the code"
  code 5 11 0 28
fi

# Elements read and written through slices that a function makes itself: a goal asks
# for the buffer's own element, so much further on. With another offset in the goals
# they are of another element, and those that read one do not count.
if turn; then
  core=$tmp/sliced.core
  "$piac" --verify --no-lint --core-file="$core" "$sliced" >/dev/null ||
    fail "piac, on sliced"
  expect 0 "$core" "30 goals ask what the rules here say of the code"
  expect 0 "$core" "4 promises that calls rely on are what a goal of the function called claims"
  LC_ALL=C sed "s/#smt.bv<2>/#smt.bv<6>/g" "$core" >"$tmp/bad.core"
  expect 0 "$tmp/bad.core" "24 more ask for something that no rule here says yet"
  line=" goals ask what the rules here say of the code"
  code 30 60 14 142
fi

# What a slice that is given to a call, and the buffer it is cut from, have before and
# after it: every such fact is shown, also where a record's fields give four slices with
# the same ends. Where the facts are of a slice with other ends, they are not.
if turn; then
  core=$tmp/handed_on.core
  "$piac" --verify --no-lint --core-file="$core" "$handed_on" >/dev/null ||
    fail "piac, on handed_on"
  expect 0 "$core" "27 goals ask what the rules here say of the code"
  expect 0 "$core" "19 more say of an element of a buffer what each value stored there is, or of a view which elements it has"
  expect 0 "$core" "0 more are taken on the compiler's word"
  LC_ALL=C sed "s/#smt.bv<4>/#smt.bv<9>/g" "$core" >"$tmp/bad.core"
  expect 0 "$tmp/bad.core" "12 more are taken on the compiler's word"
  line=" goals ask what the rules here say of the code"
  code 27 54 11 181
fi

# An element replaced by another slice is that slice when it is read: not with another
# index in the goals, which is then of an element that nothing here stored.
if turn; then
  core=$tmp/relaid.core
  "$piac" --verify --no-lint --core-file="$core" "$relaid" >/dev/null ||
    fail "piac, on relaid"
  expect 0 "$core" "18 goals ask what the rules here say of the code"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  LC_ALL=C sed "s/#smt.bv<1>/#smt.bv<6>/g" "$core" >"$tmp/bad.core"
  expect 0 "$tmp/bad.core" "16 more ask for something that no rule here says yet"
  line=" goals ask what the rules here say of the code"
  code 18 27 14 67
fi

# A slice that an `if` chooses is what the arm that was taken cut out: not where the
# goals, or the facts of what such a slice has, are of slices with other ends.
if turn; then
  core=$tmp/either_cut.core
  "$piac" --verify --no-lint --core-file="$core" "$either_cut" >/dev/null ||
    fail "piac, on either_cut"
  expect 0 "$core" "18 goals ask what the rules here say of the code"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  expect 0 "$core" "0 more are taken on the compiler's word"
  LC_ALL=C sed "s/#smt.bv<2>/#smt.bv<6>/g" "$core" >"$tmp/bad.core"
  expect 0 "$tmp/bad.core" "7 more ask for something that no rule here says yet"
  expect 0 "$tmp/bad.core" "3 more are taken on the compiler's word"
  line=" goals ask what the rules here say of the code"
  code 18 32 14 113
fi

# A `requires` that cuts a slice out of a parameter is what a call is asked for: not
# where it says so of a slice with other ends.
if turn; then
  core=$tmp/asked_of_part.core
  "$piac" --verify --no-lint --core-file="$core" "$asked_of_part" >/dev/null ||
    fail "piac, on asked_of_part"
  expect 0 "$core" "4 preconditions that goals may assume are what the code asks of a call"
  expect 0 "$core" "0 more may be more than a call is asked for"
  LC_ALL=C sed "s/#smt.bv<2>/#smt.bv<7>/g" "$core" >"$tmp/bad.core"
  expect 0 "$tmp/bad.core" "3 more may be more than a call is asked for"
  line=" preconditions that goals may assume are what the code asks of a call"
  code 4 4 14 73
fi

# A call is asked for what the callee's `requires` says of a slice that the callee
# makes: of its elements and its length, and not with another end or index.
if turn; then
  core=$tmp/cut_when_called.core
  "$piac" --verify --no-lint --core-file="$core" "$cut_when_called" >/dev/null ||
    fail "piac, on cut_when_called"
  expect 0 "$core" "13 goals ask what the rules here say of the code"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  LC_ALL=C sed "s/#smt.bv<2>/#smt.bv<9>/g" "$core" >"$tmp/bad.core"
  expect 0 "$tmp/bad.core" "4 more ask for something that no rule here says yet"
  LC_ALL=C sed "s/#smt.bv<3>/#smt.bv<9>/g" "$core" >"$tmp/bad.core"
  expect 0 "$tmp/bad.core" "3 more ask for something that no rule here says yet"
  line=" goals ask what the rules here say of the code"
  code 13 14 7 96
fi

# What an `if` in an arm of another gives is one of its slices, whichever it is:
# not where a slice starts elsewhere.
if turn; then
  core=$tmp/chained.core
  "$piac" --verify --no-lint --core-file="$core" "$chained" >/dev/null ||
    fail "piac, on chained"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  expect 0 "$core" "0 more are taken on the compiler's word"
  LC_ALL=C sed "s/#smt.bv<2>/#smt.bv<4>/g" "$core" >"$tmp/bad.core"
  expect 0 "$tmp/bad.core" "4 more ask for something that no rule here says yet"
  line=" goals ask what the rules here say of the code"
  code 7 22 11 50
fi

# A claim about each element may stand beside another, in a `requires` or on a
# condition of a loop's invariant. Changing what its terms are applied to takes it
# away, but where that says no more than before.
if turn; then
  core=$tmp/joined.core
  "$piac" --verify --no-lint --core-file="$core" "$joined" >/dev/null ||
    fail "piac, on joined"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  expect 0 "$core" "0 more are taken on the compiler's word"
  line=" goals ask what the rules here say of the code"
  code 8 22 3 92
  line=" more are taken on the compiler's word"
  wanted 0 $((9 + 6 * $(word 1) + 7 * $(word 2) + 5 * $(word 3) + 3 * $(word 4))) "$(word 5)" 296
fi

# What an invariant says of one variable of a loop is not so of the other: not
# even where all its goals are proved, of the one that it was for.
if turn; then
  core=$tmp/turned.core
  "$piac" --verify --no-lint --core-file="$core" "$turned" >/dev/null ||
    fail "piac, on turned"
  expect 0 "$core" "0 more are taken on the compiler's word"
  args=$((9 + 6 * $(word 1) + 7 * $(word 2) + 5 * $(word 3) + 3 * $(word 4)))
  some=$((args + 77))
  more=$((args + 88))
  cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
  put "$tmp/bad.core" "$some" "$(word "$more")"
  expect 0 "$tmp/bad.core" "7 goals ask what the rules here say of the code"
  # The other fact of the two is so, and its own goals still show it.
  expect 0 "$tmp/bad.core" "1 more are taken on the compiler's word"
fi

# What a function asks of each element of a slice is asked of it in a goal only
# where the element is in its type's range, which it always is: not where the
# goal has another number for the least of the type, in either of two calls.
if turn; then
  core=$tmp/each_of_slice.core
  "$piac" --verify --no-lint --core-file="$core" "$each_of_slice" >/dev/null ||
    fail "piac, on each_of_slice"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  expect 0 "$core" "0 more are taken on the compiler's word"
  args=$((9 + 6 * $(word 1) + 7 * $(word 2) + 5 * $(word 3) + 3 * $(word 4)))
  for least in 138 321; do
    cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
    put "$tmp/bad.core" $((args + least)) 3
    expect 0 "$tmp/bad.core" "2 more are taken on the compiler's word"
  done
  # Nor where the third has the slices, or how long each is, from its own place.
  for place in 492 502; do
    cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
    put "$tmp/bad.core" $((args + place)) 41
    expect 0 "$tmp/bad.core" "1 more are taken on the compiler's word"
  done
fi

# A name of a contract that none of its preconditions reads may be for something
# else in the goals, such as what a slice that is read back holds. One that they do
# read may not: not a name that is a whole precondition, nor the length in one.
if turn; then
  core=$tmp/unread.core
  "$piac" --verify --no-lint --core-file="$core" "$unread" >/dev/null ||
    fail "piac, on unread"
  expect 0 "$core" "4 preconditions that goals may assume are what the code asks of a call"
  expect 0 "$core" "0 more may be more than a call is asked for"
  tops=$((9 + 6 * $(word 1) + 7 * $(word 2) + 5 * $(word 3)))
  for name in "152 156 1" "165 170 2" "170 165 2"; do
    set -- $name
    cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
    put "$tmp/bad.core" $((tops + $1)) "$(word $((tops + $2)))"
    expect 0 "$tmp/bad.core" "$3 more may be more than a call is asked for"
  done
fi

# Of two invariants of one form, each is for its own variable. What the loop leaves
# its own variable at is not also what the other invariant was proved of, though no
# goal reads that for anything in the code: or the one that is at most 1000 would be
# at most how often the loop ran.
if turn; then
  core=$tmp/like_shaped.core
  "$piac" --verify --no-lint --core-file="$core" "$like_shaped" >/dev/null ||
    fail "piac, on like_shaped"
  expect 0 "$core" "10 more are a loop's invariant"
  expect 0 "$core" "0 more are taken on the compiler's word"
  args=$((9 + 6 * $(word 1) + 7 * $(word 2) + 5 * $(word 3) + 3 * $(word 4)))
  cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
  put "$tmp/bad.core" $((args + 143)) "$(word $((args + 141)))"
  expect 0 "$tmp/bad.core" "1 more are taken on the compiler's word"
fi

# That a number which is divided is not below 0 follows from the types of what it
# is worked out from, one of them a loop's variable. Of 3 less a number that may be
# 100 it does not.
if turn; then
  core=$tmp/typed_sums.core
  "$piac" --verify --no-lint --core-file="$core" "$typed_sums" >/dev/null ||
    fail "piac, on typed_sums"
  expect 0 "$core" "18 goals ask what the rules here say of the code"
  expect 0 "$core" "0 more are taken on the compiler's word"
  args=$((9 + 6 * $(word 1) + 7 * $(word 2) + 5 * $(word 3) + 3 * $(word 4)))
  cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
  put "$tmp/bad.core" $((args + 155)) 15
  expect 0 "$tmp/bad.core" "5 more are taken on the compiler's word"
fi

# Of any index 100 less it may be below 0, and the product of two may not fit: a
# loop's variable has the type that its first operation shows that it fits. Of 0 less
# the variable it may be below 0 all the same, and a fact that this operation may
# assume does not rest on what it shows.
if turn; then
  core=$tmp/by_round.core
  "$piac" --verify --no-lint --core-file="$core" "$by_round" >/dev/null ||
    fail "piac, on by_round"
  expect 0 "$core" "13 goals ask what the rules here say of the code"
  expect 0 "$core" "0 more are taken on the compiler's word"
  args=$((9 + 6 * $(word 1) + 7 * $(word 2) + 5 * $(word 3) + 3 * $(word 4)))
  cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
  put "$tmp/bad.core" $((args + 101)) 2
  expect 0 "$tmp/bad.core" "4 more are taken on the compiler's word"
  cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
  put "$tmp/bad.core" $((args + $(word 5) + 2 * $(word 6) + 15)) 7
  expect 0 "$tmp/bad.core" "1 more are taken on the compiler's word"
fi

# After a loop that goes in steps its variable is no less than the end and less than
# a step past it. It is not always less than one past it, and that it is a whole
# number of other steps from the start is not so either.
if turn; then
  core=$tmp/by_steps.core
  "$piac" --verify --no-lint --core-file="$core" "$by_steps" >/dev/null ||
    fail "piac, on by_steps"
  expect 0 "$core" "18 more are a loop's invariant"
  expect 0 "$core" "0 more are taken on the compiler's word"
  args=$((9 + 6 * $(word 1) + 7 * $(word 2) + 5 * $(word 3) + 3 * $(word 4)))
  for at in "97 26" "103 32"; do
    cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
    put "$tmp/bad.core" $((args + ${at% *})) "${at#* }"
    expect 0 "$tmp/bad.core" "1 more are taken on the compiler's word"
  done
fi

# That an index is not below 0 is asked of the number that the code indexes with,
# and of 0: not of the buffer's length, nor of the least that the type holds. That
# the index is within bounds has the same term in it.
if turn; then
  core=$tmp/signed_index.core
  "$piac" --verify --no-lint --core-file="$core" "$signed_index" >/dev/null ||
    fail "piac, on signed_index"
  expect 0 "$core" "7 goals ask what the rules here say of the code"
  args=$((9 + 6 * $(word 1) + 7 * $(word 2) + 5 * $(word 3) + 3 * $(word 4)))
  for at in "20 1" "21 6"; do
    cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
    put "$tmp/bad.core" $((args + ${at% *})) "${at#* }"
    expect 0 "$tmp/bad.core" "2 more ask for something that no rule here says yet"
  done
fi

# A product has room for a loop's variable twice by its type, which the loop's first
# goal shows, and for a number made narrower. What it is a product of counts.
if turn; then
  core=$tmp/squares.core
  "$piac" --verify --no-lint --core-file="$core" "$squares" >/dev/null ||
    fail "piac, on squares"
  expect 0 "$core" "9 goals ask what the rules here say of the code"
  expect 0 "$core" "0 more are taken on the compiler's word"
  args=$((9 + 6 * $(word 1) + 7 * $(word 2) + 5 * $(word 3) + 3 * $(word 4)))
  cp "$core" "$tmp/bad.core" && chmod u+w "$tmp/bad.core"
  put "$tmp/bad.core" $((args + 10)) 1
  expect 0 "$tmp/bad.core" "2 more ask for something that no rule here says yet"
fi

# A comparison of two floats counts by what it reads of their bits, by which of them
# it asks for, and a constant by its own.
if turn; then
  core=$tmp/floats.core
  "$piac" --verify --no-lint --core-file="$core" "$floats" >/dev/null ||
    fail "piac, on floats"
  expect 0 "$core" "10 goals ask what the rules here say of the code"
  expect 0 "$core" "0 more may be more than a call is asked for"
  expect 0 "$core" "0 more are taken on the compiler's word"
  while read -r to n m; do
    LC_ALL=C sed "s/$to/" "$core" >"$tmp/bad.core"
    expect 0 "$tmp/bad.core" "$n more ask for something that no rule here says yet"
    expect 0 "$tmp/bad.core" "$m more may be more than a call is asked for"
  done <<'END'
bv<2139095040>/bv<2139095039> 5 3
bv<2147483647>/bv<2147483646> 5 3
bv<-2147483648>/bv<-2147483647> 5 3
bv<9218868437227405312>/bv<9218868437227405311> 3 3
predicate=2/predicate=0 2 0
predicate=5/predicate=6 2 1
bits=-1071644672/bits=-1071644673 1 1
END
fi
# The other operations of floats count by which function of them the goal has, for the
# width that they are of, and a float turned into an integer by the two bounds of its
# type.
if turn; then
  core=$tmp/floated.core
  "$piac" --verify --no-lint --core-file="$core" "$floated" >/dev/null ||
    fail "piac, on floated"
  expect 0 "$core" "17 goals ask what the rules here say of the code"
  expect 0 "$core" "0 more may be more than a call is asked for"
  expect 0 "$core" "0 more are taken on the compiler's word"
  while read -r to n m; do
    swapped "${to%/*}" "${to#*/}"
    expect 0 "$tmp/bad.core" "$n more ask for something that no rule here says yet"
    expect 0 "$tmp/bad.core" "$m more may be more than a call is asked for"
  done <<'END'
f32.add/f32.sub 1 1
f32.div/f32.mul 1 1
arith.addf/arith.subf 2 2
f32.trunc/f64.trunc 2 0
f64.of_int/f32.of_int 2 2
f64.of_f32/f32.of_f64 2 2
bv<1132462080>/bv<1132462079> 2 0
bv<1325400064>/bv<1325400065> 1 0
bv<4890909195324358656>/bv<4890909195324358657> 2 0
bv<-1082130432>/bv<-1082130431> 6 0
bv<-4548635486205247488>/bv<-4548635486205247487> 3 0
bv<-4476578029604175872>/bv<-4476578029604175871> 2 0
bv<-822083584>/bv<-822083583> 1 0
pia.int<-128/pia.int<-127 1 0
lowBit=0/lowBit=1 1 1
END
fi
# A dividend that is a product has to be no less than 0, by the bits of its factors.
if turn; then
  core=$tmp/dividends.core
  "$piac" --verify --no-lint --core-file="$core" "$dividends" >/dev/null ||
    fail "piac, on dividends"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  expect 0 "$core" "0 more are taken on the compiler's word"
  while read -r to n; do
    LC_ALL=C sed "s/$to/" "$core" >"$tmp/bad.core"
    expect 0 "$tmp/bad.core" "$n more are taken on the compiler's word"
  done <<'END'
bv<31>/bv<-5> 4
END
fi
# What a loop keeps about a shift by its count, which a goal says with the question
# whether the shift is in range and the fact without: the rest of the facts answer it.
if turn; then
  core=$tmp/shift_kept.core
  "$piac" --verify --no-lint --core-file="$core" "$shift_kept" >/dev/null ||
    fail "piac, on shift_kept"
  expect 0 "$core" "19 goals ask what the rules here say of the code"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  expect 0 "$core" "0 more are taken on the compiler's word"
  while read -r to n m; do
    swapped "${to%/*}" "${to#*/}"
    expect 0 "$tmp/bad.core" "$n more ask for something that no rule here says yet"
    expect 0 "$tmp/bad.core" "$m more are taken on the compiler's word"
  done <<'END'
bv<1>/bv<2> 10 5
bv<7>/bv<9> 6 1
pred=3/pred=2 9 3
smt.bv.mul/smt.bv.mux 6 1
END
fi
# The count of a `while` in the round of a `for`, which no goal reads after it, is in
# the range that the inner loop keeps it in.
if turn; then
  core=$tmp/inner_while.core
  "$piac" --verify --no-lint --core-file="$core" "$inner_while" >/dev/null ||
    fail "piac, on inner_while"
  expect 0 "$core" "15 goals ask what the rules here say of the code"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  expect 0 "$core" "0 more are taken on the compiler's word"
  while read -r to n m; do
    LC_ALL=C sed "s/$to/" "$core" >"$tmp/bad.core"
    expect 0 "$tmp/bad.core" "$n more ask for something that no rule here says yet"
    expect 0 "$tmp/bad.core" "$m more are taken on the compiler's word"
  done <<'END'
pred=1/pred=4 15 5
scf.for/scf.fox 15 5
bv<3>/bv<4> 2 0
scf.while/scf.whilf 15 9
END
fi
# What a loop stores that no goal reads, as no goal comes after it, and an invariant
# that joins a bound and a claim of each element.
if turn; then
  core=$tmp/sieve.core
  "$piac" --verify --no-lint --core-file="$core" "$sieve" >/dev/null ||
    fail "piac, on sieve"
  expect 0 "$core" "15 goals ask what the rules here say of the code"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  expect 0 "$core" "0 more are taken on the compiler's word"
  while read -r to n m; do
    LC_ALL=C sed "s/$to/" "$core" >"$tmp/bad.core"
    expect 0 "$tmp/bad.core" "$n more ask for something that no rule here says yet"
    expect 0 "$tmp/bad.core" "$m more are taken on the compiler's word"
  done <<'END'
pia.store/pia.stora 4 3
scf.while/scf.whilf 6 5
bv<2>/bv<3> 6 3
smt.forall/smt.foralm 3 3
END
fi
# What the code writes through a slice that a call lent, which the callee's own slice
# may view: the proof forgets what that one holds, and not what was written.
if turn; then
  core=$tmp/vector_push.core
  "$piac" --verify --no-lint --core-file="$core" "$vector_push" >/dev/null ||
    fail "piac, on vector_push"
  expect 0 "$core" "14 goals ask what the rules here say of the code"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  expect 0 "$core" "0 more are taken on the compiler's word"
  while read -r to n m; do
    LC_ALL=C sed "s/$to/" "$core" >"$tmp/bad.core"
    expect 0 "$tmp/bad.core" "$n more ask for something that no rule here says yet"
    expect 0 "$tmp/bad.core" "$m more are taken on the compiler's word"
  done <<'END'
pia.lent/pia.lenu 1 1
pia.store/pia.stora 4 1
bv<2>/bv<3> 2 0
bv<1000000>/bv<2000000> 8 0
END
fi
# A slice that a call gives back has no part of a buffer that the call was not lent, and
# neither has a part of that slice: what is written through it leaves that buffer.
if turn; then
  core=$tmp/given_slice.core
  "$piac" --verify --no-lint --core-file="$core" "$given_slice" >/dev/null ||
    fail "piac, on given_slice"
  expect 0 "$core" "26 goals ask what the rules here say of the code"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  expect 0 "$core" "0 more are taken on the compiler's word"
  while read -r to n m; do
    swapped "${to%/*}" "${to#*/}"
    expect 0 "$tmp/bad.core" "$n more ask for something that no rule here says yet"
    expect 0 "$tmp/bad.core" "$m more are taken on the compiler's word"
  done <<'END'
pia.store/pia.stora 10 1
func.call/func.calm 5 4
bv<1>/bv<2> 14 0
pia.lent/pia.lenu 1 1
END
fi

# A claim of every element that calls a plain function of it: in an `ensures`, in
# what a loop keeps, beside what the element was, and in what a call is asked for.
if turn; then
  core=$tmp/called_under.core
  "$piac" --verify --no-lint --core-file="$core" "$called_under" >/dev/null ||
    fail "piac, on called_under"
  expect 0 "$core" "15 goals ask what the rules here say of the code"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  expect 0 "$core" "0 more may be more than a call is asked for"
  expect 0 "$core" "0 more are taken on the compiler's word"
  # A name of a variable spelt as another's is there twice, and then nothing is said.
  for to in "bound 1/bound 0" "value=3 /value=4 " "pia.mul/pia.add"; do
    LC_ALL=C sed "s/$to/" "$core" >"$tmp/bad.core"
    expect 2 "$tmp/bad.core" "the file lists a name twice"
  done
  while IFS=/ read -r from to n m; do
    swapped "$from" "$to"
    expect 0 "$tmp/bad.core" "$n more ask for something that no rule here says yet"
    expect 0 "$tmp/bad.core" "$m more may be more than a call is asked for"
  done <<'END'
smt.bv.mul/smt.bv.add/3/0
pia.mul/pia.add/2/0
pia.load/pia.loae/9/2
func.call/func.calm/8/2
pia_contract.old/pia_contract.olx/1/0
value=3 /value=2 /4/2
bv<400>/bv<401>/3/0
bv<65025>/bv<65026>/3/2
END
fi

# A loop whose bounds may be less than 0: what piac says of its variable after
# it can be met where the end is no greater than a number that is not the
# greatest there is, which the end's type says here, or the end is a number with
# a minus before it. It is not known with
# another number there, of a start other than the loop's, or of a loop that is
# no loop.
if turn; then
  core=$tmp/below_zero.core
  "$piac" --verify --no-lint --core-file="$core" "$below_zero" >/dev/null ||
    fail "piac, on below_zero"
  expect 0 "$core" "24 goals ask what the rules here say of the code"
  expect 0 "$core" "26 more are a loop's invariant"
  expect 0 "$core" "0 more are taken on the compiler's word"
  as_other "smt.bv.constant value=#smt.bv<2147483647> : !smt.bv<68>" \
    "smt.bv.constant value=#smt.bv<-147573952589676412927> : !smt.bv<68>"
  expect 0 "$tmp/bad.core" "21 more are a loop's invariant"
  expect 0 "$tmp/bad.core" "5 more are taken on the compiler's word"
  while IFS=/ read -r from to n m; do
    swapped "$from" "$to"
    expect 0 "$tmp/bad.core" "$n more ask for something that no rule here says yet"
    expect 0 "$tmp/bad.core" "$m more are taken on the compiler's word"
  done <<'END'
bv<-20>/bv<-21>/3/1
bv<-100>/bv<-101>/3/3
bv<-3>/bv<-z>/2/2
bv.srem/bv.srex/0/4
scf.for/scf.fox/19/18
END
fi

# An invariant that calls a plain function outside every quantifier: each goal
# has what the code of that function makes of the values that the loop starts
# with, or that an iteration leaves, and the fact has a name for what the call
# gives, which may be passed to another. None of it is known once the callee's
# code or a number in it is another, or the call or the loop is none.
if turn; then
  core=$tmp/called_in_loop.core
  "$piac" --verify --no-lint --core-file="$core" "$called_in_loop" >/dev/null ||
    fail "piac, on called_in_loop"
  expect 0 "$core" "18 goals ask what the rules here say of the code"
  expect 0 "$core" "10 more are a loop's invariant"
  expect 0 "$core" "0 more are taken on the compiler's word"
  while IFS=/ read -r from to n m; do
    swapped "$from" "$to"
    expect 0 "$tmp/bad.core" "$n more ask for something that no rule here says yet"
    expect 0 "$tmp/bad.core" "$m more are taken on the compiler's word"
  done <<'END'
bv<2>/bv<3>/4/1
value=2 : i128/value=3 : i128/4/1
bv<9>/bv<8>/2/0
pia.div/pia.rem/1/0
pia.cmp/pia.cmq/12/1
func.call/func.calm/10/18
scf.while/scf.whilx/4/2
scf.for/scf.fox/12/11
END
fi

# An `ensures` that passes what a plain function gives to a specification
# function: the goals may have a name for what the function takes.
if turn; then
  core=$tmp/called_in_spec.core
  "$piac" --verify --no-lint --core-file="$core" "$called_in_spec" >/dev/null ||
    fail "piac, on called_in_spec"
  expect 0 "$core" "9 promises that calls rely on are what a goal of the function called claims"
  expect 0 "$core" "0 more are of a function whose goals are not known to claim them"
  expect 0 "$core" "0 more are taken on the compiler's word"
fi

# How long a view of lent bytes is: as many elements as were asked for where its
# address is a multiple of an element's bytes, which the `assert` before it says.
# Not one goal about the view is known without the `assert`, or once it or the
# length's term is of another number.
if turn; then
  core=$tmp/evened.core
  "$piac" --verify --no-lint --core-file="$core" "$evened" >/dev/null ||
    fail "piac, on evened"
  expect 0 "$core" "18 goals ask what the rules here say of the code"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  expect 0 "$core" "3 more are taken on the compiler's word"
  while IFS=/ read -r from to n; do
    swapped "$from" "$to"
    expect 0 "$tmp/bad.core" "$n more ask for something that no rule here says yet"
  done <<'END'
bv<7>/bv<8>/11
bv<3>/bv<4>/13
bv<0>/bv<1>/18
pia_contract.assert/pia_contract.assirt/6
smt.bv.and/smt.bv.anx/3
smt.bv.srem/smt.bv.sdiv/6
smt.ite/smt.itx/3
value=8 : i128/value=4 : i128/17
END
fi

# A shift by what is left after a division: less than the number divided by, so
# there is room for it, unless it is another number, or another operation.
if turn; then
  core=$tmp/remainders.core
  "$piac" --verify --no-lint --core-file="$core" "$remainders" >/dev/null ||
    fail "piac, on remainders"
  expect 0 "$core" "9 goals ask what the rules here say of the code"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  expect 0 "$core" "0 more are taken on the compiler's word"
  while IFS=/ read -r from to n; do
    swapped "$from" "$to"
    expect 0 "$tmp/bad.core" "$n more ask for something that no rule here says yet"
  done <<'END'
bv<8>/bv<9>/7
bv.srem/bv.smod/6
bv.srem/bv.sdiv/6
pia.rem/pia.div/6
pia.shl/pia.shr/4
value=8 :/value=0 :/9
END
fi

# A slice of a slice of slices passed on, in a module's state too, and a call of
# more than 40 things: what is asked is what the caller was asked, unless it is
# of another slice, of another length, or said of another operation.
if turn; then
  core=$tmp/passed_rows.core
  "$piac" --verify --no-lint --core-file="$core" "$passed_rows" >/dev/null ||
    fail "piac, on passed_rows"
  expect 0 "$core" "11 goals ask what the rules here say of the code"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  expect 0 "$core" "0 more are taken on the compiler's word"
  while IFS=/ read -r from to n; do
    swapped "$from" "$to"
    expect 0 "$tmp/bad.core" "$n more ask for something that no rule here says yet"
  done <<'END'
bv<1>/bv<7>/3
value=1 :/value=7 :/1
pia.load/pia.loab/3
pia.moved/pia.moveb/3
pia.to_index/pia.to_indeh/7
END
fi

# A slice read from a buffer of slices and stored there again, after others: what
# calls are promised of it is what it had, unless an operation is another.
if turn; then
  core=$tmp/kept_rows.core
  "$piac" --verify --no-lint --core-file="$core" "$kept_rows" >/dev/null ||
    fail "piac, on kept_rows"
  expect 0 "$core" "32 goals ask what the rules here say of the code"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  expect 0 "$core" "0 more are of a function whose goals are not known to claim them"
  expect 0 "$core" "2 more are taken on the compiler's word"
  while IFS=/ read -r from to n; do
    swapped "$from" "$to"
    expect 0 "$tmp/bad.core" "$n more are of a function whose goals are not known to claim them"
  done <<'END'
pia.moved_out/pia.moved_ouu/2
pia.fills/pia.filks/2
pia.store/pia.stora/3
pia.load/pia.loab/6
pia.empty/pia.emptz/1
pia.to_index/pia.to_indeh/3
END
fi

# A slice that a function stored last in a buffer, and then promised something of:
# what calls are promised of it is what it has, unless an operation is another.
if turn; then
  core=$tmp/put_last.core
  "$piac" --verify --no-lint --core-file="$core" "$put_last" >/dev/null ||
    fail "piac, on put_last"
  expect 0 "$core" "22 goals ask what the rules here say of the code"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  expect 0 "$core" "0 more are of a function whose goals are not known to claim them"
  expect 0 "$core" "0 more are taken on the compiler's word"
  while IFS=/ read -r from to n; do
    swapped "$from" "$to"
    expect 0 "$tmp/bad.core" "$n more are of a function whose goals are not known to claim them"
  done <<'END'
pia.store/pia.stora/5
pia.load/pia.loab/7
pia.empty/pia.emptz/4
pia.to_index/pia.to_indeh/5
scf.if/scf.ig/1
END
fi

# A slice that the module holds, after a call that may have changed it, and calls
# of a function that asks where one of several buffers starts: what the goals
# assume of a length and an address is what their types say, and no wrong range is.
if turn; then
  core=$tmp/held_slices.core
  "$piac" --verify --no-lint --core-file="$core" "$held_slices" >/dev/null ||
    fail "piac, on held_slices"
  expect 0 "$core" "29 goals ask what the rules here say of the code"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  expect 0 "$core" "0 more are of a function whose goals are not known to claim them"
  expect 0 "$core" "0 more are not known to"
  expect 0 "$core" "1 more are taken on the compiler's word"
  while IFS=/ read -r from to n; do
    LC_ALL=C sed "s/$from/$to/g" "$core" >"$tmp/bad.core"
    expect 0 "$tmp/bad.core" "$n more are taken on the compiler's word"
  done <<'END'
18446744073709551615/18446744073709551614/8
!pia.slice/!pia.slicf/10
pia.load/pia.loab/5
pia.address/pia.addresz/3
END
fi

# Calls with a part of a buffer, or a part of a part, of functions that ask where
# the buffer they are given starts, and where each part of it does.
if turn; then
  core=$tmp/places.core
  "$piac" --verify --no-lint --core-file="$core" "$places" >/dev/null ||
    fail "piac, on places"
  expect 0 "$core" "17 goals ask what the rules here say of the code"
  expect 0 "$core" "0 more ask for something that no rule here says yet"
  expect 0 "$core" "0 more are of a function whose goals are not known to claim them"
  expect 0 "$core" "0 more are taken on the compiler's word"
  while IFS=/ read -r from to n; do
    swapped "$from" "$to"
    [ "$(asks "$tmp/bad.core")" = "$n" ] || fail "places, $from as $to"
  done <<'END'
pia.address/pia.addresz/13
pia.slice/pia.slicf/7
pia.from_index/pia.from_indey/12
bv.add/bv.ade/8
bv.mul/bv.muk/10
END
fi
echo PASS
