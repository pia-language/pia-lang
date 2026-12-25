#!/usr/bin/env bash
# Runs the harness piac --test wrote for tests/std/check.pia, linked with
# Inputs/check.c (ADR 0101, sections 1 and 4), and compares each property's
# line: its verdict, the runs that held, were undecided, were discarded and
# fell back to a witness, the replays that made a failing row smaller, the
# runs that took a row made from the solver's, the size and choices of the
# last row, and the row. Then has piac report the same harness, and one whose
# property the solver gave up on.
# The rows it writes to a case file (section 4) are the checked in
# Inputs/check.cases.pia, which a second harness checks again.
# piac builds its harness with $CC, which copies the one built already.
set -uo pipefail
harness="$PWD/$1" piac="$PWD/$2" src="$3" open="$4" rows="$5" kept="$PWD/$6"
shift 6
out="$("$harness")"
status=$?
set -e
echo "$out"
[ "$status" -eq 1 ]
diff - <(tr '\t' '|' <<<"$out") <<'EXPECTED'
1 pass 100 0 0 0 0 0 c_max property 100|
2 fail 3 0 0 0 71 4 c_middle property 100 1 255|a = 1|b = 255|result = 0
3 fail 5 0 0 0 43 6 c_bump property 100 0 1 101|xs = [0; 1]|by = 101
4 stopped 3 0 0 0 18 0 c_abort property 15 51|a = 51
5 pass 10 0 1000 0 0 0 c_rare property 28|
6 pass 50 0 0 0 0 2 c_odd property 8|
7 pass 100 0 0 0 0 0 c_three property 100|
8 fail 5 0 0 0 21 0 c_digit property 5 10|a = 10|result = 10
9 fail 7 0 0 0 27 0 lowest property 7 1 8|s = { at = -8; up = false }|n = count 0|more = [{ at = 0; up = false }; { at = 0; up = false }]|result = -9
10 pass 100 0 0 41 0 8 widest property 100|
EXPECTED

paths=()
for d in "$@"; do paths+=("--iface-path=$d"); done
cat >"$TEST_TMPDIR/cc" <<'CC'
#!/usr/bin/env bash
cp "$HARNESS" "$2" && chmod +x "$2"
CC
chmod +x "$TEST_TMPDIR/cc"
export CC="$TEST_TMPDIR/cc" HARNESS="$harness"
made="$TEST_TMPDIR/rows"
report="$("$piac" --test --no-lint --cases="$made" "${paths[@]}" "$src")" &&
  exit 1
[ "$(tail -1 <<<"$report")" = "wrote 5 rows to $made/check.cases.pia" ]
diff "$rows" "$made/check.cases.pia"
diff - <(sed -n '/ proved, /,$p' <<<"$report" | sed "s|^$src:[0-9:]* ||; /^wrote /d") <<'EXPECTED'
165 proved, 0 failed, 0 skipped
passed: the property 'c_max' held in 100 runs [0 rows discarded, seed 1033677670765982926; its proof rests on the contract of the extern 'c_max']
failed: the property 'c_middle' does not hold at a = 1, b = 255, result = 0 [run 4; 0 rows discarded, seed 3990723356135162644, 4 rows made from the solver's; made smaller in 71 replays]
  call: c_middle 1 255
failed: the property 'c_bump' does not hold at xs = [0; 1], by = 101 [run 6; 0 rows discarded, seed 443144577274770853, 6 rows made from the solver's; made smaller in 43 replays]
  call: let xs : mutable [u32; 2] = [0; 1] in c_bump xs 101
failed: the property 'c_abort' stopped the program at a = 51 [run 4; 0 rows discarded, seed 7; made smaller in 18 replays]
  call: c_abort 51
passed: the property 'c_rare' held in 10 runs [1000 rows discarded, seed 584700149421270732; its proof rests on the contract of the extern 'c_rare']
warning: the requires of 'c_rare' refuses 1000 of the 1010 rows drawn; say the bound in a parameter's type, or give the parameter a generator that meets it with 'G.using' [discarding_property]
passed: the property 'c_odd' held in 50 runs [0 rows discarded, seed 2832123939472076215, 2 rows made from the solver's; its proof rests on the contract of the extern 'c_odd']
passed: the property 'c_three' held in 100 runs [0 rows discarded, seed 2287577088242512867; its proof rests on the contract of the extern 'c_three']
failed: the property 'c_digit' does not hold at a = 10, result = 10 [run 6; 0 rows discarded, seed 1195361036054596339; made smaller in 21 replays]
  call: c_digit 10
failed: the property 'lowest' does not hold at s = { at = -8; up = false }, n = count 0, more = [{ at = 0; up = false }; { at = 0; up = false }], result = -9 [run 8; 0 rows discarded, seed 242987920088402121; made smaller in 27 replays]
  call: lowest { at = -8; up = false } (count 0) [{ at = 0; up = false }; { at = 0; up = false }]
passed: the property 'widest' held in 100 runs [0 rows discarded, seed 1221398279363752265, 8 rows made from the solver's, a type's witness used in 41 runs; its proof rests on the contract of the extern 'c_max']
proved: the property 'width' holds for every input, so it is not run
proved: the property 'ordered' holds for every input, so it is not run
12 run cases: 7 passed, 5 failed, 0 not decided
EXPECTED

# The rows kept are checked again, each at its own line, and written once.
export HARNESS="$kept"
report="$("$piac" --test --no-lint --cases="$made" "${paths[@]}" "$src")" &&
  exit 1
grep -q "^17 run cases: 7 passed, 10 failed, 0 not decided$" <<<"$report"
sed -n '/ proved, /,$p' <<<"$report" | grep -A1 "^$made" | sed "s|^$made/||" | diff - <(cat <<'EXPECTED'
check.cases.pia:4:1: failed: row 1 of the property 'c_middle' does not hold at a = 1, b = 255, result = 0
  call: c_middle 1 255
check.cases.pia:5:1: failed: row 1 of the property 'c_bump' does not hold at xs = [0; 1], by = 101
  call: let xs : mutable [u32; 2] = [0; 1] in c_bump xs 101
check.cases.pia:6:1: failed: row 1 of the property 'c_abort' stopped the program at a = 51
  call: c_abort 51
check.cases.pia:7:1: failed: row 1 of the property 'c_digit' does not hold at a = 10, result = 10
  call: c_digit 10
check.cases.pia:8:1: failed: row 1 of the property 'lowest' does not hold at s = { at = -8; up = false }, n = count 0, more = [{ at = 0; up = false }; { at = 0; up = false }], result = -9
  call: lowest { at = -8; up = false } (count 0) [{ at = 0; up = false }; { at = 0; up = false }]
EXPECTED
)
diff "$rows" "$made/check.cases.pia"

# With so small a budget the solver gives up. The runs are evidence, and
# the goal is still not proved, so piac exits 1.
printf '#!/bin/sh\nprintf "1 pass 100 0 54 0 0 cubes property\\t\\n"\n' \
  >"$TEST_TMPDIR/held"
export HARNESS="$TEST_TMPDIR/held"
report="$("$piac" --test --no-lint --solver-rlimit=10000 "${paths[@]}" \
  "$open")" && exit 1
echo "$report"
grep -q "failed: the postcondition holds \[the solver gave up" <<<"$report"
grep -q "unproved: the property 'cubes' held in 100 runs \[54 rows discarded, seed [0-9]*; the runs are evidence, and it is still not proved\]" <<<"$report"
grep -q "^1 run cases: 0 passed, 0 failed, 0 not decided, 1 unproved$" <<<"$report"
