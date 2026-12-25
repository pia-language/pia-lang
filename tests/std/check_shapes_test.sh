#!/usr/bin/env bash
# Runs the harness piac --test wrote for tests/std/Inputs/check_shapes.pia, linked
# with Inputs/check_shapes.c, and compares what piac reports and the rows it
# keeps in a case file with Inputs/check_shapes.cases.pia. A second harness
# checks those rows: one is a call, one the choices that draw a tree of
# boxes, for which there is no literal.
# piac builds its harness with $CC, which copies the one built already.
set -uo pipefail
harness="$PWD/$1" piac="$PWD/$2" src="$3" rows="$4" kept="$PWD/$5"
shift 5
set -e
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
[ "$(tail -1 <<<"$report")" = "wrote 6 rows to $made/check_shapes.cases.pia" ]
diff "$rows" "$made/check_shapes.cases.pia"
diff - <(sed -n '/ proved, /,$p' <<<"$report" | sed "s|^$src:[0-9:]* ||; /^wrote /d") <<'EXPECTED'
293 proved, 0 failed, 0 skipped
failed: the property 'overs' does not hold at xs = [0; 0; 10], result = 0 [run 5; 0 rows discarded, seed 4261695617024323900; made smaller in 66 replays]
  call: overs [0; 0; 10]
failed: the property 'c_abs' does not hold at x = -1.00000012, result = -1.00000012 [run 7; 0 rows discarded, seed 473950502813959864; made smaller in 95 replays]
  call: c_abs (-1.00000012)
failed: the property 'picked' does not hold at o = Some 1000, result = 0 [run 9; 0 rows discarded, seed 3688399221765867132; made smaller in 80 replays]
  call: picked (Some 1000)
failed: the property 'lined' does not hold at s = Line 1000, result = false [run 17; 0 rows discarded, seed 1523110435991522564; made smaller in 36 replays]
  call: lined (Line 1000)
failed: the property 'nested' does not hold at j = Arr { items = [Null; Null]; used = 0 }, k = 0, result = false [run 4; 0 rows discarded, seed 1673210587564945656; made smaller in 28 replays]
  call: nested (Arr { items = [Null; Null]; used = 0 }) 0
failed: the property 'shallow' does not hold at t = Node { left = box (Leaf); key = 5; right = box (Leaf) }, k = 0, result = false [run 4; 0 rows discarded, seed 2177465448025044479; made smaller in 44 replays]
passed: the property 'runs' held in 100 runs [0 rows discarded, seed 1687470690744340985; its proof rests on the contract of the extern 'c_echo']
7 run cases: 1 passed, 6 failed, 0 not decided
EXPECTED

# The rows kept are checked again, each at its own line, and written once.
export HARNESS="$kept"
report="$("$piac" --test --no-lint --cases="$made" "${paths[@]}" "$src")" &&
  exit 1
sed -n '/ proved, /,$p' <<<"$report" | grep -A1 "^$made" | sed "s|^$made/||" | diff - <(cat <<'EXPECTED'
check_shapes.cases.pia:4:1: failed: row 1 of the property 'overs' does not hold at xs = [0; 0; 10], result = 0
  call: overs [0; 0; 10]
check_shapes.cases.pia:5:1: failed: row 1 of the property 'c_abs' does not hold at x = -1.00000012, result = -1.00000012
  call: c_abs (-1.00000012)
check_shapes.cases.pia:6:1: failed: row 1 of the property 'picked' does not hold at o = Some 1000, result = 0
  call: picked (Some 1000)
check_shapes.cases.pia:7:1: failed: row 1 of the property 'lined' does not hold at s = Line 1000, result = false
  call: lined (Line 1000)
check_shapes.cases.pia:8:1: failed: row 1 of the property 'nested' does not hold at j = Arr { items = [Null; Null]; used = 0 }, k = 0, result = false
  call: nested (Arr { items = [Null; Null]; used = 0 }) 0
check_shapes.cases.pia:9:1: failed: row 1 of the property 'shallow' does not hold at t = Node { left = box (Leaf); key = 5; right = box (Leaf) }, k = 0, result = false
13 run cases: 1 passed, 12 failed, 0 not decided
EXPECTED
)
diff "$rows" "$made/check_shapes.cases.pia"
