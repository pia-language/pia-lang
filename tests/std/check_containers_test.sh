#!/usr/bin/env bash
# Runs the harness piac --test wrote for tests/std/Inputs/check_containers.pia, linked
# with Inputs/check_containers.c, and compares what piac reports and the rows it
# keeps in a case file with Inputs/check_containers.cases.pia. A second harness
# checks those rows, each container built again from its entries.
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
[ "$(tail -1 <<<"$report")" = "wrote 6 rows to $made/check_containers.cases.pia" ]
diff "$rows" "$made/check_containers.cases.pia"
diff - <(sed -n '/ proved, /,$p' <<<"$report" | sed "s|^$src:[0-9:]* ||; /^wrote /d") <<'EXPECTED'
600 proved, 0 failed, 0 skipped
failed: the property 'last' does not hold at v = [0; 1000], result = 0 [run 8; 13 rows discarded, seed 1180704849892983420; made smaller in 104 replays]
failed: the property 'added' does not hold at v = [], k = 1000, result = true [run 5; 0 rows discarded, seed 91633238439633551; made smaller in 103 replays]
passed: the property 'spent_on' held in 100 runs [0 rows discarded, seed 688908924125760177; its proof rests on the contract of 'Pia.Mem.Vec.free<u32, Pia.Mem.Heap.global<u32>>', the contract of 'Pia.Mem.Vec.valid<u32, Pia.Mem.Heap.global<u32>>', the contract of the extern 'c_echo']
failed: the property 'aged' does not hold at m = [{ key = 0; value = 1000 }], k = 0, result = false [run 8; 0 rows discarded, seed 2450528561472947701; made smaller in 112 replays]
failed: the property 'texts' does not hold at s = [194; 128; 224; 160; 128], result = 6 [run 10; 0 rows discarded, seed 2209038149873419456; made smaller in 135 replays]
skipped: the property 'leased' cannot be checked at run time: its requires cannot be tested on a row: it calls 'Pia.Mem.Blocks.Blocks.live', which has no definition a run can use
failed: the property 'climbs' does not hold at v = [0; 500; 1000], result = false [run 4; 0 rows discarded, seed 1756343599558128521]
failed: the property 'next' does not hold at c = 1000, result = 0 [run 3; 3 rows discarded, seed 1233443627413260661; made smaller in 69 replays]
8 run cases: 1 passed, 6 failed, 1 not decided
EXPECTED

# The rows kept are checked again, each at its own line, and written once.
export HARNESS="$kept"
report="$("$piac" --test --no-lint --cases="$made" "${paths[@]}" "$src")" &&
  exit 1
sed -n '/ proved, /,$p' <<<"$report" | grep "^$made" | sed "s|^$made/||" | diff - <(cat <<'EXPECTED'
check_containers.cases.pia:4:1: failed: row 1 of the property 'last' does not hold at v = [0; 1000], result = 0
check_containers.cases.pia:5:1: failed: row 1 of the property 'added' does not hold at v = [], k = 1000, result = true
check_containers.cases.pia:6:1: failed: row 1 of the property 'aged' does not hold at m = [{ key = 0; value = 1000 }], k = 0, result = false
check_containers.cases.pia:7:1: failed: row 1 of the property 'texts' does not hold at s = [194; 128; 224; 160; 128], result = 6
check_containers.cases.pia:8:1: failed: row 1 of the property 'climbs' does not hold at v = [0; 500; 1000], result = false
check_containers.cases.pia:9:1: failed: row 1 of the property 'next' does not hold at c = 1000, result = 0
EXPECTED
)
diff "$rows" "$made/check_containers.cases.pia"
