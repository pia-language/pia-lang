#!/usr/bin/env bash
# Runs the harness piac --test wrote for tests/std/Inputs/check_seeds.pia, linked
# with Inputs/check_seeds.c, and compares what piac reports. The rows start
# from the solver's, so the same ones on every machine break each property.
# piac builds its harness with $CC, which copies the one built already.
set -uo pipefail
harness="$PWD/$1" piac="$PWD/$2" src="$3"
shift 3
set -e
paths=()
for d in "$@"; do paths+=("--iface-path=$d"); done
cat >"$TEST_TMPDIR/cc" <<'CC'
#!/usr/bin/env bash
cp "$HARNESS" "$2" && chmod +x "$2"
CC
chmod +x "$TEST_TMPDIR/cc"
export CC="$TEST_TMPDIR/cc" HARNESS="$harness"
report="$("$piac" --test --no-lint "${paths[@]}" "$src")" && exit 1
diff - <(sed -n '/ proved, /,$p' <<<"$report" | sed "s|^$src:[0-9:]* ||") <<'EXPECTED'
106 proved, 0 failed, 0 skipped
passed: the property 'place' held in 100 runs [316 rows discarded, seed 2070846067572402154, 100 rows made from the solver's; its proof rests on the contract of the extern 'place']
failed: the property 'within' does not hold at xs = [0; 0; 7; 7], n = 4, x = 8, result = 4 [run 2; 0 rows discarded, seed 1346686901511160768, 2 rows made from the solver's; made smaller in 193 replays]
  call: within [0; 0; 7; 7] 4 8
failed: the property 'tied' does not hold at ps = [{ a = 0; b = 0 }; { a = 0; b = -6 }], p = { a = 20; b = -6 }, s = At { a = 77; b = -6 }, o = Some (-70000), b = true, d = 2.5, z = [0; 0; 9; 0], n = 31, m = 18446744073709551002, result = 2 [run 3; 0 rows discarded, seed 2586968671795169166, 3 rows made from the solver's; made smaller in 500 replays]
  call: tied [{ a = 0; b = 0 }; { a = 0; b = -6 }] { a = 20; b = -6 } (At { a = 77; b = -6 }) (Some (-70000)) true 2.5 [0; 0; 9; 0] 31 18446744073709551002
failed: the property 'long' does not hold at xs = [500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500], n = 40, result = 500 [run 1; 0 rows discarded, seed 1729832690988571803, 1 row made from the solver's; made smaller in 500 replays]
  call: long [500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500; 500] 40
4 run cases: 1 passed, 3 failed, 0 not decided
EXPECTED
