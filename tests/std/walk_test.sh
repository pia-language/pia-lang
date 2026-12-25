#!/usr/bin/env bash
# Runs the harness piac --test wrote for tests/std/Inputs/walk.pia, linked
# with Inputs/walk.c (ADR 0101, section 5), and compares what piac reports:
# the stack that loses its fourth value and the socket that recycles to the
# wrong state, each shrunk to the calls that show it, and the bank that
# passes with a call no walk made. The rows it keeps are Inputs/walk.cases.pia,
# which a second harness checks: they call the walks that G.walk writes.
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
report="$("$piac" --test --no-lint --cases="$made" "${paths[@]}" "$src" 2>"$TEST_TMPDIR/notes")" &&
  exit 1
[ "$(tail -1 <<<"$report")" = "wrote 2 rows to $made/walk.cases.pia" ]
diff "$rows" "$made/walk.cases.pia"
grep -q "note: the planned rows of the walk over 'Conn' make 5 of the machine's 6 transitions, and 7 of the 7 pairs of those$" \
  "$TEST_TMPDIR/notes"
diff - <(sed -n '/ proved, /,$p' <<<"$report" | sed "s|^$src:[0-9:]* ||; /^wrote /d") <<'EXPECTED'
208 proved, 0 failed, 0 skipped
failed: the walk 'Stack_walk' does not hold at steps = [Stack_push 0; Stack_push 0; Stack_push 0; Stack_push 1; Stack_top], result = Stack_walk_broke_at 5 [run 17; 0 rows discarded, seed 120098574296745962, 8 rows made from the solver's; made smaller in 278 replays]
  call: Stack_walk [Stack_push 0; Stack_push 0; Stack_push 0; Stack_push 1; Stack_top]
passed: the walk 'Bank_walk' held in 100 runs [22 rows discarded, seed 2345096550885426964, 4 rows made from the solver's]
warning: the walk 'Bank_walk' never made the call 'Bank_last': its requires never held, or it always returned Err [walk_misses]
failed: the walk 'Conn_walk' does not hold at steps = [Conn_dial; Conn_hang; Conn_hang; Conn_recycle], result = Conn_walk_broke_at 4 [run 22; 0 rows discarded, seed 1515515668709458834, 7 rows made from the solver's; made smaller in 91 replays]
  call: Conn_walk [Conn_dial; Conn_hang; Conn_hang; Conn_recycle]
failed: planned row 1 of the walk 'Conn_walk' does not hold at steps = [Conn_dial; Conn_hang; Conn_hang; Conn_recycle; Conn_dial; Conn_send], result = Conn_walk_broke_at 4
  call: Conn_walk [Conn_dial; Conn_hang; Conn_hang; Conn_recycle; Conn_dial; Conn_send]
failed: planned row 2 of the walk 'Conn_walk' does not hold at steps = [Conn_dial; Conn_hang; Conn_hang; Conn_recycle; Conn_dial; Conn_send; Conn_hang; Conn_hang; Conn_recycle; Conn_dial; Conn_send; Conn_hang; Conn_hang; Conn_recycle; Conn_dial; Conn_send; Conn_send], result = Conn_walk_broke_at 4
  call: Conn_walk [Conn_dial; Conn_hang; Conn_hang; Conn_recycle; Conn_dial; Conn_send; Conn_hang; Conn_hang; Conn_recycle; Conn_dial; Conn_send; Conn_hang; Conn_hang; Conn_recycle; Conn_dial; Conn_send; Conn_send]
5 run cases: 1 passed, 4 failed, 0 not decided
EXPECTED

# The rows kept are checked again, each at its own line, and written once.
export HARNESS="$kept"
report="$("$piac" --test --no-lint --cases="$made" "${paths[@]}" "$src" 2>/dev/null)" &&
  exit 1
sed -n '/ proved, /,$p' <<<"$report" | grep -A1 "^$made" | sed "s|^$made/||" | diff - <(cat <<'EXPECTED'
walk.cases.pia:4:1: failed: row 1 of the walk 'Stack_walk' does not hold at steps = [Stack_push 0; Stack_push 0; Stack_push 0; Stack_push 1; Stack_top], result = Stack_walk_broke_at 5
  call: Stack_walk [Stack_push 0; Stack_push 0; Stack_push 0; Stack_push 1; Stack_top]
walk.cases.pia:5:1: failed: row 1 of the walk 'Conn_walk' does not hold at steps = [Conn_dial; Conn_hang; Conn_hang; Conn_recycle], result = Conn_walk_broke_at 4
  call: Conn_walk [Conn_dial; Conn_hang; Conn_hang; Conn_recycle]
EXPECTED
)
diff "$rows" "$made/walk.cases.pia"
