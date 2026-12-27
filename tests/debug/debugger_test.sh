#!/bin/sh
# `piac -g` in a debugger (#658, steps 1 to 3): lines.pia, built with -g
# and linked with lines_main.c, stops at a breakpoint on a line of the Pia
# file, shows the loop's locals on its second iteration, and steps into the
# Pia function that line calls, whose parameters it shows. types.pia stops
# in `g` and prints its buffers of records, then in `f` and prints its
# record, distinct, slice, variant and array parameters; simd.pia prints
# its `simd f32 4` local's lanes, and box.pia a `box Shape`'s type and
# object. gdb on Linux, lldb on macOS. CI runs it after the tests, on
# the piac they built.
# smooth.pia, the spread docs/debugging.md debugs, stops in one
# iteration on a worker thread, reads the index and the slices there, and
# finds the program's thread waiting in the function the spread is in; it
# links with the spread runtime, the second argument
# (src/runtime/async/BUILD.bazel).
# odds.pia and frame.pia stop where a generator is walked, and read what is
# in its frame and on no stack: the line it is stopped at and its locals.
# waits.pia does the same for a task and its chain of waits, and held.pia
# for arrays and slices that a frame or a loop keeps.
#
# fibres.pia suspends two coroutines, which tools/debug/pia_fibres.py lists
# and whose locals it shows (#987); in nested.pia one coroutine resumes
# another. tasks.pia has three tasks that no stack holds, which it lists with
# what each waits for, and whose locals it prints (#77). They need the library's
# objects, so Bazel compiles them: the rest of the arguments are the objects of
# //tests/debug:fibres, :nested and :tasks.
#
#   tests/debug/debugger_test.sh <piac> <libmlir_async_runtime.{so,dylib}>
#     <objects>...
set -eu
# Absolute, since the script works in a directory of its own.
piac=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
here=$(cd "$(dirname "$0")" && pwd)
runtime=$(cd "$(dirname "$2")" && pwd)
shift 2
repo=$(pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
# gdb on Ubuntu asks debuginfod for the system libraries' debug info, a
# download that once hung this script on CI past its 5 minutes; Pia's own
# debug info is all it needs. Each run is bounded too, so a hang fails
# here, with what the debugger printed, rather than at the step's limit.
DEBUGINFOD_URLS=
export DEBUGINFOD_URLS
if [ "$(uname)" != Darwin ]; then
  gdb_path=$(command -v gdb)
  gdb() {
    timeout 60 "$gdb_path" -iex 'set debuginfod enabled off' "$@"
  }
fi
cp "$here/lines.pia" "$here/lines_main.c" "$here/types.pia" "$here/types_main.c" \
  "$here/simd.pia" "$here/simd_main.c" "$here/box.pia" "$here/box_main.c" \
  "$here/shapes.pia" "$here/smooth.pia" "$here/odds.pia" "$here/frame.pia" \
  "$here/waits.pia" "$here/held.pia" \
  "$here/places.pia" "$here/assigned.pia" "$here/assigned.c" .
"$piac" --emit=obj -g -O0 --no-lint -o lines.o lines.pia
cc -g -O0 -o lines lines_main.c lines.o
"$piac" --emit=obj -g -O0 --no-lint -o types.o types.pia
cc -g -O0 -o types types_main.c types.o
# The line of the call in `total`'s loop, and of `bump`'s `let`.
call=$(grep -n 't <- bump t i' lines.pia | cut -d: -f1)
bump=$(grep -n '^let bump' lines.pia | cut -d: -f1)
# A step stops at the body's first line, after the prologue that stores
# the parameters; the function's own line is accepted too.
body=$((bump + 1))

# The second stop on the call's line is the loop's second iteration, where
# `i` is 1 and `t` is 0, and the step goes into `bump t i` with those.
if [ "$(uname)" = Darwin ]; then
  dsymutil lines
  lldb --batch -o "breakpoint set --file lines.pia --line $call" -o run \
    -o continue -o 'thread backtrace' -o 'frame variable' -o step \
    -o 'thread backtrace' -o 'frame variable' -o kill \
    ./lines > out.txt 2>&1 || true
  stop="frame #0: .*total.* at lines.pia:$call:"
  stepped="frame #0: .*bump\\(t=0, i=1\\) at lines.pia:($bump|$body):"
  locals=") i = 1\$"
else
  gdb -nx -batch -ex "break lines.pia:$call" -ex run -ex continue -ex bt \
    -ex 'info locals' -ex step -ex bt -ex 'info args' -ex kill \
    ./lines > out.txt 2>&1 || true
  stop="^#0  .*total \\(.* at lines.pia:$call\$"
  stepped="^#0  .*bump \\(t=0, i=1\\) at lines.pia:($bump|$body)\$"
  locals="^i = 1\$"
fi
cat out.txt
grep -Eq "$stop" out.txt || { echo "FAIL: no stop at lines.pia:$call"; exit 1; }
grep -Eq "$locals" out.txt || { echo "FAIL: the loop's 'i' is not 1 on its second iteration"; exit 1; }
grep -Eq "$stepped" out.txt || { echo "FAIL: step did not reach bump (t=0, i=1) at lines.pia:$bump"; exit 1; }

# `f`'s parameters, field by field, and a slice's elements through its
# pointer; then `g`'s buffers of records, a field's element by index. A
# debugger for C prints an 8-bit integer as a character too.
if [ "$(uname)" = Darwin ]; then
  dsymutil types
  lldb --batch -o "breakpoint set --name f" -o "breakpoint set --name g" \
    -o run -o 'frame variable ps' -o 'expression -- ps.x[1]' \
    -o 'expression -- (int)qs.y[1]' -o continue -o 'frame variable' \
    -o 'expression -- s.ptr[1]' -o 'expression -- a[3]' -o kill \
    ./types > types.txt 2>&1 || true
  expect='^ *len = 2$
\$0 = 3$
\$1 = -4$
\(point\) p = \(x = 5, y = .*\)$
\(metres\) m = 42$
^ *tag = Dot$
^ *Dot = \(x = 9, y = .*\)$
\$2 = 20$
\$3 = .*4.*$'
else
  gdb -nx -batch -ex 'break f' -ex 'break g' -ex run -ex 'print ps' \
    -ex 'print ps.x[1]' -ex 'print/d qs.y[1]' -ex continue -ex 'info args' \
    -ex 'print s.ptr[1]' -ex 'print/d a[3]' -ex kill \
    ./types > types.txt 2>&1 || true
  expect='= \{x = 0x[0-9a-f]+, y = 0x[0-9a-f]+.*, len = 2\}$
= 3$
= -4$
^p = \{x = 5, y = -1 .*\}$
^m = 42$
^s = \{ptr = 0x[0-9a-f]+, len = 2\}$
^o = \{tag = Dot, Dot = \{x = 9, y = 3 .*\}\}$
= 20$
= 4$'
fi
cat types.txt
while IFS= read -r line; do
  grep -Eq -- "$line" types.txt || { echo "FAIL: types.pia: no line matching '$line'"; exit 1; }
done <<EOF
$expect
EOF

# A `simd f32 4` local, through its buffer: the debugger prints its lanes,
# and one lane by index.
mkdir -p iface
"$piac" --emit=interface -o iface "$here/../../lib/Pia/Simd.pia"
"$piac" --emit=obj -O0 --no-lint --iface-path=iface -o simd_lib.o \
  "$here/../../lib/Pia/Simd.pia"
"$piac" --emit=obj -g -O0 --no-lint --iface-path=iface -o simd.o simd.pia
cc -g -O0 -o simd simd_main.c simd.o simd_lib.o
# The stop is in `pick`, and the locals are `lanes`'s, a frame up, once
# both hold their lanes.
if [ "$(uname)" = Darwin ]; then
  dsymutil simd
  lldb --batch -o "breakpoint set --name pick" -o run -o up \
    -o 'frame variable v w' -o 'expression -- w.lanes[2]' -o kill \
    ./simd > simd.txt 2>&1 || true
else
  gdb -nx -batch -ex 'break pick' -ex run -ex up -ex 'print v' \
    -ex 'print w' -ex 'print w.lanes[2]' -ex kill ./simd > simd.txt 2>&1 || true
fi
cat simd.txt
grep -Eq 'lanes = [{(]1, 2, 3, 4[})]|\[0\] = 1' simd.txt ||
  { echo "FAIL: simd.pia: v's lanes are not 1, 2, 3, 4"; exit 1; }
grep -Eq 'lanes = [{(]1, 2, 9, 4[})]|\[2\] = 9' simd.txt ||
  { echo "FAIL: simd.pia: w's lanes are not 1, 2, 9, 4"; exit 1; }
grep -Eq '= 9$' simd.txt || { echo "FAIL: simd.pia: w.lanes[2] is not 9"; exit 1; }

# A box over a concept: its descriptor's symbol says what it holds, and its
# object is read through the union of the types the module boxes. The
# second stop in `peek` is the rect's box. lldb shows an 8-bit integer as
# a character, as it does C's, so the rect is printed in decimal.
"$piac" --emit=obj -g -O0 --no-lint -o box.o box.pia
cc -g -O0 -o box box_main.c box.o
if [ "$(uname)" = Darwin ]; then
  dsymutil box
  lldb --batch -o "breakpoint set --name peek" -o run -o continue \
    -o 'frame variable b' -o 'frame variable --format d b.object.rect' -o kill \
    ./box > box.txt 2>&1 || true
else
  gdb -nx -batch -ex 'break peek' -ex run -ex continue -ex 'print b' \
    -ex 'print b.object.rect' -ex kill ./box > box.txt 2>&1 || true
fi
cat box.txt
# gdb prints the symbol a pointer points at; lldb, for a `void *`, only
# the address.
desc='descriptor = 0x[0-9a-f]+ .*pia\$t\$rect\$Shape'
[ "$(uname)" = Darwin ] && desc='descriptor = 0x[0-9a-f]+'
grep -Eq "$desc" box.txt ||
  { echo "FAIL: box.pia: b's descriptor is not rect's"; exit 1; }
grep -Eq 'w = 2.*h = 5|h = 5' box.txt ||
  { echo "FAIL: box.pia: b's rect is not 2 by 5"; exit 1; }
# places.pia gives locals values computed before (#1853): `m` is 5 until
# `m <- b` runs and 3 after it, the `if` that does not run leaves it alone,
# and `p`'s fields swap.
"$piac" --emit=obj -g -O0 --no-lint -o places.o places.pia
cc -o places places.o
at() { grep -n "$1" places.pia | tail -1 | cut -d: -f1; }
if [ "$(uname)" = Darwin ]; then
  dsymutil places
  lldb --batch -o "breakpoint set -f places.pia -l $(at 'let c =')" \
    -o "breakpoint set -f places.pia -l $(at 'let d =')" \
    -o "breakpoint set -f places.pia -l $(at 'let e =')" \
    -o run -o 'expression -- m + 100' -o continue -o 'expression -- m + 200' \
    -o continue -o 'expression -- p.x * 10 + p.y' -o kill \
    ./places > places.txt 2>&1 || true
else
  gdb -nx -batch -ex "break places.pia:$(at 'let c =')" \
    -ex "break places.pia:$(at 'let d =')" \
    -ex "break places.pia:$(at 'let e =')" -ex run -ex 'print m + 100' \
    -ex continue -ex 'print m + 200' -ex continue \
    -ex 'print p.x * 10 + p.y' -ex kill ./places > places.txt 2>&1 || true
fi
cat places.txt
for v in 103 203 73; do
  grep -Eq "= $v\$" places.txt ||
    { echo "FAIL: places.pia: no value $v, so a local shows a stale value"; exit 1; }
done

# assigned.pia is optimised (#1858): in the frame that calls `seen`, `m` is
# never the 5 it held before `m <- b`, and is 77 once it is given that.
"$piac" --emit=obj -g -O2 --no-lint -o assigned.o assigned.pia
cc -O0 -o assigned assigned.c assigned.o
if [ "$(uname)" = Darwin ]; then
  dsymutil assigned
  lldb --batch -o 'breakpoint set --name seen_c' -o run -o continue \
    -o continue -o continue -o 'up 2' -o 'frame variable m' -o continue \
    -o 'up 2' -o 'frame variable m' -o continue -o 'up 2' \
    -o 'frame variable m' -o kill ./assigned > assigned.txt 2>&1 || true
else
  gdb -nx -batch -ex 'break seen_c' -ex run -ex continue -ex continue \
    -ex continue -ex 'up 2' -ex 'print m' -ex continue -ex 'up 2' \
    -ex 'print m' -ex continue -ex 'up 2' -ex 'print m' -ex kill \
    ./assigned > assigned.txt 2>&1 || true
fi
cat assigned.txt
grep -Eq '= 5$' assigned.txt &&
  { echo "FAIL: assigned.pia: 'm' shows the 5 it held before 'm <- b'"; exit 1; }
grep -Eq '= 77$' assigned.txt ||
  { echo "FAIL: assigned.pia: 'm' is not 77 after 'm <- 77'"; exit 1; }

# shapes.pia is docs/debugging.md's program, a whole program whose `main`
# is Pia, and these are its sessions' commands: a source listing, breakpoints on a function and a line, a
# variant and a buffer of records, the loop's locals, a watchpoint's old
# and new values, and the caller's frame.
"$piac" --emit=obj -g -O0 -o shapes.o shapes.pia
cc -o shapes shapes.o
if [ "$(uname)" = Darwin ]; then
  dsymutil shapes
  lldb --batch -o 'source list -f shapes.pia -l 9 -c 9' \
    -o 'breakpoint set -n reach' -o 'breakpoint set -f shapes.pia -l 15' \
    -o run -o 'frame variable s' -o 'expression -- s.Dot.x' -o continue \
    -o 'frame variable' -o 'expression -- ps.x[2]' \
    -o 'watchpoint set variable t' -o 'breakpoint delete 2' -o continue \
    -o continue -o 'thread backtrace' -o up -o 'frame variable' \
    -o 'watchpoint delete' -o kill ./shapes > shapes.txt 2>&1 || true
  expect='^ *15 .*t <- t \+ ps\.\[i\]\.x$
stop reason = breakpoint 1\.1
^ *tag = Dot$
\$0 = 7$
^ *len = 3$
\) i = 0$
\$1 = 5$
^old value: 1$
^new value: 4$
frame #1: .*__pia_main at shapes\.pia:22
\) d = 15$'
else
  gdb -nx -batch -ex 'list shapes.pia:9,17' -ex 'break reach' \
    -ex 'break shapes.pia:15' -ex run -ex 'print s' -ex 'print s.Dot.x' \
    -ex continue -ex 'info args' -ex 'info locals' -ex 'print ps.x[2]' \
    -ex 'watch t' -ex 'delete 2' -ex continue -ex continue -ex backtrace \
    -ex up -ex 'info locals' -ex kill ./shapes > shapes.txt 2>&1 || true
  expect='^15	    t <- t \+ ps\.\[i\]\.x$
^Breakpoint 1, reach \(s=\.\.\.\) at shapes\.pia:6$
= \{tag = Dot, Dot = \{x = 7, y = 8\}\}$
^ps = \{x = 0x[0-9a-f]+, y = 0x[0-9a-f]+.*, len = 3\}$
^i = 0$
= 5$
^Old value = 1$
^New value = 4$
^#1  .* in __pia_main \(\) at shapes\.pia:22$
^d = 15$'
fi
cat shapes.txt
while IFS= read -r line; do
  grep -Eq -- "$line" shapes.txt || { echo "FAIL: shapes.pia: no line matching '$line'"; exit 1; }
done <<EOF
$expect
EOF

# smooth.pia: a conditional breakpoint in the spread's body stops the
# iteration where i is 4, on whichever thread runs it; the body is
# `smooth.spread`, and the program's thread waits in `smooth`.
"$piac" --emit=obj -g -O0 -o smooth.o smooth.pia
cc -o smooth smooth.o -L"$runtime" -lmlir_async_runtime -Wl,-rpath,"$runtime"
if [ "$(uname)" = Darwin ]; then
  dsymutil smooth
  lldb --batch -o 'breakpoint set -f smooth.pia -l 5 -c "i == 4"' -o run \
    -o 'thread list' -o 'frame variable' -o 'p xs.ptr[i]' \
    -o 'thread backtrace -c 3' -o 'thread select 1' -o 'thread backtrace' \
    -o kill ./smooth > smooth.txt 2>&1 || true
  expect='frame #0: .*smooth\.spread\(xs=.*ys=.*\) at smooth\.pia:5
^ *len = 8$
\) i = 4$
\) 15$
frame #1: .*smooth\.spread\.dispatch at smooth\.pia:3
frame #[0-9]+: .*smooth`smooth\(xs=.*\) at smooth\.pia:3
frame #[0-9]+: .*__pia_main at smooth\.pia:12'
else
  gdb -nx -batch -ex 'break smooth.pia:5 if i == 4' -ex run \
    -ex 'info threads' -ex 'info args' -ex 'info locals' -ex 'p xs.ptr[i]' \
    -ex 'bt 3' -ex 'thread 1' -ex 'bt -3' -ex kill ./smooth > smooth.txt 2>&1 || true
  expect='hit Breakpoint 1, smooth\.spread \(xs=\.\.\., ys=\.\.\.\) at smooth\.pia:5$
"llvm-worker-[0-9]+" 
^xs = \{ptr = 0x[0-9a-f]+, len = 8\}$
^i = 4$
= 15$
^#1  .* in smooth\.spread\.dispatch \(\) at smooth\.pia:3$
^#[0-9]+ +0x[0-9a-f]+ in smooth \(xs=\.\.\., ys=\.\.\.\) at smooth\.pia:3$
^#[0-9]+ +0x[0-9a-f]+ in __pia_main \(\) at smooth\.pia:12$'
fi
cat smooth.txt
while IFS= read -r line; do
  grep -Eq -- "$line" smooth.txt || { echo "FAIL: smooth.pia: no line matching '$line'"; exit 1; }
done <<EOF
$expect
EOF

# fibres.pia: at the third call of `look`, the first coroutine waits in
# `squares` after its second yield, and the second has not started. Its
# caller's frames and locals are read from its own stack. Before that, at its
# first yield, it runs, and is listed so. In lldb it is chosen again and
# again, which crashed when each time added the commands anew (#2025).
mkdir coro
i=0
for o; do
  i=$((i + 1))
  case $o in /*) ;; *) o=$repo/$o ;; esac
  case $o in
    */tests/debug/*) cp "$o" . ;;
    *) cp "$o" "coro/$i.o" ;;
  esac
done
for p in fibres nested tasks; do
  [ -f $p.o ] || { echo "FAIL: no object of //tests/debug:$p"; exit 1; }
  cc -o $p $p.o coro/*.o -lm -lpthread
  cp "$here/$p.pia" .
done
commands=$here/../../tools/debug/pia_fibres.py
look=$(grep -n '^let look' fibres.pia | cut -d: -f1)
yield=$(grep -n 'match yield k sq' fibres.pia | cut -d: -f1)
if [ "$(uname)" = Darwin ]; then
  dsymutil fibres
  lldb --batch -o "command script import $commands" \
    -o "breakpoint set -f fibres.pia -l $yield" -o run -o 'pia fibres' \
    -o 'breakpoint delete 1' -o "breakpoint set -f fibres.pia -l $look" \
    -o continue -o continue -o continue -o 'pia fibres' -o 'pia fibre 1' -o 'frame variable' \
    -o 'thread backtrace' -o 'pia fibre off' -o 'pia fibre 1' \
    -o 'pia fibre off' -o 'pia fibre 1' -o 'pia fibre off' \
    -o 'thread backtrace' -o kill ./fibres > fibres.txt 2>&1 || true
  expect="\\) lo = 3$
\\) hi = 9$
\\) i = 4$
\\) sum = 25$
^  \\* frame #[0-9]+: .*fibres\`squares\\(.*lo=3, hi=9\\) at fibres\\.pia:$yield:
^  \\* frame #0: .*fibres\`look\\(x=12\\) at fibres\\.pia:$look:"
else
  gdb -nx -batch -x "$commands" -ex "break fibres.pia:$yield" -ex run \
    -ex 'pia fibres' -ex 'delete 1' -ex "break fibres.pia:$look" \
    -ex continue -ex continue -ex continue -ex 'pia fibres' -ex 'pia fibre 1' \
    -ex 'info locals' -ex backtrace -ex 'pia fibre off' -ex backtrace \
    -ex kill ./fibres > fibres.txt 2>&1 || true
  expect="^i = 4$
^sum = 25$
^#[0-9]+ +0x[0-9a-f]+ in squares \\(k=\\.\\.\\., lo=3, hi=9\\) at .*fibres\\.pia:$yield$
^#0  look \\(x=12\\) at .*fibres\\.pia:$look$"
fi
expect="^  1  0x[0-9a-f]+  running    on a thread's stack now$
^  1  0x[0-9a-f]+  suspended  in squares at fibres\\.pia:$yield$
^  2  0x[0-9a-f]+  suspended  not started, or built without -g$
$expect"
cat fibres.txt
while IFS= read -r line; do
  grep -Eq -- "$line" fibres.txt || { echo "FAIL: fibres.pia: no line matching '$line'"; exit 1; }
done <<EOF
$expect
EOF

# nested.pia: `look` runs on the inner coroutine's stack, and the outer one
# waits in `middle`, which resumed it.
look=$(grep -n '^let look' nested.pia | cut -d: -f1)
resume=$(grep -n 'match resume b' nested.pia | cut -d: -f1)
if [ "$(uname)" = Darwin ]; then
  dsymutil nested
  lldb --batch -o "command script import $commands" \
    -o "breakpoint set -f nested.pia -l $look" -o run -o 'pia fibres' \
    -o kill ./nested > nested.txt 2>&1 || true
else
  gdb -nx -batch -x "$commands" -ex "break nested.pia:$look" -ex run \
    -ex 'pia fibres' -ex kill ./nested > nested.txt 2>&1 || true
fi
cat nested.txt
for line in "0x[0-9a-f]+  running    on a thread's stack now$" \
  "0x[0-9a-f]+  resuming another  in middle at nested\\.pia:$resume$"; do
  grep -Eq -- "$line" nested.txt || { echo "FAIL: nested.pia: no line matching '$line'"; exit 1; }
done

# tasks.pia: at the call of `look`, one task has stopped twice in `squares` and
# another waits for it. The third, in a scope, is in `squares` itself. Which of
# them comes first depends on where the system maps memory.
look=$(grep -n '^let look' tasks.pia | cut -d: -f1)
pause=$(grep -n 'wait pause;' tasks.pia | cut -d: -f1)
join=$(grep -n 'wait (join h) in v' tasks.pia | cut -d: -f1)
inner=$(grep -n 'let _ = wait (squares n)' tasks.pia | cut -d: -f1)
if [ "$(uname)" = Darwin ]; then
  dsymutil tasks
  lldb --batch -o "command script import $commands" \
    -o "breakpoint set -f tasks.pia -l $look" -o run -o 'pia fibres' \
    -o 'pia fibre 1' -o 'pia fibre 2' -o 'pia fibre 3' \
    -o kill ./tasks > tasks.txt 2>&1 || true
  expect='^locals = \(sum = 1, i = 2\)$
^locals = \(squares = \(i = 3\)\)$'
else
  gdb -nx -batch -x "$commands" -ex "break tasks.pia:$look" -ex run \
    -ex 'pia fibres' -ex 'pia fibre 1' -ex 'pia fibre 2' -ex 'pia fibre 3' \
    -ex kill ./tasks > tasks.txt 2>&1 || true
  expect='^locals = \{sum = 1, i = 2 .*\}$
^locals = \{squares = \{i = 3 .*\}\}$'
fi
expect="  ready +in squares at tasks\\.pia:$pause$
  waiting +in doubled at tasks\\.pia:$join, waiting for [1-3]$
  ready +in checked at tasks\\.pia:$inner, waiting on squares$
^state = line_$pause$
^state = line_${inner}_squares_$pause$
$expect"
cat tasks.txt
while IFS= read -r line; do
  grep -Eq -- "$line" tasks.txt || { echo "FAIL: tasks.pia: no line matching '$line'"; exit 1; }
done <<EOF
$expect
EOF

echo "PASS"

# odds.pia, the generator docs/debugging.md debugs: at the second value,
# the loop's copy of it, `y$gen`, is stopped at the `yield` on line 10 with
# its own locals, while `g` is still at the first. Then a stop in the body,
# which is `odds.body`, and the end of the walk, where it waits at line 13.
"$piac" --emit=obj -g -O0 -o odds.o odds.pia
cc -o odds odds.o
if [ "$(uname)" = Darwin ]; then
  dsymutil odds
  lldb --batch -o 'breakpoint set -f odds.pia -l 20' -o run -o continue \
    -o 'frame variable y$gen.state y$gen.locals g.state g.locals' \
    -o 'expression -- y$gen.params.xs.ptr[y$gen.locals.line_10.i]' \
    -o 'breakpoint set -f odds.pia -l 9' -o continue -o 'thread backtrace' \
    -o 'frame variable' -o 'breakpoint delete 2' -o continue -o continue \
    -o 'frame variable y$gen.state' -o kill ./odds > odds.txt 2>&1 || true
  expect='y\$gen\.state = line_10$
line_10 = \(i = 3, seen = 2\)
line_10 = \(i = 1, seen = 1\)
\) \$0 = 11$
frame #0: .*odds\.body\(xs=.*, low=5\) at odds\.pia:9
frame #[0-9]+: .*__pia_main at odds\.pia:19
\) seen = 2$
y\$gen\.state = line_13$'
else
  gdb -nx -batch -ex 'break odds.pia:20' -ex run -ex continue \
    -ex 'info locals' -ex 'print y$gen.params.xs.ptr[y$gen.locals.line_10.i]' \
    -ex 'break odds.pia:9' -ex continue -ex backtrace -ex 'info locals' \
    -ex 'delete 2' -ex continue -ex continue -ex 'print y$gen.state' -ex kill \
    ./odds > odds.txt 2>&1 || true
  expect='^y\$gen = \{state = line_10, item = 11, params = \{xs = \{ptr = 0x[0-9a-f]+, len = 5\}, low = 5\}, locals = \{line_10 = \{i = 3, seen = 2\}\}\}$
^g = \{state = line_10, item = 7, .*line_10 = \{i = 1, seen = 1\}\}\}$
^\$1 = 11$
^Breakpoint 2, odds\.body \(xs=\.\.\., low=5\) at odds\.pia:9$
^#[0-9]+  .* in __pia_main \(\) at odds\.pia:19$
^seen = 2$
^\$2 = line_13$'
fi
cat odds.txt
while IFS= read -r line; do
  grep -Eq -- "$line" odds.txt || { echo "FAIL: odds.pia: no line matching '$line'"; exit 1; }
done <<EOF
$expect
EOF

# frame.pia: records in a frame, whose fields may be anywhere in it, at the
# generator's third value; and once the walk is over, `ended`.
"$piac" --emit=obj -g -O0 --no-lint -o frame.o frame.pia
cc -o frame frame.o
walk=$(grep -n 'sum +| q\.x$' frame.pia | cut -d: -f1)
if [ "$(uname)" = Darwin ]; then
  dsymutil frame
  lldb --batch -o "breakpoint set -f frame.pia -l $walk" -o run -o continue \
    -o continue -o 'expression -- q$gen.locals.line_21.p.x' \
    -o 'expression -- q$gen.locals.line_21.was.x' \
    -o 'expression -- q$gen.locals.line_21.p' -o kill \
    ./frame > frame.txt 2>&1 || true
  expect='\) \$0 = 0$
\) \$1 = 1$
\$2 = \((y = 1, x = 0|x = 0, y = 1)\)$'
else
  gdb -nx -batch -ex "break frame.pia:$walk" -ex run -ex continue \
    -ex continue -ex 'print q$gen.locals.line_21.p.x' \
    -ex 'print q$gen.locals.line_21.was.x' \
    -ex 'print q$gen.locals.line_21.p' -ex kill ./frame > frame.txt 2>&1 || true
  expect='^\$1 = 0$
^\$2 = 1$
^\$3 = \{(y = 1, x = 0|x = 0, y = 1)\}$'
fi
cat frame.txt
while IFS= read -r line; do
  grep -Eq -- "$line" frame.txt || { echo "FAIL: frame.pia: no line matching '$line'"; exit 1; }
done <<EOF
$expect
EOF

# waits.pia, the task docs/debugging.md debugs: its third stop is in `double`,
# which line 26 of `total` waits on, and the frame has the locals of both.
# Then a stop after the wait, where `double` is a frame of the backtrace.
"$piac" --emit=obj -g -O0 -o waits.o waits.pia
cc -o waits waits.o
if [ "$(uname)" = Darwin ]; then
  dsymutil waits
  lldb --batch -o 'breakpoint set -f waits.pia -l 36' -o run -o continue \
    -o continue -o continue -o 'frame variable it' \
    -o 'expression -- it.locals.line_26_double_18.total.sum' \
    -o 'breakpoint set -f waits.pia -l 19' -o continue -o 'thread backtrace' \
    -o up -o 'frame variable' -o kill ./waits > waits.txt 2>&1 || true
  expect='^  state = line_26_double_18$
total = \(sum = 2, i = 2\)$
double = \(n = 2\)$
\) \$0 = 2$
frame #0: .*double\(n=2\) at waits\.pia:19
frame #1: .*total\.body\(count=4\) at waits\.pia:26
\) sum = 2$'
else
  gdb -nx -batch -ex 'break waits.pia:36' -ex run -ex 'print it.state' \
    -ex 'continue 3' -ex 'print it' -ex 'break waits.pia:19' -ex continue \
    -ex backtrace -ex up -ex 'info locals' -ex kill \
    ./waits > waits.txt 2>&1 || true
  expect='^\$1 = not_started$
^\$2 = \{state = line_26_double_18, value = 0, params = \{count = 4\}, locals = \{line_26_double_18 = \{total = \{sum = 2, i = 2\}, double = \{n = 2\}\}\}\}$
^#0  double \(n=2\) at waits\.pia:19$
^#1  total\.body \(count=4\) at waits\.pia:26$
^#[0-9]+  .* in __pia_main \(\) at waits\.pia:40$
^sum = 2$'
fi
cat waits.txt
while IFS= read -r line; do
  grep -Eq -- "$line" waits.txt || { echo "FAIL: waits.pia: no line matching '$line'"; exit 1; }
done <<EOF
$expect
EOF

# held.pia: an array a task keeps while it is stopped, one of a function that
# is running again, one in a record that a loop replaces at each step, and
# slices of what a task borrows, one of them in a record.
"$piac" --emit=obj -g -O0 --no-lint -o held.o held.pia
cc -o held held.o
if [ "$(uname)" = Darwin ]; then
  dsymutil held
  lldb --batch -o 'breakpoint set -f held.pia -l 39' -o run -o continue \
    -o continue -o continue \
    -o 'frame variable *it.locals.line_29_double_20.double.seen' \
    -o 'breakpoint set -f held.pia -l 22' -o continue -o 'frame variable seen' \
    -o 'breakpoint disable' -o 'breakpoint set -f held.pia -l 53' \
    -o continue -o continue -o continue -o 'frame variable *r.data' \
    -o 'breakpoint disable' -o 'breakpoint set -f held.pia -l 39' \
    -o continue -o continue -o 'frame variable it.locals' \
    -o kill ./held > held.txt 2>&1 || true
  expect='double\.seen = \(\[0\] = 1, \[1\] = 42, \[2\] = 3\)$
\) seen = \(\[0\] = 6, \[1\] = 42, \[2\] = 3\)$
\) \*r\.data = \(\[0\] = 1, \[1\] = 4, \[2\] = 3, \[3\] = 4\)$
^    mid = \(ptr = .*, len = 2\)$
^      at = \(ptr = .*, len = 3\)$'
else
  gdb -nx -batch -ex 'break held.pia:39' -ex run -ex 'continue 3' \
    -ex 'print *it.locals.line_29_double_20.double.seen' \
    -ex 'break held.pia:22' -ex continue -ex 'print seen' -ex 'delete' \
    -ex 'break held.pia:53' -ex continue -ex 'continue 2' \
    -ex 'print *r.data' -ex 'delete' -ex 'break held.pia:39' -ex continue \
    -ex continue -ex 'print it.locals.line_61.mid.ptr[0]@2' \
    -ex 'print it.locals.line_61.p.at.len' -ex kill ./held > held.txt 2>&1 || true
  expect='^\$1 = \{1, 42, 3\}$
^\$2 = \{6, 42, 3\}$
^\$3 = \{1, 4, 3, 4\}$
^\$4 = "\\001\\a"$
^\$5 = 3$'
fi
cat held.txt
while IFS= read -r line; do
  grep -Eq -- "$line" held.txt || { echo "FAIL: held.pia: no line matching '$line'"; exit 1; }
done <<EOF
$expect
EOF
