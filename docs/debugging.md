# Debugging Pia in gdb and lldb

A Pia program is proved before it is compiled, so it does not overflow, read out of bounds or break a contract. It can still compute the wrong thing within its contracts, and then you step through it the way you would a C program. `piac -g` writes DWARF debug info, and gdb and lldb use it to stop at lines of the `.pia` file, list its source, step, watch a local change, walk the stack, and print parameters and locals with their Pia types. That includes records, variants, slices, arrays, `simd` vectors, boxes and buffers of records, and the iterations of a `spread` on their worker threads. A kernel placed on the GPU keeps its Pia lines for Xcode's shader debugger. The debug info also lists the proved facts the optimiser was given.

Most of this page debugs one small program in gdb and then in lldb; [threads](#threads-a-spread), [GPU kernels](#gpu-kernels) and [coroutines](#coroutines) come after. The sessions are real output, recorded on x86_64 Linux with GNU gdb 15.1 and lldb 18.1.3; on macOS lldb shows the same values at other addresses. The program is `tests/debug/shapes.pia`, and CI runs the same commands on it in gdb on Linux and in lldb on macOS (`tests/debug/debugger_test.sh`), so these sessions stay true. For how the debug info is made, see [codegen.md](codegen.md#debug-info).

## The program

`shapes.pia` is a whole program: its `main` is Pia, so there is no C in it. `main` calls `reach` on a variant and `sum_x` on a slice of records, and `sum_x` adds up the slice's `x` fields in a loop. The program exits with 0 when the sum is what it should be:

<!-- example: shapes.pia -->
<!-- source: tests/debug/shapes.pia -->
```ocaml
let point = type { x : int{0..999}; y : int{0..999} }
let shape = type | Dot of point | Empty

let reach (s : shape) : u32 =
  match s with
  | Dot p -> p.x + p.y
  | Empty -> 0

let sum_x (ps : [point]) : int{0..999000}
  requires len ps <= 1000 =
  let t : mutable int{0..999000} = 0 in
  for i in 0 .. len ps
    invariant t <= i * 999
  do
    t <- t + ps.[i].x
  done;
  t

let main () : i32 =
  let pts : [point; 3] = [{ x = 1; y = 2 }; { x = 3; y = 4 }; { x = 5; y = 6 }] in
  let d = reach (Dot { x = 7; y = 8 }) in
  if d + sum_x pts.[0 .. 3] = 24 then 0 else 1
```

## Building with debug info

Compile with `-g`, and with `-O0` so every line and local stays as written:

```console
$ piac --emit=obj -g -O0 -o shapes.o shapes.pia
```

Then link it. A Pia `main` is the program's entry point, so the object is the whole program, and `cc` only links it with the C runtime that starts it:

```sh
cc -o shapes shapes.o
```

In Bazel, `pia_binary(name = "shapes", src = "shapes.pia")` does both.

On macOS, run `dsymutil shapes` to collect the debug info into `shapes.dSYM`, which lldb finds beside the binary. In Bazel, `bazel build -c dbg` passes `-g -O0` to `pia_library`, `pia_link` and `pia_object`, as it does `-g` for C and C++. `-g` never changes the code: at `-O3` the instructions are the same with and without it.

A generic function from an imported module is compiled into the importer, once for each set of type arguments, as `Pia.Mem.Vec.push<u32>`. Its lines are those of the module that wrote it: a breakpoint on a line of `Vec.pia` stops in every instance, and the debugger steps through the generic's own source, also where it was inlined. The interface artifact records where each exported definition was written, as an `@source` line (`docs/abi.md`), with the path piac was given when it made the interface. A relative path is found from the directory the importer was compiled in, which in Bazel is the workspace root for both.

## gdb

Start it with `gdb ./shapes`.

### Source listing

`list` shows the Pia source by line, so you can pick where to stop:

```text
(gdb) list shapes.pia:9,17
9	let sum_x (ps : [point]) : int{0..999000}
10	  requires len ps <= 1000 =
11	  let t : mutable int{0..999000} = 0 in
12	  for i in 0 .. len ps
13	    invariant t <= i * 999
14	  do
15	    t <- t + ps.[i].x
16	  done;
17	  t
```

### Breakpoints

A breakpoint goes on a function by its Pia name, or on a line of the `.pia` file. `run` starts the program and stops at the first one it reaches:

```text
(gdb) break reach
Breakpoint 1 at 0x114e: file shapes.pia, line 6.
(gdb) break shapes.pia:15
Breakpoint 2 at 0x1213: file shapes.pia, line 15.
(gdb) info breakpoints
Num     Type           Disp Enb Address            What
1       breakpoint     keep y   0x000000000000114e in reach at shapes.pia:6
2       breakpoint     keep y   0x0000000000001213 in sum_x at shapes.pia:15
(gdb) run

Breakpoint 1, reach (s=...) at shapes.pia:6
6	  | Dot p -> p.x + p.y
```

### Printing values

Values print with their Pia types. `reach`'s variant `s` shows its constructor as `tag` beside the payload. `sum_x`'s `ps` is a buffer of records, which Pia keeps as one buffer per field, so it prints as each field's data pointer and the slice's length, and `ps.x[2]` reads field `x` of element 2. `info locals` shows the loop index `i` and the mutable local `t`. `ptype` gives the types, named as in the source:

```text
(gdb) print s
$1 = {tag = Dot, Dot = {x = 7, y = 8}}
(gdb) print s.Dot.x
$2 = 7
(gdb) ptype s
type = struct shape {
    enum shape.tag tag;
    struct point Dot;
}
(gdb) continue

Breakpoint 2, sum_x (ps=...) at shapes.pia:15
15	    t <- t + ps.[i].x
(gdb) info args
ps = {x = 0x7fffffffb310, y = 0x7fffffffb316, len = 3}
(gdb) info locals
i = 0
t = 0
(gdb) print ps.x[2]
$3 = 5
(gdb) print ps.y[0] + ps.y[1]
$4 = 6
(gdb) ptype ps
type = struct [point] {
    int{0..999} *x;
    int{0..999} *y;
    usize len;
}
```

### Watchpoints

`watch t` stops whenever `t` changes and prints the old and new values. Here it is set at the top of the loop's first iteration, and breakpoint 2 is deleted, so each `continue` runs one more iteration:

```text
(gdb) watch t
Hardware watchpoint 3: t
(gdb) delete 2
(gdb) continue

Hardware watchpoint 3: t

Old value = 0
New value = 1
sum_x (ps=...) at shapes.pia:12
12	  for i in 0 .. len ps
(gdb) continue

Hardware watchpoint 3: t

Old value = 1
New value = 4
sum_x (ps=...) at shapes.pia:12
12	  for i in 0 .. len ps
```

### The stack

`backtrace` shows the Pia frames down to `main`, which is Pia too: `__pia_main` is `main`'s body, and `main` below it is the entry point that turns its result into the exit status. `up` moves to the caller, whose locals are then in scope:

```text
(gdb) backtrace
#0  sum_x (ps=...) at shapes.pia:12
#1  0x0000555555555363 in __pia_main () at shapes.pia:22
#2  0x0000555555555386 in main () at shapes.pia:19
(gdb) up
#1  0x0000555555555363 in __pia_main () at shapes.pia:22
22	  if d + sum_x pts.[0 .. 3] = 24 then 0 else 1
(gdb) info locals
d = 15
```

`step`, `next` and `finish` work as they do in C. `step` goes into a Pia function a line calls, and `finish` returns from it.

## lldb

Start it with `lldb ./shapes`. The commands are lldb's, and the values are the same. lldb names a scalar by its C type (`unsigned short` for an `int{0..999}`) where gdb uses the Pia type's name.

### Source listing

```text
(lldb) source list -f shapes.pia -l 9 -c 9
   9   	let sum_x (ps : [point]) : int{0..999000}
   10  	  requires len ps <= 1000 =
   11  	  let t : mutable int{0..999000} = 0 in
   12  	  for i in 0 .. len ps
   13  	    invariant t <= i * 999
   14  	  do
   15  	    t <- t + ps.[i].x
   16  	  done;
   17  	  t
   18
```

### Breakpoints

```text
(lldb) breakpoint set -n reach
Breakpoint 1: where = shapes`reach + 30 at shapes.pia:6:5, address = 0x000000000000114e
(lldb) breakpoint set -f shapes.pia -l 15
Breakpoint 2: where = shapes`sum_x + 147 at shapes.pia:15:14, address = 0x0000000000001213
(lldb) breakpoint list
Current breakpoints:
1: name = 'reach', locations = 1
  1.1: where = shapes`reach + 30 at shapes.pia:6:5, address = shapes[0x000000000000114e], unresolved, hit count = 0

2: file = 'shapes.pia', line = 15, exact_match = 0, locations = 1
  2.1: where = shapes`sum_x + 147 at shapes.pia:15:14, address = shapes[0x0000000000001213], unresolved, hit count = 0

(lldb) run
Process 322 launched: '/home/me/shapes/shapes' (x86_64)
Process 322 stopped
* thread #1, name = 'shapes', stop reason = breakpoint 1.1
    frame #0: 0x000055555555514e shapes`reach(s=shape @ 0x00007fffffffb2b2) at shapes.pia:6:5
   3
   4   	let reach (s : shape) : u32 =
   5   	  match s with
-> 6   	  | Dot p -> p.x + p.y
    	    ^
   7   	  | Empty -> 0
   8
   9   	let sum_x (ps : [point]) : int{0..999000}
```

### Printing values

`frame variable` prints every parameter and local, and `expression` evaluates an expression with them:

```text
(lldb) frame variable s
(shape) s = {
  tag = Dot
  Dot = (x = 7, y = 8)
}
(lldb) expression -- s.Dot.x
(unsigned short) $0 = 7
(lldb) continue
Process 322 resuming
Process 322 stopped
* thread #1, name = 'shapes', stop reason = breakpoint 2.1
    frame #0: 0x0000555555555213 shapes`sum_x(ps=[point] @ 0x00007fffffffb290) at shapes.pia:15:14
   12  	  for i in 0 .. len ps
   13  	    invariant t <= i * 999
   14  	  do
-> 15  	    t <- t + ps.[i].x
    	             ^
   16  	  done;
   17  	  t
   18
(lldb) frame variable
([point]) ps = {
  x = 0x00007fffffffb330
  y = 0x00007fffffffb336
  len = 3
}
(unsigned long) i = 0
(unsigned int) t = 0
(lldb) expression -- ps.x[2]
(unsigned short) $1 = 5
```

### Watchpoints

lldb reports the value when you set the watchpoint, then the old and new values at each change:

```text
(lldb) watchpoint set variable t
Watchpoint created: Watchpoint 1: addr = 0x7fffffffb2ac size = 4 state = enabled type = m
    declare @ '/home/me/shapes/shapes.pia:11'
    watchpoint spec = 't'
Watchpoint 1 hit:

new value: 0
(lldb) breakpoint delete 2
1 breakpoints deleted; 0 breakpoint locations disabled.
(lldb) continue

Watchpoint 1 hit:
old value: 0
new value: 1
Process 322 resuming
Process 322 stopped
* thread #1, name = 'shapes', stop reason = watchpoint 1
    frame #0: 0x0000555555555223 shapes`sum_x(ps=[point] @ 0x00007fffffffb290) at shapes.pia:12:3
   9   	let sum_x (ps : [point]) : int{0..999000}
   10  	  requires len ps <= 1000 =
   11  	  let t : mutable int{0..999000} = 0 in
-> 12  	  for i in 0 .. len ps
    	  ^
   13  	    invariant t <= i * 999
   14  	  do
   15  	    t <- t + ps.[i].x
(lldb) continue

Watchpoint 1 hit:
old value: 1
new value: 4
Process 322 resuming
Process 322 stopped
* thread #1, name = 'shapes', stop reason = watchpoint 1
    frame #0: 0x0000555555555223 shapes`sum_x(ps=[point] @ 0x00007fffffffb290) at shapes.pia:12:3
   9   	let sum_x (ps : [point]) : int{0..999000}
   10  	  requires len ps <= 1000 =
   11  	  let t : mutable int{0..999000} = 0 in
-> 12  	  for i in 0 .. len ps
    	  ^
   13  	    invariant t <= i * 999
   14  	  do
   15  	    t <- t + ps.[i].x
```

### The stack

The frames in libc below `main` are left out here:

```text
(lldb) thread backtrace
* thread #1, name = 'shapes', stop reason = watchpoint 1
  * frame #0: 0x0000555555555223 shapes`sum_x(ps=[point] @ 0x00007fffffffb290) at shapes.pia:12:3
    frame #1: 0x0000555555555363 shapes`__pia_main at shapes.pia:22:10
    frame #2: 0x0000555555555386 shapes`main at shapes.pia:19:1
(lldb) up
frame #1: 0x0000555555555363 shapes`__pia_main at shapes.pia:22:10
   19  	let main () : i32 =
   20  	  let pts : [point; 3] = [{ x = 1; y = 2 }; { x = 3; y = 4 }; { x = 5; y = 6 }] in
   21  	  let d = reach (Dot { x = 7; y = 8 }) in
-> 22  	  if d + sum_x pts.[0 .. 3] = 24 then 0 else 1
    	         ^
(lldb) frame variable
(unsigned int) d = 15
```

`thread step-in`, `thread step-over` and `thread step-out` (`s`, `n` and `finish`) step as they do in C.

## What each Pia type looks like

| Pia | In the debugger |
|---|---|
| A scalar such as `int{0..999}`, `u8`, `bool`, `f32` | its value. gdb names its type after the Pia type, `int{0..999}`. An 8-bit integer prints with a character beside it, as C's does, and `print/d` in gdb or `--format d` in lldb prints the number alone |
| A record | a struct of its fields, in order |
| A distinct type (`let metres = type int{0..10000}`) | a typedef named `metres` |
| A variant | a struct of its `tag`, which names the constructor, and each constructor's payload |
| A slice `[t]` | `{ptr, len}`, so `print s.ptr[1]` reads an element |
| An array `[t; n]` | its elements |
| A buffer of records `[point]` | each field's data pointer and the slice's `len`: `print ps.x[1]` |
| `simd f32 4` | `{lanes = {1, 2, 3, 4}}`, a vector, so `print v.lanes[2]` reads one lane |
| A generator, `gen t` | `{state, item, params, locals}`, its frame: the line it is stopped at, the value it stands at, and what it keeps ([coroutines](#coroutines)) |
| `box Shape` | the box's descriptor, which gdb names after the boxed type (`<pia$t$rect$Shape>`), and `object`, a union of the types the module boxes: `print b.object.rect` |

Spec values and contracts are erased before code is made, so they are not variables. A buffer of records whose fields are not all scalars is not described yet, nor is a slice whose data pointer gets an offset at run time in optimised code ([#658](https://github.com/pia-language/pia-lang/issues/658)).

## Optimised code

At `-O1` and above, debugging works as it does for optimised C. Lines move with the code, and a value LLVM removed shows as `<optimized out>`. Locals have no stack slot. Each value is described where it is computed, so a record's fields can live in different registers. After an assignment, a local shows its new value or `<optimized out>`, and not the value it held before. Use `-O0` to step line by line.

At `-O0` with `-g`, each local has a stack slot, so a function uses more stack than it does without `-g`. A `costs stack` bound that is tight for the plain build can be too small for this one, and `piac` then says by how much.

## Threads: a spread

A `spread` runs its iterations on every core ([ADR 0060](adr/0060-spread-v0-ownership-and-runtime.md)). MLIR's async runtime splits the range into blocks and hands them to a pool of worker threads, so the body runs in a function of its own on each worker. With `-g` that function is named after the one the spread is in, `smooth.spread` here, and it shows the spread's index and the buffers the body reads as its own variables. The functions that hand blocks to the workers are `smooth.spread.dispatch` and `smooth.spread.task`.

`tests/debug/smooth.pia` smooths a slice: each iteration averages a cell with its neighbours.

<!-- example: smooth.pia -->
<!-- source: tests/debug/smooth.pia -->
```ocaml
let smooth (xs : [u32]) (ys : out mutable [u32]) : unit
  requires len ys = len xs && len xs >= 2
= spread i in 1 .. len xs - 1 do
    let s : u64 = xs.[i - 1] in
    let t : u64 = s + xs.[i] + xs.[i + 1] in
    ys.[i] <- (if t / 3 < 4294967295 then t / 3 else 4294967295)
  done

let main () : i32 =
  let xs : [u32; 8] = [3; 6; 9; 12; 15; 18; 21; 24] in
  let ys : mutable [u32; 8] = [0; 0; 0; 0; 0; 0; 0; 0] in
  smooth xs.[0 .. 8] ys.[0 .. 8];
  if ys.[3] = 12 then 0 else 1
```

A spread calls the runtime, so the program links with it, `libmlir_async_runtime`. In Bazel, a `pia_binary` takes it as a C dependency:

```python
pia_binary(
    name = "smooth",
    src = "smooth.pia",
    cc_deps = ["@llvm-project//mlir:mlir_async_runtime"],
)
```

Outside Bazel, link the one each release ships in `lib/`, beside `piac` (`~/.local/pia/lib` after `pia-update`): `cc -o smooth smooth.o -L$PIA/lib -lmlir_async_runtime -Wl,-rpath,$PIA/lib`, where `$PIA` is the directory `piac` is in. It is `libmlir_async_runtime.so` on Linux and `libmlir_async_runtime.dylib` on macOS, with everything it needs linked in, and the rpath lets the program find it when it runs.

### In gdb

Every iteration stops at a breakpoint in the body, on whichever thread runs it (the program's own thread runs blocks too), so give the breakpoint a condition to stop the one you want. `info threads` shows the workers, each in its own iteration, and the program's own thread waiting for them:

```text
(gdb) break smooth.pia:5 if i == 4
Breakpoint 1 at 0x18a9: file smooth.pia, line 5.
(gdb) run
[Thread debugging using libthread_db enabled]
Using host libthread_db library "/lib/x86_64-linux-gnu/libthread_db.so.1".
[New Thread 0x7ffff71ff6c0 (LWP 15566)]
[New Thread 0x7ffff69fe6c0 (LWP 15567)]
[New Thread 0x7ffff61fd6c0 (LWP 15568)]
[New Thread 0x7ffff59fc6c0 (LWP 15569)]
[Switching to Thread 0x7ffff71ff6c0 (LWP 15566)]

Thread 2 "llvm-worker-0" hit Breakpoint 1, smooth.spread (xs=..., ys=...) at smooth.pia:5
5	    let t : u64 = s + xs.[i] + xs.[i + 1] in
(gdb) info threads
  Id   Target Id                                         Frame 
  1    Thread 0x7ffff79fd780 (LWP 15563) "smooth"        0x00007ffff7698e31 in __futex_abstimed_wait_common64 (private=0, cancel=true, abstime=0x0, op=393, expected=0, futex_word=0x55555556b6e8) at ./nptl/futex-internal.c:57
* 2    Thread 0x7ffff71ff6c0 (LWP 15566) "llvm-worker-0" smooth.spread (xs=..., ys=...) at smooth.pia:5
  3    Thread 0x7ffff69fe6c0 (LWP 15567) "llvm-worker-1" smooth.spread (xs=..., ys=...) at smooth.pia:5
  4    Thread 0x7ffff61fd6c0 (LWP 15568) "llvm-worker-2" smooth.spread (xs=..., ys=...) at smooth.pia:5
  5    Thread 0x7ffff59fc6c0 (LWP 15569) "llvm-worker-3" smooth.spread (xs=..., ys=...) at smooth.pia:5
```

The index and the slices are the body's own variables, read in the thread that stopped:

```text
(gdb) info args
xs = {ptr = 0x555555556050, len = 8}
ys = {ptr = 0x7fffffffb390, len = 8}
(gdb) info locals
t = 140737339449680
s = 12
i = 4
(gdb) p xs.ptr[i]
$1 = 15
(gdb) bt 3
#0  smooth.spread (xs=..., ys=...) at smooth.pia:5
#1  0x0000555555555ca7 in smooth.spread.dispatch () at smooth.pia:3
#2  0x0000555555555f6d in smooth.spread.task.resume () at smooth.pia:3
```

The worker's stack starts in the runtime, so `bt 3` shows just its top. The program's thread is where `smooth` waits for the workers to finish the spread, at its line 3, and `bt -3` shows the outermost frames:

```text
(gdb) thread 1
[Switching to thread 1 (Thread 0x7ffff79fd780 (LWP 15563))]
#0  0x00007ffff7698e31 in __futex_abstimed_wait_common64 (private=0, cancel=true, abstime=0x0, op=393, expected=0, futex_word=0x55555556b6e8) at ./nptl/futex-internal.c:57
warning: 57	./nptl/futex-internal.c: No such file or directory
(gdb) bt -3
#7  0x0000555555555606 in smooth (xs=..., ys=...) at smooth.pia:3
#8  0x000055555555574f in __pia_main () at smooth.pia:12
#9  0x000055555555576e in main () at smooth.pia:9
```

`thread <n>` switches to another worker, and `thread apply all bt 3` shows each one's iteration. `set scheduler-locking step` keeps the other threads stopped while you step one.

### In lldb

The condition goes in `-c`. lldb names each worker too:

```text
(lldb) breakpoint set -f smooth.pia -l 5 -c "i == 4"
Breakpoint 1: where = smooth`smooth.spread + 313 at smooth.pia:5:23, address = 0x00000000000018a9
(lldb) run
Process 15608 launched: '/home/me/smooth/smooth' (x86_64)
Process 15608 stopped
* thread #2, name = 'llvm-worker-0', stop reason = breakpoint 1.1
    frame #0: 0x00005555555558a9 smooth`smooth.spread(xs=[u32] @ 0x00007ffff71fe0f0, ys=[u32] @ 0x00007ffff71fe100) at smooth.pia:5:23
   2   	  requires len ys = len xs && len xs >= 2
   3   	= spread i in 1 .. len xs - 1 do
   4   	    let s : u64 = xs.[i - 1] in
-> 5   	    let t : u64 = s + xs.[i] + xs.[i + 1] in
    	                      ^
   6   	    ys.[i] <- (if t / 3 < 4294967295 then t / 3 else 4294967295)
   7   	  done
   8
(lldb) thread list
Process 15608 stopped
  thread #1: tid = 15608, 0x00007ffff7698e31 libc.so.6`__GI___futex_abstimed_wait_cancelable64 [inlined] __futex_abstimed_wait_common64(private=<unavailable>, cancel=true, abstime=0x0000000000000000, op=393, expected=0, futex_word=0x000055555556b6e8) at futex-internal.c:57:12, name = 'smooth'
* thread #2: tid = 15615, 0x00005555555558a9 smooth`smooth.spread(xs=[u32] @ 0x00007ffff71fe0f0, ys=[u32] @ 0x00007ffff71fe100) at smooth.pia:5:23, name = 'llvm-worker-0', stop reason = breakpoint 1.1
  thread #3: tid = 15616, 0x00007ffff769d211 libc.so.6`pthread_create@GLIBC_2.2.5 at pthread_create.c:780:12, name = 'llvm-worker-1'
  thread #4: tid = 15617, 0x00007ffff7c8d950 libmlir_async_runtime.so`llvm::Twine::isNull() const + 32, name = 'llvm-worker-0'
```

```text
(lldb) frame variable
([u32]) xs = {
  ptr = 0x0000555555556050
  len = 8
}
([u32]) ys = {
  ptr = 0x00007fffffffb3c0
  len = 8
}
(unsigned long) t = 140737339449680
(unsigned long) s = 12
(unsigned long) i = 4
(lldb) p xs.ptr[i]
(unsigned int) 15
(lldb) thread backtrace -c 3
* thread #2, name = 'llvm-worker-0', stop reason = breakpoint 1.1
  * frame #0: 0x00005555555558a9 smooth`smooth.spread(xs=[u32] @ 0x00007ffff71fe0f0, ys=[u32] @ 0x00007ffff71fe100) at smooth.pia:5:23
    frame #1: 0x0000555555555ca7 smooth`smooth.spread.dispatch at smooth.pia:3:3
    frame #2: 0x0000555555555f6d smooth`smooth.spread.task.resume at smooth.pia:3:3
```

`thread select 1` goes to the program's thread, waiting in `smooth` at line 3 (libc's frames cut):

```text
(lldb) thread select 1
(lldb) thread backtrace
* thread #1, name = 'smooth'
    frame #5: 0x00007ffff7c7f6b7 libmlir_async_runtime.so`void std::condition_variable::wait<mlirAsyncRuntimeAwaitAllInGroup::$_0>(std::unique_lock<std::mutex>&, mlirAsyncRuntimeAwaitAllInGroup::$_0) + 71
    frame #6: 0x00007ffff7c7f608 libmlir_async_runtime.so`mlirAsyncRuntimeAwaitAllInGroup + 88
    frame #7: 0x0000555555555606 smooth`smooth(xs=[u32] @ 0x00007fffffffb328, ys=[u32] @ 0x00007fffffffb338) at smooth.pia:3:3
    frame #8: 0x000055555555574f smooth`__pia_main at smooth.pia:12:3
    frame #9: 0x000055555555576e smooth`main at smooth.pia:9:1
```

## GPU kernels

A spread placed on the GPU with `@place(gpu)` ([ADR 0068](adr/0068-gpu-compute-through-spirv-and-metal.md)) runs as a Metal kernel. gdb and lldb debug the CPU side only: a breakpoint on the spread's line stops where the program hands the kernel to the GPU, and after it you can print what the kernel wrote. Inside the kernel, Xcode's shader debugger steps instead, and with `-g` it steps by `.pia` line.

<!-- example: glow.pia -->
```ocaml
let glow (xs : [u32]) (ys : out mutable [u32]) : i32
  requires len ys = len xs
=
  match (spread i in 0 .. len xs @place(gpu) do
    let x = xs.[i] in
    let half = x / 2 in
    ys.[i] <- half + (if x > 100 then 50 else 0)
  done) with
  | Ok -> 0
  | Err e -> 1

let main () : i32 =
  let xs : [u32; 4] = [40; 80; 120; 160] in
  let ys : mutable [u32; 4] = [0; 0; 0; 0] in
  glow xs.[0 .. 4] ys.[0 .. 4]
```

With `-g`, each statement of the kernel keeps the line of the Pia it came from, as a `#line` in its Metal source, which `--emit=msl` shows on any host:

```console
$ piac --emit=msl -g -o - glow.pia
...
#line 7 "glow.pia"
        pia_kernel_0_arg_1._m0[_32] = (pia_kernel_0_arg_0._m0[_32] / 2u) + _47;
#line 4 "glow.pia"
    }
#line 4 "glow.pia"
}
...
```

The body's three lines become one statement, since the Metal compiler is given the whole expression; lines 5 and 6 are in it. Each line of Metal a statement becomes keeps the statement's `#line`, and the kernel's signature has the spread's. When piac compiles the kernel for Metal, it passes `-gline-tables-only -frecord-sources`. The library in the binary then carries a line table by `.pia` line: for `glow.pia`, lines 4 and 7. It also carries the generated Metal source, but not the `.pia` file, so Xcode reads that from its path, which piac makes absolute.

To step through the kernel, record a GPU trace and open it in Xcode. `PIA_GPU_CAPTURE` names the file, and the program's first GPU run, a placed spread or sequence, is recorded:

```sh
PIA_GPU_CAPTURE=glow.gputrace ./glow
open glow.gputrace
```

Metal records a trace only when `MTL_CAPTURE_ENABLED=1` is set before it starts, which the program sets for you when `PIA_GPU_CAPTURE` is set. In Xcode, select the dispatch and use **Debug** on the shader to pick a thread, by its position in the grid, which is the spread's index. Stepping through the kernel this way has not been tested yet ([#658](https://github.com/pia-language/pia-lang/issues/658)). Outside Bazel, a GPU program links with the Metal shim each macOS release ships in `lib/`, `libpia_metal_shim.a`, and the spread runtime beside it: `cc -o glow glow.o -L$PIA/lib -lpia_metal_shim -lmlir_async_runtime -Wl,-rpath,$PIA/lib -framework Metal -framework Foundation`. In Bazel, a `pia_binary` takes `//src/runtime/metal` as a C dependency.

## Coroutines

What a debugger shows of a suspended coroutine depends on where it keeps its locals: a generator or a function that waits in a frame, a coroutine of `Pia.Coro` on a stack. `pia fibres` lists the coroutines on [stacks](#coroutines-on-stacks-of-their-own) and the [tasks](#tasks) of a stopped program.

### Generators

A generator ([tour](tour.md#generators)) that is stopped at a `yield` is on no stack. All of it is in its frame, a plain value in whatever holds it, and `-g` describes that value as what it means. `tests/debug/odds.pia` walks a generator of a slice's odd numbers:

<!-- example: odds.pia -->
<!-- source: tests/debug/odds.pia -->
```ocaml
let odds (xs : [u32]) (low : u32) : gen u32
  requires len xs <= 1000
= let seen : mutable u32 = 0 in
  for i in 0 .. len xs
    invariant len yielded <= i
  do
    let x = xs.[i] in
    if x % 2 = 1 && x >= low then
      (seen <- seen +| 1;
       yield x)
    else ()
  done;
  yield seen

let main () : i32 =
  let ys : [u32; 5] = [4; 7; 8; 11; 13] in
  let sum : mutable u32 = 0 in
  let g = odds ys.[0 .. 5] 5 in
  for y in g do
    sum <- sum +| y
  done;
  if sum = 34 then 0 else 1
```

Stop in the `for` loop, at the second value:

```text
(gdb) break odds.pia:20
(gdb) run

Breakpoint 1, __pia_main () at odds.pia:20
20	    sum <- sum +| y
(gdb) continue

Breakpoint 1, __pia_main () at odds.pia:20
20	    sum <- sum +| y
(gdb) print y$gen
$1 = {state = line_10, item = 11, params = {xs = {ptr = 0x555555557010, len = 5}, low = 5}, locals = {line_10 = {i = 3, seen = 2}}}
(gdb) print y$gen.locals.line_10.i
$2 = 3
```

A `for` loop walks a copy of the generator, which the debugger shows as `y$gen` after the loop's variable `y`, or as `walk$gen` when the loop has a pattern such as `(i, x)`. `g` itself still stands at the first value. A frame has these parts:

- `state` is the line of the `yield` it is stopped at, `line_10`, or `ended`. A second `yield` on one line adds its column, as in `line_21_col_14`.
- `item` is the value it yielded last.
- `params` holds what the generator was called with.
- `locals` holds what the body still needs, under the name of each state, since one part of the frame can hold different locals at different `yield`s. Read the one that `state` names. A local that the body writes before it reads it again is not kept, so it is not there.

lldb reads the same frame, with `frame variable` or in an expression:

```text
(lldb) frame variable y$gen
(odds'gen) y$gen = {
  state = line_10
  item = 11
  params = {
    xs = {
      ptr = 0x0000555555557010
      len = 5
    }
    low = 5
  }
  locals = {
    line_10 = (i = 3, seen = 2)
  }
}
```

A breakpoint on a line of the body stops in `odds.body`, the function that runs the body from one `yield` to the next. The locals the frame kept are variables there again, and the backtrace shows who asked for the next value:

```text
(gdb) break odds.pia:9
(gdb) continue

Breakpoint 2, odds.body (xs=..., low=5) at odds.pia:9
9	      (seen <- seen +| 1;
(gdb) backtrace
#0  odds.body (xs=..., low=5) at odds.pia:9
#1  0x000055555555561f in odds'next (gen'it=...) at odds.pia:1
#2  0x00005555555556cf in step (gen'it=...) at odds.pia:1
#3  0x00005555555554b3 in __pia_main () at odds.pia:19
#4  0x0000555555555576 in main () at odds.pia:15
(gdb) info locals
x = 13
i = 3
seen = 2
```

At `-O0`, a local of the body that the frame did not keep has no value until the body sets it again, as an unset variable in C.

### A chain of waits

A function that waits ([#77](https://github.com/pia-language/pia-lang/issues/77)) may stop far from where it was started: `total` waits on `double`, which waits on `pause`. While it is stopped, none of them is on a stack. The task's frame holds all of it, and `-g` describes the frame as the stack it stands for. `tests/debug/waits.pia` runs such a task to its end:

<!-- example: waits.pia -->
<!-- source: tests/debug/waits.pia -->
```ocaml
let meta Task (t : type) (r : type) : concept = sig
  let spec ok : (it : t) -> bool
  let spec ended : (it : t) -> bool
  let spec left : (it : t) -> usize
  let is_done : (it : t) -> bool
    ensures result = ended it
  let resume : (it : inout mutable t) -> unit
    requires ok it && ended it = false
    ensures ok it
    ensures left it < old (left it)
  let outcome : (it : moved t) -> r
    requires ok it && ended it
end

let pause () : unit @suspends ensures true = extern "pia_task_pause"

let double (n : int{0..1'000}) : int{0..2'000} @suspends =
  wait pause;
  2 * n

let total (count : int{0..1'000}) : u32 @suspends =
  let sum : mutable u32 = 0 in
  for i in 0 .. count
    invariant sum <= 2'000 * i
  do
    sum <- sum + wait (double i)
  done;
  sum

let run (t : type) (r : type where Task t r) (first : moved t) : r
  requires ok first
= let it : mutable t = first in
  while is_done it = false
    invariant ok it
    decreases left it
  do resume it done;
  outcome it

let main () : i32 =
  if run (total 4) = 12 then 0 else 1
```

Stop where `run` resumes the task, before its first step and at its third stop:

```text
(gdb) break waits.pia:36
(gdb) run

Breakpoint 1, run<total'frame, u32> () at waits.pia:36
36	  do resume it done;
(gdb) print it.state
$1 = not_started
(gdb) continue 3

Breakpoint 1, run<total'frame, u32> () at waits.pia:36
36	  do resume it done;
(gdb) print it
$2 = {state = line_26_double_18, value = 0, params = {count = 4}, locals = {line_26_double_18 = {total = {sum = 2, i = 2}, double = {n = 2}}}}
```

Read the state from left to right, as a stack from its entry: line 26 of `total` waits on `double`, which is stopped at line 18. A task's frame differs from a generator's in these parts:

- `state` is `not_started` until the first step, since making a task runs nothing, then the chain of waits, and `ended` once it returned.
- `value` is what it returned, once `state` is `ended`.
- `locals`, under the name of each state, has a struct for each function in the chain, the task's own first. A parameter of a function that is waited on is one of its locals here. An array the frame keeps is a pointer to its elements, as an array field of a record is: `print *it.locals.line_26_double_18.double.seen` prints them. A slice is a pointer and a length.

A breakpoint in a function that is waited on works as in any other, and the backtrace is the chain of waits, with each function's own locals, down to what resumed the task:

```text
(gdb) break waits.pia:19
(gdb) continue

Breakpoint 2, double (n=2) at waits.pia:19
19	  2 * n
(gdb) backtrace
#0  double (n=2) at waits.pia:19
#1  total.body (count=4) at waits.pia:26
#2  0x00005555555551da in total'next (task'it=...) at waits.pia:21
#3  0x000055555555526a in resume (task'it=...) at waits.pia:21
#4  0x00005555555554d3 in run<total'frame, u32> () at waits.pia:36
#5  0x000055555555516b in __pia_main () at waits.pia:40
#6  0x0000555555555186 in main () at waits.pia:39
(gdb) up
#1  total.body (count=4) at waits.pia:26
26	    sum <- sum + wait (double i)
(gdb) info locals
i = 2
sum = 2
```

lldb shows the same:

```text
(lldb) frame variable it
(total'frame) it = {
  state = line_26_double_18
  value = 0
  params = (count = 4)
  locals = {
    line_26_double_18 = {
      total = (sum = 2, i = 2)
      double = (n = 2)
    }
  }
}
(lldb) expression -- it.locals.line_26_double_18.total.sum
(unsigned int) $0 = 2
```

### Coroutines on stacks of their own

A coroutine of [`Pia.Coro`](library.md) runs on a stack of its own ([ADR 0119](adr/0119-coroutines-on-stacks-proved-big-enough.md)). While it is suspended no thread is on that stack, so `info threads` and `bt` do not show it, but all its frames are there. `tools/debug/pia_fibres.py` adds two commands to gdb and lldb that do; a release has it in `lib/`:

| Command | What it does |
|---|---|
| `pia fibres` | lists the coroutines: a number, the address of each one's block, its state, the function it runs and the line it waits at |
| `pia fibre 1` | shows the first one's stack to `bt`, `frame` and the commands that print locals |
| `pia fibre off` | goes back to the thread's own stack |

The commands only read memory, so they work on a core file too, and stepping or continuing goes back to the thread by itself.

`fibres.pia` has two coroutines over one generator, `squares`, which yields from a loop. The second is made and never resumed:

<!-- source: tests/debug/fibres.pia -->
<!-- untested: it imports Pia.Coro, so //tests/debug:fibres proves it -->
```ocaml
import Pia.Mem.Alloc.Allocators
import Pia.Coro.Coroutines { yielder, coro, cancelled, make, yield, resume, cancel }
import Pia.Coro.Step.Steps { step }

(* Yields the squares of lo to hi, one at each resume. *)
let squares (k : borrowed inout mutable yielder u64 u64) (lo : u32) (hi : u32) : result unit cancelled
  requires lo <= hi
= let i : mutable u32 = lo in
  let sum : mutable u64 = 0 in
  let over : mutable bool = false in
  while i < hi && over = false invariant lo <= i && i <= hi decreases hi - i do
    let sq : u64 = i * i in
    sum <- sum +| sq;
    (match yield k sq with | Ok _ -> () | Err _ -> over <- true);
    i <- i + 1
  done;
  if over then Err Cancelled else Ok ()

let look (x : u64) : u64 = x / 2

let next (c : inout mutable coro u64 u64 u64) : u64
= if c.live then (match resume c 0 with | Yielded y -> look y | Done d -> d) else 0

let main () : i32 =
  let lo : int{0..9} = 3 in
  let body = let [lo] (k : borrowed inout mutable yielder u64 u64) (x : moved u64) : u64 =>
    (match squares k lo 9 with | Ok () -> 1 | Err _ -> 0) in
  let later = let [lo] (k : borrowed inout mutable yielder u64 u64) (x : moved u64) : u64 =>
    (match squares k (lo + 17) 30 with | Ok () -> 1 | Err _ -> 0) in
  match make body with
  | Err _ -> 1
  | Ok a0 ->
    let a : mutable = a0 in
    let first = next a in
    let second = next a in
    let code : i32 =
      (match make later with
       | Err _ -> 1
       | Ok b0 ->
         let b : mutable = b0 in
         let t = look (first +| second) in
         cancel b;
         if t = 6 then 0 else 2) in
    cancel a;
    code
```

It uses the library, so Bazel builds it: `debug = True` on a `pia_library` compiles that module with `-g -O0` in every mode, and `bazel build -c dbg` does so for all of them.

### Coroutines in gdb

The third time `look` is called, `main` holds both coroutines, and `squares` has yielded twice in the first:

```text
(gdb) source tools/debug/pia_fibres.py
(gdb) break look
Breakpoint 1 at 0x1e148: file fibres.pia, line 19.
(gdb) run

Breakpoint 1, look (x=9) at fibres.pia:19
19	let look (x : u64) : u64 = x / 2
(gdb) continue 2

Breakpoint 1, look (x=12) at fibres.pia:19
19	let look (x : u64) : u64 = x / 2
(gdb) pia fibres
  1  0x7ff8f74d0000  suspended  in squares at fibres.pia:14
  2  0x7ff8f74d1000  suspended  not started, or built without -g
(gdb) pia fibre 1
Frame 0 is the thread's; from frame 1 on is the coroutine at 0x7ff8f74d0000.
#3  0x0000555555571f26 in squares (k=..., lo=3, hi=9) at fibres.pia:14
14	    (match yield k sq with | Ok _ -> () | Err _ -> over <- true);
(gdb) backtrace
#0  look (x=12) at fibres.pia:19
#1  0x0000555555556f9d in __pia$Pia$Coro$Switch$switch ()
#2  0x0000555555577554 in Pia.Coro.yield<usize, usize> (k=..., x=16) at lib/Pia/Coro.pia:238
#3  0x0000555555571f26 in squares (k=..., lo=3, hi=9) at fibres.pia:14
#4  0x0000555555577ae6 in apply[lambda@fibres.pia:26:14] (k=..., x=0) at fibres.pia:27
#5  0x000055555558788f in Pia.Coro.body<usize, usize, usize, lambda@fibres.pia:26:14> (q=..., k=..., g=...) at lib/Pia/Coro.pia:272
#6  0x000055555558726e in Pia.Coro.run<usize, usize, usize, lambda@fibres.pia:26:14> (q=..., k=..., g=...) at lib/Pia/Coro.pia:277
#7  0x0000555555586cf9 in Pia.Coro.entry<usize, usize, usize, lambda@fibres.pia:26:14> (q=..., g=..., at=140707277635584) at lib/Pia/Coro.pia:295
#8  0x0000555555586406 in apply[lambda@fibres.pia:2:1] (at=140707277635584) at lib/Pia/Coro.pia:410
#9  0x000055555558648d in apply[lambda@fibres.pia:2:1]$borrowed#usize -> unit () at lib/Pia/Coro.pia:412
#10 0x00005555555570ff in __pia$Pia$Coro$Switch$start ()
(gdb) info locals
sq = 16
over = false
sum = 25
i = 4
(gdb) pia fibre off
(gdb) backtrace
#0  look (x=12) at fibres.pia:19
#1  0x0000555555574765 in __pia_stateful_main () at fibres.pia:41
#2  0x000055555557731f in __pia_main () at fibres.pia:25
#3  0x000055555557733e in main () at fibres.pia:24
```

A coroutine is "not started" until its first resume. While it is chosen, frame 0 is still the thread's, and frame 1 is where the coroutine left its stack, inside `Pia.Coro`. `pia fibre` selects the first frame of your own code, here `squares`. Its `i` is 4 and its `sum` is 9 + 16.

### Coroutines in lldb

Load the commands with `command script import tools/debug/pia_fibres.py`, set the breakpoint with `breakpoint set --name look`, and `continue` twice after `run`. lldb shows the chosen coroutine as a thread, named `coroutine`, until the program goes on:

```text
(lldb) pia fibres
  1  0x7ff8f74d0000  suspended  in squares at fibres.pia:14
  2  0x7ff8f74d1000  suspended  not started, or built without -g
(lldb) pia fibre 1
The coroutine at 0x7ff8f74d0000 is a thread until the program goes on.
(lldb) thread backtrace --count 4
* thread #2, name = 'coroutine'
    frame #0: 0x0000555555556f9d fibres`__pia$Pia$Coro$Switch$switch + 61
    frame #1: 0x0000555555577554 fibres`Pia.Coro.yield<usize, usize>(k=Pia.Coro.yielder<usize, usize> @ 0x00007ff8f74d04b0, x=16) at Coro.pia:238:6
  * frame #2: 0x0000555555571f26 fibres`squares(k=Pia.Coro.yielder<usize, usize> @ 0x00007ff8f74d07a8, lo=3, hi=9) at fibres.pia:14:12
    frame #3: 0x0000555555577ae6 fibres`apply[lambda@fibres.pia:26:14](k=Pia.Coro.yielder<usize, usize> @ 0x00007ff8f74d08c8, x=0) at fibres.pia:27:12
(lldb) frame variable lo hi sq i sum
(unsigned int) lo = 3
(unsigned int) hi = 9
(unsigned long) sq = 16
(unsigned int) i = 4
(unsigned long) sum = 25
(lldb) pia fibre off
```

The other states are `running`, for one a thread is on now, whose frames are that thread's; `resuming another`, for one that resumed a second and waits for it; `ended`; and `cancelled`, for one that is being told to stop.

### Tasks

A program of [`Pia.Task`](library.md#running-a-task) may have thousands of tasks that wait, none of them on a stack. `pia fibres` finds them too: each task's cell is lent by the heap's cache for its type, and the cache's own books say which cells are. In `tasks.pia`, `doubled` waits for a task that runs `squares`, and `checked`, a task in a [scope](library.md#any-number-of-tasks), waits on `squares` itself:

<!-- source: tests/debug/tasks.pia -->
<!-- untested: it imports Pia.Task, so //tests/debug:tasks proves it -->
```ocaml
import Pia.Task.Tasks { Task, pause, run, spawn, join }
import Pia.Task.Scope.Scopes { make, start, close }

(* Adds the squares below `n`, one a turn. *)
let squares (n : int{0..100}) : u32 @suspends =
  let sum : mutable u32 = 0 in
  for i in 0 .. n
    invariant sum <= 10'000 * i
  do
    wait pause;
    sum <- sum + i * i
  done;
  sum

(* Waits for a task that adds them. *)
let doubled (n : int{0..100}) : u32 @suspends =
  match spawn (squares n) with
  | Err f -> run f
  | Ok h -> let v = wait (join h) in v +| v

(* Adds them itself. *)
let checked (n : int{0..100}) : unit @suspends =
  let _ = wait (squares n) in ()

let look (x : u32) : u32 = x / 2

let program (n : int{0..100}) : u32 @suspends =
  match make with
  | Err _ -> 0
  | Ok s0 ->
    let s : mutable = s0 in
    (match start s (checked 7) with | Ok -> () | Err f -> run f);
    let v =
      (match spawn (doubled n) with
       | Err f -> run f
       | Ok h ->
         for i in 0 .. 8 do wait pause done;
         let half = look 14 in
         let v = wait (join h) in
         v +| half) in
    wait (close s);
    v

let main () : i32 = if run (program 5) = 67 then 0 else 1
```

Stop in `look`, after the others have had a few turns:

```text
(gdb) source tools/debug/pia_fibres.py
(gdb) break look
(gdb) run

Breakpoint 1, look (x=14) at tasks.pia:25
25	let look (x : u32) : u32 = x / 2
(gdb) pia fibres
  1  0x7fe2daf10000  ready      in squares at tasks.pia:10
  2  0x7fea2224c000  waiting    in doubled at tasks.pia:19, waiting for 1
  3  0x7ff169588000  ready      in checked at tasks.pia:23, waiting on squares
(gdb) pia fibre 1
The task at 0x7fe2daf10000 has no stack: this is its squares'frame.
state = line_10
params = {n = 5 '\005'}
locals = {sum = 1, i = 2 '\002'}
(gdb) pia fibre 3
The task at 0x7ff169588000 has no stack: this is its checked'frame.
state = line_23_squares_10
params = {n = 7 '\a'}
locals = {squares = {i = 3 '\003'}}
```

A task is `ready` when it is in the queue, `waiting` when it is not, `running` while it has its turn, and `ended` until it is joined. The line is the task's own. It is followed by the number of the task it joins, or by the function it waits on. `pia fibre` prints a task's frame, whose parts are those of [a chain of waits](#a-chain-of-waits), and does not change what `bt` shows. gdb also keeps the frame as `$task`, so `print $task.locals.line_10.sum` works. A frame holds only the locals that the task needs again, so `checked`, which throws its sum away, has no `sum`.

lldb's `pia fibres` and `pia fibre 1` print the same. Both work on a core file. In a program built without `-g` the tasks are listed, but not their lines and locals. Optimised code may not keep the address of the task that runs, so when several of its type are ready, it is listed as one of those. The task given to `run` has no cell: its frame is a variable of `run`, on the thread's stack.

## The proved facts in the binary

The optimiser is given facts the prover proved, such as "this addition does not overflow" or "this load is in range" ([ADR 0098](adr/0098-optimising-from-proved-facts.md)). With `-g`, each fact is in the debug info: those it gave LLVM and those it dropped, each with the goals that prove it, and for a dropped fact why. `pia-cert facts` lists them by source place:

```text
$ pia-cert facts shapes.o
shapes.pia:4 reach function at 0x0: ends; proved; kept; goals reach/0
shapes.pia:4:12 reach param s.tag: range; proved; kept; goals none
shapes.pia:4:12 reach param s.Dot.x: range; proved; kept; goals none
shapes.pia:4:12 reach param s.Dot.y: range; proved; kept; goals none
shapes.pia:6:18 reach op at 0x32: nowrap; proved; kept; goals reach/0
shapes.pia:9 sum_x function at 0x50: ends; proved; kept; goals sum_x/0 sum_x/1 sum_x/2
shapes.pia:9 sum_x function at 0x50: load_range; proved; kept; goals sum_x/0 sum_x/1 sum_x/2
shapes.pia:9 sum_x function at 0x50: range; proved; kept; goals sum_x/0 sum_x/1 sum_x/2
shapes.pia:10:19 sum_x op: assume; proved; kept; goals main/4
shapes.pia:13:22 sum_x op: nowrap; proved; kept; goals none
shapes.pia:15:12 sum_x op at 0xed: nowrap; proved; kept; goals sum_x/2
shapes.pia:19 __pia_main function at 0x110: ends; proved; kept; goals main/0 main/1 main/2 main/3 main/4 main/5
shapes.pia:22:8 __pia_main op at 0x239: nowrap; proved; kept; goals main/5
```

On macOS, pass the binary and its `.dSYM`'s DWARF file: `pia-cert facts shapes shapes.dSYM/Contents/Resources/DWARF/shapes`. The format is in [abi.md](abi.md#facts-in-debug-info).
