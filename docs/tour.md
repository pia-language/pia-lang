# A tour of Pia

This tour covers the language as `piac` implements it today. Every example on this page is a complete program, and the test suite proves each one with `piac --verify`. The [last section](#designed-but-not-built-yet) shows the parts of the language that are designed but not built yet, and those examples are marked as such.

Pia's syntax is close to OCaml. Comments are `(* ... *)`, which nest, and `\` comments to the end of a line. `(** ... *)` is a doc comment. The compiler keeps every comment, so metaprograms and your editor can read them ([Comments and literate programs](#comments-and-literate-programs)).

## Bindings and functions

`let` is the only way to define anything. A top-level `let` with parameters is a function. Each parameter has a type, and so does the result:

```ocaml
let width : u32 = 1024

let area (w : u32) (h : u16) : u64 = w * h

let pixels : u64 = area width 768
```

Function application is by juxtaposition, as in OCaml: `area width 768`. Functions are curried in the design, and every call passes all of its arguments for now.

Inside a function, `let ... in` binds a local value, and `;` sequences expressions:

```ocaml
let sum_of_squares (x : u16) (y : u16) : u64 =
  let xx : u32 = x * x in
  let yy : u32 = y * y in
  xx + yy
```

`let rec` marks a recursive function. The prover sees the recursion, and a `decreases` clause gives the measure that will prove it terminates:

```ocaml
let rec gcd (a : u32) (b : u32) : u32
  decreases b
= if b = 0 then a else gcd b (a mod b)
```

### The program's main

A program starts at `main`. It takes nothing, or the command line as one byte slice for each argument, and its result is the program's exit status:

```ocaml
let main (args : [[u8]]) : u8 =
  if len args < 2 then 64
  else if len args.[1] = 0 then 65
  else 0
```

The first slice is the name the program was started by, as in C, and there may be none at all, so the length is tested before `args.[1]`: the goal that the index is in bounds is what asks for it. An argument is bytes rather than text, since the operating system does not promise UTF-8. The slices are the operating system's own memory, which `main` only reads.

A second parameter is the environment, one `NAME=value` for each variable:

```ocaml
let main (args : [[u8]]) (env : [[u8]]) : u8 = if len env = 0 then 1 else 0
```

A program sees its environment only this way, so a function that depends on it says so in its parameters. [`Pia.Sys.Process`](library.md) starts another program with the arguments and the environment it is given: `start program args env` hands this one's on ([tests/std/Inputs/process_run.pia](https://github.com/pia-language/pia-lang/blob/main/tests/std/Inputs/process_run.pia)).

A program that says hello imports `print` ([text to the screen](library.md#text-to-the-screen)):

<!-- untested: needs Pia.Io.Console's interface artifact; docs/library.md proves it and tests/std/console_run_test.sh runs it -->
```ocaml
import Pia.Io.Console.Console { print }

let main () = print "Hello, world!\n"
```

The result is `unit`, which is exit status 0, or an integer that fits in `i32`. Use `u8`: a Unix parent process sees only the low eight bits, so a `u8` arrives as it was given. It may also be a `result` of one of these: `Ok` gives the exit status, and an `Err` ends the program with 1 after a line on standard error that names it, `pia: main failed: NoSpace`. So `main` can use `?`, and when its type is not written, the first `?` settles the error it returns ([tests/irgen/main_result.pia](https://github.com/pia-language/pia-lang/blob/main/tests/irgen/main_result.pia)). `main` cannot have a `requires`, because the operating system starts it and nothing would prove the condition there. A program needs no runtime for any of this; `cc` links the object as it is ([tests/codegen/main_args_run.pia](https://github.com/pia-language/pia-lang/blob/main/tests/codegen/main_args_run.pia), [tests/irgen/main_errors.pia](https://github.com/pia-language/pia-lang/blob/main/tests/irgen/main_errors.pia)).

### No shadowing

A binding may not reuse a name that is already in scope: a local, a parameter, a function, a type or a core builtin. So every name in a function means exactly one thing, for you and for the prover. Primes are ordinary identifier characters, and the compiler suggests them when you need a new name for a related value:

```ocaml
let next (x : u8) : u16
  ensures result = x + 1
= let x' : u16 = x in x' + 1
```

### Mutation

Bindings are immutable unless they say `mutable`. A mutable local is assigned with `<-`:

```ocaml
let count_up (n : u8) : u8 =
  let i : mutable u8 = 0 in
  if n > 10 then i <- 10 else i <- n;
  i
```

`let x : mutable = e` takes its type from `e`, as a plain `let` does, so a mutable local needs no type written out:

```ocaml
let count_down (n : u8) : u8 =
  let i : mutable = n in
  if i > 0 then i <- i - 1 else ();
  i
```

### Module state

A top-level `let` whose type is `mutable` is *module state*: one value that lives as long as the program, which the module's functions read and change, with an `invariant` every one of them must keep ([ADR 0120](adr/0120-one-default-heap-per-type-in-module-state.md), [ADR 0039](adr/0039-module-and-interface-syntax.md#7-module-state-is-a-symbol-and-importers-cannot-write-it)):

```ocaml
let count : mutable u32 invariant count <= 100 = 0

let bump () : unit = if count < 100 then count <- count + 1 else ()

let get () : u32 = count

let main () : i32 = (bump (); bump (); if get () = 2 then 0 else 1)
```

- **How it is proved.** It is proved as the [REPL's state](repl.md#state) is: every function that uses a state, directly or through a call, takes it as a one-element buffer, requires the invariant and ensures it, and keeps it at every loop, and ensures that a state it never writes is unchanged, also after a loop that calls a function which reads it ([tests/verify/state_loop_reader.pia](https://github.com/pia-language/pia-lang/blob/main/tests/verify/state_loop_reader.pia)). The initial value is proved to meet the invariant. A function that could break it, such as `count <- count + 1`, fails at the invariant.
- **How it runs.** Each state is one global in the object, holding its initial value when the program starts. `main` and the functions an interface lists are entered from outside, so each gets a wrapper under its own name that binds the globals and assumes the invariants, which hold between calls since only the module's own functions write its state. Importers see only the interface, and nothing of a state that it does not [list](theories.md#a-state-that-an-interface-lists) ([tests/modules/module_state_import.pia](https://github.com/pia-language/pia-lang/blob/main/tests/modules/module_state_import.pia)).
- **An invariant over several states.** An invariant may name other states of its module, as `let hi : mutable u32 invariant lo <= hi = 9` names `lo`. A function that uses `hi`, or writes `lo`, may rely on it and leaves it true, and the initial values are proved to meet it together. A state may also be a theory's value, which contracts read and compiled code does not hold: [a state that is a theory's value](theories.md#a-state-that-is-a-theorys-value).
- **Part of a state.** `table.rows.[i] <- v`, on a state that holds an array or a record of one, writes that element where it lies, and the state's other parts are known to be as they were. So does the same write to an element of a buffer, as `xs.[k].[i] <- v` or `xs.[k].at.x <- v` ([tests/verify/write_parts.pia](https://github.com/pia-language/pia-lang/blob/main/tests/verify/write_parts.pia)).
- **Code that comes back.** A function reference, or a box over a concept, may hold code that calls this module again, so each state the caller holds must meet its invariant before such a call, and only the invariant is known after it. A call of an imported function marked `@reenters` in its interface does the same ([tests/modules/state_reentered.pia](https://github.com/pia-language/pia-lang/blob/main/tests/modules/state_reentered.pia)).
- **Drops and overloads.** A `drop` may use module state, and it runs wherever a value goes out of scope, so a function that only lets one end there takes the state too: `use` below proves what its value's drop wrote. So does one that uses an operator whose function, such as `eq_t`, uses state ([tests/verify/state_operators.pia](https://github.com/pia-language/pia-lang/blob/main/tests/verify/state_operators.pia)). Each overload of a name takes only the state it uses itself ([tests/verify/state_drop.pia](https://github.com/pia-language/pia-lang/blob/main/tests/verify/state_drop.pia), [tests/verify/state_overloads.pia](https://github.com/pia-language/pia-lang/blob/main/tests/verify/state_overloads.pia)):

```ocaml
let last : mutable u8 = 0
let token = type { id : u8 }
let drop (t : moved token) : unit
  ensures last = t.id
= match t with | { id } -> last <- id

let use (i : u8) : u8
  ensures last = i
= let t : token = { id = i } in t.id
```

- **Statics.** State can belong to a type, as a C++ `static` data member belongs to its class. It is written with the type's name before its own, needs no keyword, and is declared only in the module that defines the type. Each static is a state of its own, so a function that writes `node.count` is proved to leave `leaf.count` as it was ([tests/verify/statics.pia](https://github.com/pia-language/pia-lang/blob/main/tests/verify/statics.pia)):

```ocaml
let node = type { v : u32 }
let leaf = type { w : u8 }

let node.count : mutable u32 invariant node.count <= 100 = 0
let leaf.count : mutable u32 = 0

let tick () : unit = if node.count < 100 then node.count <- node.count + 1 else ()

let main () : i32 =
  let before = leaf.count in
  tick ();
  assert leaf.count = before;
  0
```

- **Statics of generic types** are one state per instance, as a C++ `static` member of a class template is one per instantiation. `box.count u8` and `box.count u16` are apart. A function takes the instances its body and its calls reach, which piac finds through each call's type arguments, so `bump 7u8` is proved to leave `box.count u16` as it was. The initial value is proved to meet the invariant once, for every type ([tests/verify/statics_generic.pia](https://github.com/pia-language/pia-lang/blob/main/tests/verify/statics_generic.pia)):

```ocaml
let box = let (t : type) => type { v : t }

let box.count (t : type) : mutable u32 invariant box.count t <= 100 = 0

let bump (t : type) (x : t) : unit =
  if box.count t < 100 then box.count t <- box.count t + 1 else ()

let main () : i32 =
  let before = box.count u16 in
  bump 7u8;
  assert box.count u16 = before;
  0
```

- **A state for each thread.** Mark a state or a static `@per_thread`, before its invariant, and each thread has its own, as with C++'s `thread_local`. No other thread can read or write it, so a function that uses one may be `@threadsafe`, and a thread proves of its own state what it would prove of any other ([tests/verify/per_thread.pia](https://github.com/pia-language/pia-lang/blob/main/tests/verify/per_thread.pia)):

```ocaml
let tick = type { n : u64 }
let tick.seen : mutable u64 @per_thread invariant tick.seen <= 1000 = 0

let next () : bool @threadsafe
= if tick.seen < 1000 then (tick.seen <- tick.seen + 1; true) else false
```

  The initial value is a constant, since no init runs as a thread starts. A thread that starts after another has ended may take over the state that one left, which keeps a cache or a heap in use, so rely on the invariant and not on the initial value. A type with a `drop` is refused, because nothing would drop what an ended thread left. A `spread` body may not use such a state, nor may a function that uses one itself wait in the middle, because it might go on in another thread. [codegen.md](codegen.md#a-state-for-each-thread) says how the threads are numbered.

- **A state that every thread uses, one at a time.** Mark a state `@locked` and it has a lock of its own. A function that names the state takes the lock when it is called and gives it back when it returns, so its body relies on the invariant and must keep it, as for any state, and it may be `@threadsafe` ([tests/verify/locked_state.pia](https://github.com/pia-language/pia-lang/blob/main/tests/verify/locked_state.pia)):

```ocaml
let till = type { coins : u32; sales : u32 }
let till.main : mutable till @locked invariant till.main.sales <= till.main.coins
= { coins = 0; sales = 0 }

let sell (price : int{1..100}) : bool @threadsafe
= if till.main.coins > 1'000'000 then false
  else (till.main <- { coins = till.main.coins + price;
                       sales = till.main.sales + 1 };
        true)
```

  A caller knows nothing of the state, since another thread may change it as soon as the call returns, so a contract cannot name it. While the lock is held a function must not wait for a thread that may want it. piac refuses a call that would take the same lock again, two locks taken in both orders by two functions, a `spread`, a `@blocking` function and a call through a function reference or a box. The lock is for short work, because a thread that waits for it spins. For a lock around a value that you make and pass on, use [`Pia.Sync`](library.md). The initial value is a constant, and the type has no `drop` and is `Sendable`. A static of a generic type cannot be `@locked` yet.

- **A state made of atomic cells.** Every thread may use an `atomic t` at once, so a state of one, or a table of them, needs neither a lock nor `mutable`. A cell starts as `atomic_new` of a literal and a table as `zeros` ([tests/verify/cells_state.pia](https://github.com/pia-language/pia-lang/blob/main/tests/verify/cells_state.pia)):

```ocaml
let hits : atomic u64 = atomic_new 0
let flags : [atomic u32; 64] = zeros

let hit () : u64 @threadsafe = @wrap (atomic_add relaxed hits 1)
let raise (i : int{0..63}) : unit @threadsafe = atomic_store release flags.[i] 1

let list = let (t : type) => type { head : t }
let list.made (t : type) : [atomic u32; 8] = zeros

let make (t : type) (x : t) : list t @threadsafe
= let _ = @wrap (atomic_add relaxed (list.made t).[0] 1) in { head = x }
```

  Only the atomic operations read or write a cell, and a load may give any value of the cell's type, so a bound goes in that type, as in `atomic int{1..9}`, not in an invariant. A generic type has one table per instance.

- **Initial values computed when the program starts.** A state's initial value may be any expression, such as a call. A constant (a literal, a constructor such as `Empty` or `Full 3`, a record of constants) is laid out in the state's global, and nothing runs. For anything else the global starts as zero, and the module's init stores the value before anything reads the state, so the invariant is proved from the initial value's contract instead of assumed ([ADR 0033](adr/0033-module-initialisation-and-registries.md), [tests/codegen/state_init_run.pia](https://github.com/pia-language/pia-lang/blob/main/tests/codegen/state_init_run.pia)):

```ocaml
let square (x : int{0..1000}) : u32
  ensures result = x * x
= x * x

let limit : mutable u32 invariant limit <= 1'000'000 = square 1000

let main () : i32 = if limit = 1'000'000 then 0 else 1
```

- **`@init`.** A module may have one function marked `@init`, which runs once after its states have their initial values. It takes nothing and returns `unit`, or `result unit e` when it can fail. It reads and writes the module's state as any of its functions does, so it keeps every invariant, and it may call the modules it imports:

```ocaml
let no_base = type | NoBase

let first : mutable u32 = 0

let setup () : result unit no_base @init =
  if first > 1000 then Err NoBase else (first <- first + 10; Ok)

let seen () : u32 = first
```

- **The launch.** A module has an init when one of its states is computed when the program starts or it has an `@init`. Before `main` runs, the program runs every module's init, each after the inits of the modules it needs, and ties go by module name, so the order is the same on every run and machine. A module needs another when its init calls, through any chain, a function that reads that module's state. Each interface records what its functions need (`@initialised("Zulu")`) and the inits below it, so the order comes from the interfaces alone. An init that needs a module it does not import is an error that names the call chain, and so are inits that wait on each other. If an `@init` fails, the program prints `pia: the init of module Mid failed: no_base`, exits with status 70, and `main` never runs. No loader runs any of this: a Pia object has no `__mod_init_func` or `.init_array` ([init.md](init.md), [tests/modules/init_order.pia](https://github.com/pia-language/pia-lang/blob/main/tests/modules/init_order.pia), [init_unimported.pia](https://github.com/pia-language/pia-lang/blob/main/tests/modules/init_unimported.pia), [init_cycle.pia](https://github.com/pia-language/pia-lang/blob/main/tests/modules/init_cycle.pia)). A function C calls through `@abi(c)` may not need an init, since a C host does not run the launch.
- **Drops at exit.** A state whose type has a `drop` is dropped after `main` returns, the main module's first and then each module's in exact reverse init order; when an init fails, the modules already initialised are dropped in reverse before the program exits ([tests/modules/init_run_test.sh](https://github.com/pia-language/pia-lang/blob/main/tests/modules/init_run_test.sh)).
- **Records, variants, slices and linear values.** A static may hold a record, a variant or a slice, and its initial value is a constant laid out in each instance's global, so no instance runs code at launch: a literal, a record of constants, a constructor of a constant or of none such as `Empty`, or `[]`, a slice of no elements. A value computed when the program starts goes in the module's `@init`. A state of a `@linear` type is in its slot between calls: every function that takes it is given it so and gives it back so, so `swap` may move the old value out as long as it stores one back. Writing one field of a record state is a write, and a function that only reads a state is proved to leave each of its fields that has an equality as it was. A state holds only loans from the region `program`, which outlives every call, so storing a local's slice in one is an error ([tests/verify/statics_records.pia](https://github.com/pia-language/pia-lang/blob/main/tests/verify/statics_records.pia), [tests/irgen/state_loans_errors.pia](https://github.com/pia-language/pia-lang/blob/main/tests/irgen/state_loans_errors.pia)):

```ocaml
let slot = let (t : type) => type | Empty | Full of t
let cell = let (t : type) => type { n : u32; m : t } @linear
let box = let (t : type) => type { v : t }

let box.held (t : type) : mutable slot (cell t) = Empty
let box.seen (t : type) : mutable [u8] = []

let swap (t : type) (x : moved cell t) : slot (cell t) =
  let prev = box.held t in
  box.held t <- Full x;
  prev
```

- **What a state may keep.** Storing what a caller lent is an error too, since it may end when the call does. A function that keeps its argument in a state says that it borrows only from `program`, by its type, `(v : view program)`, or with `borrowed(program)`, and each call is checked: a constant, what a state holds and what lives on a [default heap](library.md#memory) last, and a local array does not. For a value that is moved in, write `(x : borrowed(program) moved t)` ([tests/verify/program_loans.pia](https://github.com/pia-language/pia-lang/blob/main/tests/verify/program_loans.pia), [tests/irgen/program_loans_errors.pia](https://github.com/pia-language/pia-lang/blob/main/tests/irgen/program_loans_errors.pia)):

```ocaml
let kept = type { xs : [u32] }
let nothing () : kept = { xs = [] }
let current : mutable kept = nothing ()

let table : [u32; 3] = [1; 2; 3]

let use_table (xs : borrowed(program) [u32]) : unit = current.xs <- xs

let setup () : unit = use_table table
```

- **What a state may give out.** A function may return a slice that a state holds only to be read, as `borrowed(program) [u8]`. Memory that a state holds to write has no other reader, since a later call may write it: a function returns a copy or an element of it instead. A slice that its caller may write, `borrowed(program) mutable [u8]`, must be the caller's alone, so the function moves it out: it stores something else in the state before it returns. The same goes for a slice it leaves in another state, or in an `inout` record. Such a slice comes from a field declared `borrowed(r) mutable`, which is only ever given memory that may be written; what a state or a parameter holds as a plain `[u8]` may only be read. Nor does such a field let a function write what it was lent only to read: a parameter `v : view r` is read-only with all that it holds, also through a copy, and one that is written is `borrowed mutable` or `inout` ([tests/verify/read_only_record.pia](https://github.com/pia-language/pia-lang/blob/main/tests/verify/read_only_record.pia)) ([tests/verify/handouts.pia](https://github.com/pia-language/pia-lang/blob/main/tests/verify/handouts.pia), [tests/irgen/handout_errors.pia](https://github.com/pia-language/pia-lang/blob/main/tests/irgen/handout_errors.pia)). A module that lends each part of a state's memory once, and answers for that itself, as a pool does, says `unsafe loan` of the slice it returns, which `--trust-report` lists ([tests/verify/handouts_unsafe.pia](https://github.com/pia-language/pia-lang/blob/main/tests/verify/handouts_unsafe.pia)):

```ocaml
let lent = let (r : region) => type { m : borrowed(r) mutable [u8] }

let box = let (t : type) => type { v : t }

let box.spare (t : type) : mutable lent program = { m = [] }

let take () : borrowed(program) mutable [u8] =
  let p : mutable = (box.spare u8).m in
  (box.spare u8).m <- [];
  p
```

- **What a call may keep.** A parameter that borrows from `program` may be kept in a state when the call returns, and lent again by a later one. So the caller does not use what it lent such a call to write (`borrowed(program) mutable [u8]`, or a record with a `mutable` field), and does not write what it lent to be read. Where the call was lent a part of a buffer, as `a.[0 .. k]`, the rest may still be used, and that a later use does not overlap the part is a goal. piac reads from the function's body whether the call keeps it, also through the functions that it calls, so a caller in the same module goes on as before where it does not ([ADR 0141](adr/0141-what-may-be-read-and-written.md)). A function that returns what it was given counts as one that may keep it. For a caller in another module, `piac --emit=interface` works it out from the source and writes it after the function's type: `@derived(stores("x"))` where a call may keep the argument for `x`, `@derived(stores())` where it keeps nothing. To promise it, write `@stores()` or `@stores("x")` there yourself, and piac refuses a body that keeps more. A caller that goes on only because of a mark that is not promised gets the lint `derived_mark`; `--trust-report` lists each such mark, and if the function later keeps the argument, the link is refused until the caller is proved again ([marks_link.pia](https://github.com/pia-language/pia-lang/blob/main/tests/modules/marks_link.pia)). A C function has no body to read, so its declaration says it by `@stores()`, and without that a call may keep what it is given ([tests/modules/stores.pia](https://github.com/pia-language/pia-lang/blob/main/tests/modules/stores.pia), [stores_errors.pia](https://github.com/pia-language/pia-lang/blob/main/tests/modules/stores_errors.pia), [tests/verify/kept.pia](https://github.com/pia-language/pia-lang/blob/main/tests/verify/kept.pia), [tests/irgen/kept_errors.pia](https://github.com/pia-language/pia-lang/blob/main/tests/irgen/kept_errors.pia)).
- **Saying who holds memory.** `writable x` says that nothing else may hold the memory of `x`, and `readable x` that nothing else may write it. Both stand in an `assert`, a `requires`, an `ensures` or a loop's `invariant`, where they are proved like any other claim ([ADR 0141](adr/0141-what-may-be-read-and-written.md), section 2). They are for a call that keeps what it is given only sometimes: `ensures result = false ==> writable x` tells the caller that it has `x` back when the result is `false`, and after `assert writable x`, which that proves, the caller may write `x` again. In a loop, `invariant mine ==> writable x` says what the rounds before left. What a function sees of `x` starts when it is given it: whoever lent it `x` may hold it too, so for a parameter `writable x` says that no call or state has kept it since. Neither can be asked in a spec function or a lemma, under a quantifier or in `old`, and a test run by `piac --test` takes them as true, since only the proof knows. The names are not reserved: a function of yours called `writable` comes first ([tests/verify/writable.pia](https://github.com/pia-language/pia-lang/blob/main/tests/verify/writable.pia), [writable_unproved.pia](https://github.com/pia-language/pia-lang/blob/main/tests/verify/writable_unproved.pia), [tests/irgen/writable_errors.pia](https://github.com/pia-language/pia-lang/blob/main/tests/irgen/writable_errors.pia)).
- **A block that only reads.** In `read x do ... done`, `x` is read, and not written or given away ([ADR 0141](adr/0141-what-may-be-read-and-written.md), section 2). piac refuses an assignment to `x`, a call that may write it, and a write through any other name for its memory, such as a slice taken before, what a call lent from it, or a state that holds it. It also refuses to move `x`, or to store its memory in a state or a buffer. Other memory may be written, and so may another part of a buffer that `x` is a slice of, where piac proves that the two do not overlap. The block only takes rights away: after it, `x` may be written as before. Its value is that of its body, and a `?` in the body needs a `handle` there. A call is taken to write each module state that it uses, so to call one in `read st do`, read the state into a local first. `read` is not reserved: it starts a block only where a statement starts and a `do` follows the name, so a function called `read` keeps working, also in `while read x do` ([tests/verify/read_block.pia](https://github.com/pia-language/pia-lang/blob/main/tests/verify/read_block.pia), [read_name.pia](https://github.com/pia-language/pia-lang/blob/main/tests/verify/read_name.pia), [tests/irgen/read_errors.pia](https://github.com/pia-language/pia-lang/blob/main/tests/irgen/read_errors.pia)).
- **Statics across modules.** An interface that lists a generic type lists its statics too, so a generic function of that module that another module instantiates reaches the instance it needs. Only the owning module's functions read or write a static; the importer names it nowhere. Each instance is one weak global named by the owning module, `__pia_static_Demo$Tally$box.n_u8_`, so every object that uses `box.n u8` shares one value ([tests/modules/statics_across.pia](https://github.com/pia-language/pia-lang/blob/main/tests/modules/statics_across.pia), [tally_run_test.sh](https://github.com/pia-language/pia-lang/blob/main/tests/modules/tally_run_test.sh)).
- **A call may change a static its caller holds.** Two modules that use `box.count u64` use one state, so a call into another module may change what the caller knows. `piac --emit=interface` works out which exported functions do, through what they call and drop, and records it after the function's type: `let touch : (n : u64) -> u64 @changes("Demo.Counter.holder.count")`. At a call of `touch`, each instance of that static the caller holds must meet its invariant, and afterwards only the invariant is known ([static_changes.pia](https://github.com/pia-language/pia-lang/blob/main/tests/modules/static_changes.pia)). A call of a function reference, or through a box over a concept, runs code the caller cannot name, so it does the same to every static the caller holds, and an exported function that makes one is marked `@reenters` ([statics_reentered.pia](https://github.com/pia-language/pia-lang/blob/main/tests/verify/statics_reentered.pia)). One that only reads such a static is marked `@reads("...")`, and one with no mark touches none. You do not write the marks, except for a state that an [interface lists](theories.md#a-state-that-an-interface-lists): there `@changes(steps)` is your promise, and a function that breaks it is an error. If piac finds, when it proves the module, that a function does more than its interface was given, it says which mark to add by hand.
- **Default heaps are statics.** Each element type's default heap is the library's static `Pia.Mem.Heap.typed.default t`, which takes nothing until it is first taken from, and each type's box cache is the static `objects.cache t`. Each thread has its own of both, so boxing a value waits for nobody, and a box that moves to another thread goes back to the thread that made it. All of them cut their blocks from one pool of pages, so memory that one type gives back is there for the next. So `Pia.Mem.Box.make v ?` and a container's `empty<t>` ([the standard library](library.md#memory)) name no allocator, and still give back every block they take ([ADR 0120](adr/0120-one-default-heap-per-type-in-module-state.md), sections 6 and 7). This is where a C or C++ program's static pools and per-class allocators go.
- **For now** a state is private, and passing one as an `inout` argument is not supported: move it out and store it back. Exported `fixed` state and instances shared between images are the next steps of ADR 0120. The REPL does not take `@init` yet, though it runs the inits of modules it [imports](repl.md#imports).

## Integers

Integers are bounded, and there are no implicit narrowing conversions. The types are `u8` `u16` `u32` `u64` `i8` `i16` `i32` `i64`, `usize` and `isize`, `bool`, and range types such as `int{0..255}`. A range type is an integer whose bounds are part of its type, and it is stored in the smallest machine integer that holds the range.

A literal takes the type its context expects, and a suffix such as `42u8` fixes it. Digits group with `'` or `_`, as in `100'000` or `0xFFFF'FFFF`. `min t` and `max t` are the bounds of an integer type, as literals, so `max u16` is `65'535` and a contract never needs to spell it out. Widening is implicit and always safe. Narrowing is a goal: it must be proved to fit.

```ocaml
let widen (x : u8) : u32 = x

let clamp_byte (x : u32) : u8 = if x < 256 then x else 255
```

The narrowing in `clamp_byte` is proved by the branch it is on.

Arithmetic happens at the type its context expects, and otherwise at the type of its operands: two `u8` values add as a `u8`, and that the sum fits is a goal. Range types do better. Where nothing says what type the result has, it is the exact range of the result, so a bound in a type never makes arithmetic fail that a wider type with a `requires` would allow:

```ocaml
let below (x : int{1..64}) : u8 = let d = x - 1 in d                   (* d : int{0..63} *)
let average (x : int{0..200}) (y : int{0..200}) : u8 = (x + y) / 2     (* x + y : int{0..400} *)
```

One side of a machine type's range may be left open: `u32{1..}` is a `u32` that is not zero, and `i32{..-1}` a negative `i32`. It is the same type as the range written out, `int{1..4294967295}`, and is stored as the machine type.

```ocaml
let share (n : u32) (parts : u32{1..}) : u32 = n / parts
let before (i : usize{1..}) : usize = i - 1
```

The result stays unsigned while its operands are, so the difference of two counts still has to be proved not to go below zero. Write a signed type, `let d : i8 = x - y in`, where it may. Nothing is wider than 64 bits: past that, the goal is back.

Ranges carry facts the prover uses for free. Here the index can never be out of bounds, and the divisor can never be zero, because the parameter types say so. A bound on one value belongs in its type rather than in a `requires` clause, so that it travels with the value ([Idiomatic Pia](idioms.md)):

```ocaml
let lookup (lut : [u8; 256]) (i : int{0..255}) : u8 = lut.[i]

let per_tile (n : u32) (tile : int{1..64}) : u32 = n / tile
```

### Overflow is explicit

By default an arithmetic result must be proved to fit its type: this is `@overflow(proof)`. The other modes give overflow a defined meaning, and then there is nothing to prove:

| Mode | On overflow |
| --- | --- |
| `@overflow(proof)` (default) | cannot happen: the compiler proves it |
| `@overflow(wrap)` | wraps around, modulo the size of the type |
| `@overflow(saturate)` | clamps to the type's minimum or maximum |
| `@overflow(trap)` | stops the program |

The mode goes after the result type and applies to the function's arithmetic. The operators `+|` and `-|` saturate whatever the mode is.

```ocaml
let add_px (a : u8) (b : u8) : u8 @overflow(saturate)
  ensures result >= a && result >= b
= a + b

let tick (x : u8) : u8 @overflow(wrap)
  ensures x = 255 ==> result = 0
= x + 1

let brighten (p : u8) : u8 = p +| 40
```

Wrapping and saturating arithmetic are modelled exactly, so the postconditions above are proved too. In loops, saturating arithmetic vectorises into NEON's saturating instructions, such as `uqadd`.

## Floats

`f32` and `f64` are IEEE 754 floats, and strict: each operation is rounded once, to nearest, `a * b + c` is two roundings rather than a fused multiply-add, and subnormals are kept, so a result is the same bit for bit as C's built with `-ffp-contract=off`. A float literal has a decimal point or an exponent, and takes the float type its context expects, or a suffix such as `0.5f32`. An integer literal is never a float: write `2.0`, not `2`.

Floats never mix with integers implicitly. A type applied to a value converts it: `f32 n` rounds an integer to the nearest float, `f64 x` widens an `f32`, and `i32 x` truncates a float toward zero. Truncating is a goal, since C leaves it undefined for a NaN or a value out of range, so the range is stated where the float comes from. `to_bits x` and `from_bits u` are the IEEE encoding as a `u32` or `u64`.

```ocaml
let mean (xs : [f32]) : f32
  requires len xs > 0
=
  let s : mutable f32 = 0.0 in
  for i in 0..len xs do s <- s + xs.[i] done;
  s / f32 (len xs)

let to_byte (x : f64) : u8
  requires -1.0 < x && x < 256.0
= u8 x

let abs32 (x : f32) : f32 = from_bits (to_bits x & 2147483647)
```

The prover sees a float as its bits. Comparisons are exactly IEEE's, so it knows a NaN is unordered and `-0.0 = 0.0`, which is what proves `u8 x` fits in `to_byte`. The one exception is in a generic: `ensures result = a` on a `t` says the two are one value, so at `f32` it says they have the same bits, a NaN included.

A contract states what a float computes against real arithmetic ([ADR 0038](adr/0038-float-kernels-against-real-theories.md)). `to_real x` is the exact value of a float as a spec-only `real`, `finite x` says it is neither infinite nor NaN, and `eps f32` is the unit roundoff, 2⁻²⁴ (2⁻⁵³ for `f64`). The prover knows that each operation is rounded once: a finite result lies within `eps` of the exact one, relative to its size, plus `tiny f32` (2⁻¹⁵⁰) for results in the subnormal range, and a result is finite when the exact value is below the largest float. So rounding error and finiteness are proved like any other bound:

```ocaml
let spec mag (x : real) : real = if x >= 0.0 then x else 0.0 - x

let fma_free (a : f32) (b : f32) (c : f32) : f32
  requires finite a && finite b && finite c
  requires mag (to_real a) <= 1000.0 && mag (to_real b) <= 1000.0 && mag (to_real c) <= 1000.0
  ensures finite result
  ensures mag (to_real result - (to_real a * to_real b + to_real c)) <= 3000000.0 * eps f32
= a * b + c
```

A loop states its bound in its invariant. `finite` also compiles, to a test of the exponent bits. Long sums and dot products are in `Pia.Float.Error`.

A tolerance has its own form: `a ~= e within b`, or `a ≈ e within b`, says the float `a` is finite and within `b` of the real `e`. It is a comparison, so it joins other conditions with `&&`:

```ocaml
let add2 (a : f32) (b : f32) : f32
  requires a ~= 0.0 within 1000.0 && b ~= 0.0 within 1000.0
  ensures result ~= to_real a + to_real b within eps f32 * 2000.0 + tiny f32
= a + b
```

Without `within`, piac derives the bound from the body. It follows the body forward, one rounding per operation, from the bounds the preconditions give the parameters, and fills in the clause, which is then proved like any other. An interface publishes the derived bound, so a caller proves from it:

```ocaml
let mix (a : f32) (b : f32) : f32
  requires a ~= 0.0 within 1.0 && b ~= 0.0 within 1.0
  ensures result ~= to_real a * to_real b + to_real a
= a * b + a
```

The body may use `+`, `-`, `*`, negation, literals, parameters and `let ... in` so far, and each parameter it uses needs a bound, `x ~= c within r`, in a precondition.

### Licensed reassociation and FMA

Strict IEEE keeps a float reduction in order, one addition after another, so it cannot use SIMD lanes, and never fuses `a * b + c` into one instruction. A function that wants either says so with `@fp` ([ADR 0012](adr/0012-floating-point-reassociation.md)): `@fp(reassoc)` lets codegen reorder its sums and products, which lets LLVM vectorise a reduction into several partial sums, and `@fp(contract)` lets it fuse a multiply and an add into one FMA, which rounds once. `@fp(reassoc, contract)` gives both. Nothing else of C's `-ffast-math` comes with it: NaNs, infinities, signed zeros and subnormals keep their IEEE meaning. A licence covers the operations written in its function and stops at its calls: a call's result is rounded as the callee's contract says, even when the callee is inlined into a licensed caller.

Where auto-vectorisation is not enough, `Pia.Simd` fixes the shape: `simd t k` is `k` lanes of `t`, a record of an array whose `@lower` makes it a machine vector ([ADR 0087](adr/0087-simd-vectors-as-a-library-type.md)). Which widths exist depends on the target. `supports t k` asks the target's model, so `simd f32 8` is a type on x86-64-v3 and a type error on arm64, and `natural f32` is the lanes of one native vector. Each op has a contract over the lanes, a Pia body that is its specification, and a trusted lowering to MLIR `vector`, so a lane of `plus` rounds as the scalar `+` does and the prover sees it as one. Lanes are compared with `identical`, which is bit equality on floats:

<!-- untested: needs Pia.Simd's interface artifact; tests/std/Inputs/simd_ops.pia proves these ops -->
```ocaml
import Pia.Simd.Vectors as V

let axpy4 (a : f32) (xs : [f32]) (ys : inout mutable [f32]) : unit
  requires len xs >= 4 && len ys >= 4
= let x : V.simd f32 4 = V.load xs 0 in
  let y : V.simd f32 4 = V.load ys 0 in
  let s : V.simd f32 4 = V.splat a in
  V.store ys 0 (V.fma s x y)
```

A function's vector width comes from a type annotation, `let x : V.simd f32 4 = ...`, since a lane count is not yet written as an argument. A loop keeps a running vector in a small array, as `tests/std/Inputs/simd_kernels.pia`'s dot product does: each step loads the `[f32; 4]` of partial sums, `fma`s it and stores it back, and LLVM keeps it in one register, because the verifier cannot yet carry a `simd` value round a loop. Each float op also bounds its lanes' error against real arithmetic, so a kernel's accuracy proof builds on them: a lane of `V.plus a b` is `V.rounded (to_real r) (to_real x + to_real y) (eps t) (tiny t)`, within `eps t * |e| + tiny t` of the exact sum, when it and its operands are finite, and a lane of `V.fma` is `V.fused`, the bound that one rounding and two both meet. These bounds are the same on every target. Integer lanes have the lane ops and arithmetic that wraps to the lane's width, as a machine vector's does: `V.wrap_plus`, `V.wrap_minus` and `V.wrap_times`, whose contracts name each lane as `V.wrapping_add`, `V.wrapping_sub` or `V.wrapping_mul` of the operands' lanes. Checked integer lane arithmetic, with an overflow goal a lane, comes later.

The same holds for many vectors at once. [tests/codegen/tiled_matmul_simd.pia](../tests/codegen/tiled_matmul_simd.pia) is a tiled matrix multiply written by a metaprogram, whose 16 accumulators are one `[f32; 64]` that each step loads from and stores to at a constant offset: a 4 by 16 tile whose inner loop on arm64 is 16 `fmla.4s`, equal bit for bit to the chain of `fmaf` calls it spells out, and proved to leave every cell finite and within a rounding bound of the exact sum. Its twin makes the `i32` tile from `wrap_plus` and `wrap_times`, 16 `mla.4s` a step, and that tile is proved equal to the naive triple loop: every cell of `c` is the wrapping sum of its row of `a` times its column of `b` ([design](design.md#tiled-matrix-multiply-as-a-metaprogram) has how the proof is kept cheap). It puts each `load`, `fma` and `store` in a small function of its own, which keeps `store`'s quantified postconditions out of each other's proofs.

```ocaml
let dot (xs : [f32]) (ys : [f32]) : f32 @fp(reassoc, contract)
  requires len xs = len ys
=
  let s : mutable f32 = 0.0 in
  for i in 0..len xs do s <- s + xs.[i] * ys.[i] done;
  s
```

On an M1 this loop runs as four-lane `fmla` instructions, and on x86-64-v3 as eight-lane `vfmadd` ones; without the licence it is summed in order, one lane at a time. The licence covers the function's own code. Its contracts stay strict, since they are the specification, and a function it calls is strict unless it has a licence of its own. A licensed sum need not give the bits of the strict sum a contract names, so bit-exact claims about it fail; with `to_real`, the prover gives order-free rounding-error and finiteness bounds ([ADR 0038](adr/0038-float-kernels-against-real-theories.md), step 4) that hold for every reassociation and FMA contraction, so tolerance contracts such as `Pia.Float.Error.dot`'s prove on vectorised kernels while unsound cancellation or order-dependent claims still fail. Index, length and integer goals in the function are proved as anywhere else.

The licence can belong to a type instead of a function. `@fp` on a distinct type over a float (see [Records](#records)) makes its `+ - * /` float operations that carry the licence wherever they are written, and the prover gives them the same order-free bounds, so a kernel over such values vectorises without an `@fp` of its own. A generic one serves both widths:

```ocaml
let fast = let (t : type) => type t @fp(reassoc, contract)

let dot_fast (xs : [fast f32]) (ys : [fast f32]) : fast f32
  requires len xs = len ys
=
  let s : mutable fast f32 = fast 0.0f32 in
  for i in 0..len xs do s <- s + xs.[i] * ys.[i] done;
  s
```

`fast x` makes one from a float and `f32 v` takes the float back out, as for any distinct type; `finite v` and `to_real v` read it directly. A literal beside a fast value is of its float type, as in `v * 0.5`, negation is exact and comparisons are IEEE's. `@fp` on a type of anything but one float is an error, and so is `fast u8`.

## Arrays and slices

`[T; n]` is an array of a fixed length `n`, and `[T]` is a slice whose length is known at run time as `len xs`. Both are indexed with `xs.[i]`, and every index is a goal: `0 <= i < len xs`.

```ocaml
let first (xs : [i32; 4]) : i32 = xs.[0]

let last (xs : [u8]) : u8
  requires len xs > 0
= xs.[len xs - 1]
```

`xs.[a .. b]` is a slice of elements `a` up to but not including `b`. It is a view, not a copy: it shares the buffer's storage, so a function that writes a slice writes that part of the buffer, and the verifier knows the rest is unchanged. Its bounds are a goal, `0 <= a <= b <= len xs`. Either end may be left off: `xs.[a ..]` runs to `len xs`, `xs.[.. b]` starts at 0, and `xs.[..]` is all of it ([tests/verify/open_ranges.pia](../tests/verify/open_ranges.pia)). An array also passes where a slice is expected, as a slice of all of it. A slice may hold fixed arrays, `[[u32; 4]]`, laid out as C lays out `uint32_t rows[n][4]`: `s.[i]` copies row `i`, and `s.[i] <- r` replaces it ([tests/verify/array_buffers.pia](../tests/verify/array_buffers.pia)).

```ocaml
let fill (dst : out mutable [u8]) (v : u8) : unit =
  for i in 0..len dst do dst.[i] <- v done

let clear_tail (xs : out mutable [u8]) (n : usize) : unit
  requires n <= len xs
= fill (xs.[n .. len xs]) 0
```

An array literal `[a; b; c]` gives an array its values. At the top level it is a constant table in read-only data, and the verifier knows every value in it:

```ocaml
let squares : [u16; 4] = [0; 1; 4; 9]

let square (i : int{0..3}) : u16
  ensures result = i * i
= squares.[i]
```

A local that holds a slice is written, by index or by passing it to an `out` or `inout` parameter, only when it is `mutable` and what it views may be written: a writable parameter, a `mutable` local or record, or a slice of one. A read-only parameter, a local that is not `mutable` and a `cast` view are refused at the call as at `xs.[i] <- v` ([tests/irgen/inout_buffer_errors.pia](../tests/irgen/inout_buffer_errors.pia)): A record is no way round this: one built from a slice of a read-only parameter may not be passed where the callee can write the record's slices (`inout`, or `moved mutable`), and a `mutable` record of the function's own that holds one cannot write it either, nor can one that holds a constant table ([tests/irgen/record_read_only_errors.pia](../tests/irgen/record_read_only_errors.pia)). Take the parameter `borrowed mutable`, or declare the field `borrowed`, which is never written.

A `borrowed mutable` parameter may be written without being `inout`, by lending it on or through a record that holds it. So after `set xs`, the caller knows of the elements only what `set`'s `ensures` says, unless `set` is in the same module and its code writes nothing. A function that takes `xs : borrowed mutable [t]` and leaves the elements as they were says `ensures xs = old xs`. An `ensures` that names a `moved` parameter reads what it held at the call: in `ensures result = get b`, `b` is the box as it was given, though the function has dropped it ([tests/verify/mutable_writes.pia](../tests/verify/mutable_writes.pia)).

```ocaml
let zero (dst : out mutable [u8]) : unit =
  for i in 0..len dst do dst.[i] <- 0 done

let clear_head (xs : out mutable [u8]) (n : usize) : unit
  requires n <= len xs
= let head : mutable = xs.[0 .. n] in
  zero head
```

Constant data cannot be passed to an `out` or `inout` parameter. For now the elements must be integer literals.

### String literals

A string literal is an array of bytes. On its own it is a slice, `[u8]`, of read-only data that lasts as long as the program. Where an array is expected it is one, and its length must be the array's. The verifier knows the length and every byte, so an index past the end of a literal does not prove:

<!-- example: greeting.pia -->
```ocaml
let greeting = "Hello, world!\n"

let size () : usize
  ensures result = 14
= len greeting

let magic : [u8; 4] = "\x7FELF"

let is_elf (file : [u8]) : bool
  requires len file >= 4
  ensures result ==> file.[1] = 69
=
  file.[0] = magic.[0] && file.[1] = magic.[1]
    && file.[2] = magic.[2] && file.[3] = magic.[3]
```

The characters are stored as UTF-8, so `len "é"` is 2, and no zero byte is added at the end: write `"name\0"` for a C function that wants one. The escapes are `\n`, `\t`, `\r`, `\0`, `\"`, `\\` and `\x41`, a byte in two hex digits. Any other is an error ([tests/irgen/string_literal_errors.pia](../tests/irgen/string_literal_errors.pia)). A `mutable [u8; n]` that starts as a literal is a copy, so writing it leaves the literal as it was ([tests/verify/string_literals.pia](../tests/verify/string_literals.pia)).

A `match` on bytes takes string literals as patterns. It means the comparisons it stands for, the length and then each byte, so an arm knows both of what it matched, and `s.[2]` needs no check there. The last arm takes the rest ([tests/verify/string_patterns.pia](../tests/verify/string_patterns.pia)):

```ocaml
let command (s : [u8]) : u8 =
  match s with
  | "build" -> 1
  | "run" -> s.[2] - 108
  | _ -> 64
```

Two slices are not compared with `=`: use `equal` from [`Pia.Core.Algo.Search`](../lib/Pia/Core/Algo/Search.pia).

#### Raw string literals

Text full of quotes and backslashes, such as a regular expression, is easier to read as a raw string literal. As in C++, it starts with `R"(` and ends with `)"`, and every character between them is itself: a backslash is only a backslash, and line ends and blanks stay. When the text holds `)"`, put a word of your choice on both ends:

<!-- example: raw.pia -->
```ocaml
let number = R"(\d+\.\d+)"

let same () : bool
  ensures result
= number = "\\d+\\.\\d+"

let call = R"re("\((\w+)\)")re"

let page = R"html(<p>
  Level: "fine"
</p>
)html"
```

The word has at most 16 characters, none of them a blank, a quote, a parenthesis or a backslash. A line end in the text is one `\n`, also in a file that ends its lines with `\r\n`. A raw literal is a string literal in every other way ([tests/verify/raw_strings.pia](../tests/verify/raw_strings.pia)).

#### Literals as a type

The type of a string literal is `literal`: text that the compiler knows in full. It is a `[u8]` wherever one is expected, but a `[u8]` is never a `literal`. So a function can say that it takes only text written in the program:

<!-- example: complain.pia -->
```ocaml
(* A program's own would call `print_error`. *)
let write (text : [u8]) : usize
  ensures result = len text
= len text

let complain (what : literal) : usize
  ensures result = len what + 8
= write ("error: " ++ what ++ "\n")

let no_tank () : usize
  ensures result = 20
= complain "no such tank"

let title (name : literal) : literal = "# " ++ name

let name_of (title : literal) : [u8] = title.[2 ..]
```

`++` joins two literals while compiling, so `no_tank` passes one constant, `"error: no such tank\n"`. What is made of literals alone may be returned as a `literal`, as in `title`. Such a function has no contract. A cut `s.[lo .. hi]` whose bounds are known while compiling is a literal too, and `=` compares the bytes of two literals. Anything that depends on the running program is a `[u8]`: a cut at an index known only then, a choice with `if`, or a `let` that says `[u8]`. Passing one where a `literal` belongs is an error ([tests/irgen/literal_type_errors.pia](../tests/irgen/literal_type_errors.pia)).

A function that takes a `literal` is made and proved for each one that it is given, as a generic is for each type ([tests/verify/literal_type.pia](../tests/verify/literal_type.pia)), also when another module exports it ([tests/modules/literals.pia](../tests/modules/literals.pia)). The program holds only the text that it reads when it runs, with no symbol. So do not look for a literal in a binary by name, and do not hide a secret in one.

In a specification, `[e for i < n]` builds an array from its elements: element `i` is `e`, for each `i` below `n`, which must be the array's length, as its type from the context says ([ADR 0088](adr/0088-theories-cross-module-boundaries.md), section 5). A spec function can return one, and the prover sees each element:

```ocaml
let spec incremented (a : [u8; 4]) : [u16; 4] = [a.[i] + 1 for i < 4]

let lemma every_incremented (a : [u8; 4]) (j : usize) : unit
  requires j < 4
  ensures (incremented a).[j] = a.[j] + 1
= ()
```

This is how a theory's model gives a sort of fixed arrays an operation that builds a new one ([theories.md](theories.md#theories-across-modules)). The same form in code is designed but not built yet; there it is an error.

Arrays are values, so a function can return one. The caller makes room for it, and the result is a copy, never storage the callee owned:

<!-- example: reversed.pia -->
```ocaml
let reversed (xs : [u8; 4]) : [u8; 4]
  ensures forall (i in 0 .. 4). result.[i] = xs.[3 - i]
= let r : mutable [u8; 4] = [0; 0; 0; 0] in
  for i in 0 .. 4
    invariant forall (j in 0 .. i). r.[j] = xs.[3 - j]
  do r.[i] <- xs.[3 - i] done;
  r

let first_of_reversed (xs : [u8; 4]) : u8
  ensures result = xs.[3]
= let r = reversed xs in r.[0]
```

The caller sees only `reversed`'s contract, and that is enough for `first_of_reversed`.

`abort ()` stops the program. Its precondition is `false`, so every `abort` is a goal that it is never reached: it marks a case the contracts rule out. It has whatever type is wanted where it stands: an integer, a bool, or a record or variant ([tests/verify/abort_record.pia](https://github.com/pia-language/pia-lang/blob/main/tests/verify/abort_record.pia)).

### Parameter modifiers

Parameters say how a function uses what it is given, on three axes, so a function's signature tells callers and the prover everything about its effects:

| Axis | Options | Default |
| --- | --- | --- |
| Ownership | `borrowed`, `moved` | `borrowed` |
| Access | `in`, `out`, `inout` | `in` |
| Modifiability | `fixed`, `mutable` | `fixed` |

The default is a read-only borrow. Writing to a buffer requires `out` or `inout`, and `mutable`:

```ocaml
let swap (xs : borrowed inout mutable [u8; 2]) : unit
  ensures xs.[0] = old (xs.[1]) && xs.[1] = old (xs.[0])
= let t = xs.[0] in xs.[0] <- xs.[1]; xs.[1] <- t
```

`old e` in a postcondition is the value of `e` when the function was called.

A buffer a function may write shares no storage with any other buffer it is given. The function is proved as if each parameter were its own buffer, so every call proves it: two views of one buffer must overlap in no element, and passing the same buffer twice is a failed goal. What a record or an array holds counts too, as in `f v a` where `v` is `{ at = a }`. Codegen relies on it too, and tells LLVM the buffers do not alias, so a loop over them vectorises with no run-time overlap check:

```ocaml
let add_into (src : [u8]) (dst : inout mutable [u8]) : unit
  requires len src = len dst
= for i in 0 .. len dst
    invariant len dst = len src
  do dst.[i] <- dst.[i] +| src.[i] done

(* proved: [0, 4) and [4, 8) do not overlap. `add_into xs xs` fails. *)
let fold_halves (xs : inout mutable [u8]) : unit
  requires len xs = 8
= add_into xs.[0 .. 4] xs.[4 .. 8]
```

A call gives each `inout` argument its new value when it returns, so nothing else in the call may write the same place, or one of the writes would be lost. `put s (tick s)`, where `tick` writes `s` too, is an error that says to bind `tick s` with `let` first, and so are one variable passed for two `inout` parameters and a lambda that writes it. Two fields of one record are two places (`tests/irgen/inout_twice_errors.pia`, `tests/verify/inout_arguments.pia`).

To the caller, an `inout` record may come back different in every field. `@changes(d.depth)` after the result type promises that only `depth` does ([ADR 0144](adr/0144-shared-state-contracts.md), section 2):

```ocaml
let tank = type { depth : u32; limit : u32; name : [u8; 4] }

let fill (d : inout mutable tank) : unit @changes(d.depth)
  ensures d.depth = d.limit
= d.depth <- d.limit

let refill (d : inout mutable tank) : unit
= let limit = d.limit in
  fill d;
  assert d.limit = limit && d.depth = limit
```

piac proves that `fill` leaves `limit` and `name` as they were, and its callers may use that, in other modules too. The mark takes several parts, `@changes(d.depth, d.at.x)`, and it goes on an interface's entry like any other promise ([tests/modules/changes_part_import.pia](https://github.com/pia-language/pia-lang/blob/main/tests/modules/changes_part_import.pia)).

A record that holds a buffer counts as that buffer. Two parameters whose types share a region share an allocator, not storage, so two buffers it lent are still apart, but one record passed twice, or two records that borrow one buffer, are an error (`tests/irgen/region_overlap_errors.pia`). So are a buffer and one an `if` may have chosen from it, as in `copy a (if c then a else b)`, and a record's array under two names, as in `let k = s in copy s.key k.key` (`tests/irgen/chosen_overlap_errors.pia`). A record's own borrowed buffers are apart: a record literal or a field assignment that would put one buffer in two fields is an error, so a call may pass two different buffer fields of one record, one to be written, as `Pia.Mem.HashMap` passes its keys, values and tags to one kernel (`tests/irgen/record_buffers_apart.pia`). A record holds its fixed arrays inline, so two array fields, of one record or of records inside it, are always apart, and one call may write `s.key` and read `s.id` (`tests/verify/record_arrays_apart.pia`). Two views of one buffer may be two fields when they overlap in no element, which is a goal as at a call: so a heap can carve its books from one mapping, `{ mem = cast m.[0 .. 2048]; bits = cast m.[2048 .. 4096] }`, where a `cast` view, or a slice of one, counts as the bytes it covers. Bytes that a local holds only as a loan from a region outlive the local, so such views may leave the function in the record (`tests/verify/record_carve.pia`). Two paths from one value that part at fields each holding their buffers alone, a lease or a linear record, are apart too, so a map may pass its keys, held by a lease, and its slab, held in a linear record, to one kernel (`tests/irgen/owned_records_apart.pia`). A buffer that a call returns from a region, `borrowed(r) mutable [t]`, may be one that its argument holds, so a write through either makes the other's elements unknown; an allocator says `borrowed(r) out mutable [t]`, fresh memory apart from the rest (`tests/verify/region_views.pia`). A value with one owner is apart from what any other holds, and a function that returns one, or leaves one in a parameter, is checked for that: what `m` and `o` hold must not overlap when `let share m o` returns (`tests/verify/one_owner.pia`). It may still be memory that the caller gave the call, so an older name that the caller kept for it sees what is written through it (`tests/verify/handed_views.pia`).

A value borrowed from another, as `borrowed(p)` in a result type says, keeps its lender from changing while the borrow is live: the lender cannot be moved, assigned, or passed `out` or `inout`, since a write may move what the borrow views. The exception is a parameter marked `@keeps`, which promises that every loan taken from its argument survives the call, and piac checks the promise: the function may write the buffers its parameter holds element by element and change its fields that hold no buffer, but may not replace a buffer, by assignment or by passing it on to a parameter that is not `@keeps`. After such a call a loan still views the same storage, so its length is known, but the call may have written the elements, so what was known of them is forgotten (`tests/verify/borrow_keeps_forget.pia`). So `take` below may be called while an earlier ticket is live, and a hash map's `insert`, which may grow the table and move every entry, may not ([ADR 0103](adr/0103-loans-end-at-writes-unless-kept.md); `tests/verify/borrow_keeps.pia`, `tests/irgen/borrow_keeps_errors.pia`):

```ocaml
let pool = type { next : u8; mem : [u8] }
let ticket = type { n : u8 }

let take (@keeps p : inout mutable pool) : borrowed(p) ticket
  requires p.next < 255
  ensures p.next = old p.next + 1
= let n = p.next in
  p.next <- n + 1;
  { n = n }

let two (m : borrowed mutable [u8]) : u8 =
  let p : mutable pool = { next = 0; mem = m } in
  let a = take p in
  let b = take p in
  if a.n < b.n then a.n else b.n
```

A loan follows a value wherever it goes. A payload that `match` binds is lent from what its variant was, so `match find m x with Some w -> ...` keeps `m` lent while `w` is live, just as binding the option with `let` first does. A view of a buffer that a record holds from a region may be lent from the record itself, as `find (m : borrowed t r) : borrowed(m) mutable option [v]` is, so a call that may move the record's buffers ends it. An interface lists such a result, and a `@keeps` parameter, exactly as the definition does (`tests/verify/borrow_match_lease.pia`, `tests/irgen/borrow_match_errors.pia`, `tests/verify/borrow_interface.pia`). Matching a value the function only borrows binds its payload as a loan too, even a `@linear` one: an arm reads it and consumes nothing, since the caller still owns it, a view of it is lent from the matched value and may be returned, and moving it out is an error (`tests/verify/borrow_match_linear.pia`, `tests/irgen/borrow_match_linear_errors.pia`). A caller of a function that returns a view knows what its `ensures` says of each element, `result.[k]`, of the view it got (`tests/verify/call_slice_result.pia`). A read-only parameter's slices are its caller's, so they follow the same rule. Stored in an `inout` record, `m.k <- w`, they need the record to say so, `(m : borrowed(w) inout mutable holder)`, also when the store goes through a slice of the record's buffer (`tests/irgen/store_through_view_errors.pia`), and a record of a region may not keep them, directly or through a value of the region's type passed on, unless the parameter says its slices are in that region, `(w : borrowed(r) [u8])`. A result with no `borrowed` of its own, such as `let tail (w : [u8]) : [u8] = w.[1 ..]`, holds whatever the call's arguments with slices borrow, however they are passed, and the arrays given for its fixed array parameters, so `h.k <- tail buf.[0 .. 4]` keeps `buf` lent to `h` like any other loan. A result that names a lender holds only that loan, so a function whose type says `borrowed(a)` may not return a view of anything else a parameter lent; leave `borrowed(a)` out when it may return either. An array with no name, such as one a call returns, lives in the frame of the function that made it, so a slice of it may be used there and not returned or stored in a parameter (`tests/irgen/unnamed_array_errors.pia`, `tests/irgen/result_lender_errors.pia`, `tests/irgen/param_store_lent_errors.pia`, `tests/irgen/param_return_lent_errors.pia`, `tests/irgen/param_region_lent_errors.pia`). Two loans that a call's result takes from one value, `lend p` twice, may view the same elements, so they may not overlap in time when either can be written: while `let a : mutable = lend p` is still used, `p` lends no other result, and while any loan of `p` is still used, it lends no result that may be written. Take them one after the other, or split the buffer into views that do not overlap first (`tests/irgen/loan_overlap_errors.pia`).

A function that takes a value `moved` may keep it, and with it whatever the value borrows, where the result's type does not show it: a coroutine keeps its body on a stack of its own. `: borrowed(v)` of a `moved` v says so. `v` ends in the call, and its result borrows what `v` borrowed, so it may not outlive that. No later call shows what the hidden value reads, so while the result is used nothing may write what it borrows, not even one element. A value that borrows nothing leaves the result free. A function that is passed such a value need not say that it holds a loan: whatever it returns or writes that may hold the value is taken to borrow the same (`tests/irgen/hidden_loan_errors.pia`). What is moved there may not be a lambda that captures an `inout` variable, since its writes would be out of sight too (`tests/verify/borrowed_moved.pia`, `tests/irgen/borrowed_moved_errors.pia`):

```ocaml
let guess = type { n : u8 }

let keep_all (t : type) (v : moved t) : borrowed(v) guess = { n = 1 }

let last_use (n : u64) : u8 =
  let xs : mutable [u64; 4] = [n; n; n; n] in
  let g = keep_all (let [borrowed xs] (i : u8) : u64 => xs.[0]) in
  let y = g.n in
  xs.[0] <- 7;  (* one line up, 'g' would still be in use: an error *)
  y
```

A record may hold a loan itself: a field marked `borrowed` holds a shared, read-only view of a value the record does not own, even a `@linear` one such as a B+ tree map. A literal `{ src = b; ... }` borrows `b` rather than moving it, so the record is lent from `b`, and a function that returns one says so with `borrowed(b)`. The field makes its record neither linear nor gives it a drop, so a view is copied and dropped freely, and a copy borrows from the same lender. `v.src` reads the lender's value: it may be read and passed to borrowed parameters, but moving it, assigning it, writing through it or passing it `inout` is an error. Within a function the field is the lender itself, so `v.src.n = b.n` needs no contract; through a call, the caller knows what the callee's `ensures` says, and since the lender cannot change while the view is used, that stays true ([ADR 0105](adr/0105-ranges-walks-and-set-operators.md), step 3; `tests/verify/loan_fields.pia`, `tests/irgen/loan_field_errors.pia`, `tests/modules/loan_fields.pia`):

```ocaml
let bag = type { n : usize; xs : [u8] } @linear
let view = let (c : type) => type { src : borrowed c; lo : usize; hi : usize }

let window (b : bag) (lo : usize) (hi : usize) : borrowed(b) view bag
  ensures result.src.n = b.n && result.lo = lo && result.hi = hi
= { src = b; lo = lo; hi = hi }

let size (b : bag) : usize = b.n

let through (b : bag) : usize
  ensures result = b.n
= let v = window b 0 1 in
  let w = v in
  size w.src
```

A key range, or a pipeline over one, may itself be such a view. Walked or counted where it is written, `for x in m.[lo .. hi] |> filter p` is one loop with no view value. Used as a value instead, bound by `let` and walked later, returned, passed to a function or stored in a record, it is a record of `Pia.Range` (import `Pia.Range.Views`) whose type names each layer: `m.[10 .. 30] |> filter p` is a `filter_view (range_view c k) f`, where `range_view` holds `m` by loan in `src`, with `lo` and `hi`, and `f` is the lambda's own closure type. So `m` cannot be written while the view is used. Where the view is walked, `for x in v`, or consumed, `v |> filter q |> count`, piac takes its type apart again into the pipeline over `v.src.[v.lo .. v.hi]` and builds the same loop as if it were written there, calling each closure directly, so it proves the same facts. A lambda stage's untyped parameter takes the entries' type, and one that reads a local lists it as a capture, `filter (let [lim] (y : u8) => y > lim)`, since the closure outlives the line. A function that returns a range view says what it borrows, `: borrowed(b) Pia.Range.range_view bag usize`, and one that takes a filtered view is generic over its predicate, `(f : type where Function f u8 bool) (v : Pia.Range.filter_view (Pia.Range.range_view bag usize) f)`, proved once through `Function` ([ADR 0105](adr/0105-ranges-walks-and-set-operators.md), section 5; `tests/verify/range_views.pia`, `tests/std/btree_range_view.pia`, `tests/irgen/range_view_errors.pia`).

A filtered or mapped view's type names its lambdas' closure types, which have no name to write, so a function that returns one writes its result as `view`, with what it is lent from: `let hot (m : map16 r) : borrowed(m) view = m.[10 .. 30] |> filter (let (e) => e.value > 2)`. Its type is the one its body builds, found as a function-type result's is, so callers get every layer: `for e in hot m`, `let v = hot m in v |> count` and `hot m |> count` all expand to the inlined loop, and `hot`'s `ensures` may name `result.inner.lo` or `result.inner.hi`. A function generic over a view parameter's closure may return a view of it, `: borrowed(v) view`, and is then proved at each instance. An importer sees no body to take that type from, so a function an interface shows returns a real box instead: written `: borrowed(m) view e`, naming its entries' type, its result is the `view e` box over its body's view, for its own module's callers too, and the importer walks it, counts it or passes it on through View, knowing what the interface's `ensures` says (`ensures ok result`). Written bare `view`, it cannot be exported, unless the entry is marked `@inline`: `let hot : (b : bag) -> borrowed(b) view @inline` exports the definition with the interface, so the importer infers the view's type from the body as the module's own callers do and gets every layer, the inlined loop with each stage's facts, at the cost of seeing the body. The entry states no contract, since importers see the definition's, and the functions the body walks with must be listed too (`tests/verify/view_results.pia`, `tests/std/view_export.pia`, `tests/std/view_export_inline.pia`, `tests/irgen/view_result_export_errors.pia`, `tests/irgen/view_inline_errors.pia`).

Four more adaptors keep state as they go: `take n` keeps the first `n` entries, `drop n` skips them, `take_while p` keeps entries until the first that `p` rejects, and `enumerate` pairs each entry with its position as a tuple, `for (i, e) in m.[0 .. 99] |> enumerate`. Inlined, each keeps its count or flag in a hidden local the loop carries, with an invariant the proof uses: take's count stays at most `n`, and enumerate's index goes up only after the cursor moves on, so it stays below the walk's measure at its start and cannot overflow. take and take_while end the loop early: there is no `break`, so the loop's condition asks the count, or the flag, before the cursor. `|> count`, `|> any q` and `|> every q` after one of them are walks, and a count past `take n` is at most `n`, so `m.[10 .. 30] |> take 2 |> count` fits `int{0..2}`. `v |> first` is the first entry that passes the stages, `Some e`, or `None` (import `Pia.Core.Option.Optional`); it walks `v |> take 1`, and a filter after the last map holds of the entry it gives. Escaping, they are `take_view v` and `drop_view v` (`inner`, `n`), `take_while_view v f` and `enumerate_view v` (`tests/verify/range_adaptors.pia`). [Ranges: a sensor log, walked and proved](ranges.pia.md) puts all of this together on one running example, proved as a literate page.

A view also has a meaning of its own, apart from the loop it expands into: `import Pia.Range.Laws` gives the concept `View v e`, a view that is its own cursor, with `more x`, `item x`, `step x` (which moves a mutable copy on) and the measure `left x`, and its model, the entries it has left to give, `rest_len x` and `rest_at x i`. Each adaptor record meets View over any inner View, with its law proved once in `Pia.Range`: a filter's rest is `keep p` of its inner's (`kept`, `pick`), a map's is `each g`, a take's a prefix, a drop's a suffix and a take_while's the longest prefix `p` keeps (`lead`). `range_view c k` meets it over any container whose module meets `Walk`, the walk protocol over a key range with the range's model. The consumers `count_view`, `every_view` and `any_view` are proved once over View, so `count_view` of a filtered range is exactly `Pia.Range.kept p r 0`, by the laws, with no lemma about a loop; the entry types are deduced from each inner view's `item`, so none is written (`tests/std/range_laws.pia`). A pipeline written in place is still the inlined loop. `enumerate_view` holds no index, so it is not a View yet. `View`'s model, `left`, `rest_len` and `rest_at`, is listed as `let spec` requirements: contracts call them, and code never does.

When the view's type is not known where it is used, as for a parameter that takes any view, a slice of views of different types, or a record field, its type is `view e`, a box over `View` at the entries' type `e` ([ADR 0046](adr/0046-box-over-a-type-or-a-concept.md)'s concept box: one cache line, the descriptor's address and then the view's state; a view owns nothing, so a box that holds it inline has no drop and no allocator). `widen v` boxes any view that meets `View t e`, and the box's `rest_len` is the view's:

<!-- untested: needs Pia.Range's interface artifact; tests/std/view_box.pia proves these -->
```ocaml
import Pia.Range.Laws

let counted (v : view usize) : usize
  ensures result = rest_len v
= v |> count

let both (xs : [view usize]) : usize
  requires len xs = 2
  requires rest_len xs.[0] <= 1000 && rest_len xs.[1] <= 1000
  ensures result = rest_len xs.[0] + rest_len xs.[1]
= counted xs.[0] + counted xs.[1]
```

`v |> count` calls `count_view`, proved once over View, and `for x in v` is a `while` that calls `more`, `item` and `step` through the box, so what either proves comes from View's laws, whatever type the box holds. Where the `widen` is in sight, as in `let b = widen u in for x in b do ...`, the verifier proves which type the box holds and every call is to that type's function by name, so the box costs nothing; through a parameter each call is one load and one indirect call. A result written `: borrowed(m) view e` is still the view the body builds, erased into its callers, with `e` checked. A view too large for the line, over 40 bytes, lives in a block from the heap instead, so boxing it can fail: its `widen` returns a result, `widen v?`, whose error is `Pia.Mem.Alloc.oom`. The box then owns the block and gives it back when it is dropped, so in a module that boxes such a view a `view e` is not copied: a function that walks or counts one takes it `moved`, and the walk or count drops it. A view that holds its container by loan, as a key range does, is boxed with the container's buffers held by address, and the box is lent from the view: the container cannot be written while the box is used (`tests/std/view_box.pia`, `tests/std/view_box_spill.pia`, `tests/std/view_box_lent.pia`, `tests/irgen/view_box_errors.pia`).

An import names a module's functions only with the module's path, unless it lists them, `import Pia.Mem.BtreeMap.BtreeMaps { reserve }`. A call whose first argument is a record of an imported module may leave the path off, as a walk does: `reserve cold n ?`, where `cold` is a `Pia.Mem.BtreeMap.btree_map`, calls `Pia.Mem.BtreeMap.reserve` when no `reserve` in scope takes `cold`. A function of the program's own, or one an import lists, that takes `cold` still wins, and a name the record's module does not export is an error that says so (`tests/verify/container_calls.pia`).

A view also has a meaning of its own, apart from the loop it expands into: `import Pia.Range.Laws` gives the concept `View v e`, a view that is its own cursor, with `more x`, `item x`, `step x` (which moves a mutable copy on) and the measure `left x`, and its model, the entries it has left to give, `rest_len x` and `rest_at x i`. `ok x` says the view may be walked: `more`, `item` and `step` require it, and a step keeps it. A range view is `ok` when its container is (a B+ tree map when it is `valid`), and an adaptor when its inner view is; a container that is always walkable makes it `true`. Each adaptor record meets View over any inner View, with its law proved once in `Pia.Range`: a filter's rest is `keep p` of its inner's (`kept`, `pick`), a map's is `each g`, a take's a prefix, a drop's a suffix and a take_while's the longest prefix `p` keeps (`lead`). `range_view c k` meets it over any container whose module meets `Walk`, the walk protocol over a key range with the range's model. The consumers `count_view`, `every_view` and `any_view` are proved once over View, so `count_view` of a filtered range is exactly `Pia.Range.kept p r 0`, by the laws, with no lemma about a loop; the entry types are deduced from each inner view's `item`, so none is written (`tests/std/range_laws.pia`). `zip_view v w`, `{ inner = x; other = y }`, pairs two views' entries, `(e, f)`, stepping both, and its rest is the pairs of both rests as long as the shorter, so `count_view` of a zip is the smaller count. Written in a pipeline, `a.[0 .. 8] |> zip b.[0 .. 4]` builds one, and since two cursors step together it is not inlined into one container's walk: `for (x, y) in a.[0 .. 8] |> zip b.[0 .. 4]` loops over View's `more`, `item` and `step`, measured by `left`, and `|> count`, `|> every q` and `|> any q` call `count_view`, `every_view` and `any_view`, so `a.[0 .. 8] |> zip b.[0 .. 4] |> count` proves `= 4` for an 8- and a 4-entry range by the laws alone. Stages before and after the zip are views too (`|> filter p |> zip w |> take 2`); `|> first` gives a zip's first pair and `|> fold` combines its entries with their Monoid (`let t : total = a.[0 .. 8] |> zip b.[0 .. 4] |> map g |> fold`), walking it; `extend`, which takes filters only, takes none (`tests/std/range_zip.pia`, `tests/std/range_zip_errors.pia`). A box of one is a `view (e, f)`, a tuple as the concept's argument; two ranges zipped are too large for the line, so `widen z?` spills them to the heap, and each pair comes back from a call through the box as its two fields (`tests/std/Inputs/view_box_zip_run.pia`). A pipeline with no zip written in place is still the inlined loop. ``enumerate_view` holds `i`, the position of its next entry (0 where it is made), so it is a View too: its rest is each entry of the inner view's with its position from `i`, and its `ok` says no position overflows; a walk of an enumerate view value goes on from its `i`. `View`'s model, `left`, `rest_len` and `rest_at`, is listed as `let spec` requirements: contracts call them, and code never does.

When the view's type is not known where it is used, as for a parameter that takes any view, a slice of views of different types, or a record field, its type is `view e`, a box over `View` at the entries' type `e` ([ADR 0046](adr/0046-box-over-a-type-or-a-concept.md)'s concept box: one cache line, the descriptor's address and then the view's state; a view owns nothing, so a box that holds it inline has no drop and no allocator). `widen v` boxes any view that meets `View t e`, and the box's `rest_len` is the view's:

<!-- untested: needs Pia.Range's interface artifact; tests/std/view_box.pia proves these -->
```ocaml
import Pia.Range.Laws

let counted (v : view usize) : usize
  requires ok v
  ensures result = rest_len v
= v |> count

let both (xs : [view usize]) : usize
  requires len xs = 2 && ok xs.[0] && ok xs.[1]
  requires rest_len xs.[0] <= 1000 && rest_len xs.[1] <= 1000
  ensures result = rest_len xs.[0] + rest_len xs.[1]
= counted xs.[0] + counted xs.[1]
```

`v |> count` calls `count_view`, proved once over View, and `for x in v` is a `while` that calls `more`, `item` and `step` through the box, so what either proves comes from View's laws, whatever type the box holds. Where the `widen` is in sight, as in `let b = widen u in for x in b do ...`, the verifier proves which type the box holds and every call is to that type's function by name, so the box costs nothing; through a parameter each call is one load and one indirect call. A result written `: borrowed(m) view e` is still the view the body builds, erased into its callers, with `e` checked. A view too large for the line, over 40 bytes, lives in a block from the heap instead, so boxing it can fail: its `widen` returns a result, `widen v?`, whose error is `Pia.Mem.Alloc.oom`. The box then owns the block and gives it back when it is dropped, so in a module that boxes such a view a `view e` is not copied: a function that walks or counts one takes it `moved`, and the walk or count drops it. A view that holds its container by loan, as a key range does, is boxed with the container's buffers held by address, and the box is lent from the view: the container cannot be written while the box is used (`tests/std/view_box.pia`, `tests/std/view_box_spill.pia`, `tests/std/view_box_lent.pia`, `tests/irgen/view_box_errors.pia`). A key range of a B+ tree map boxes the same way, `widen w` of a `range_view` over the map, whose entries are `Pia.Mem.Map.entry k v` records, and the box's count is the map's own `inside m lo hi` (`tests/std/btree_range_view.pia`).

An import names a module's functions only with the module's path, unless it lists them, `import Pia.Mem.BtreeMap.BtreeMaps { reserve }`. A call whose first argument is a record of an imported module may leave the path off, as a walk does: `reserve cold n ?`, where `cold` is a `Pia.Mem.BtreeMap.btree_map`, calls `Pia.Mem.BtreeMap.reserve` when no `reserve` in scope takes `cold`. A function of the program's own, or one an import lists, that takes `cold` still wins, and a name the record's module does not export is an error that says so (`tests/verify/container_calls.pia`).

## Records

Types are values in Pia, so a record type is bound with `let` like anything else. Records are values too: they can be built, passed, returned and copied.

```ocaml
let pixel = type { r : u8; g : u8; b : u8; a : u8 }

let opaque (p : pixel) : pixel
  ensures result.a = 255 && result.r = p.r
= { r = p.r; g = p.g; b = p.b; a = 255 }

let luma (p : pixel) : u16 = p.r + p.g + p.b
```

A record literal takes its type from where it goes, an annotation or a parameter, and otherwise from the one record type whose fields are exactly the ones it writes. Passed to an overloaded function, a literal that no one type names by its fields takes the type of the parameter it goes to, once the other arguments have chosen it, so `update m k { val = v }` and `update m k { key = k2; val = v }` call different overloads over generic records (`tests/verify/record_literal_overloads.pia`).

`let byte = u8` gives another name to a type: a type is a value, so a `let` can name it. `type` always makes a new type, so `let length = type u32` is a type of its own, which never mixes with a `u32` or with another type over one. Every conversion is written, by applying a type to a value: `length 5` makes a length, and `u32 l` takes one apart. The bounds of the type underneath carry over, and a length proves as the number it holds, at no cost:

```ocaml
let length = type u32

let area (w : length) (h : length) : u64
  requires u32 w * u32 h <= max u32
= u32 w * u32 h

let longer (a : length) (b : length) : length
  ensures u32 result >= u32 a
= if u32 a >= u32 b then a else b
```

A distinct type can be generic, `let tagged = let (t : type) => type t`, and `tagged x` then makes a `tagged u8` from a u8.

An alias can take parameters too: a `let` whose value is a function to a type names a family of types, with nothing new made. It takes what a generic type takes, types, regions and integer values, and is written as a lambda or as a function; the two spellings mean the same, and a generic type may be written either way too, `let cell (t : type) = type { v : t }`. `same u8` is `pair u8 u8`, so a value of one passes for the other, and a generic function deduces `t` through the alias. Messages print the type it stands for ([`type_alias_params`](https://github.com/pia-language/pia-lang/blob/main/tests/verify/type_alias_params.pia)):

```ocaml
let pair = let (t : type) (u : type) => type { a : t; b : u }
let same = let (t : type) => pair t t
let ring (n : usize) = [u8; n]

let swap (p : same u8) : pair u8 u8
  ensures result.a = p.b && result.b = p.a
= { a = p.b; b = p.a }

let first (t : type) (p : same t) : t = p.a

let head (x : ring 16) : u8 = x.[0]
```

This is how a container that names its allocators gets a short name: `let log_map (r : region) = btree_map u16 u8 (on u16 r) (on u8 r) (on u32 r) (on usize r) (on bool r) r`. An alias cannot name itself, and is used with all its arguments; `type` in front of one still makes a new type. A distinct type over a float may carry a float licence, as `fast` does in [Licensed reassociation and FMA](#licensed-reassociation-and-fma).

A length has no operators of its own, so `w * h` is an error rather than a length. Each family of operators is opted into with a derive ([ADR 0064](adr/0064-distinct-types.md)): `ord` compares, `add` gives `+` and `-` between two lengths, `scale` gives `*`, `/` and `%` by a u32 on the right, and `bounds` gives the constants `min_length` and `max_length`. Each is stated in terms of the numbers underneath, and requires that its result fits, so overflow stays the caller's goal:

```ocaml
let span = type u32 @derive(eq, ord, add, scale, bounds)

let total (a : span) (b : span) : span
  requires u32 a <= 1000 && u32 b <= 1000
  ensures u32 result = u32 a + u32 b
= a + b

let wider (a : span) (b : span) : span
  ensures u32 result >= u32 a
= if a < b then b else a
```

`a * a` is still an error, since a length times a length is an area: a program writes that function itself.

Three derives come from library modules, for programs that import them: `@derive(arbitrary)` from Pia.Test.Arb, which draws random values for tests ([meta](meta.md#random-values)), `@derive(hash)` from Pia.Core.Hash, so `hash_all<span>` works and a span hashes as the u32 it holds, and `@derive(json)` from Pia.Text.Json.Derive, which writes and reads a span as the bare JSON number, `5`, not an object.

A field of a mutable record can be assigned:

```ocaml
let pixel = type { r : u8; g : u8; b : u8; a : u8 }

let without_red (p : pixel) : pixel
  ensures result.r = 0 && result.g = p.g
= let q : mutable pixel = p in
  q.r <- 0;
  q
```

So can an element of an array that it holds. The array is the record's own, copied from what the record was made from, and a slice of it sees the write:

```ocaml
let header = type { tag : [u8; 4]; size : u32 }

let retag (h : header) (x : u8) : bool
  ensures result = true
= let own : mutable header = h in
  let tail = own.tag.[2 ..] in
  own.tag.[3] <- x;
  tail.[1] = x && own.tag.[0] = h.tag.[0]
```

Records have no built-in equality. `@derive(eq)` generates it, as a function with a postcondition that says what it means, so callers can prove things about `p = q`:

```ocaml
let pixel = type { r : u8; g : u8 } @derive(eq)

let same (p : pixel) (q : pixel) : bool
  ensures result ==> p.r = q.r
= p = q
```

A type with a function `drop (x : moved t) : unit` is dropped at the end of the scope that owns it, on every path that has not moved it. `@derive(drop)` writes that function for a type made of parts that have one: a record drops its fields in declaration order, and a variant the payload of the constructor it holds. What a part's own `drop` requires is a goal of the derived one, so here each file is closed once, with a descriptor its type says is open:

```ocaml
let close_fd (fd : i32) : unit
  requires fd >= 0
= extern "close_fd"

let file = type { fd : i32{0..} }
let drop (f : moved file) : unit = close_fd f.fd

let copying = type { src : file; dst : file; bytes : u64 } @derive(drop)
let source = type | Empty | One of file | Copy of copying @derive(drop)

let progress (c : moved copying) : u64 = c.bytes
```

`progress` owns `c`, so it closes both files after it has read `bytes`.

A record can carry an invariant over its fields, written `where` after its closing brace. Every value of the type keeps it: a function may assume it of each parameter, and must prove it of its result and of each `out` or `inout` parameter it hands back, so no function restates it and none can break it. A value stored in a buffer or in a recursive value must keep it too, so what is read back from there does. Here `width` cannot underflow, and `widen` keeps `lo <= hi`:

```ocaml
let span = type { lo : u32; hi : u32 } where lo <= hi

let width (s : span) : u32 = s.hi - s.lo

let widen (s : inout mutable span) : unit
  requires s.hi < max u32
= s.hi <- s.hi + 1
```

A field can also carry a refinement of its own, `v : u8 where v <= 100`, which the record's invariant may rely on. [The verifier](verifier.md#theories) has the details. In a variant, the payload's invariant holds where the payload is there: a function that returns `result span u8` proves it of what it puts in `Ok`, and nothing of a span when it returns `Err 1` ([tests/verify/variant_payload_invariants.pia](https://github.com/pia-language/pia-lang/blob/main/tests/verify/variant_payload_invariants.pia)).

A record marked `@sealed` is made only by the module that defines it, and by the modules it names: anywhere else, a literal of it or a write to one of its fields is an error. Importers still read its fields, pass it on and take it apart. So every value of the type came from its module's functions, and whatever they ensure of it holds of all of them. For the same reason a loop elsewhere keeps the type's `where` invariant without stating it: no iteration can break it ([tests/modules/sealed_loop.pia](https://github.com/pia-language/pia-lang/blob/main/tests/modules/sealed_loop.pia)). A lease is sealed this way, so that holding one proves an allocator lent it ([ADR 0120](adr/0120-one-default-heap-per-type-in-module-state.md), step 9):

```ocaml
let token = type { id : u32; n : u32 } @sealed("Friend")

let mint (n : u32) : token
  ensures result.n = n
= { id = 7; n = n }
```

Here only this module and `Friend` can write `{ id = ...; n = ... }` at type `token`; another importer gets one from `mint` ([tests/modules/sealed.pia](https://github.com/pia-language/pia-lang/blob/main/tests/modules/sealed.pia)).

A record marked `@secret` is read only by the module that defines it. Code anywhere else may make one, copy it and pass it on, but not read its fields, so it cannot branch on what they hold, index by it or divide by it, and so cannot take a time that tells it. Contracts read the fields as they do any other's, so what a function computes from a secret is proved as usual. `Pia.Leak` has the one most programs want, `secret t` over `bool` and the unsigned integers ([ADR 0104](adr/0104-hardware-attacks-are-theories.md), [hardware attacks](hardware-attacks.md#secrets-and-constant-time)). Its operators take secrets and give secrets, a comparison gives a `secret bool`, `select` chooses without a branch, and `reveal` makes a value public:

<!-- untested: needs Pia.Leak's interface artifact; tests/std/leak.pia proves these functions -->
```ocaml
import Pia.Leak.Leak { secret, hide_all, reveal, same_bytes, select, less }

\ Reads all of both tags whatever they hold, so its time says nothing of where they differ.
let tag_ok (tag : [u8]) (want : [secret u8]) : bool
  requires len tag = 16 && len want = 16
  ensures result <==> forall (i in 0 .. 16). tag.[i] = want.[i].raw
  tells forall (i in 0 .. 16). tag.[i] = want.[i].raw
= reveal (same_bytes (hide_all tag) want)

let largest (a : secret u32) (b : secret u32) : secret u32
  ensures result.raw = (if a.raw < b.raw then b.raw else a.raw)
= select (less a b) b a
```

The usual loop that stops at the first byte that differs is an error, since `tag.[i] = want.[i]` has no public answer ([tests/std/leak_errors.pia](https://github.com/pia-language/pia-lang/blob/main/tests/std/leak_errors.pia)). A type names the functions that make it public, as `@secret(reveal, reveal_all)`, and a function that calls one says in a `tells` clause what it lets out. piac compares two runs with different secrets and proves that they tell no more than that, so a tag check that also said where the tags differ would fail ([what a reveal tells](hardware-attacks.md#what-a-reveal-tells)). `--trust-report` lists every clause, because whether a program may tell a value is for a person to decide. A module can have a secret type of its own ([tests/modules/secret.pia](https://github.com/pia-language/pia-lang/blob/main/tests/modules/secret.pia)):

```ocaml
let key = type { raw : u32 } @secret(open_key)

let bxor_key (a : key) (b : key) : key
  ensures result.raw = a.raw ^ b.raw
= { raw = a.raw ^ b.raw }

let open_key (k : key) : u32
  ensures result = k.raw
  tells k
= k.raw
```

An importer writes `a ^ b` for `bxor_key a b`: an operator on a record calls the function of the type's module that is named for the operator and the type. These are rules about the Pia program. The compiled code is checked too, in every object piac makes for x86-64 and arm64: a secret that reaches a branch, an address, a division or an instruction whose time nobody has measured is an error there, whether the module's own code asked for it or the optimiser put it back ([hardware attacks](hardware-attacks.md#secrets-and-constant-time), [tests/codegen/secret_told.pia](https://github.com/pia-language/pia-lang/blob/main/tests/codegen/secret_told.pia)). A function that holds a secret clears its registers and its stack before it returns, and secrets in the heap are overwritten when their memory is given back ([erasure](hardware-attacks.md#erasure)). None of this protects a secret from Spectre yet ([speculation](hardware-attacks.md#speculation)).

Arrays and slices can hold records. The compiler stores them as one buffer per field, so a loop over one field reads contiguous memory and vectorises:

```ocaml
let pixel = type { r : u8; g : u8; b : u8; a : u8 }

let set_alpha (xs : inout mutable [pixel]) (i : usize) (v : u8) : unit
  requires i < len xs
  ensures xs.[i].a = v && xs.[i].r = old xs.[i].r
= xs.[i].a <- v
```

### Tuples

A tuple holds a few values without naming a record for them: `(a, b)` is a tuple, and `(u32, bool)` its type. `t.0` and `t.1` read its elements. A function returns several values by returning a tuple, and may name them for its contracts, though not for its type, which stays `(u32, u32)`. A `let` takes a tuple apart, with or without parentheses, and patterns nest:

```ocaml
let divmod (a : u32) (b : u32) : (q : u32, r : u32)
  requires b > 0
  ensures q * b + r = a && r < b
= (a / b, a % b)

let last_digit (a : u32) : u32
  ensures result <= a
= let q, r = divmod a 10 in
  r

let first (p : ((u8, bool), u32)) : u8
  ensures result = p.0.0
= let ((x, _), _) = p in
  x
```

A `match` arm may test elements against literals, as long as a later arm matches every value. A payload that is a tuple is taken apart where it is matched, so `?` and a pattern together read several results of a call that can fail:

```ocaml
let oom = type | OutOfMemory

let divmod (a : u32) (b : u32) : (q : u32, r : u32)
  requires b > 0
  ensures q * b + r = a && r < b
= (a / b, a % b)

let classify (t : (u32, bool)) : u32
  ensures t.1 = false ==> result = 0
= match t with
  | (_, false) -> 0
  | n, _ -> n

let checked (a : u32) (b : u32) : result (u32, u32) oom
  ensures (match result with | Ok (q, r) -> r < b | Err _ -> b = 0)
= if b = 0 then Err OutOfMemory else Ok (divmod a b)

let tens (a : u32) : result u32 oom
= let q, r = checked a 10 ? in
  Ok q
```

A tuple is the anonymous record whose elements are its fields, so it proves as a record does, and two tuples with the same element types have the same type wherever they are written.

Patterns take records apart the same way, by field name: `{ at; found = f }` binds `at` and `f`. A record pattern names every field, or ends with `; _` to leave the rest, so a field added later finds every pattern that meant to see them all. A binder may carry a mode, as a parameter does. A plain name copies its element, or takes it out of the value when it cannot be copied, and `moved x` always takes it out; the value's other elements can still be read, but not the value whole. `borrowed x` refers to the element in place, a loan of the value until `x`'s last use. `inout x` refers to it writably, and its writes go back into the value after its last use, on every path out, a `?` too:

```ocaml
let tok = type { id : u32 } @linear
let spend (t : moved tok) : u32 = match t with | { id } -> id

let person = type { name : u32; age : u8; height : u16 }

let first (p : moved (tok, u32)) : u32
= let moved t, _ = p in
  let id = spend t in
  if id > p.1 then id else p.1

let birthday (p : inout mutable person) : unit
  requires p.age < 200
  ensures p.age = old (p.age) + 1 && p.name = old (p.name)
= let { inout age; _ } = p in
  age <- age + 1
```

A variant's payload can be bound `borrowed` as well: `match h.b with | Some (borrowed g) -> read g | None -> 0` reads a @linear payload in place, through a record the function only borrows, and leaves `h` whole. The matched value must be a named value or a field of one, every arm that binds a payload binds it `borrowed`, and `g` cannot be moved (`tests/verify/borrow_payload.pia`, `tests/irgen/borrow_payload_errors.pia`).

An `inout` binder on a payload writes it in place: in `match o.g with | Some (inout g) -> put_at g l i x | None -> ()`, a field write or an element write through `g` is a write to `o.g`'s payload, and codegen copies nothing out or back. `o` must be a mutable local or an `inout mutable` parameter, and the matched value `o` or one field of it (bind a deeper record with `let { inout ...; _ }` first). The prover sees `o.g <- Some g` at `g`'s last use, so the tag is unchanged and the payload is `g`'s final value. Until then `o` is lent to `g`, so the arm can neither read `o` nor change its tag. A binder into a `@keeps` parameter is `@keeps` too, so the arm may write the payload's elements but not replace its buffers, and the function keeps its callers' loans (`tests/verify/inout_payload.pia`, `tests/irgen/inout_payload_errors.pia`, `tests/codegen/inout_payload.pia`).

A parameter the function only borrows cannot have parts taken out of it. An `inout` parameter can, as long as the function assigns it whole again before every exit, as a container swaps in new buffers: take it apart, give the old parts back, and write `p <- { ... }` with the new ones. A ref needs a named value to refer to, so `borrowed` on a call's result is an error that says to bind it first.

A buffer's element that is `@linear`, or has a `drop`, and holds no slices leaves its slot when it is read as a value, so it is never in two places. Which slots are full is state the prover keeps, and a contract names it as `moved s.[i]`: a value read requires `moved s.[i] = false` and leaves `moved s.[i]`, a store of a whole element requires `moved s.[i]` and leaves it false, and reading it twice, or writing over a full slot, is a failed goal. A buffer the function cannot write cannot be moved out of at all, an error. A field read or a `borrowed` argument only borrows the element, as `s.[0].id` does (`tests/verify/linear_slots.pia`, `tests/verify/linear_slots_errors.pia`):

```ocaml
let ticket = type { id : u32 } @linear

let take (s : inout mutable [ticket]) : ticket
  requires len s = 1 && moved s.[0] = false
  ensures moved s.[0]
= s.[0]

let put (s : inout mutable [ticket]) (t : moved ticket) : unit
  requires len s = 1 && moved s.[0]
  ensures moved s.[0] = false
= s.[0] <- t
```

A local array can hold such values too. Its literal fills the slots, `zeros` leaves them empty, and every slot must be moved out of by the end of the array's scope, on each way out, or a goal fails. When the elements have a `drop` and nothing moved one out, they are dropped there instead. The array itself is never copied, returned or put in a record (`tests/verify/owner_arrays.pia`):

```ocaml
let door = type { n : u32 } @linear
let close (x : moved door) : unit = match x with | { n } -> ()

let both (a : moved door) (b : moved door) : unit
= let ds : mutable [door; 2] = [a; b] in
  close ds.[1];
  close ds.[0]
```

A generic function over `t` that says `moved xs.[i]` is proved once, as if `t` were `@linear`, and that proof serves every instance, as `refill` does in `tests/verify/generic_linear_slots.pia`. A generic that never says `moved` is proved as if its elements were copied, so a `@linear` instance of it is proved on its own, and so is an instance at an element that owns slices, which must also own nothing where it is stored. `moved` may be said at any instance, a copied type's included, where the slot states are ghost state the prover keeps. A `cast` of bytes holds nothing live, so every element of the view comes out moved, and an allocator's `take` promises the same of a fresh lease, `forall (j in 0 .. len b.slot). moved b.slot.[j]` (`Pia.Mem.Pool.Freeing`), so a container can move elements into new slots (`tests/verify/fresh_slots_moved.pia`). A slot moved out of owns nothing, so a generic's proof also serves an instance at an element that owns slices, such as a string kept in a map (`tests/verify/slice_slots_generic.pia`); that is why such an element's slice fields are never written in place, only by storing the whole element where one was moved out.

A parameter can be a pattern too, written `(pattern : type)`, and so can a function literal's. Its contracts name the pieces, as if each were a parameter of its own:

```ocaml
let span ((x0, y0) : (u32, u32)) ((x1, y1) : (u32, u32)) : u32
  requires x0 <= x1 && y0 <= y1 && x1 - x0 <= 1000 && y1 - y0 <= 1000
  ensures result = (x1 - x0) * (y1 - y0)
= (x1 - x0) * (y1 - y0)

let area (corner : (u32, u32)) : u32
  requires corner.0 <= 1000 && corner.1 <= 1000
= span (0, 0) corner
```

The parameter itself has no name of its own, so a caller passes a whole tuple or record, and an interface writes the parameter as usual. `for k, v in m` takes each item apart the same way, with the same binder modes.

## Variants and match

A variant type lists its constructors, each with at most one payload. `match` takes a value apart. Its arms must cover every constructor, or end with `_`, and an arm that can never be reached is an error. The verifier knows which constructor built a value, so a match on a known constructor picks its arm:

```ocaml
let opt = type | None | Some of u32

let get_or (o : opt) (d : u32) : u32 =
  match o with
  | Some x -> x
  | None -> d

let roundtrip (x : u32) : u32
  ensures result = x
= match Some x with
  | Some y -> y
  | None -> 0
```

A payload's type can be an integer, `bool`, a record, another variant or `unit`. Arrays and slices inside a variant are not supported yet. Patterns are a constructor with a name, `_`, or a [tuple](#tuples) or record pattern for its payload, `()` for a unit payload, a name that matches anything, or `_`.

### Recursive types

A type that refers to itself is declared `let rec`, and every type in a cycle of types that refer to each other must be. Each recursive occurrence sits inside an indirection, a `box` or a `vec`, so every type has a size, and at least one constructor must build a value without already having one ([ADR 0047](adr/0047-recursive-sum-types-and-shared-references.md)). Here a box is a record holding a slot, a slice of one element, as `Pia.Mem.Box`'s does:

<!-- example: tree.pia -->
```ocaml
let box = let (t : type) => type { slot : [t] }

let rec tree = type
  | Leaf
  | Node of { left : box tree; key : u32; right : box tree }

(* The keys in a tree, capped at a million. *)
let rec total (t : tree) : int{0..1000000} =
  match t with
  | Leaf -> 0
  | Node n ->
    let l = if len n.left.slot = 1 then total n.left.slot.[0] else 0 in
    let r = if len n.right.slot = 1 then total n.right.slot.[0] else 0 in
    let lr : int{0..2000000} = l + r in
    if n.key <= 1000000 && lr <= 1000000 - n.key then lr + n.key else 1000000
```

`total` has no `decreases`: each call is on a value its argument holds, so the recursion is structural, and the verifier proves it ends:

```console
$ piac --verify tree.pia
tree.pia:12:47: proved: the index is within bounds [presburger]
tree.pia:12:41: proved: the recursion terminates: 't' is smaller in each recursive call [presburger]
tree.pia:13:48: proved: the index is within bounds [presburger]
tree.pia:13:42: proved: the recursion terminates: 't' is smaller in each recursive call [presburger]
tree.pia:14:34: proved: '+' does not overflow int{0..2000000} [intervals]
tree.pia:15:42: proved: '-' does not overflow u32 [presburger]
tree.pia:15:58: proved: '+' does not overflow int{0..4296967295} [intervals]
tree.pia:9:3: proved: the value fits in int{0..1000000} [presburger]
8 proved, 0 failed, 0 skipped
```

The library's box is [`Pia.Mem.Box`](library.md#memory)'s `box t`. Each type has its own object cache, a static of the type ([ADR 0120](adr/0120-one-default-heap-per-type-in-module-state.md), section 6). So `Pia.Mem.Box.make v ?` names no allocator and no region, and `unbox`, `free` and the box's drop give the slot back. A box of `tree` takes its slots from the cache for `tree`, which lays each node out as its variant is laid out in memory.

Other recursion takes a measure, which may be `depth t` or `size t`, spec-only `int`s that are smaller for a value's parts than for the value. The verifier treats a recursive value as an SMT datatype, so a goal knows which constructor built a value and what it holds. Forgetting `rec` is an error that says so:

<!-- example: chain.pia -->
<!-- expect: fail -->
```ocaml
let box = let (t : type) => type { slot : [t] }
let chain = type | End | Link of box chain
```

```console
$ piac --verify chain.pia
chain.pia:2:1: error: 'chain' refers to itself; declare it 'let rec chain = ...' (ADR 0047)
  let chain = type | End | Link of box chain
  ^
```

A recursive value compiles to a struct of its tag and its constructors' payloads, with a box's slot as a pointer and a length into the memory its allocator lent. Building a node allocates its boxes explicitly, through its allocator, so every allocation is visible and can fail where it is made. Equality on recursive values, `@derive(eq)` for them, and dropping one that an allocator frees block by block come later.

## Generics

A generic type is a function from types to a type, and a generic function takes type parameters, written `(t : type)`, before its other parameters. Each use names concrete types: `option u8` is an instance of `option`, and a call of `unwrap_or` with an `option u16` calls its instance `unwrap_or<u16>`. Every instance is generated and proved on its own, so each goal is about concrete types. As with any call, a caller knows only what the instance's contract says, so `same` proves from `id`'s `ensures`:

```ocaml
let option = let (t : type) => type | None | Some of t
let result = let (t : type) (e : type) => type | Ok of t | Err of e
let oom = type | OutOfMemory

let unwrap_or (t : type) (o : option t) (d : t) : t =
  match o with
  | Some v -> v
  | None -> d

let first (v : u16) : u16 = unwrap_or (Some v) 0

let id (t : type) (x : t) : t
  ensures result = x
= x

let same (v : u8) : u8
  ensures result = v
= id v

let reserve (n : usize) : result unit oom =
  if n > 4096 then Err OutOfMemory else Ok ()
```

The type arguments are deduced. A constructor takes its instance from the type it is expected to have, as `Err OutOfMemory` does from `reserve`'s result, or else from its payload, as `Some v` does. A call takes them from its arguments, then from the type it is expected to have. To force a choice, give them: `unwrap_or<u16> (Some v) 0`, or by name, `unwrap_or<t = u16>`. A generic function needs its return type written, and recursive generic types, such as a list, are not supported yet.

A generic type can also take values, written `(n : usize)` beside its type parameters, so a length is part of the type. `block u8 4` and `block u8 5` are different types. Inside the type, the parameter can be an array's length, an argument to another type, or a name in an invariant, so `row 8 r` below promises a slice of exactly eight bytes to every function that takes one ([ADR 0074](adr/0074-library-types-tensors.md)). An argument is an integer literal for now. A function can be generic over one: a name in a value parameter's place that no parameter declares, `n` in `(b : block t n)`, is deduced from the argument like a type parameter, and in the body and contracts it is the argument's value. Each instance is proved on its own. An interface lists such a function as it is defined, `let first : (b : block t n) -> t`, and importers get its definition, as they do any generic's.

A value parameter can also be a shape, `(s : shape)`: a list of extents such as `[4; 4]`, whose length is its rank, so one type covers vectors, matrices and every other rank. In the body, and in a function generic over it, `s` is a constant `[usize; r]`, so `len s` is the rank and `s.[i]` an extent. A function names the extents it needs, `[m; k]`, or the whole shape, `s`:

```ocaml
let grid = let (s : shape) (r : region) => type {
  data : borrowed(r) [u8]
} where len s = 2 && len data = s.[0] * s.[1]

let corner (r : region) (g : grid [4; 4] r) : u8 = g.data.[15]

let first (r : region) (g : grid [m; k] r) : u8
  requires 0 < m && 0 < k
= g.data.[0]

let cells (r : region) (g : grid s r) : usize
  ensures result = s.[0] * s.[1]
= len g.data
```

A record can also say what it is in MLIR. `@lower("memref<$s x i8>", data)` after `grid`'s invariant makes each value of it a `memref` view of its bytes, 4 x 4 for `grid [4; 4] r`, where `$s` is the shape and `i8` is how MLIR spells a byte. A function's own `@lower` that splices a `grid` then works on that view, as in `linalg.matmul ins($a, $b : $a.type, $b.type) outs($c : $c.type)`. The Pia definition is still what the verifier reasons about. This is how a library type such as a tensor reaches MLIR without a new primitive ([codegen.md](codegen.md#lowerings-written-in-pia), [ADR 0074](adr/0074-library-types-tensors.md)).

```ocaml
let block = let (t : type) (n : usize) => type { cells : [t; n] }

let top (b : block u8 4) : u8 = b.cells.[3]

let row = let (n : usize) (r : region) => type {
  data : borrowed(r) [u8]
} where len data = n

let last (r : region) (v : row 8 r) : u8 = v.data.[7]

let size (t : type) (b : block t n) : usize
  ensures result = n
= len b.cells

let four (b : block u8 4) : usize
  ensures result = 4
= size b
```

### Concepts

A concept says what a type must provide. It is a metaprogram that returns a signature: each requirement is a function a type must have, a law is a lemma every type must prove, and `include` brings in another concept; to include several, put each in parentheses, `include (Same t)`, so its arguments end there (`tests/verify/concept_includes.pia`). A constraint on a type parameter, `(t : type where Ord t)`, names one:

```ocaml
let meta Same (t : type) : concept = sig
  let same : (a : t) -> (b : t) -> bool
  let lemma reflexive (a : t) ensures same a a
end

let meta Ord (t : type) : concept = sig
  include Same t
  let less : (a : t) -> (b : t) -> bool
  let lemma irreflexive (a : t) ensures less a a = false
end

let same (a : u8) (b : u8) : bool
  ensures result <==> a = b
= (a = b)

let less (a : u8) (b : u8) : bool
  ensures result <==> a < b
= (a < b)

let max (t : type where Ord t) (a : t) (b : t) : t =
  if less a b then b else a

let biggest (a : u8) (b : u8) : u8 = max a b
```

A type meets a concept when a function with each requirement's name and exact type is in scope, so `u8` meets `Ord` through the two functions above. In scope are this module's functions, the concept's module's, and those of the module that defines each record the concept is checked at, so an importer's `flat_hash_map` meets `Pia.Mem.Map`'s `Map` through `Pia.Mem.HashMap`'s functions, there and in every instance of a generic over it (`tests/std/hash_map_edges.pia`). Each law is then proved for `u8`, from those functions' contracts. In a generic body each law is a fact, triggered by the calls in its `requires`, and by those in its `ensures` too when the `requires` leaves a parameter out (`tests/verify/law_conclusion_trigger.pia`). A call with a type that does not meet a constraint is an error that says what is missing: `bool does not meet Ord: no function 'same : bool -> bool -> bool' (from 'include Same')`. A generic body may use only what its constraints promise, and that is checked where the generic is written: with `(t : type where Same t)`, a call `less a b` is an error that suggests constraining `t` by `Ord t`, even if no caller has used the generic yet. Every other name in a generic's body means what it meant in the generic's own module: an importer's instance of `Pia.Mem.Slab`'s `take` calls the module's lemma `kept`, even when the importer defines a `kept` of its own, and the body's locals may share names with the importer's functions (`tests/modules/own_names.pia`).

A generic body may also use a concept at a type it builds from its own type parameters, when that type's module gives the instance for every argument: `Pia.Mem.Vec.empty` takes `(t : type where Release t program)` and passes `Pia.Mem.Heap.global t` where a `Freeing` allocator is wanted, though nothing constrains `global t`. The record's module defines `take`, `give` and the rest for every `t`, so piac decides the instance from that module's generic functions, once, and still proves each law at the generic's parameters (`tests/modules/blanket_instances.pia`). The same holds of a type parameter itself. With `let same (t : type where Ord t) (a : t) (b : t) : bool` in scope, every `t` that meets `Ord` also meets `Same`, so a body that promises `Ord t` may call one that asks for `Same t`, and `Same`'s laws are proved once, for every such `t` (`tests/verify/blanket_param.pia`). A parameter that nothing meets the concept for still needs the constraint.

A concept's argument is a type: a name, a generic type's application, or a tuple of types, as in `(t : type where Gives t (u8, u16))` for a concept `Gives t e` whose `give` returns an `e`. A box over a concept takes one too, so `view (u8, u16)` holds any view of pairs, such as a zip (`tests/verify/concept_tuple_args.pia`).

A function that uses [module state](#module-state) meets a requirement only when the requirement says what a call may do to states, with `@changes` ([ADR 0144](adr/0144-shared-state-contracts.md), section 2). Its contract may name them:

```ocaml
let lines : mutable u64 invariant lines <= 1000 = 0

let meta Log (t : type) : concept = sig
  let write : (x : t) -> unit @changes(lines)
    requires lines < 1000
    ensures lines = old lines + 1
end

let write (x : u8) : unit
  requires lines < 1000
  ensures lines = old lines + 1
= lines <- lines + 1

let twice (t : type where Log t) (x : t) : unit
  requires lines = 0
  ensures lines = 2
= write x; write x

let start () : unit requires lines = 0 = twice 7u8
```

`twice` is proved from the requirement alone, and each function that meets it is held to the contract and the mark. One that changes another state that an interface lists does not meet `Log`, and `@changes()` promises that a call changes none. A state that no interface lists is its module's own affair, so a generic function that speaks of one is proved again for a type whose function changes it. A concept that a module exports may name the states that its interface lists ([tests/modules/changes_concept.pia](../tests/modules/changes_concept.pia)). A call through a [box](#boxes-over-concepts) passes no state, so such a requirement cannot be called through one.

An adapter supplies a concept's requirements for a type that does not meet it, or meets it in a way a caller does not want. Its functions are reached only through it, never by their own names:

```ocaml
let meta Same (t : type) : concept = sig
  let same : (a : t) -> (b : t) -> bool
  let lemma reflexive (a : t) ensures same a a
end

let pixel = type { r : u8; g : u8 }

let adapter by_red : Same pixel = struct
  let same (p : pixel) (q : pixel) : bool
    ensures result <==> p.r = q.r
  = (p.r = q.r)
end

let alike (t : type where Same t) (a : t) (b : t) : bool = same a b

let red_alike (p : pixel) (q : pixel) : bool = alike p q
```

A type that meets a concept directly uses its own functions, with the requirement's types and modifiers; for a type that is copied (nothing `@linear`, no drop, no slice), a `moved` parameter and a plain one are the same, so a map whose `insert` moves its keys still meets a concept that copies them at `u32` (`tests/verify/concept_moved_params.pia`). An adapter is used when the call names it, as in `alike<Same = by_red> p q`, or when it is the only way the type meets the concept, as here. Its laws are proved about its own functions. Two adapters for the same concept and type, with neither named, are an error that names both.

Functions may share a name when their parameter types differ. They form an overload set, and each call picks the one that fits its arguments best: an exact type beats a conversion, and a function that is not generic beats a generic one. A generic overload whose type arguments do not meet its constraints drops out of the call, so it is only chosen for the types it can serve. Overloads with the same parameter types are told apart by their preconditions, and each call gets the most specific one whose precondition is proved where it is made. The choice is made at compile time, from proofs, and never adds a test at run time:

```ocaml
let pick (x : u8) : u8
  ensures result = 0
= 0

let pick (x : u8) : u8
  requires x < 10
  ensures result = 1
= 1

let by_branch (x : u8) : u8
  ensures (x < 10 ==> result = 1) && (x >= 10 ==> result = 0)
= if x < 10 then pick x else pick x
```

Their `requires` clauses must be ordered, each overload's including every clause of a less specific one, so the most specific is always well defined. Between two generics that both fit, the one whose parameter types are an instance of the other's wins (`pair t t` over `pair a b`), and then the one whose constraints entail the other's: a `rank` for `Ord t` beats a `rank` for `Same t` when the type meets both, because `Ord` includes `Same`. Two concepts that require the same functions and state no laws entail each other, whatever their names, so two overloads that differ only by them are an error at the second.

A requirement may be a value instead of a function, `let origin : t`, as a monoid's `empty` is ([ADR 0106](adr/0106-senders-and-receivers.md)). A value is a definition with no parameters, and values may share a name when their types differ: a call picks the one of the type it is expected to have, and in a generic body, the one of the type parameter's type. Two values of one name and one type are an error.

```ocaml
let meta Pointed (t : type) : concept = sig
  let origin : t
end

let origin : u8 = 0

let origin : u16 = 1

let first (t : type where Pointed t) (x : t) : t = origin

let low (a : u8) : u8 = first a

let wide (b : u16) : u16 = first b

let start : u16 = origin
```

### Boxes over concepts

A generic function is compiled once per type it is used with, so every call is direct. Sometimes the type is only known at run time: a list of shapes that holds squares and rectangles side by side, a widget tree, or an error that may be of any type. For those, a box can hold a value of any type that meets a concept. `box Shape` holds a square or a rectangle, and code that takes a `box Shape` calls `Shape`'s requirements through it, proved from `Shape`'s contracts alone ([ADR 0046](adr/0046-box-over-a-type-or-a-concept.md)):

```ocaml
let oom = type | OutOfMemory
let bump = let (t : type) (r : region) => type { mem : borrowed(r) mutable [t] }

let alloc (t : type) (r : region) (m : inout mutable bump t r) (n : usize) : result (borrowed(r) out mutable [t]) oom
  ensures (match result with
           | Ok b -> len b = n
           | Err _ -> true)
= if n <= len m.mem then
    (let b : mutable = m.mem.[0 .. n] in
     m.mem <- m.mem.[n .. len m.mem];
     Ok b)
  else Err OutOfMemory

let box = let (@unsized t : type) (r : region) => type { slot : borrowed(r) mutable [t]; state : int }

let make (t : type) (r : region) (m : inout mutable bump t r) (v : t) : result (box t r) oom
  ensures (match result with
           | Ok b -> len b.slot = 1 && b.state = 1
           | Err _ -> true)
= let s : mutable = alloc m 1? in
  s.[0] <- v;
  Ok { slot = s; state = 1 }

let meta Shape (t : type) : concept = sig
  let area : (s : t) -> u32 ensures result <= 10000
end

let square = type { side : u8 }
let area (s : square) : u32 @allow(range_ensures) ensures result <= 10000 =
  if s.side <= 100 then s.side * s.side else 10000

let rect = type { w : u8; h : u8 }
let area (s : rect) : u32 @allow(range_ensures) ensures result <= 10000 =
  if s.w <= 100 && s.h <= 100 then s.w * s.h else 10000

let total (xs : [box Shape]) : u32 @allow(range_ensures)
  requires len xs = 2
  requires forall (i in 0 .. len xs). full xs.[i]
  ensures result <= 20000
= area xs.[0] + area xs.[1]

let two (sq : borrowed mutable [square]) (rc : borrowed mutable [rect]) (xs : borrowed inout mutable [box Shape]) : result u32 oom
  requires len sq = 1 && len rc = 1 && len xs = 2
  requires forall (i in 0 .. len xs). unknown xs.[i]
  ensures (match result with
           | Ok _ -> forall (i in 0 .. len xs). full xs.[i]
           | Err _ -> forall (i in 0 .. len xs). unknown xs.[i])
= let ms : mutable bump square = { mem = sq } in
  let mr : mutable bump rect = { mem = rc } in
  let a = make ms { side = 3 }? in
  let b = make mr { w = 2; h = 5 }? in
  xs.[0] <- widen a;
  xs.[1] <- widen b;
  Ok (total xs)

let maybe (x : box Shape) : u32
  requires unknown x
= if is_full x then area x else 0

let side (x : box Shape) : u8
  requires full x
= let b : mutable box Shape = x in
  match consume<square> b with
  | Ok v -> v.side
  | Err _ -> 0
```

`alloc`'s result is `borrowed(r) out`, memory from the region `r` that nothing else holds, and that is proved: what it returns must be apart from what `m` still holds, so a bump allocator returns the front of its memory and keeps the rest. One that kept all of `m.mem` and counted what it had lent would get a failed goal (`tests/verify/fresh_result.pia`).

A box's type parameter is `@unsized`, which lets it be a concept as well as a type. `make` fills a `box square` and a `box rect` from two bump allocators, so each allocation is visible and may fail, and `widen` turns each into a `box Shape`. `widen` is where the use check runs: the boxed type must meet `Shape`, contracts and laws included, so whatever a `box Shape` holds, `area`'s `ensures result <= 10000` is true of it, and `total`'s bound is proved through the boxes without knowing which types they hold. A module may box types as several concepts, and one type as more than one: each concept has its own `widen` and `make`, and the box the context expects says which is meant, as in `let s : box Shape = widen b` (`tests/verify/box_two_concepts.pia`). (Its `@allow(range_ensures)` keeps the bound in a contract, since a requirement whose result is a range type cannot be called through a box yet.)

Every contract says what state each box is in: `requires full x` for a box that holds a value, `ensures full ...` for one a function fills, and `requires unknown x` when the caller cannot know. Each element of a slice is a box of its own, so a slice's states are stated per element, under `forall`. A box in a record's field or a variant's payload is in no known state either, until a contract says so: `requires full h.b`, or `match f with | Found b -> full b | Missing -> true` (`tests/verify/box_stored.pia`). A call through a box needs it full, so `maybe`, which may be given an empty box, asks first with `is_full x`, a run-time test; called without that test, `area x` is a failed goal with a counterexample. `is<square> x` asks whether it holds a square. To get the value itself back, name its type: `consume<square> b` returns the square and leaves `b` empty, moved from, in the `Ok` arm, and gives `Err Mismatch` for any other type, leaving the box as it was. `take b d` moves the value into an empty `box square` `d` instead. A generic function constrained by a concept takes a box over that concept too, since `box Shape` meets `Shape` by forwarding each requirement. A requirement may also return `unit` or write what it is given, such as a filter's `narrow : (p : q) -> (xs : [u32]) -> (sel : inout mutable [bool]) -> bool`, which clears the rows of `sel` it does not keep; a call through a box then gives its `ensures`, and two calls need not agree (`tests/verify/box_effects.pia`).

There is no vtable and no hidden allocation. In compiled code a `box Shape` is one cache line, 64 bytes on x86-64 and 128 on Apple silicon: the first word is the address of a descriptor for the boxed type, which holds its size, its alignment, its drop and one entry per requirement, and a small object sits inline in the rest of the line, while one too large for it lives in a block leased from an allocator, such as `Pia.Mem.Alloc`'s heap. A call through the box is one load and one indirect call, and where LLVM can see which type a box holds, as right after `widen`, the call is direct ([codegen](codegen.md)). A box over a concept is also how an error set stays closed while one case carries an error of any type, `Cxx of box Exception` ([stdlib](stdlib.md#errors-and-scope-cleanup)). `tests/verify/box_concept.pia` has more examples, among them calls that fail, and `tests/modules/box_across.pia` boxes values across modules.


## Control flow

`if ... then ... else` is an expression. `&&`, `||` and `==>` short-circuit, so a guard protects what follows it, and a variable the right operand writes, through an `inout` argument or an assignment, keeps its old value where the right operand was skipped (`tests/verify/short_circuit_writes.pia`):

```ocaml
let starts_with_zero (xs : [u8]) : bool = len xs > 0 && xs.[0] = 0
```

`for i in lo..hi do ... done` loops over a half-open range, optionally with `step`. The loop variable's type is the smallest range holding both bounds' types, and a literal bound widens it rather than having to fit the other bound's type, so with `n : int{1..31}`, `for i in 0 .. n` gives `i : int{0..31}`. The bounds may be negative: `for i in -3..n` runs `i` from -3 up to `n - 1`, and `for d in -2..3` gives `d : int{-2..3}`. `while c do ... done` loops while `c` holds, and can carry an `invariant` and a `decreases` measure:

```ocaml
let add_rows (a : [u8]) (b : [u8]) (dst : out mutable [u8]) : unit
  requires len a = len dst && len b = len dst
= for i in 0..len dst do dst.[i] <- a.[i] +| b.[i] done

let find (xs : [i32]) (x : i32) : usize =
  let i : mutable usize = 0 in
  while i < len xs && xs.[i] <> x
    invariant i <= len xs
    decreases len xs - i
  do
    i <- i + 1
  done;
  i
```

The verifier proves each invariant on entry and after an arbitrary iteration, proves the goals in the body for every iteration where the invariant holds, and knows only the invariant after the loop. A `while` loop needs a `decreases` measure that is never negative and goes down, or its termination is not proved. Both loops above are proved, and `add_rows` becomes a NEON loop that adds 16 bytes at a time. [The verifier](verifier.md#loops) has the details.

## Contracts

A contract is a claim the compiler must prove. Pia has these today:

| Clause | Meaning |
| --- | --- |
| `requires p` | precondition: proved at every call, assumed in the body |
| `ensures p` | postcondition: proved at every return, assumed by callers; `result` is the returned value |
| `assert p` | proved at that point |
| `assume p` | assumed at that point, without proof; only in a file marked `@trusted` |
| `invariant p`, `decreases m` | on a loop: holds at every iteration, and the measure decreases |
| `old e` | in a postcondition, `e` as it was on entry |
| `forall (i in lo..hi). p`, `exists (i in lo..hi). p` | quantifiers, in contracts and assertions |

Calls are checked against contracts, not bodies. A caller proves the callee's precondition and then knows its postcondition, so proofs stay local to each function. A caller in the same module also sees the body of a pure function of scalars, one with no loop, buffer or recursion ([the verifier](verifier.md)); an importer sees only its contract, so state in the contract whatever callers need:

```ocaml
let plus (a : u8) (b : u8) : u8
  requires a + b <= 255
  ensures result = a + b
= a + b

let plus3 (a : u8) (b : u8) (c : u8) : u8
  requires a + b + c <= 255
  ensures result = a + b + c
= plus (plus a b) c
```

Arithmetic inside a contract is exact mathematics, so a contract can say `a + b` without worrying that it overflows:

```ocaml
let avg (a : u8) (b : u8) : u8
  ensures 2 * result <= a + b
= (a +| b) / 2

let below (xs : [u8]) (lim : u8) : bool
  requires forall (i in 0..len xs). xs.[i] < lim
  ensures len xs > 0 ==> xs.[0] < lim
= true
```

### Cost bounds

`costs` bounds what a function spends, and the bound is proved like any other contract ([ADR 0062](adr/0062-cost-bounds-in-contracts.md)). Each bound names its counter: `iterations` counts the iterations of the function's loops, and `calls` its calls, each of which also adds the callee's own bound at its arguments. In an invariant, `spent c` is what the function has spent on `c` so far:

```ocaml
let find (xs : [u32]) (v : u32) : usize
  ensures result <= len xs
  costs iterations <= len xs
  costs calls <= 0
=
  let i : mutable usize = 0 in
  while i < len xs && xs.[i] <> v
    invariant i <= len xs && spent iterations <= i && spent calls = 0
    decreases len xs - i
  do
    i <- i + 1
  done;
  i

let has (xs : [u32]) (v : u32) : bool
  costs iterations <= len xs
  costs calls <= 1
= find xs v < len xs
```

`has` proves its bounds from `find`'s, without looking at its loop. A function that calls one with a loop and no bound cannot bound its own cost, and that is an error that names the callee.

A counter can also be a function of the module: `costs less <= e` counts the calls of `less`, the way C++ states its complexity in comparisons. A callee that cannot call `less` at all adds nothing, whatever loops it has, so only the code on the way to `less` needs a bound:

```ocaml
let less (a : u32) (b : u32) : bool = a < b

let count_below (xs : [u32]) (v : u32) : usize
  ensures result <= len xs
  costs less <= len xs
=
  let n : mutable usize = 0 in
  for i in 0..len xs invariant n <= i && spent less <= i do
    if less xs.[i] v then n <- n + 1
  done;
  n
```

The counter can be a function parameter too, `costs p <= e`, which bounds how many times the function applies `p`, or a requirement of a concept, as in `costs less <= len xs` on a generic over `Ord t`. The bound is proved once, for any function or type, and a caller counts what it passed by its name, or `apply` for a closure or a function object:

```ocaml
let find_first (xs : [u8]) (p : u8 -> bool) : usize
  ensures result <= len xs
  costs p <= len xs
= let i : mutable usize = 0 in
  while i < len xs && p xs.[i] = false
    invariant i <= len xs && spent p <= i
    decreases len xs - i
  do i <- i + 1 done;
  i

let big (x : u8) : bool = x > 3

let first_big (xs : [u8]) : usize
  costs big <= len xs
= find_first xs big
```

An interface can state a bound as it states an `ensures`, and an importer counts the call by it without the definition. A definition that states no contract takes the interface's; one that states its own bound proves it is no larger. A concept's requirement can promise one too, as `costs calls <= 0` on a cheap `less`, and each instance's `less` proves it. `Pia.Math.Log` has the logarithms such bounds are written in, so `Pia.Core.Algo.BinarySearch`'s `lower_bound` promises C++'s "at most log2(n) + 1 comparisons" as `costs less <= Pia.Math.Log.bits (len xs)`, and `Pia.Mem.Vec`'s `push` promises the amortised bound below, with `phi v.len (len v.buf.slot)` as its potential.

A bound that uses `old` is **amortised**: it is read at the return, with `old` at entry, so it can charge a potential, a spec function of the state that a cheap call adds to and an expensive one spends. A stack that doubles when full copies every element on that push, but `2 len - cap` pays for it, so each push costs 2 plus what it takes out of `phi`, and a caller's loop keeps `spent iterations + phi` within 3 per push:

```ocaml
let stack = type { len : usize; cap : usize }

let spec phi (n : usize) (c : usize) : usize
  ensures result <= n
  ensures n = 0 ==> result = 0
= if n <= c then (if c - n <= n then n - (c - n) else 0) else 0

let push (s : inout mutable stack) : unit
  requires s.len <= s.cap && s.cap <= 1000000
  ensures s.len = old s.len + 1
  ensures s.cap = (if old s.len = old s.cap then 2 * old s.cap + 1 else old s.cap)
  costs iterations <= 2 + phi (old s.len) (old s.cap) - phi s.len s.cap
= if s.len = s.cap then
    (for i in 0 .. s.len invariant spent iterations <= i do () done;
     s.cap <- 2 * s.cap + 1);
  s.len <- s.len + 1

let pushes (n : int{0..1000}) : unit
  costs iterations <= 3 * n
= let s : mutable stack = { len = 0; cap = 0 } in
  for i in 0 .. n
    invariant s.len = i && s.len <= s.cap && s.cap <= 2 * i + 1
    invariant spent iterations + phi s.len s.cap <= 3 * i
  do push s done
```

A bound can name another function's bound, `cost of g x`, so that a caller restates no long expression: `ticks_twice` spends two calls and two runs of `ticks`, whatever `ticks`'s bound says, and its goal compares the names, never the bounds written out. Any other caller sees what `cost of ticks n` is, so a constant bound over `ticks_twice` proves too.

```ocaml
let ticks (n : u16) : u16
  costs calls <= n +| 3
= let i : mutable u16 = 0 in
  while i < n
    invariant i <= n && spent calls <= i
    decreases n - i
  do i <- i + 1 done;
  i

let ticks_twice (n : u16) : u16
  costs calls <= 2 + cost of ticks n + cost of ticks n
= ticks n +| ticks n

let ticks_few (n : u16) : u16
  requires n <= 10
  costs calls <= 29
= ticks_twice n
```

A concept's requirement can be named the same way, with no bound in the concept at all. `both` is proved once for every type, with `same`'s cost an unknown of its arguments; a caller of the u8 instance reads what the u8 `same` costs, here no calls, since it has no loop.

```ocaml
let meta Same (t : type) : concept = sig
  let same : (a : t) -> (b : t) -> bool
end

let same (a : u8) (b : u8) : bool = a = b

let both (t : type where Same t) (a : t) (b : t) : bool
  costs calls <= 2 + cost of same a b + cost of same b a
= let x = same a b in
  let y = same b a in
  x && y

let both_u8 (a : u8) (b : u8) : bool
  costs calls <= 3
= both a b
```

### Stack bounds

`costs stack <= e` bounds the bytes of stack a function needs, from its entry to the deepest point below it, its own frame included ([ADR 0119](adr/0119-coroutines-on-stacks-proved-big-enough.md)). A call gives its stack back when it returns, so the bound is on the deepest call, not the sum of them, and loops add nothing. How big a frame is only the compiled code knows, so a bound names it: `frame f` is the frame of `f`, and `cost of g x` what `g` needs.

```ocaml
let half (x : u32) : u32 = x / 2

let quarter (x : u32) : u32
  costs stack <= frame quarter + cost of half x
= half (half x)

let eighth (x : u32) : u32
  costs stack <= 256
= quarter (half x)
```

`quarter`'s bound is proved like any other contract, for every size its frames could have. `eighth`'s is a number, so the compiler checks it instead: when it writes the object it adds up the frames it laid out, inlined and spilled as they are, and refuses to write one that needs more, naming the chain of calls.

A function with no recursion needs no clause for its callers to be bounded. A recursive one counts its frames over its measure, `costs stack <= frames (n + 1) (frame visit)`, with the lemmas of [`Pia.Coro.Stack`](library.md#pia-coro-stack). A C function runs on the thread's own stack when a function with a stack bound calls it: the call crosses over and back, and counts 256 bytes. `@stack(n)` on its `extern`, which is trusted and listed by `--trust-report`, says how much it uses, and the call then runs in place. A function of another module whose interface states no bound crosses over the same way, unless it takes a function, a box, a coroutine or the `hand` of a task to write: it could then suspend the stack it is called from, and the bound is an error.

`@frame(n)` promises that a function's own frame is at most n bytes. The compiler refuses the object if it is larger, and the proof may use the number, so a bound over frames becomes one in bytes. In an interface's entry it holds for the module's importers too, and the definition must promise as much ([tests/std/frame_import.pia](https://github.com/pia-language/pia-lang/blob/main/tests/std/frame_import.pia)). That is how a caller of a recursive function gets a number, and how code finds, before it makes a stack, how large it has to be:

```ocaml
let step (x : u32) : u32 @frame(128)
  costs stack <= frame step
= x / 2

let two_steps (x : u32) : u32 @frame(128)
  costs stack <= 256
= step (step x)
```

Here 256 is proved and not only checked, since both frames are promised. For a recursion, [`Pia.Coro.Stack`](library.md#pia-coro-stack)'s `frames_within` turns `frames n (frame walk)` into n times the promise ([stack_frame](../tests/verify/stack_frame.pia)).

In code, `stack f` is the bytes of stack a call of `f` uses, a constant the compiler fills in when it has laid out the frames. `f` is a function's name, a function parameter, or a local that holds a lambda, and a function whose depth has no number, such as a recursive one, is an error. `stack f n` is for an `f` that calls a function whose bound is over its arguments: it adds the n bytes the caller has found those need. The verifier knows nothing of the value.

A call that goes somewhere the caller cannot see is bounded by what the callee promised. A function type states its bound after its result, and whatever is passed for it is held to that:

```ocaml
let apply_twice (f : u32 -> u32 costs stack <= 128) (x : u32) : u32
  costs stack <= frame apply_twice + 128
= f (f x)
```

A box over a concept works the same way: a requirement's `costs stack <= 96` bounds a call through the box, and each type's own function must meet it. Dropping a box runs the drop of whatever it holds, so a concept that is boxed on a bounded stack also says what that may use, `let drop : (x : moved t) -> unit costs stack <= 128`. A type with nothing to drop meets that as it is.

## Function values

A nameless `let` is a function literal, a lambda: there is no `fun` keyword. A parameter with a function type, `(p : u8 -> bool)`, takes a lambda or the name of a top-level function. Each call compiles to its own copy of the function with the argument called directly, so a lambda costs what writing its body in the loop would ([ADR 0044](adr/0044-function-values-and-lambdas.md)).

A lambda's body is its definition: where it is passed, the verifier knows what it computes. So `find`'s contract, which mentions `p`, means `x > 3` at this call, and the lambda needs no contract of its own:

<!-- example: find_big.pia -->
```ocaml
let find (xs : [u8]) (p : u8 -> bool) : usize
  ensures result <= len xs
  ensures result < len xs ==> p xs.[result]
= let i : mutable usize = 0 in
  while i < len xs && p xs.[i] = false
    invariant i <= len xs
    decreases len xs - i
  do i <- i + 1 done;
  i

let first_big (xs : [u8]) : usize
  ensures result < len xs ==> xs.[result] > 3
= find xs (let (x : u8) => x > 3)
```

A function type can carry a contract that names its parameters and `result`. The function that takes it may call it wherever its `requires` holds and relies on its `ensures`, and every argument is proved to meet both. A lambda may also give a result type and contracts before its `=>`:

```ocaml
let apply_twice (x : u8) (f : (y : u8) -> u8 requires y < 200 ensures result > y) : u8
  requires x < 100
  ensures result > x
= let a = f x in
  if a < 200 then f a else a

let plus2 (x : u8) : u8
  requires x < 100
  ensures result > x
= apply_twice x (let (y : u8) : u8 requires y < 250 => y + 1)
```

A function that takes nothing has the type `() -> t`, and its lambda is `let () => e`. `f ()` calls it:

<!-- example: attempts.pia -->
```ocaml
let first_or (ready : bool) (make : () -> u8) : u8
  ensures ready = false ==> result = 1
= if ready then make () else 1

let three () : u8 = 3

let a () : u8 = first_or true three
let b () : u8 = first_or true (let () => 7)
```

A function that uses its module's state cannot be passed as a function yet.

A **function object** is any record or variant whose module defines `apply` for it. Applying it, `g x`, calls `apply g x`, and it can be passed wherever a function is expected, carrying state in its fields. `Function`, a standard concept, is what all of these meet, and a generic can say so itself, `(f : type where Function f t bool)`. A name may have one overload that takes a value and one that takes a function: a lambda, a named function or a function object only fits the second, and anything else only the first.

<!-- example: find_either.pia -->
```ocaml
let meta Eq (t : type) : concept = sig
  let same : (a : t) -> (b : t) -> bool
end

let same (a : u8) (b : u8) : bool = (a = b)

let find (t : type where Eq t) (xs : [t]) (v : t) : usize
  ensures result <= len xs
= let i : mutable usize = 0 in
  while i < len xs && same xs.[i] v = false
    invariant i <= len xs
    decreases len xs - i
  do i <- i + 1 done;
  i

let find (t : type) (xs : [t]) (p : t -> bool) : usize
  ensures result <= len xs
  ensures result < len xs ==> p xs.[result]
= let i : mutable usize = 0 in
  while i < len xs && p xs.[i] = false
    invariant i <= len xs
    decreases len xs - i
  do i <- i + 1 done;
  i

let below = type { lim : u8 }
let apply (g : below) (x : u8) : bool = (x < g.lim)

let where3 (xs : [u8]) : usize = find xs 3

let first_below (xs : [u8]) (lim : u8) : usize
  ensures result < len xs ==> xs.[result] < lim
= let b : below = { lim = lim } in
  find xs b
```

A lambda lists what it **captures**, in brackets after `let`, and says how: a bare name is **copied** when the lambda is made, `borrowed x` is a shared read-only loan, and `inout x` is an exclusive loan the lambda may write. A local the body uses but does not list is an error that suggests the three forms. A module's state is captured the same way: `[st]` copies what it holds when the lambda is made ([tests/verify/lambda_state_copy.pia](../tests/verify/lambda_state_copy.pia)). While the lambda is live, a borrowed variable cannot be written, and a referenced one cannot be touched at all; its writes are seen after the lambda's last use. The lambda itself may not write what it captures `borrowed` either, by any name, also when it writes another capture ([tests/verify/lambda_borrow_beside_write.pia](../tests/verify/lambda_borrow_beside_write.pia)). A lambda with an `inout` capture has an effect, so it is never called in a contract, and it can be passed only for a parameter whose function type is written `(f : inout t -> unit)`, or for a `borrowed` reference (see below). Each lambda has its own type, a record of its captures that meets `Function`, so passing one costs what passing its captures does, and its body is still known at the call:

```ocaml
let find (xs : [u8]) (p : u8 -> bool) : usize
  ensures result <= len xs
  ensures result < len xs ==> p xs.[result]
= let i : mutable usize = 0 in
  while i < len xs && p xs.[i] = false
    invariant i <= len xs
    decreases len xs - i
  do i <- i + 1 done;
  i

let first_between (xs : [u8]) (lo : u8) (hi : u8) : usize
  ensures result < len xs ==> lo <= xs.[result] && xs.[result] <= hi
= find xs (let [lo, hi] (x : u8) => lo <= x && x <= hi)
```

```ocaml
let for_each (xs : [u8]) (f : inout u8 -> unit) : unit =
  for i in 0 .. len xs do f xs.[i] done

let count_small (xs : [u8]) : usize =
  let n : mutable usize = 0 in
  for_each xs (let [inout n] (x : u8) : unit =>
    if x < 10 && n < 65535 then n <- n + 1 else ());
  n
```

A lambda's parameter types may be left out where it is passed: they come from the parameter's function type, once the other arguments have fixed its type parameters, so `find xs (let (x) => x > 3)` with `xs : [u8]` makes `x` a `u8`. A typed lambda fixes them itself. A `let` of a lambda with untyped parameters and no captures is **generic**, like a C++ `auto` lambda: each use is an instance, proved on its own. A lambda can also take type parameters with constraints, which is proved once over them. A lambda's result type, when not written, comes from its body:

```ocaml
let meta Ord (t : type) : concept = sig
  let less : (a : t) -> (b : t) -> bool
end

let less (a : u8) (b : u8) : bool = (a < b)

let both_small (a : u8) (b : u16) : bool =
  let small = let (v) => v < 100 in
  small a && small b

let smaller (a : u8) (b : u8) : u8 =
  let min = let (t : type where Ord t) (x : t) (y : t) : t =>
    if less y x then y else x in
  min a b
```

A higher-order function can require a **law** of its function argument, such as `requires Pia.Fn.strict_weak_order less` on a sort. `Pia.Fn` defines the laws as spec functions; the function assumes the law, and each caller proves it for its argument, which for a lambda over a small type is a bit-vector fact.

A function with parameters left is a value: `below lim` passes a lambda of the rest, capturing `lim`. A function whose result is written as a function type returns the closure its body makes, and a lambda can own what it captures with `[moved t]`, after which the closure is dropped like a record holding it:

```ocaml
let below (lim : u8) (x : u8) : bool = (x < lim)

let adder (n : u8) : u8 -> u8 = let [n] (x : u8) : u8 => x +| n

let compose (f : u8 -> u8) (g : u8 -> u8) : u8 -> u8 =
  let [f, g] (x : u8) : u8 => f (g x)

let five (x : u8) : u8
  requires x < 100
  ensures result = x + 5
= let add5 = adder 5 in add5 x

let small (x : u8) : bool = let is_small = below 9 in is_small x
```

A lambda whose body moves on what it owns, such as one that consumes a `@linear` value, runs once. Calling it gives it up, as passing it `moved` does, so a second call is an error, and so is a path that never calls it or passes it on when what it owns must be consumed. A function that takes one and does not run it hands it back:

```ocaml
let ticket = type { n : u8 } @linear
let tear (t : moved ticket) : u8 = let { n } = t in n

let meta Run (f : type) : concept = sig
  let apply : (g : moved f) -> (x : u8) -> u8
end

let maybe (f : type where Run f) (g : moved f) (now : bool) : result u8 f
= if now then Ok (apply g 1) else Err g

let either (t : moved ticket) (now : bool) : u8
= match maybe (let [moved t] (x : u8) : u8 => tear t +| x) now with
  | Ok n -> n
  | Err back -> back 2
```

A top-level function is a value too, and a `let` of a function type holds a **reference** to it ([ADR 0071](adr/0071-function-references.md)). There is no address operator: the name is the value, and a reference can be copied but never makes a copy of the function. Only an instance of a generic function is a function, so its types are named, `sort<u32>`. A lambda that captures nothing is one as well. When the arrow has a contract, the function is proved against it once, where the reference is made, and every call through the reference sees only the arrow's contract, so `grow` below knows `result > x` but not that `h y` is `y + 1`:

```ocaml
let succ (x : u8) : u8 requires x < 255 ensures result = x + 1 = (x + 1)

let half (x : u8) : u8 = x / 2

let grow (y : u8) : u8 requires y < 10 ensures result > y =
  let h : (x : u8) -> u8 requires x < 100 ensures result > x = succ in
  h y

let quarter (x : u8) : u8 =
  let g : u8 -> u8 = half in
  g (g x)
```

A reference is fixed, like every binding, unless it is `mutable`. A mutable reference is rebound with `<-`, each function bound to it is proved against the arrow where it is bound, and a call through it is an indirect call that sees only the arrow's contract, whichever function it holds:

```ocaml
let succ (x : u8) : u8 requires x < 255 ensures result = x + 1 = (x + 1)

let twice (x : u8) : u8 requires x < 128 ensures result = x + x = (x + x)

let pick (op : u8) (y : u8) : u8 requires y < 100 ensures result >= y =
  let h : mutable ((x : u8) -> u8) requires x < 100 ensures result >= x = succ in
  if op = 2 then h <- twice else ();
  h y
```

The parentheses make `mutable` the reference's, not its parameter's.

A record field of an arrow type holds a reference too, so a buffer of such records is a table of functions. The field's contracts follow its arrow, and a function stored in the field, in a record literal or with `<-`, is proved against them there. A call through the field, `t.[op].f y`, is an indirect call that sees only the arrow's contract. `zeros` cannot make such a table, since no function is zero; fill it from a literal, or make it of `option op` below, which starts as `None` (`tests/verify/zero_functions.pia`). A field can also take the same field of another record of its type, which was proved when it was stored:

```ocaml
let succ (x : u8) : u8 requires x < 255 ensures result = x + 1 = (x + 1)

let add3 (x : u8) : u8 requires x < 200 ensures result = x + 3 = (x + 3)

let handler = type {
  f : (x : u8) -> u8 requires x < 100 ensures result > x;
  tag : u8
}

let run (t : [handler; 4]) (op : usize) (y : u8) : u8
  requires op < 4 && y < 100
  ensures result > y
= t.[op].f y

let install (t : inout [handler; 4]) : unit =
  t.[0] <- { f = succ; tag = 0 };
  t.[1].f <- add3;
  t.[2].f <- t.[1].f
```

A variant carries a reference the same way, as a constructor's record payload, `| Run of step` with `step` such a record. To give an arrow and its contract a name of their own, make it a type: `type` over an arrow is a new type ([ADR 0064](adr/0064-distinct-types.md)) whose contract is part of it, so `option op` is a reference with a contract that may be missing, and two arrows with different contracts are never one type. `op succ` makes an `op`, checking `succ` against the arrow there, and an `op` is called like a function:

```ocaml
let option = let (t : type) => type | None | Some of t

let succ (x : u8) : u8 requires x < 255 ensures result = x + 1 = (x + 1)

let op = type (x : u8) -> u8 requires x < 100 ensures result > x

let run (h : option op) (y : u8) : u8 requires y < 100 ensures result >= y =
  match h with
  | Some f -> f y
  | None -> y

let start () : option op = Some (op succ)
```

A function's name is never an `op` by itself: `let h : op = succ` is an error that suggests `op succ`. An arrow with no contract is a type argument as it is, so `option (u8 -> u8)` holds any function that takes every `u8`: its name goes in directly, and a function with a precondition goes in only when the precondition holds for every argument. An arrow with a contract is never a type argument; name it as a type first:

```ocaml
let option = let (t : type) => type | None | Some of t

let half (x : u8) : u8 = x / 2

let run (h : option (u8 -> u8)) (y : u8) : u8 =
  match h with
  | Some f -> f y
  | None -> y

let start () : option (u8 -> u8) = Some half
```

A parameter of a function type is inlined at each call, a specialisation per argument, because that is fast. Write it `borrowed` to take a reference instead, so the function has one instance whatever it is given, and a call through the parameter knows only the arrow's contract. A **borrowed reference** may hold a lambda that captures: it is two words, the code and the closure's address, as C++'s `function_ref` is, and the closure stays in the caller's frame for the call. Whatever is passed is checked against the arrow there:

```ocaml
let op = type (x : u8) -> u8 requires x < 200 ensures result > x

let call_op (f : borrowed op) (y : u8) : u8
  requires y < 100 ensures result > y
= f y

let succ (x : u8) : u8 requires x < 255 ensures result = x + 1 = (x + 1)

let named (y : u8) : u8 requires y < 100 ensures result > y = call_op succ y

let captured (y : u8) (k : u8) : u8 requires y < 100 ensures result > y =
  call_op (let [k] (x : u8) : u8 requires x < 200 ensures result > x =>
             if x < k then x + 2 else x + 1) y
```

A borrowed reference lasts only for the call it is passed to, so it can be called and passed on to another `borrowed` parameter of the same arrow, but not stored. It may hold a lambda that writes what it captures. A buffer the lambda captures must not overlap one the same call passes, when either may write it: the function is proved with each buffer its own. The arrow cannot say how often the callee calls it, so after the call the variables it writes are any values of their types, and the caller checks what it needs:

```ocaml
let twice (f : borrowed (u8 -> unit)) (y : u8) : unit =
  f y;
  f y

let counted (y : u8) : u32 =
  let n : mutable u32 = 0 in
  twice (let [inout n] (x : u8) : unit => if n < 1000 then n <- n + 1) y;
  n
```

In an overload set, a borrowed parameter takes a function's name or a lambda whose parameter and result types are its arrow's, so `apply_to` may have one overload taking `borrowed (u8 -> u8)` and another taking `borrowed (u16 -> u16)`; a lambda whose types are not written fits any arrow of as many parameters. A stored reference may be passed for a borrowed one of the same function type. Its address is the second word, and it is checked against the borrowed arrow where it is passed, so its own arrow's contract must give that one's:

```ocaml
let op = type (x : u8) -> u8 requires x < 200 ensures result > x

let call_op (f : borrowed op) (y : u8) : u8
  requires y < 100 ensures result > y
= f y

let succ (x : u8) : u8 requires x < 255 ensures result = x + 1 = (x + 1)
let add2 (x : u8) : u8 requires x < 200 ensures result = x + 2 = (x + 2)

let chosen (y : u8) (pick : bool) : u8 requires y < 100 ensures result > y =
  let h : mutable op = op succ in
  (if pick then h <- op add2);
  call_op h y
```

A stored reference takes integers, bools, floats, and fixed arrays and slices of them, and returns a scalar or unit, for now. At the C boundary a reference of a distinct arrow type is a C function pointer: an `extern` can take one, so C calls back into Pia, or return one of C's, and an `@abi(c)` export can take one ([codegen](codegen.md#foreign-functions)). What C does with it is trusted and listed by `--trust-report`. An `option` of a reference is one address, `NULL` for `None`, which an export and an `extern` alike take and return ([codegen](codegen.md#c-abi)). A fixed array parameter is a pointer to its first element there, so `qsort` can call a Pia comparator, and a slice parameter is that pointer and its length. Copies of a mutable reference into a local come later.

## Generators

A generator is a function that gives a sequence of values, one at a time ([ADR 0027](adr/0027-coroutines-and-race-freedom.md)). Its result type is `gen t`, and `yield e` in its body gives the next value and stops there until the next one is asked for. Its contract speaks of the whole sequence as if it were a slice: `len result` is how many values it gives, and `result.[k]` is the value at position `k`:

<!-- example: squares.pia -->
```ocaml
let squares (n : int{0..1000}) : gen u64
  ensures len result = n
  ensures forall (k in 0 .. n). result.[k] = k * k
= for i in 0 .. n
    invariant len yielded = i
    invariant forall (k in 0 .. i). yielded.[k] = k * k
  do yield i * i done

let nonzero (xs : [u8]) : gen u8
  ensures len result <= len xs
  ensures forall (k in 0 .. len result). result.[k] > 0
= for i in 0 .. len xs
    invariant len yielded <= i
    invariant forall (k in 0 .. len yielded). yielded.[k] > 0
  do if xs.[i] > 0 then yield xs.[i] else () done

let checked (n : int{0..1000}) : unit
= for (i, x) in squares n |> enumerate do assert x = i * i done

let ratios (total : u32) (xs : [u8]) : u32
= let sum : mutable u32 = 0 in
  for x in nonzero xs do sum <- sum +| total / x done;
  sum
```

In the body, `yielded` is the sequence so far. Only invariants and asserts may read it, since the compiled code keeps no such sequence. A loop that yields says in its invariant how many values it has yielded, because their number must fit in a `usize`. The body is proved once, from start to end, as if nothing stopped it. That proof holds however the generator is run, because a body may only compute and read: it may not write what its caller lent it, use module state, or call C. It must also be proved to end, so a loop with no `decreases` is a goal left open, as it is anywhere else.

A `for` loop walks a generator, and so do the stages and consumers of a [pipeline](#records), such as `take 5`, `filter p`, `enumerate` and `count`. Each value in the walk has what the generator's `ensures` says of it, which is why `total / x` above needs no check for zero. With `import Pia.Range.Laws`, a generator is a `View`, so `zip`, `first`, `any` and the rest of `Pia.Range` take one too, and a view of one can be stored or passed on.

Calling a generator runs its body up to its first `yield` and gives back a plain value, its frame: the parameters, the value it stands at, and the locals the body still needs. The frame never allocates, its size is known when the program is compiled, and a copy of it is a second generator that goes its own way. A frame made from a slice borrows it, so the slice outlives the generator, and writing to the slice ends what is known of the values still to come.

A claim the contract does not support fails in the walk:

<!-- example: countdown.pia -->
<!-- expect: fail -->
```ocaml
let countdown (n : u8) : gen u8
  ensures len result = n
= let k : mutable u8 = n in
  while k > 0
    invariant len yielded + k = n
    decreases k
  do yield k; k <- k - 1 done

let positive (n : u8) : unit
= for x in countdown n do assert x > 0 done
```

```console
$ piac --verify countdown.pia
countdown.pia:5:5: proved: the loop invariant holds on entry [presburger]
countdown.pia:7:6: proved: the number of values yielded fits in usize [presburger]
...
countdown.pia:10:27: failed: the assertion holds
  counterexample: n = 8
...
25 proved, 1 failed, 0 skipped
```

`countdown` never yields zero, but its `ensures` only gives the length. Adding `ensures forall (k in 0 .. n). result.[k] = n - k`, with the same fact about `yielded` in the invariant, proves the assert.

A module exports a generator by listing it, `let squares : (n : int{0..1000}) -> gen u64`, with its contract. As with a generic function, the interface carries the body too, so that an importer can lay out the frame, but the proof stays with the module that made it.

A generator may be generic. Its body is proved once, for every type, and each use compiles a frame for its own type:

<!-- example: repeated.pia -->
```ocaml
let repeated (t : type) (x : t) (n : int{0..100}) : gen t
  ensures len result = n && forall (k in 0 .. n). result.[k] = x
= for i in 0 .. n
    invariant len yielded = i && forall (k in 0 .. i). yielded.[k] = x
  do yield x done

let filled (w : f64) (b : bool) : unit
= for x in repeated w 3 do assert to_bits x = to_bits w done;
  for x in repeated b 5 do assert x = b done
```

A generator may borrow from several slices, and its frame is lent from all of them, so writing any of them ends what its contract says (`tests/verify/generator_two_slices.pia`). It cannot yield a value with a `drop` or a `@linear` one. A generator that must yield from inside a function it calls needs a stack of its own, which [`Pia.Coro`](library.md#pia-coro) gives it.

## Functions that wait

A function that waits stops until another one ends, and hands the thread back meanwhile. `wait (g a)` runs `g a` to its end and is its result. A function that waits is `@suspends`; so is whatever waits on it, which piac infers inside a module.

<!-- example: waits.pia -->
```ocaml
let pause () : unit @suspends ensures true = extern "pia_task_pause"

let double (n : int{0..1'000}) : u32 @suspends
  ensures result = 2 * n
= let kept : mutable [u32; 2] = [n; n] in
  wait pause;
  kept.[0] + kept.[1]

let total (count : int{0..1'000}) : u32 @suspends =
  let sum : mutable u32 = 0 in
  for i in 0 .. count
    invariant sum <= 2'000 * i
  do
    sum <- sum + wait (double i)
  done;
  sum
```

To the proof, `wait (double i)` is a call of `double`: its precondition is a goal, and its `ensures` is all that `total` learns. Nobody else can change what either of them owns or borrows while it is stopped, so what was true before the `wait` still is. [Module state](#module-state) is the exception: whoever runs meanwhile may change it, so after a `wait` only its invariant is known, and a function that waits may not borrow a slice of it. `pause` is where a task really stops, and `Pia.Task` has it: everything else stops because it waits on something that does.

Naming `double 3` without `wait` runs nothing. Given to a function that runs tasks, such as [`Pia.Task.run`](library.md#running-a-task), it is a task: a plain value, the frame of `double` and of all it waits on in one, with a size known when the program is compiled. It holds the parameters, the numbers, bools, arrays and slices that are needed after a stop, and nothing else, and it never allocates. A slice it is given stays lent until the task has ended: writing to it before then is an error. A slice of an array that the task holds itself cannot be kept across a stop, because the frame may move; take it again after the `wait`. A task is `@linear`, so it is run to its end, once. [Debugging](debugging.md#a-chain-of-waits) has a whole program that runs one, and shows a stopped task in gdb and lldb.

A module exports a function that waits with `@suspends` after its type, `let double : (n : int{0..1000}) -> u32 @suspends`, and importers trust its proof as they do any other function's. A function that waits cannot be called from C, and `wait` cannot be in a lambda or a `spread`. One that is generic or takes an `inout` parameter can be waited on, but not run as a task yet. `Pia.Task`'s `spawn` and `join` run several tasks beside each other on one thread ([library](library.md#tasks-beside-each-other)); a scheduler over several threads is [designed](concurrency.md) but not built.

## Parallel loops

`spread` is a `for` loop whose iterations run at the same time, on every core ([ADR 0060](adr/0060-spread-v0-ownership-and-runtime.md)). It is proved one iteration at a time, with one more goal at every access to a buffer the body writes: the iteration owns that cell. By default iteration `i` owns cell `i`; `@owns(buf, owner)` says iteration `b` owns the cells `c` with `owner.[c] = b` instead. No two iterations own a cell, so a proved `spread` has no data race:

<!-- example: spread.pia -->
```ocaml
let brighten (px : borrowed inout mutable [u8]) : unit =
  spread i in 0 .. len px do
    if px.[i] < 200 then px.[i] <- px.[i] + 50 else px.[i] <- 255
  done

let clear_basins (label : [usize]) (v : borrowed inout mutable [u32]) (nb : usize) : unit
  requires len label = len v
= spread b in 0 .. nb @owns(v, label) do
    for c in 0 .. len v do
      if label.[c] = b then v.[c] <- 0 else ()
    done
  done
```

A `spread` may run inside another, as when a body calls a function that spreads. The thread that comes to the inner loop starts on its iterations, and any thread that has run out of work helps.

What runs the iterations are the workers of [`Pia.Task.Crew`](library.md#green-threads-on-several-os-threads). In a task of a crew they are that crew's own, and while the task waits for the last iterations its worker runs other tasks. Elsewhere the program has a crew for this, a thread for each processor beside the one that spreads, which starts with the first spread.

Since another task may run on the same thread before a spread ends, a function may not start one while it holds the lock of a `@locked` state, nor if it uses a `@per_thread` state itself. A function that starts one through any of its calls is marked `@spreads` in its module's interface, by piac, so importers are held to the same.

A body that reads a cell another iteration writes is a race, and a failed goal:

<!-- example: blur.pia -->
<!-- expect: fail -->
```ocaml
let blur (v : borrowed inout mutable [u32]) : unit
  requires len v >= 2
= spread i in 1 .. len v do v.[i] <- v.[i - 1] done
```

```console
$ piac --verify blur.pia
blur.pia:3:29: proved: the iteration owns the cell it writes in 'v' (c = i) [presburger]
blur.pia:3:43: proved: '-' does not overflow usize [presburger]
blur.pia:3:38: failed: the iteration owns the cell it reads in 'v' (c = i)
...
4 proved, 1 failed, 0 skipped
```

Below a failed goal, piac names two iterations that meet and the cell they meet at. The cell may come from data, as in a histogram, where two pixels can fall in one bin:

<!-- example: hist.pia -->
<!-- expect: fail -->
```ocaml
let histogram (px : [u8]) (counts : inout mutable [u32]) : unit
  requires len counts = 8 && len px <= 100000
= spread i in 0 .. len px do counts.[px.[i] / 32] <- 1 done
```

```console
$ piac --verify hist.pia
hist.pia:3:38: proved: the index is within bounds [presburger]
hist.pia:3:45: proved: the divisor is not zero [intervals]
hist.pia:3:45: proved: '/' does not overflow usize [intervals]
hist.pia:3:30: failed: the iteration owns the cell it writes in 'counts' (c = i)
  counterexample: i = 66050, i' = 28760, c = 0, px.[i] = 4, px.[i'] = 4, len px = 99067, len counts = 8
  hint: iterations i = 66050 and i' = 28760 both write counts.[0]
hist.pia:3:30: proved: the index is within bounds [presburger]
4 proved, 1 failed, 0 skipped
```

An iteration may write a whole tile. piac reads which cells are whose from the indices the body writes at: `v.[k * i + j]` gives iteration `i` the cells `k * i .. k * i + k`, where `k` is a literal or a `usize` from before the loop, and `v.[i - lo]` the one cell `i - lo`. That is only a guess at who owns what, and every access is still a goal, so an index that leaves its tile fails:

<!-- example: tiles.pia -->
```ocaml
let halve_rows (px : borrowed inout mutable [u8]) (w : usize) (h : usize) : unit
  requires w <= 65536 && h <= 65536 && len px = w * h
= spread y in 0 .. h do
    let row = w * y in
    for x in 0 .. w do px.[row + x] <- px.[row + x] / 2 done
  done
```

A call in the body may be given a slice of a buffer the spread writes. The goal is then that the iteration owns every cell of the slice, so `f v.[i .. i + 1]` proves and `f v` fails. Two views of one buffer can be written side by side when they do not overlap:

<!-- example: halves.pia -->
```ocaml
let mark (v : borrowed inout mutable [u32]) (x : u32) : unit
  requires len v = 1
  ensures v.[0] = x
= v.[0] <- x

let halves (v : borrowed inout mutable [u32]) (k : usize) : unit
  requires k < 1000 && len v = 2 * k
= let lo : mutable [u32] = v.[0 .. k] in
  let hi : mutable [u32] = v.[k ..] in
  spread i in 0 .. k do
    mark lo.[i .. i + 1] 1;
    mark hi.[i .. i + 1] 2
  done
```

A spread whose iteration `i` writes only cell `i` can run on the GPU instead: `@place(gpu)` after its range moves the body into a GPU kernel, and the proof stays the same. A placed spread can fail at run time, if there is no GPU or it runs out of memory, so it is a `result` the caller handles ([D8 directions and the picture on the GPU](placed.pia.md), [ADR 0068](adr/0068-gpu-compute-through-spirv-and-metal.md)). The body may use integers and `f32`, with `+`, `-`, `*` and comparisons on floats. A float `a * b + c` rounds twice on the GPU, as it does in the proof, unless `@fp(contract)` lets the GPU fuse it. Float code that may run there is proved from the GPU's float model, which lets a subnormal be read as zero ([floats as reals](verifier.md#floats-as-reals)). On a target with no Metal, such as Linux, a placed loop is still checked and then evaluates to `Err Gpu_unavailable`. `piac --emit=msl` prints the kernel a placed spread becomes.

### Collectives

A collective is a function that every iteration of a spread calls together, once ([ADR 0086](adr/0086-spread-collectives.md)). The compiler knows no collective by name: `@collective` after a function's return type makes it one, and `@collective(xs)` names its **gathered** parameters. A gathered parameter is an array over a `range`, `xs : [t; r]` for a parameter `(r : range)`: it has a cell for each position `r.lo <= k < r.hi`, and `xs.[k]` is the cell at position `k`. At a call in a spread body, an iteration passes a `t`, as in `sum xs.[i]`, and nothing for the range: the function runs once, on every iteration's argument, iteration `i`'s at position `i`, and every iteration gets the one result. Its body is an ordinary loop, proved against its contract. `@collective` with no names gathers nothing and is a barrier: a buffer the spread writes, passed to it, is **published**, so every iteration may read any cell of it, and none may write it, until the next collective. So a stencil can run many time steps in one spread, reading its neighbours' cells after each exchange:

<!-- example: collectives.pia -->
```ocaml
let sum (r : range) (xs : [u32; r]) : u64
  @collective(xs)
  requires len xs <= 4'294'967'295
  ensures forall (k in r.lo .. r.hi). result >= xs.[k]
= let s : mutable u64 = 0 in
  for j in r.lo .. r.hi
    invariant forall (k in r.lo .. j). xs.[k] <= s
    invariant s <= (j - r.lo) << 32
  do s <- s + xs.[j] done;
  s

let exchange (b : [u32]) : unit @collective = ()

let relax (a : borrowed inout mutable [u32]) (b : borrowed inout mutable [u32]) (steps : u32) : unit
  requires len b = len a && len a <= 1000000
= let n = len a in
  spread i in 0 .. n do
    for t in 0 .. steps do
      exchange a;
      let l = if i > 0 then a.[i - 1] else a.[i] in
      let r = if i + 1 < n then a.[i + 1] else a.[i] in
      b.[i] <- l / 2 + r / 2;
      exchange b;
      a.[i] <- b.[i]
    done
  done

let share (xs : [u32]) (ys : out mutable [u64]) : unit
  requires len ys = len xs && len xs <= 4294967295
= spread i in 0 .. len xs do
    let total = sum xs.[i] in
    ys.[i] <- total - xs.[i]
  done
```

In the spread, each iteration knows its own argument's cell of the gathered array, so `sum`'s postcondition says `total` is at least `xs.[i]`, which proves the subtraction, and `sum`'s precondition is a goal on the spread's range. `Pia.Par` defines the usual collectives this way: `sum`, `least`, `most`, `any`, `every` and `exchange` ([Library](library.md)).

Every iteration must reach the same collectives in the same order, or the others would wait forever, and piac checks this as it reads the body: an `if` or `for` around a collective must have a condition or range that is the same in every iteration, computed from names bound before the spread, collective results and buffers no iteration writes, and so must every argument it does not gather. `if i = 0 then exchange a else ()` is a compile error at the collective, naming the condition. A value an iteration computes before a collective and uses after it is an error too, with a hint to keep it in a cell the iteration owns: codegen runs the code between collectives as its own parallel loop, so the join at its end is the barrier, and no new runtime is needed. A buffer the spread writes may be passed to a function only while a collective has published it, and only to a parameter the function reads (no `mutable`, `out`, `inout` or `moved`); before that, piac rejects the call, since the function could read a cell another iteration is writing. [pull_spread.pia.md](pull_spread.pia.md) passes the published loads to its `gather` this way.

An iteration knows only its own cells after a collective, which is enough for races and bounds but not for what a cell computes from its neighbours. A `for` around a collective runs in step in every iteration, so its invariants are **shared** ([ADR 0089](adr/0089-shared-loop-invariants.md)): at each collective in the loop, each iteration proves its own instance, with the others' cells forgotten, and then knows every iteration's. An invariant about the iteration's own cell then tells every iteration about its neighbours':

```ocaml
let exchange (b : [u32]) : unit @collective = ()

let counts (a : borrowed inout mutable [u32]) (b : borrowed inout mutable [u32]) (n : u32) : unit
  requires len b = len a
  requires forall (k in 0 .. len a). a.[k] = 0
= spread i in 0 .. len a do
    for t in 0 .. n
      invariant a.[i] = t
    do
      exchange a;
      b.[i] <- (if i > 0 then a.[i - 1] else t);
      assert b.[i] = t;
      exchange b;
      a.[i] <- t + 1
    done
  done
```

A shared invariant may name the spread's variable, the loop's variable and names bound before the spread, but not a value the iteration computed, which would mean something else in another iteration. [pull_spread.pia.md](pull_spread.pia.md) proves the sediment step equal to the sequential one this way.

A gathered argument that every iteration computes from shared data, such as a cell of a buffer an `exchange` has just published, is known at every position, not only the iteration's own. Then a collective can say what its gathered array holds, and what its result is exactly:

```ocaml
let exchange (b : [u32]) : unit @collective = ()

let spec upto (w : [u32]) (j : usize) : u64
  requires j <= len w && len w <= 4'294'967'295
  ensures result <= j << 32
  decreases j
= if j = 0 then 0 else upto w (j - 1) + w.[j - 1]

let add_all (r : range) (xs : [u32; r]) (w : [u32]) : u64
  @collective(xs)
  requires r.lo = 0 && r.hi = len w && len w <= 4'294'967'295
  requires forall (k in r.lo .. r.hi). xs.[k] = w.[k]
  ensures result = upto w r.hi
= let s : mutable u64 = 0 in
  for j in r.lo .. r.hi
    invariant s = upto w j
  do s <- s + xs.[j] done;
  s

let totals (a : borrowed inout mutable [u32]) (res : borrowed inout mutable [u64]) : unit
  requires len res = len a && len a <= 4'294'967'295
= spread i in 0 .. len a do
    a.[i] <- 1;
    exchange a;
    res.[i] <- add_all a.[i] a
  done
```

`add_all`'s precondition is proved because `a.[i]`, after `exchange a`, is the same expression in every iteration, so the gathered array is `a` itself; without the `exchange` it is a failed goal. `Pia.Par.sum` has the same exact contract, over its spec fold `sum_upto`, and [pull_spread.pia.md](pull_spread.pia.md) adds up what leaves the map inside its spread this way.

## Metaprograms

A metaprogram is a function marked `let meta` that runs at compile time. It takes and returns values, and code is one kind of value: `` `( ... ) `` quotes code, and `$x` splices a value into it. Whatever a metaprogram produces is type checked and proved like code you wrote.

Pia has no built-in operators. Each one is a metaprogram that gives a symbol a precedence and expands it to a function call. The prelude defines the usual ones, such as `let meta operator ( + ) : prec 6 left = let (a) (b) => `( add $a $b )`, and a program can add its own:

```ocaml
let meta operator ( ** ) : prec 8 right = let (a) (b) => `( pow $a $b )

let pow (a : u8) (b : int{0..1}) : u8 = if b = 0 then 1 else a

let times : u16 = 2 * 3 ** 1
```

A top-level call of a metaprogram is replaced by the items it returns, and `@derive(x)` on a type calls the metaprogram `derive_x`. Expansion runs to a fixed point, so a metaprogram can generate code that uses other metaprograms:

```ocaml
let meta make_byte () : item = `( let byte = u8 )

make_byte ()

let wide = type { v : byte; w : u8 } @derive(eq)
```

A metaprogram can call an ordinary function of the program. The function is proved first, then compiled for the machine piac runs on and run there, so a metaprogram gets the language's own code at native speed rather than the interpreter's. Its arguments are checked against its parameter types and its `requires`, and before it runs, its proved cost bound at those arguments is charged to the expansion's budget of a million steps, so expansion still always stops. A function with a loop states `costs iterations`, and one that recurses states `costs calls` ([cost bounds](#cost-bounds)):

```ocaml
let gcd (a : u32) (b : u32) : u32
  costs iterations <= b
  costs calls <= 0
= let x : mutable u32 = a in
  let y : mutable u32 = b in
  while y <> 0
    invariant y <= b
    invariant spent iterations + y <= b && spent calls = 0
    decreases y
  do
    let t = x % y in
    x <- y;
    y <- t
  done;
  x

let meta constant (name : string) (v : int) : item = `( let $name : u32 = $v )

constant "common" (gcd 84 36)
```

`common` is `12`. Only proved code runs at compile time: a call that reaches an `extern`, an `assume` or an unproved goal is an error that names it, and so is a call whose arguments break the `requires`. Integers and `bool` cross between a metaprogram and compiled code so far ([compile-time calls](meta.md#compile-time-calls)).

Quotes are hygienic: names a quote binds are renamed so they cannot capture yours, and free names in a quote refer to where the metaprogram is defined. [Metaprograms](meta.md) describes the interpreter, its builtins and the expansion loop.

Metaprograms also write tests. `G.cases f`, from `Pia.Test.Gen`, reads `f`'s parameter types and contract and writes, for each combination of boundary values its `requires` allows, a lemma that some result can meet `f`'s `ensures` there and a lemma that `f` does. A contract that no result can meet, such as `ensures result = a + b` on a `u8` result, fails as a *specification failure* at the inputs that break it ([tests from contracts](meta.md#tests-from-contracts)).

## Comments and literate programs

Comments are part of the program. The compiler attaches each one to the code it describes, and a doc comment, `(** ... *)`, is the documentation that hovering over a name shows in your editor:

```ocaml
(** The number of elements in one SIMD tile. *)
let tile : u32 = 16  \ a NEON register holds 16 bytes

\ Two `\` lines in a row are one comment.
\ Neither is a doc comment.
let tiles (n : int{0..4096}) : u32 = (n + 15) / 16
```

A metaprogram sees the comments too. `listing ()` gives it the program's items, and `doc x` an item's documentation, so a project can insist on documenting everything:

<!-- example: documented.pia -->
```ocaml
(** Fails unless every top-level function has a doc comment. *)
let meta require_docs () : item =
  let check (item : expr) : unit =
    if kind item = "LetItem" && doc item = "" then
      fail (concat (name item) " has no doc comment")
    else () in
  fold (let (acc) (i) => check i) () (listing ())

(** Adds one, saturating at 255. *)
let bump (x : u8) : u8 = x +| 1

require_docs ()
```

A file named `*.pia.md` is a literate program: Markdown whose fenced `pia` blocks are the code. The prose before a block is the documentation of its first item, so the page you read and the program you prove are the same file. [Metaprograms](meta.md#comments-and-literate-programs) lists the builtins, and [ADR 0029](adr/0029-comments-as-syntax-and-literate-pia.md) the rules.

## Designed but not built yet

These parts of Pia are designed, and the parser reads most of them, but `piac` does not compile them yet. [Language design](design.md) has the full picture, [Status](status.md) the order they arrive in, and [the feature index](features.md) what is built.

**`dyn`**, a tagged value whose tags the prover can enumerate:

<!-- untested: dyn is not implemented yet -->
```ocaml
let shape = type
  | Circle of f32
  | Rect of { w : f32; h : f32 }

let describe (v : dyn) : str =
  match v with
  | (x : u8)  -> "byte"
  | (x : f32) -> "float"
  | _         -> "other"
```

**Tiles.** `spread`, `@place(gpu)` and collectives (`@collective`) are built ([Collectives](#collectives)), and the sediment step runs as one spread with collectives between its waves ([pull_spread.pia.md](pull_spread.pia.md)); tiled grids with halo rows, and `@place(auto)`, which lets the compiler choose the device, are not:

<!-- untested: tiled grids and @place(auto) are not implemented yet -->
```ocaml
let sediment_step (grid : borrowed in mutable tiled<cell, 256, 256, halo = 1>) : unit
  ensures total_mass grid = old (total_mass grid) - outflow grid
=
  halo_exchange grid;
  spread tile in grid @place(auto) do
    erode_and_deposit tile
  done;
  record_outflow grid (all_reduce add (map outflow_of grid))
```

**More floats.** `f16`, and `@finite` to prove no NaN or infinity appears. (The licensed `fast f32` type, the tolerance `a ~= e within b` and float kernels proved against real arithmetic, [ADR 0038](adr/0038-float-kernels-against-real-theories.md), are built: see [Floats](#floats).) **Refinement types** such as `{ y : i32 | lo <= y && y <= hi }` and `where` invariants on values.
