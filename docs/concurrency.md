# Coroutines, tasks and race freedom

Status: accepted design, 2026-11-21 ([ADR 0027](adr/0027-coroutines-and-race-freedom.md)); section 1 amended 2026-12-06 ([ADR 0119](adr/0119-coroutines-on-stacks-proved-big-enough.md), Accepted 2026-12-07): stackful coroutines and green threads on stacks proved big enough, beside the stackless ones. Built so far: `spread`, generators, functions that `wait` (the [tour](tour.md#functions-that-wait) shows them), tasks that `spawn` and `join` others on one thread ([library](library.md#tasks-beside-each-other)), green threads on one or several OS threads, I/O, locks, channels and the search over every order of a function's threads; [the plan](#implementation-plan) has the state of each step. On one thread, `spawn` takes the call to run, `spawn (g a)`, and gives a handle that keeps what the task borrows lent, so it needs no scope and no closure. Code blocks show designed syntax.

[ADR 0014](adr/0014-concurrency-model.md) made Pia concurrent by default, with `spread` loops, collectives, task graphs and futures. It settled one question about safety: tiles are `moved` to workers, so they cannot race. This page designs the rest:

1. **Coroutines and lightweight tasks**, so a program can have many thousands of concurrent activities, such as I/O, pipelines and the task graph for flow accumulation, without one OS thread each.
2. **Locking, synchronisation and communication primitives**: mutexes, atomics, channels, barriers and friends.
3. **A prover that answers "could access to this resource race?"** for every piece of shared state, and refuses to compile the program when it cannot prove "no".
4. **How the answers reach proof certificates** ([ADR 0024](adr/0024-published-proof-certificates.md)), so a library's concurrency guarantees cross module and binary boundaries.

The rule from [ADR 0004](adr/0004-strongest-guarantee-by-default.md) applies throughout. An unproved race is an unproved obligation, so it is a compile error unless `--allow-unproved` names it.

## Summary of the choices

Each choice has a recommendation. The alternatives are below in each section.

| # | Question | Recommendation |
| --- | --- | --- |
| 1 | Stackless coroutines or stackful green threads? | **Both** ([ADR 0119](adr/0119-coroutines-on-stacks-proved-big-enough.md)): stackless frames of known size for generators and `@suspends` functions, and stacks of their own, lent by a stack allocator and sized by a proved `stack` bound, for green threads and coroutines that suspend deep in callees. The runtime holds the slots values pass between stacks through. Green threads are tasks on a scheduler written in Pia |
| 2 | Structured or detached tasks? | **Structured**: a task handle is `@linear` and must be joined inside the `scope` that spawned it |
| 3 | How is suspension visible? | **`@suspends` effect**, inferred inside a module and written in exported interfaces. Two keywords: `wait` and `yield` |
| 4 | How is race freedom proved? | **Permissions first**: ownership and borrows in the type checker, disjointness by Presburger (FPL) and Z3, and the **model checker** only for what types cannot express (the primitives themselves, protocols, deadlock) |
| 5 | How do locks work? | **A lock owns its data** (`mutex<T>`), with a **lock invariant** and a **static level**. Levels must increase, which rules out lock-order deadlocks at compile time |
| 6 | Which memory orders for atomics? | **`seq_cst`, `acquire`, `release` and `acq_rel`** are checked from day one. `relaxed` was to be an unproved obligation until the model checker supported RC11. [ADR 0052](adr/0052-atomics.md) models RC11 from the start, so `relaxed` is proved like the other orders |
| 7 | How are deadlocks in channel communication (CSP) found? | **A deadlock goal for every scope**: a forest-shaped channel topology is proved by a lemma, protocols inferred per channel end are checked for compatibility and matched against proved patterns (pipeline, worker pool, request and reply), and the model checker searches the rest for any set of tasks blocked forever |
| 8 | What does an unproved race or deadlock do? | **Compile error**, with the accesses or blocked tasks and a witness. `--allow-unproved=race:...` or `deadlock:...` accepts it, records it in the certificate as trusted, and recommends a TSan build |

## 1. Coroutines on stacks of their own

A **coroutine** is a function that can suspend and later resume. A **task** is a coroutine that a scheduler runs. Pia's "green threads" are tasks: many of them run on a few OS worker threads.

There are two ways to build them:

| | Stackless (C++20, Rust `async`, Kotlin, Swift) | Stackful (Go, Erlang, Java virtual threads, Lua) |
| --- | --- | --- |
| What suspends | one function frame, which the compiler turns into a state machine | a whole call stack, switched by the runtime |
| Memory per task | the frame: a size known at compile time | a stack: guessed, grown, or segmented |
| Calling a suspending function | only from another suspending one ("function colouring") | from anywhere |
| Foreign code on the stack | never across a suspension | possible, and unsafe if foreign code keeps pointers into the stack |

This page first chose stackless coroutines only, because a stack's size was "a proof goal Pia cannot discharge in general". [ADR 0119](adr/0119-coroutines-on-stacks-proved-big-enough.md) discharges it, and Pia has both kinds. Stackless frames, with a size known at compile time, serve generators and `@suspends` functions whose suspensions are all in their own body. Generators are built ([tour](tour.md#generators)): a generator's frame is a plain value that never allocates, which piac splits out of the body itself, after the proof. Stackful coroutines and green threads serve code that suspends deep in its callees, and their stacks are not guessed, grown or segmented: their size is proved.

- **A stack is a lease from a stack allocator.** `Pia.Coro.stacks` is a freeing allocator ([ADR 0100](adr/0100-freeing-allocators.md)) over the default page heap. A coroutine's handle owns its stack as a `@linear` lease and gives it back when the coroutine finishes or is cancelled. Inside the stack, each call takes a frame from the top and its return gives it back. The stack never moves, so a borrow into a frame stays valid across a suspension.
- **Its size is a proved bound.** `costs stack <= e` ([ADR 0062](adr/0062-cost-bounds-in-contracts.md)) bounds a function's deepest point in bytes, over spec constants `frame f`. Without recursion it is inferred; a recursive function states it over its `decreases` measure, as `height t * frame visit`. `make` and `spawn` evaluate the bound with the coroutine's arguments and take a block of that size, so a small generator gets a small block from a slab span and a deep recursion gets a stack sized for its input.
- **The frame sizes are checked in the object.** piac reads each function's frame size from LLVM's code generator, walks the object's call graph (inlined code counts in the frame it was inlined into), and evaluates every proved bound with the measured frames. Signals run on a per-worker alternate stack, so they are never charged to a coroutine.
- **The runtime holds the slots.** Values pass between stacks only through slots held by the runtime, outside every stack, as blocks of a pool that refines the same `Blocks` theory as the allocators. `resume g v` moves `v` in, `yield y x` moves `x` out, and each slot holds a value exactly once. The only references that cross stacks are loans with a proved end: a task borrowing from the scope that spawned it (which joins it), and a coroutine yielding a loan of its own memory, which ends at the next `resume`.
- **The switch is a Pia function lowered per target** through `@lower`: it saves and loads the callee-saved registers and the stack pointer, about twenty instructions on x86_64 and on arm64, listed as a trusted lowering until it is proved against an ISA model.
- **Foreign code runs on the worker's own stack.** A foreign call switches to the OS thread's stack and back, unless its extern states a trusted `@stack(n)`. No foreign frame is on a stack at a suspension.
- **A capability marks a deep suspension.** A function that may switch stacks takes a `yielder t` (a coroutine's) or a `fibre` (a green thread's), or passes one it was given. It is an ordinary function with no rewrite, so a suspension in any callee costs only an argument. `@suspends` keeps marking stackless functions, and a green thread may `wait` on one.

A stackful coroutine whose stack bound is not proved is a compile error. `Pia.Coro.on_big_stack n f x` runs one call with no bound on a stack of its own, behind a guard page, as a trust item.

### Syntax

Two keywords, both single imperative words: `wait` suspends until a task or operation completes, and `yield` suspends a generator with a value: `yield x` in a stackless generator's own body, or `yield y x` to hand `x` to a stackful coroutine's yielder `y` from any depth. Everything else is library code.

```ocaml
import Pia.Task { scope, spawn, join }
import Pia.Io   { conn, read }

(* A suspending function. @suspends is inferred inside the module, and must
   be written when the function is exported. *)
let read_exact (c : borrowed inout conn) (dst : borrowed out mutable [u8; n]) : result<unit, io_error> @suspends
= let mutable got = 0 in
  while got < n
    invariant 0 <= got && got <= n
    decreases n - got
  do
    match wait (read c dst.[got .. n]) with
    | Ok 0   -> return (Err Eof)
    | Ok k   -> got <- got + k
    | Err e  -> return (Err e)
  done;
  Ok ()

(* A stackless generator: yields each row, suspends between them. *)
let rows (img : borrowed [u8]) (w : usize) (h : usize) : gen [u8]
  requires w <= 64 && h <= 64 && len img = w * h
= for y in 0 .. h invariant len yielded = y do
    yield img.[y * w .. (y + 1) * w]
  done

(* A stackful generator, on its own stack: yields each key of a tree in order. The
   recursion states its stack bound over its measure; make evaluates it for
   t and takes a stack of that size. *)
let rec visit (t : borrowed in tree) (y : borrowed inout yielder u32) : unit
  costs stack <= height t * frame visit
  decreases t
= match t with
  | Leaf -> ()
  | Node (l, k, r) -> visit l y; yield y k; visit r y

let keys (t : borrowed in tree) : result (coro u32 unit) oom =
  Pia.Coro.make (let (y) => visit t y)
```

`resume g` returns `Yielded k` or `Done ()`. The yield happens two calls deep in `visit`, which a stackless coroutine could not do without making `visit` itself a coroutine. The `rows` generator above stays stackless, since its only `yield` is in its own body.

### Worked example: a streaming parser that backtracks

Dean (2026-12-07): "The canonical reason for mixing stackful and stackless coroutines is parsing with backtracking and resumption." This example parses statements that arrive over a socket in chunks of any size, in a grammar that needs backtracking. It uses each kind of coroutine where the other would be wrong.

The grammar is a parsing expression grammar. `/` is ordered choice: try the left alternative, and if it fails, go back and try the right one.

```text
program := stmt*
stmt    := assign / call          (both start with an identifier)
assign  := ident '=' expr ';'
call    := ident '(' args? ')' ';'
args    := expr (',' expr)*
expr    := term (('+' / '-') term)*
term    := number / ident / '(' expr ')'
```

`stmt` cannot decide between `assign` and `call` until it has read past the identifier, which may be any length and may be split across two network reads. If `assign` fails at `(`, the parser must go back to the start of the identifier and try `call`. `expr` nests through `(`, so the parser recurses as deeply as the input nests.

**Four pieces, and which kind each one is:**

| Piece | Kind | Why |
| --- | --- | --- |
| The connection handler | green thread (stackful, a `fibre`) | it parks on the socket's reads, which are senders (ADR 0106), and runs one per connection |
| The parser | stackful coroutine (`Pia.Coro.make`) | it runs out of input deep inside `expr`'s recursion, and must suspend there and resume there with the next chunk |
| The lexer | stackless generator (`gen token`) | it suspends only in its own loop, its frame is a few words, and backtracking throws one away and starts a fresh one at a mark |
| The input | a rope of chunks with marks (ADR 0114) | it keeps the bytes from the oldest live mark on, and nothing older |

```ocaml
import Pia.Coro { yielder, make, resume, Yielded, Done }
import Pia.Task { fibre }
import Pia.Io   { conn, read }
import Pia.Text { rope, mark, reset, commit }

let feed  = type | More of moved rope_chunk | Eof     (* driver to parser *)
let event = type | Need | Stmt of moved stmt          (* parser to driver *)

(* Stackless. Tokens from position `at` of the input seen so far. When a
   token runs past the end of what has arrived, it yields Short and keeps
   the partial token in its frame; stepping it again after more input
   arrives carries on from there. *)
let lex (inp : borrowed in rope) (at : pos) : gen lexed = ...

(* The parser's state: the input, the lexer's frame, and the depth limit. *)
let parser = type { inp : rope; lexer : gen lexed; max_depth : u32 } @linear

(* The next token. If the lexer is short of bytes, the whole parse suspends
   here, however deep in expr it is, and the driver resumes it with more. *)
let next (p : borrowed inout parser) (y : borrowed inout yielder event feed) : result token syntax
= loop
    match step p.lexer with                    (* resume the stackless lexer *)
    | Token t -> return (Ok t)
    | Short ->
      match yield y Need with                  (* switch to the driver's stack *)
      | More c -> append p.inp c               (* the lexer's frame carries on *)
      | Eof -> close p.inp

(* Ordered choice with backtracking. A mark is @linear: it keeps the input
   from its position, and must be committed or reset on every path. *)
let stmt (p : borrowed inout parser) (y : borrowed inout yielder event feed) : result stmt syntax
= let m = mark p.inp (position p.lexer) in
  match assign p y 0 with
  | Ok a -> commit p.inp m; Ok (Assign a)
  | Err _ ->
    p.lexer <- lex p.inp (reset p.inp m);      (* drop the lexer frame, start one at the mark *)
    match call p y 0 with
    | Ok c -> Ok (Call c)
    | Err e -> Err e

(* Recursion bounded by the depth limit, so the parser's stack is too. *)
let rec expr (p : borrowed inout parser) (y : borrowed inout yielder event feed) (d : u32) : result expr syntax
  requires d <= p.max_depth
  costs stack <= (p.max_depth - d + 1) * (frame expr + frame term)
  decreases p.max_depth - d
= ...   (* a '(' at depth max_depth is Err TooDeep, never a deeper call *)

(* The parse: committed statements go out one at a time. *)
let program (p : moved parser) (y : borrowed inout yielder event feed) : result unit syntax
= while not (at_end p) do
    let s = stmt p y ? in
    yield y (Stmt s)
  done;
  Ok ()

(* The connection handler: a green thread. It parks on the socket, and
   resumes the parser with each chunk. *)
let serve (c : moved conn) (f : borrowed inout fibre) (h : borrowed inout handler) : result unit failure
= let p = new_parser 64 ? in                   (* at most 64 levels of nesting *)
  let g = make (let (y) => program p y) ? in   (* a stack sized for 64 levels *)
  let mutable next_feed = Eof in               (* the first resume's value is ignored *)
  loop
    match resume g next_feed with
    | Yielded Need -> next_feed <- (match wait f (read c) ? with | Some chunk -> More chunk | None -> Eof)
    | Yielded (Stmt s) -> run h s; next_feed <- Eof
    | Done r -> return r
```

**How it runs.** The handler resumes the parser. The parser calls `stmt`, `assign`, `expr`, `term`, and `next` asks the lexer for a token. The lexer runs out of bytes in the middle of an identifier and yields `Short`. `next` yields `Need`, which switches from the parser's stack back to the handler's, with every frame of the recursion left where it is. The handler parks its green thread on the socket. When bytes arrive, the scheduler wakes the handler, which resumes the parser with `More chunk`. `next` appends the chunk and steps the lexer, which finishes the identifier it had started. If `assign` then fails at `(`, `stmt` resets to its mark: the rope still holds the identifier's bytes, so a new lexer frame starts at the mark and `call` reads the same identifier again.

**Why both kinds are needed:**

- **The parser must be stackful.** Stackless, every parsing function would be a `@suspends` state machine, so every level of `expr` would be a heap frame and every call an await. The recursion would be written as code that drives coroutines, not as a parser.
- **The lexer should be stackless.** Backtracking needs the lexer's state at an earlier position. A stackless lexer's state is a small frame that is a function of the input and a position, so going back means dropping one frame and starting another at the mark. A stack cannot be copied or rewound, because frames hold addresses into it, so a stackful lexer would need its own stack to be thrown away and a new one made at every reset.
- **Backtracking is data, not continuations.** Pia's continuations are one-shot: a stack resumes once from where it stopped. Backtracking goes through marks, which are values the proof can see, and that is what makes it provable.

**What is proved:**

- **The parser's stack** is bounded by its depth limit: `make` evaluates `(64 + 1) * (frame expr + frame term)` plus `stmt`'s and `next`'s frames, and takes a stack of that size. Input nested deeper than 64 is `Err TooDeep`, never an overflow.
- **Every mark ends.** Marks are `@linear`, so each one is committed or reset on every path, including through `?`. The rope keeps only the bytes from the oldest live mark on, so after each committed statement it gives back every chunk before it. With a lookahead limit, `mark` requires the bytes held to stay under it, and the memory per connection is bounded.
- **Chunking does not change the parse.** The lexer's specification is over all the bytes received so far, and a lemma says that stepping it across `append` gives the same tokens as lexing the joined bytes. So the statements are the same however the network splits the input.
- **Resetting restores the lexer exactly.** A lexer frame started at a position is determined by the input and that position, so `reset` gives the same tokens the first try saw.
- **No speculative output escapes.** A statement is yielded only after its choice commits. A failed `assign` yields nothing.
- **Handoffs are exactly once.** Chunks are `moved` into the parser through its in-slot, and statements `moved` out through its out-slot (ADR 0119, section 4). The yielder is pinned to the parser's stack, so no other stack can make it yield.
- **The handler makes progress.** Each segment between suspensions terminates, so the scheduler runs every connection's handler in turn.

### Worked example: a game engine whose epochs resolve fibres against one canonical state

Dean (2026-12-07): "Another is a game engine with epochs and each epoch has fibres all representing multiplayer actions that get resolved against a canonical game state." Each epoch, a tick of the simulation, runs one fibre per player action. The fibres read the canonical state of that epoch, which nobody may change while they run. Each produces intents. When every fibre has finished its part of the epoch, a resolver applies the intents in a fixed order and makes the next epoch's state.

**The pieces, and which kind each one is:**

| Piece | Kind | Why |
| --- | --- | --- |
| A player's action | green thread (stackful, a `fibre`) | action scripts are straight-line code that waits deep in helpers: `walk_to` waits for the next epoch inside its loop, `attack` waits on an animation, and a script may wait on that player's network input |
| Small per-entity effects (a cooldown, an easing curve, a particle burst) | stackless generators | thousands of them, each a few words of frame, stepped once per epoch, suspending only in their own loop |
| The canonical state | a value shared read-only for the epoch | every fibre borrows it `fixed`, so no fibre writes it and they cannot race |
| Intents | values moved into each fibre's slot | each fibre writes only its own, so the order the fibres ran in cannot change what they wrote |
| The resolver | ordinary code, or a `spread` over disjoint regions | applies the epoch's intents in a canonical order, then the loans of the old state end |

```ocaml
import Pia.Task { fibre, scope, spawn, join }

let intent = type | Move of player * cell | Take of player * item | Hit of player * player * u32

(* One epoch: spawn an action fibre per player's command, give each a
   read-only borrow of the state, join them, and resolve. *)
let epoch (s : borrowed inout world) (cmds : borrowed in [command]) : unit
= let intents = scope (let (sc) =>
      let ts = map cmds (let (c) => spawn sc (let (f) => act (fixed s) c f)) in
      map ts join)                              (* one-epoch actions end here *)
  in
  resolve s (sort_by canonical intents)         (* the only write to the state *)

(* A player's action: ordinary code that suspends anywhere. *)
let act (s : borrowed fixed world) (c : command) (f : borrowed inout fibre) : [intent]
= match c with
  | Goto (p, target) -> [Move (p, step_towards s p target)]
  | Grab (p, i) -> if reachable s p i then [Take (p, i)] else []
  | Duel (p, q) ->
    let swing = wait f (animation p Swing) in   (* parks this fibre only *)
    [Hit (p, q, damage s p q swing)]

(* Applies intents in canonical order. Two players taking one item: the
   first in order takes it, and the second's intent is void. *)
let resolve (s : borrowed inout world) (xs : borrowed in [intent]) : unit
  requires sorted canonical xs
  ensures conserved (old s) s                   (* no item made or lost *)
  ensures forall (p in players s). hp s p <= max_hp
= ...
```

**Actions that last several epochs.** A `walk_to` that takes ten epochs is a fibre in the game's outer scope, not the epoch's. It waits for the next epoch inside its loop, and hands each epoch's intents through its slot before it parks, so the resolver sees them with the rest. At the boundary its borrow of the old state must end, because the resolver is about to write that state. ADR 0103 says a write to the lender ends its loans, so the fibre cannot keep a reference into the old state across the boundary: it is resumed with a fresh borrow of the new one and re-reads where it is. The proof makes stale reads of last epoch's world a compile error, not a desync.

**What is proved:**

- **No races, without locks.** Every fibre borrows the state `fixed` and writes only its own intents, so the race proof (section 3) settles every pair of accesses by permissions alone. Fibres run in parallel on every worker.
- **The result is independent of scheduling.** Intents are moved out of disjoint slots and sorted by a canonical key before resolution, so the next state is a function of the old state and the commands. Every client in a lockstep game computes the same state, and a replay gives the same game. The deterministic scheduler mode tests it, and the proof does not depend on it.
- **The resolver keeps the game's invariants.** `resolve`'s contract states them: items are conserved, health stays in range, two intents for one item give it to the first. They are proved once, for every order of intents.
- **No stale state.** A fibre that spans epochs cannot hold a borrow of the old state across the boundary.
- **Each epoch ends.** Every segment of a fibre terminates, and the epoch's scope joins or parks every fibre at the boundary, so the barrier is always reached. A frame budget is an opt-in `costs` bound on each action's segment.
- **Small stacks.** Each action's stack is sized by its proved bound, so ten thousand actions cost ten thousand small blocks, not ten thousand 64 KiB stacks.

**Rollback netcode is the limit.** A stack cannot be copied, so a fibre suspended across an epoch cannot be snapshotted and re-run from an earlier epoch when a late input arrives. A rollback game keeps an action's state across epochs as data in the canonical state (`walking: target, 7 epochs left`), and its fibres end at every boundary. The epoch's `scope` can require that (`scope_within_epoch`), so rollback safety is proved, not a convention. This is the same lesson as the parser's marks: what must be rewound is data, never a stack.

### Worked example: a genetic algorithm over a mesh of machines, searching for proved optimisations

Dean (2026-12-07): "Genetic algorithms over a distributed pool of workers over the network with generational migration and resampling. Think about supercompilation and using multiple machines in a mesh for distributed genetic algorithms for random exploration of potential optimisations."

**What is being searched.** An individual is a recipe for optimising a Pia program: a supercompilation configuration (how far to unfold calls and drive them on known values, where to generalise, when the whistle blows), a `@schedule` transform script (tile sizes, unrolling, vector width, fusion; ADR 0065), and a sequence of proved rewrites. Its fitness is what the optimised program costs on a corpus of benchmarks. A random search over such recipes finds optimisations nobody wrote by hand, and the danger of random search is that it also finds wrong ones. Here it cannot: **every candidate is proved to refine the original program before it is measured** (the refinement goal of ADR 0065, as `f'lowered` is proved today). The search is random; what it keeps is correct.

**The island model.** Each machine in the mesh runs an island: a population that evolves on its own. Every few generations an island sends copies of its best individuals to its neighbours and takes in theirs. Migration spreads good recipes without making the islands converge too early. Resampling re-measures individuals whose fitness is too close to call, because wall-clock times are noisy.

| Piece | Kind | Why |
| --- | --- | --- |
| An island's generation loop | green thread | it waits on evaluations, on migration links and on timers |
| Evaluating one candidate | green thread per candidate | build, prove, run the corpus, measure: each step waits on a subprocess, a proof or a remote worker, deep inside helpers |
| Mutation and crossover | stackless generators | each yields children from a seeded random stream, suspending only in its own loop; thousands are cheap |
| A migration link to a neighbour | green thread per link | sends emigrants and receives immigrants over the network, as senders on io_uring or kqueue (ADR 0050) |
| Resampling | green thread | re-measures the individuals whose confidence intervals straddle the selection cut |

```ocaml
import Pia.Task { fibre, scope, spawn, join }
import Pia.Chan { offer, drain }

(* One generation on one island. Generations are epochs, as in the game
   engine: candidates are evaluated against a population that nothing
   writes until every evaluation has finished. *)
let generation (isl : borrowed inout island) (f : borrowed inout fibre) : unit
= let children = take isl.pop_size (breed (fixed isl.pop) isl.seed) in   (* stackless *)
  let scored = scope (let (sc) =>
      let ts = map children (let (c) => spawn sc (let (g) => evaluate c isl.corpus g)) in
      map ts join) in
  let immigrants = drain isl.inbox in             (* whatever has arrived; never waits *)
  isl.pop <- select isl.pop_size (merge isl.pop scored immigrants);
  resample isl f;
  if isl.gen % isl.migrate_every = 0 then
    for n in isl.neighbours do offer n.link (best isl.migrants isl.pop) done;   (* never blocks *)
  isl.gen <- isl.gen + 1

(* A candidate is measured only once it is proved. An unprovable recipe is
   unfit, never run. *)
let evaluate (c : moved recipe) (corpus : borrowed fixed corpus) (g : borrowed inout fibre) : scored
= match wait g (prove_refines c) with           (* piac, offloaded: @blocking *)
  | Err _ -> unfit c
  | Ok prog ->
    let counts = wait g (run_counted prog corpus) in    (* instructions: deterministic *)
    let times  = wait g (run_timed prog corpus 5) in    (* wall clock: noisy, 5 samples *)
    score c counts times
```

**What is proved:**

- **Every survivor is correct.** `select` only ever sees individuals whose program was proved to refine the original. A recipe that miscompiles cannot win, because it is never measured.
- **Elitism holds.** `select` keeps the best `k` by measured fitness, so an island's best fitness never gets worse from one generation to the next. It is in `select`'s contract.
- **Memory is bounded.** Populations have a fixed size, genomes a bounded length, and each link's channel a fixed capacity, so an island's memory does not grow with the run.
- **The mesh cannot deadlock.** A mesh is not a forest, so the forest lemma (section 5) does not apply. But no island ever waits on a neighbour: `offer` drops a migrant when the link is full, and `drain` takes what has arrived without waiting. The protocol checker matches that pattern, so the deadlock goal is proved for any mesh shape. A neighbour that dies only stops sending.
- **Migration is exactly once per copy.** A migrant is serialised into the link and moved out on the other side. The sender keeps its own copy in its population.
- **Evaluations do not race.** Each candidate's fibre reads the corpus `fixed` and writes only its own score. Builds and runs are separate processes.
- **Stacks are small.** Each evaluation fibre's stack is sized by its bound, so an island can evaluate thousands of candidates at once.

**Fitness follows ADR 0099: counters decide, clocks break ties.** Instruction counts and proof costs are deterministic, so they need no resampling. Wall-clock times are noisy, so they are sampled and compared by confidence interval, and `resample` re-measures only the individuals near the cut. A recipe never wins on a clock alone.

**Reproducibility.** Each island's random stream is seeded by island and generation, so one island replays exactly. Asynchronous migration depends on network timing, so a whole run is reproducible from its seeds plus its migration log, which records each immigrant and the generation it joined. A synchronous mode, where every island migrates at the same generation boundary, is reproducible from the seeds alone, at the cost of the slowest island setting the pace.

**Optimise on principle.** A recipe found by search must help every program it applies to, not one benchmark. So fitness is measured on a training corpus and a recipe is kept only if it also improves a held-out corpus. What the search finally produces is not a binary but a proved, general rewrite or schedule, proposed as its own pull request with its measurements and build times beside them.

### Tasks are structured

`scope` opens a region. `spawn s f` starts `f` as a task in scope `s` and returns a `task<T>`, which is `@linear` ([stdlib.md](stdlib.md#7-linear-resources-and-memory)). It must be consumed by `join` (or `wait`) before the scope ends, so no task outlives the scope that started it. This is structured concurrency, as in Trio's nurseries, Kotlin's `coroutineScope`, Swift's task groups and Rust's `thread::scope`.

```ocaml
let total (xs : borrowed in [i64; n]) : i64 @suspends
  requires n >= 2
= scope (let (s) =>
    let lo = spawn s (let () => sum xs.[0 .. n / 2]) in
    let hi = spawn s (let () => sum xs.[n / 2 .. n]) in
    join lo + join hi)
```

Structure buys two things for proofs:

- **Tasks may borrow from their parent.** Both tasks above borrow `xs`, because the scope cannot end while they run. Without structure, everything a task touches would have to be `moved` or reference-counted.
- **Arenas and regions nest.** An arena region ([stdlib.md](stdlib.md#7-linear-resources-and-memory)) that encloses a scope encloses all its tasks, so a coroutine may hold arena borrows across suspension points.

**As built**, there are two ways. `spawn` gives a `@linear` handle for one task, whose `join` gives its result with its contract ([library](library.md#tasks-beside-each-other)), and [`Pia.Task.Scope`](library.md#any-number-of-tasks) is one `@linear` handle for any number of tasks that return nothing: `start s (g a)` and `wait (close s)`. Its tasks' memory comes from the default heap, or from the allocator that `make_in` is given. [`Pia.Task.Crew.Frames.Scope`](library.md#functions-that-wait-in-a-crew) is the same for the workers of a crew. Neither takes a closure as the sketch above does, since the loan of what a task borrows lasts as long as the handle.

Detached ("fire and forget") tasks are not in the first version. A long-lived service is a scope at the top of `main`. If they are added later, a detached task must own everything it touches (`moved`, no borrows) and is a `Sendable` value (section 3).

**Cancellation** is cooperative and explicit in the first version: tasks borrow a token, `Pia.Task.Cancel.token`, and operations that take one return `Err Cancelled` once it is cancelled ([built](library.md#cancelling-a-task)). Implicit cancellation at every `wait` interacts with `@linear` resources (a cancelled task must still consume its file descriptors), so it waits for experience with the explicit form.

### Errors and cleanup in tasks

Error propagation and scope cleanup are designed separately (ADR 0028, in review). The design here relies on four of its rules:

- `?` never crosses a task boundary. Inside a spawned closure it ends that task, and the error comes back from `join`.
- Inside a `lock` body, `?` leaves the closure, the lock is released, and the error is the closure's result.
- A `scope` that exits early first joins (or cancels, then joins) every child still running, and only then runs the parent's defers, because children may borrow from the parent.
- Drops and defers never suspend and never acquire a lock, so they cannot break the lock-level order.

### Calling suspending code from ordinary code

`Pia.Task.run (f : () -> T @suspends) : T` starts a scheduler, runs `f` to completion, and returns. `main` may itself be `@suspends`, in which case piac calls `run` for it, where the program imports `Pia.Task`. A non-suspending function cannot `wait`.

Overloads of one name may differ in it: `step (n : u32)` may be an ordinary function and `step (b : bool)` one that waits, and an interface says `@suspends` on the second entry alone. The arguments' types choose one, and piac then holds the call to it: `wait` on one that waits, and none on one that never does. `run (step true)` runs the one its arguments choose as a task, if every overload waits. One that has an overload that never waits needs a name of its own to be run as a task.

Generic code that takes a function, such as `map`, should work for both colours. That needs effect polymorphism over `@suspends` in generics ([ADR 0009](adr/0009-generics-concepts-adapters.md)), which is designed with M9. Until then, the library has `map` and `map_wait`.

### Blocking calls

A foreign call that blocks, such as `read` on a pipe or a long `fsync`, would stall a worker thread and every task queued on it. Foreign declarations ([stdlib.md](stdlib.md#8-posix-trusted-declarations-and-typed-wrappers)) say so with `@blocking`. Calling a `@blocking` function from `@suspends` code is an error unless it goes through `Pia.Io.Offload.offload`, which runs it on a separate blocking pool and suspends until it returns. This is Tokio's `spawn_blocking` and Go's handoff of a blocked `M`, made a compile-time rule.

**As built** so far (#79): `@blocking` on a foreign declaration, the mark it gives each function that reaches one in an interface, and the error in a function that waits ([codegen.md](codegen.md)). `@allow(blocking)` on the function that waits accepts the call. A function that is lent a green thread's `fibre`, `hand` or `local` is refused the call too, by `@waits` on their types (#986), and `Pia.Task.Crew.Offload` is the pool for tasks of several workers ([library](library.md#work-that-blocks-a-crew)). `Pia.Io.Offload` is the pool for one loop's tasks ([library](library.md#work-that-blocks)): it belongs to one loop, starts its threads as jobs need them up to a limit, and each tells the loop through a socket that its job is done.

### The scheduler is Pia

The scheduler lives in `Pia.Task`, written in Pia over the core ([ADR 0023](adr/0023-minimal-core-self-hosted-stdlib.md)):

- **Workers**: one OS thread per performance core (`sysctlbyname`), from `Pia.Sys.Thread`.
- **Queues**: a work-stealing deque per worker, a ring that its owner puts tasks in at the back and any worker takes from at the front, written in Pia over `atomic<T>` ([`Pia.Task.Deque`](library.md#the-system-and-the-gpu), built) and to be proved for any number of workers by the model checker (section 4). Tasks from outside the workers, and those that a deque has no room for, go to one queue that all share ([`Pia.Task.Shared`](library.md#the-system-and-the-gpu), built).
- **Idle workers** sleep, and a new task wakes one of them, unless a worker hunts for tasks already ([`Pia.Task.Idle`](library.md#the-system-and-the-gpu), built). A worker that finds a task while others sleep wakes the next one if there are more.
- **I/O**: `Pia.Io` wraps `kqueue`/`kevent` on macOS (epoll or io_uring on a later Linux port). A task that waits on a descriptor parks until `kevent` reports it ready. **As built** so far (#79): the loop over both epoll and kqueue, its timers, [`sleep`](library.md#tasks-that-sleep), [streams](library.md#streams) over TCP, and [groups](library.md#stopping-many-waits-at-once), which one `stop` ends.
- **Timers**: a heap of what is due when, whose order is proved ([`Pia.Io.Timers`](library.md#the-system-and-the-gpu), built). The same call that waits for descriptors waits no longer than until the first is due.
- **Stacks**: a task's stack is sized by its proved `stack` bound and lent by the stack allocator, from the default heap. Frames of functions that wait come from the allocator their scope is given ([library](library.md#any-number-of-tasks), built); a scope for stacks from one is [#2217](https://github.com/pia-language/pia-lang/issues/2217). Allocators are explicit `@linear` values ([stdlib.md](stdlib.md#7-linear-resources-and-memory)).
- **Migration**: a task moves between workers only at a suspension, and only if everything live across it is `Sendable` ([`Pia.Task.Crew`](library.md#green-threads-on-several-os-threads), built); [`spawn_local`](library.md#tasks-that-stay) keeps one on its worker (built). The deques' release and acquire order everything on a moved stack.
- **Both kinds of task**: the workers run green threads and the frames of functions that wait from the same queues ([`Pia.Task.Crew.Frames`](library.md#functions-that-wait-in-a-crew), built). Both wait for the same channels, locks, sockets, timers, events and promises.
- **Progress**: every segment between suspensions terminates, because every loop and recursion is proved to, and the run queues are first in, first out, so a runnable task is never starved. Bounds on a segment's length are opt-in `costs` clauses.
- **Deterministic mode**: `Pia.Task.run_deterministic seed f` runs every task on one thread in an order chosen by `seed`. It is for tests, for replaying a counterexample trace from the model checker, and for the doc examples.

`spread` and the collectives move onto the same scheduler. A `spread` loop is a `scope` that spawns one task per chunk, and a collective is a synchronisation operation among those tasks. There is one runtime, not a worker pool beside a task scheduler. Device placement ([ADR 0015](adr/0015-device-placement.md)) adds device queues: a GPU kernel is a task whose completion is a Metal event, and the buffers it uses are `moved` to it. Apple Silicon's unified memory means no copy, but ownership still moves, so the CPU cannot touch a buffer the GPU is writing.

## 2. Synchronisation and communication primitives

Every primitive lives in the library, in `Pia.Sync` and `Pia.Chan`. Each has a contract the race prover relies on, and its implementation is proved against that contract (section 4).

| Primitive | Type | What it guarantees |
| --- | --- | --- |
| Mutex | `mutex<T>` | owns a `T`; the only access is inside `lock`; the lock invariant holds whenever it is unlocked |
| Reader-writer lock | `rwlock<T>` | many `read` borrows or one `write` borrow |
| Atomic cell | `atomic<T>` | `T` is an integer, `bool` or `addr`; every operation takes a memory order ([stdlib.md](stdlib.md#10-simd-floats-and-atomics)) |
| Channel | `chan<T, cap>` | `send` takes `moved T`, `recv` returns it; bounded by `cap` |
| One-shot | `once<T>`, `promise<T>` | written exactly once, then shareable read-only |
| Barrier | `barrier n` | releases when exactly `n` tasks arrive; the protocol checker proves all `n` arrive |
| Semaphore | `semaphore n` | at most `n` holders |
| Notify | `event` | wakes waiters; the replacement for condition variables |

There are no bare condition variables. A condition variable's meaning (which predicate a waiter is waiting for) lives in comments, and its spurious wake-ups make every waiter a loop. `event` plus a lock invariant, or a channel, says the same thing in a form the prover reads.

**As built**, `event`, `semaphore` and `barrier` are in [`Pia.Sync.Signal`](library.md#events-permits-and-barriers), and `promise` and `once` in [`Pia.Sync.Promise`](library.md#promises), for tasks on one thread. A barrier's count is given to `make_barrier`, not in its type, and nothing proves yet that all of them arrive: if they cannot, the program stops when no task can go on.

### A lock owns its data

A `mutex<T>` holds a `T`. The only way to reach the `T` is `lock`, which passes a scoped `mutable` borrow to a closure. The borrow cannot escape the closure, so the data cannot be touched without the lock. Rust's `Mutex<T>` works the same way.

```ocaml
let pool = type { free : usize; used : usize } where free + used = cap

let slots : mutex<pool> @level(2) = mutex { free = cap; used = 0 }

let take () : bool @suspends =
  lock slots (let (p : borrowed inout mutable pool) =>
    if p.free > 0 then (p.free <- p.free - 1; p.used <- p.used + 1; true)
    else false)
```

- **Lock invariant.** `pool`'s refinement `free + used = cap` holds whenever the mutex is unlocked. Inside the closure it is assumed on entry and proved on exit, just as a loop invariant is. This is the "monitor invariant" of Chalice and VeriFast, and it is free in Pia: the refinement type already says it.
- **The body may not suspend.** A `lock` closure must not `wait`. Critical sections stay short, a worker never parks while holding a lock, and lock-order checking only has to look at straight-line code. Allocation inside a lock body is allowed. Waiting for a lock does suspend the task, not the worker.
- **Two flavours.** `mutex` is task-aware: a task that finds it held suspends. `spin_mutex` busy-waits and is for very short sections inside the runtime itself, such as the scheduler's queues.

### Lock levels rule out lock-order deadlocks

Every lock has a static level, written `@level(n)`. A task may only acquire a lock whose level is greater than every lock it already holds. The type checker tracks the set of held levels through `lock` bodies and across calls. A function's interface records the lowest level it may acquire, as `@acquires(n)`, inferred inside a module and written in exported interfaces. A call to a function that acquires level 2 while holding level 3 is a compile error.

Acquiring in a fixed order is the classic lock-ordering argument, and it makes lock-order cycles impossible. Linux's lockdep checks it at run time; Pia checks it at compile time. Levels are numbers, not a declared lattice, which keeps the check simple. Locks of equal level may not be nested. Two locks of the same level that must be held together, such as two accounts in a transfer, are taken with `lock2`, which orders them by address and is proved once in the library.

**As built** ([`Pia.Sync`](library.md#locks-that-own-their-data)), `mutex` and `rwlock` need no levels. Taking one waits, and the function under a lock cannot wait, so no task asks for a lock while it has one. `lock2` is the one way to hold two.

Levels are for `spin_mutex` ([`Pia.Sync.Spin`](library.md#locks-between-threads)), whose `lock` does not wait and so can be nested. The level is part of the lock's type, `spin_mutex pool @level(2)`, so a function that is given a lock knows its level, and a lock without one has no type. `@level(2)` stands where a type does, but no value has it. The library's `lock` says `@acquires(l)` of its lock's level `l`. piac follows what the function it was given may reach and refuses a lock of that level or a lower one, a `@blocking` call, a `spread`, and a call through a function reference or a box. The number in an interface is the lowest level the function may take, because that is the one a caller's locks must be below. An exported function without it that may take a lock is an error, with the number to write.

Deadlocks through channels, joins and barriers cannot be ruled out by levels. They have their own checks (section 5).

### Channels move ownership

`send` takes its value `moved`, so the sender cannot touch it afterwards, and the receiver owns it. Nothing sent through a channel can be raced on, whatever it contains. A channel's two ends are separate values, and both are `@linear`. `receiver<T>` has one consumer. `sender<T>` can be `clone`d for more producers, every copy must be consumed, and the channel closes when the last one is. A borrowed `sender<T>` is `shareable`. `select` waits on several channels and returns the first ready one.

The channel itself is built, as [`Pia.Chan`](library.md#channels-between-tasks), with its capacity given to `make` rather than in its type, and with `select` over two receivers. A `for` over a receiver, a `select` over more, and the checks for deadlock of section 5 are not yet.

```ocaml
let pipeline (src : moved receiver<tile>) (dst : moved sender<tile>) : unit @suspends =
  for t in src do                        (* each t is owned here *)
    smooth t;                            (* so it can be mutated without a lock *)
    wait (send dst t)                    (* and handed on: t is dead after this *)
  done
```

## 3. Proving that resources cannot race

### What a race is

Two accesses to the same resource **race** if they come from different tasks, at least one of them writes, at least one of them is not atomic, and neither happens before the other. That is the C++ and LLVM definition of a data race, applied to memory, and Pia applies it to other resources too (below).

The prover must show that for every pair of accesses that could run concurrently, one of these holds:

1. **Ownership.** Only one task can reach the resource: it was `moved` to that task, or sent through a channel.
2. **Shared reading.** Both accesses are reads through `fixed` borrows. A `fixed` value has no interior mutability, so any number of tasks may read it.
3. **Disjointness.** Both tasks reach the same buffer, but through slices or index sets that are proved not to overlap.
4. **Protection.** The resource is inside a `mutex`, `rwlock` or other primitive, and the accesses are inside its `lock`.
5. **Atomicity.** Both accesses are atomic operations on an `atomic<T>`. They do not race, though whether the program is right is a separate goal (section 4).
6. **Ordering.** A happens-before edge separates them: a `join`, a channel send and its receive, a barrier, or an acquire that reads a release.

### Who proves what

Each rule is discharged by the cheapest stage that can, in the verifier's fixed order ([ADR 0020](adr/0020-presburger-for-affine-goals.md)). The stage is recorded with the goal, as for every other goal.

| Stage | Proves | How |
| --- | --- | --- |
| Types | rules 1, 2, 4, 6 for joins and channels | ownership and borrow checking, extended with the `Sendable` and `Shareable` concepts and with task boundaries |
| Presburger (FPL) | rule 3 when the indices are affine | the access relations of two tasks, intersected; an empty intersection is a proof |
| Z3 | rule 3 when they are not | data-dependent indices, as for any non-affine goal; a model is a counterexample |
| Model checker | rules 5 and 6 for atomics, the primitives' own implementations, protocols, and deadlock | explores the interleavings of tasks as state machines |

Most programs never reach the model checker. They use ownership, `spread` over disjoint tiles, locks that own their data and channels that move values. The type checker settles those quickly and predictably. The model checker is for the library's primitives, which are proved once, and for programs that build their own synchronisation from atomics.

### Types: `Sendable` and `Shareable`

Two concepts ([ADR 0009](adr/0009-generics-concepts-adapters.md)) say which values may cross a task boundary. They are Rust's `Send` and `Sync`, named as Pia names things.

- **`Sendable t`**: a `t` may be moved to another task.
- **`Shareable t`**: several tasks may borrow a `t` at once.

Both come with the language and are built (#75). Nobody writes an instance: **a type's fields decide**, through arrays, slices, records and variants. A number, a `bool`, a function reference and an `atomic` cell are both. A `borrowed` value is only read, so a plain record of plain fields is `Shareable`, a buffer included. What a value borrows only to read, others may be reading too, so it has to be `Shareable` for the value to be `Sendable`: a task cannot lend what is not to one it spawns. A box over a concept is neither, since its object may be of any type. In a generic, `where Sendable t` promises it of `t`, and without that `t` is neither.

**A type of a `@trusted` module says so itself.** Such a module may keep an address in a `u64` and follow it with `unsafe`, which no field shows. So each of its types is neither until its author writes `@sendable` or `@shareable` after it, and then its fields still have to be. `Pia.Task.task` is both, and `Pia.Mem.Shared.giver`, which gives blocks back to an allocator that only one task may use, is only `@shareable`. The interface marks a type that says nothing `@local`, so an importer sees it. Any type may be marked `@local` to keep its values with the task that made them. Outside a trusted module, `@sendable` and `@shareable` are errors, because they would claim what the fields already settle.

Two places ask for them:

- `Pia.Task.spawn` takes a task whose frame, with all it was given, is `Sendable`, and so is what it returns. `run` asks nothing, since it stays on the thread it was called on.
- What a `spread`'s body reads from around it is `Shareable`, since the iterations run at the same time.

```console
hold.pia:12:9: error: hold'frame does not meet Sendable: a value of 'pin' is for one task at a time, since its module does not mark the type @shareable
```

A task that several OS threads run (`Pia.Task.Crew`) may stop in one thread and go on in another, with all that its stack holds. The type of what lets it stop says so with `@migrates`, `let hand = type { at : u64 } @linear @sealed @migrates`. At each call that is lent such a value to write, piac asks that whatever the function uses afterwards is `Sendable`, and names the first thing that is not:

```console
give.pia:7:3: error: this call may come back on another thread, and what it finds there again must be Sendable: a value of 'Pia.Coro.yielder<u8, u8>' stays with the task that made it, since its module does not mark the type @sendable
  = rest k;
    ^
```

Who writes what is a separate question, for the borrow checker: what a live task borrows is written by nobody until it is joined, what it borrows to write is reached by nobody else ([proved](library.md#tasks-that-write-one-buffer) from the ends of the slices, #76), and an iteration of a `spread` writes only cells it is proved to own.

Module-level mutable state is shared by every task in the program, so it must be `shareable`. A module-level `let mutable` of a plain type is a compile error when the module is used from more than one task. The fix is to mark it [`@locked`](tour.md#module-state), so that the functions that name it run one at a time, to make it of [atomic cells](tour.md#module-state), to keep it inside a task, or to mark it [`@per_thread`](tour.md#module-state), so that each OS thread has its own. For `spread` this is built. A body may not call a function that uses its module's state, even to read it. An importer does not see another module's state, so the interface marks each function that uses it `@one_task`, and the rule is the same there.

### Disjointness: FPL first

`spread`, and tasks that are spawned in a loop, are the main source of shared buffers. For each pair of tasks the verifier builds the relation "task `i` writes element `e`" and "task `j` reads or writes element `e`", adds `i != j`, and asks FPL whether the relation is empty. This is the same dependence relation `spread` legality and the vectoriser already use ([ADR 0020](adr/0020-presburger-for-affine-goals.md)). The same check covers slices handed to separately spawned tasks, as in `total` above, where `0 .. n/2` and `n/2 .. n` are disjoint.

When an index depends on data, such as a histogram whose bin comes from a pixel, the goal goes to Z3. If Z3 finds a model, it is the counterexample:

```console
$ piac --verify hist.pia
hist.pia:3:30: failed: the iteration owns the cell it writes in 'counts' (c = i)
  counterexample: i = 66050, i' = 28760, c = 0, px.[i] = 4, px.[i'] = 4, len px = 99067, len counts = 8
  hint: iterations i = 66050 and i' = 28760 both write counts.[0]
```

This is built for `spread` ([tour](tour.md#parallel-loops)). There are two ways to fix it: give each task its own `counts` and merge them with `all_reduce add`, or make the bins `atomic<u32>` and use `atomic_add relaxed`.

The second fix leads to the next rule.

### Atomics and memory orders

Atomic accesses never race in the data-race sense, but code built from atomics can still be wrong. The usual mistake is to publish data with a flag that is written `relaxed`, so the reader sees the flag but not the data. Pia's rule is that a happens-before edge from atomics only counts if the orders create one, as C++ defines it: a `release` store read by an `acquire` load.

The plan was that the model checker supports sequential consistency and release/acquire from the start. `relaxed` is harder: reasoning about it needs a weak memory model such as RC11, with the out-of-thin-air problem that comes with it. So the plan is:

- `relaxed` operations whose results never create an ordering, such as a statistics counter or the histogram bins above, are accepted by the type checker. The rule is that the value read is not used to decide whether to touch other shared data.
- Any other use of `relaxed` is an unproved obligation, so it is an error by default, until the model checker gains an RC11 mode. GenMC and CDSChecker show it can be done.

[ADR 0052](adr/0052-atomics.md) replaces this plan: the language memory model is RC11 from the start (`Pia.Memory`), checked by a battery of litmus tests, so every order, `relaxed` included, is reasoned about under the same axioms. Where a `relaxed` load must be ordered before the rest of its thread, which is what keeps values out of thin air, the program says so: `@ordered (atomic_load relaxed c)`. A plain `relaxed` load orders nothing after it, so load buffering is allowed, as on Armv8, while an `@ordered` load costs a branch on arm64 and nothing on x86_64. Release sequences are C++20's: a release store and the read-modify-writes that read it.

### Resources other than memory

"Resource" means more than memory. Foreign declarations may give a **footprint**, a named abstract resource with an optional range, and the race prover treats it like a buffer.

- **File descriptors.** An `fd` is `@linear`, so one task owns it, and two tasks cannot `write` to it at once. A `shared<fd>` is shareable, but it only offers positioned operations: `pread` and `pwrite`, whose footprint is `fd[offset .. offset + len]`. Two tasks writing to one file are race-free when FPL proves their ranges disjoint. That is how the flagship demo can write tiles of one output image in parallel. As built, `shared<fd>` is a `part` of [`Pia.Sys.Parts`](library.md#one-file-several-writers): the footprint is a slice of the file's `place`s, which take no memory, so the checks that prove slices apart prove the writes apart, with no attribute of its own.
- **Process-wide resources.** Standard output, the working directory, the environment and signal dispositions are module state of `Pia.Sys`, behind primitives. `print` from two tasks locks `stdout`, so lines never interleave mid-line.
- **Out of scope.** Pia cannot see other processes, so races on the file system between processes (one program renames a file another opens) are not proved. Advisory locks (`flock`) can be wrapped, but what another process does is not a Pia proof.

### Foreign code

A foreign function is opaque. Its declaration says whether it may be called concurrently: `@threadsafe` means calls from several tasks may overlap, `@serial` means the library wraps it in a lock, and a declaration with neither may only be called from one task, as if it were `@linear` module state. A wrong `@threadsafe` is a trust item, like any other foreign contract, and it is listed in the trust report. All three are built, for `spread` and for the threads of `Pia.Sys.Thread` ([codegen](codegen.md)). As built, the lock of `@serial` is one for the whole program, since piac cannot see which C functions share state, and piac puts it around each call, so no library code does. This is also where TSan earns its keep (the sanitizer design, ADR 0025, in review): it instruments both sides, so a race between Pia and C code shows up in a `--config=tsan` run.

## 4. The model checker

**What is built** is the search, for whole programs: `piac --test` runs a function marked `@anyorder`, whose threads come from `Pia.Sys.Thread` or a `spread`, in every order that RC11 allows, and prints one that goes wrong ([library](library.md#every-order)). It works on the program's LLVM IR and not on `pia_par`, so what it checks is the code that runs, and it finds each run once and remembers none (TruSt, POPL 2022). For tasks on `Pia.Task`'s queue it tries each task that could go on at each turn. Where the turns alone make a function go wrong, it gives a seed with which `run_deterministic` takes them again. It is a check of one function with its number of threads.

For any number of threads, `Pia.Sync.Handover` is built. Each of its functions is one atomic step beside one read or write of the data, and a file in Lean proves what such steps keep, whatever number of threads takes them. What a thread may do next is a `@linear` value, so a lock written on this layer, such as `mutex`, `rwlock` or `spin_mutex`, is checked by ownership alone and states no invariant ([library](library.md#writing-a-lock)). That each function does its step is trusted, and the search runs them with three threads.

Between the tasks of one thread, `Pia.Task.Nook` does the same work. A `nook` is a hold on data that several tasks share: `take` gives the data and a `@linear` right to put it back, and the last hold to go gets the data. Several may read the data where it is, and nobody takes it meanwhile. `Pia.Chan`, `Pia.Sync.Signal` and `Pia.Sync.Promise` are written on it with nothing trusted, and [`Nook.lean`](https://github.com/pia-language/pia-lang/blob/main/tests/lean/Nook.lean) proves its rules: whoever has a hold reads memory that is still there, one taker at a time has the data, and nobody reads what is out. Small programs with [channels](../tests/orders/tasks_chan.pia) and with [events, permits, barriers and promises](../tests/orders/tasks_signals.pia) are run in every order too: what is sent arrives once and in order, no wake-up is lost, and a barrier lets its tasks go on when all have come.

Under both is `Pia.Task.Queue`, the run queue and the lines that tasks wait in. It is trusted too, and [`Queue.lean`](https://github.com/pia-language/pia-lang/blob/main/tests/lean/Queue.lean) proves its rules for any number of tasks: no line names a task that has gone, no task is in the queue twice, and none is lost. A program that breaks a rule of a line, such as a task that ends while it stands in one, is stopped.

The rest of this section is the design: goals that a certificate lists, any number of tasks, and tasks as well as threads.

The model checker pass, already planned in [ADR 0014](adr/0014-concurrency-model.md), covers what the type system cannot. It runs on the `pia_par` dialect after coroutine lowering, so each task is a state machine and each transition is the code between two synchronisation points.

**What it checks:**

1. **The primitives.** `mutex`, `rwlock`, `chan`, `barrier`, `once` and the work-stealing deque are written in Pia over `atomic<T>` and the scheduler. Each is proved against its contract: mutual exclusion, the lock invariant, no lost wake-ups, FIFO delivery, the barrier releasing exactly when `n` tasks arrive. These proofs run once, when the library builds, and every program then relies on the contracts.
2. **Protocols and deadlock.** No set of tasks is ever blocked forever on each other's channels, joins or barriers (section 5). The topology check, the protocol metaprogram and the library's patterns settle the regular cases. The model checker takes the rest.
3. **User code built from atomics**, under the memory orders it uses.

**How it works:**

- **Exhaustive, never bounded.** It explores every interleaving, using dynamic partial-order reduction (DPOR, as in Nidhugg, GenMC and Rust's Loom) and symmetry between identical tasks. A search that hits its state limit is *unproved*, not proved. A bounded check is a test, and Pia does not count tests as proofs.
- **Small models, parametric results.** Checking a mutex for 2 or 3 tasks proves it for any number of tasks only when a cutoff argument justifies it. For the library primitives that argument is written once as a lemma. For the slots, desks and boards of `Pia.Sync.Handover`, which the library's locks are made of, and for the workers' deque, it is built: the proof is about the steps of one call, whatever the number of threads, and those steps are read from the compiled code ([library](library.md#writing-a-lock)). For user code, a parametric claim the checker cannot justify is unproved.
- **Abstraction.** The data inside tasks is abstracted to what the protocol reads, the rest being havoc, with contracts carried over as assumptions. Without that, the state space is the product of every task's variables.
- **Counterexamples are schedules.** A failure is a sequence of task steps. `piac` prints it with source locations, the language server shows it in the editor, and `Pia.Task.run_deterministic` replays it.

Writing a model checker is real work, so it comes after the type-level checks. The first programs, `spread` over tiles with collectives, need only types and FPL. The library primitives can start as trusted wrappers around `os_unfair_lock` and pthreads (both already in [stdlib.md](stdlib.md#8-posix-trusted-declarations-and-typed-wrappers)), and are replaced by proved Pia implementations when the checker lands. The trust report shows the difference.

## 5. Deadlock freedom for channel communication

Programs in the style of CSP (Hoare's Communicating Sequential Processes, as in occam and Go) build concurrency out of tasks that share nothing and talk only through channels. They cannot race, because `send` moves ownership. They can still deadlock: a set of tasks each blocked on a `send` or `recv` that only another task in the same set could complete. Lock levels do not help here. So every `scope` that uses channels gets a **deadlock goal**: no reachable state leaves a set of tasks blocked forever. Like any other goal, it is a compile error when it is unproved.

### What counts as a deadlock

In any state, every blocked task is waiting for someone:

| Blocked on | Can be woken by |
| --- | --- |
| `recv` on an empty channel | any holder of a sender, or the last sender being consumed, which closes the channel |
| `send` on a full channel, or any `send` on a rendezvous channel (`cap = 0`, CSP's synchronous send) | the holder of the receiver, or the receiver being consumed, which makes `send` return `Err Closed` |
| `join` | the child task |
| `barrier`, `event`, `promise` | the tasks that have not arrived yet, or the holders of the notifier or the writer |
| `select` | anyone who can wake any of its arms |

A state is **deadlocked** when there is a non-empty set `D` of blocked tasks such that every task that could wake a member of `D` is itself in `D`. This covers partial deadlocks too, such as two workers stuck waiting on each other while a server keeps running, not only "every task has stopped". The condition is about a single state, so checking it needs no fairness assumptions.

Three rules from earlier sections keep the waits-for relation small and computable:

- **Who can wake a task is known.** A `receiver<T>` is `@linear`, and a `sender<T>` is `@linear` too: more producers come from `clone`, and every copy must be consumed on every path. The holders of each end are therefore values the compiler tracks. A channel closes exactly when its last sender is consumed, so "forgot to close the channel" is a type error rather than a hang.
- **Mutexes are not in the relation.** A `lock` body cannot suspend, so a task holding a mutex always makes progress, and waiting for a mutex always ends. Lock levels already rule out cycles among locks.
- **Channels are bounded.** `chan<T, cap>` always has a capacity. There are no unbounded channels, which would hide memory exhaustion and give the model checker infinite states.

### Three stages, cheapest first

**Stage 1: topology.** The compiler extracts each scope's **channel topology** from ownership. The nodes are the tasks spawned in the scope and the parent. There is an edge wherever a task holds one end of a channel and another task holds the other, and from each child to the parent that joins it. Structured scopes make this graph static for most programs. If the graph is a **forest**, so that no two tasks are linked by two different paths, and every task drains its inputs (it receives until they close, then consumes its senders), then the scope is deadlock-free. A lemma proved once in the library covers this. Pipelines, broadcast trees and fan-in through one shared channel are all forests, and they cover most stream programs, including the flagship demo's tile pipeline.

A graph that only avoids directed cycles (a DAG) is not enough with bounded channels. In the diamond below, every channel points downstream, yet the program can deadlock:

```ocaml
let diamond (items : moved receiver<job>) (out : moved sender<res>) : unit @suspends =
  let (l_in, l_inr)   = chan 1 in
  let (r_in, r_inr)   = chan 1 in
  let (l_out, l_outr) = chan 1 in
  let (r_out, r_outr) = chan 1 in
  scope (let (s) =>
    let split = spawn s (let () => alternate items l_in r_in) in   (* l, r, l, r, ... *)
    let left  = spawn s (let () => work l_inr l_out) in
    let right = spawn s (let () => work r_inr r_out) in
    let merge = spawn s (let () => drain l_outr out; drain r_outr out) in  (* all of left first *)
    join split; join left; join right; join merge)
```

```console
$ piac --verify diamond.pia
diamond.pia:6:3: error: possible deadlock in this scope
  tasks split, left, right and merge can all block forever:
    split  sends to r_in      (full, capacity 1)    diamond.pia:7
    right  sends to r_out     (full, capacity 1)    diamond.pia:9
    left   receives from l_in (empty)               diamond.pia:8
    merge  receives from l_out (empty)              diamond.pia:10
  witness (model checker): a schedule of 11 steps, replay with --replay=diamond.trace
  help: merge with `select` over both inputs, or use `Pia.Chan.fan_in`
```

**Stage 2: protocols.** For each channel end a function uses, the compiler infers a **usage protocol**: a finite automaton over its sends, receives and closes, which is the function's control flow projected onto that end. `work` above follows `(recv; send)* ; close` on its two ends. Protocols are inferred inside a module and written as `@protocol` on exported parameters, so the check is modular. The protocol metaprogram from [ADR 0014](adr/0014-concurrency-model.md) checks that the protocols at the two ends of every channel are compatible, as it already does for collectives. This is not session typing, which ADR 0014 rejected: the type system is unchanged, and protocols are contracts the metaprogram checks.

The library also ships **patterns** with deadlock-freedom lemmas proved once, for any number of tasks:

- **pipeline** and **broadcast tree** (stage 1 already covers these);
- **worker pool**: a dispatcher, `n` identical workers and a collector, joined through one fan-in channel;
- **request and reply**: the request carries a one-shot `promise` for its reply, so the reply cannot block the server;
- **scatter and gather**, the channel form of the collectives.

When a scope's topology and protocols match a pattern, the goal is discharged by the pattern's lemma, with no state exploration. This is how a worker pool of `n` tasks is proved for every `n`.

**Stage 3: the model checker.** Anything else goes to the model checker (section 4). The protocol automata of every task in the scope, together with the channel capacities, form a finite system once data is abstracted away. The checker explores it with DPOR and tests the deadlock condition in every state. It finds request cycles (A waits for B's reply while B waits for A's), the diamond above, and mismatched rendezvous orders. Parametric claims need symmetry and a cutoff lemma, otherwise they are unproved. Channels sent over channels (mobile topologies, as in the pi-calculus) are explored while their number stays bounded. Topologies that grow with the data, such as a task spawned for each element of an input stream, are unproved unless they match a pattern.

**Timeouts.** A `select` with an `after d` arm is never blocked forever, so it is not a deadlock. It can still spin forever. Deadlock freedom is a safety property, and proving progress (liveness) is a later extension.

## 6. Unproved races

An unproved race goal is like any other unproved goal: `piac` refuses to compile ([codegen.md](codegen.md)). The error names both accesses, the tasks they come from, the stage that tried, and a witness: an FPL sample point, a Z3 model, or a model-checker schedule.

To compile anyway, `--allow-unproved` accepts race goals by kind:

| Flag | Accepts |
| --- | --- |
| `--allow-unproved=race:hist.pia:12` | the race goals on line 12 |
| `--allow-unproved=deadlock:pipeline` | the deadlock goals of scopes in function `pipeline` |
| `--allow-unproved=relaxed:Stats` | `relaxed` uses in module `Stats` that need RC11 |

An accepted race is a trust item in the module's certificate (below), and `piac` says that a `--config=tsan` build would check it at run time.

## 7. Interfaces and proof certificates

Modules are verified separately ([ADR 0010](adr/0010-modules-interfaces-and-proof-certificates.md)), so every fact a caller's race proof needs must be in the interface. These join the interface, and so the interface hash and the witness symbols ([ADR 0024](adr/0024-published-proof-certificates.md)):

| Fact | Example | Why callers need it |
| --- | --- | --- |
| Suspension | `@suspends` | the caller must be `@suspends` or use `run` |
| Blocking | `@blocking` | the caller must `offload` it |
| Lock levels | `@acquires(3)`, the lowest it takes | the caller's held levels must be below 3 |
| Concurrency of calls | `@threadsafe`, `@serial` | whether two tasks may call it at once |
| Concepts of exported types | `Sendable`, `Shareable` | whether a value may cross a task boundary |
| Module-state footprint | which shared primitives a function touches | rules 4 and 6 across modules |
| Channel protocols | `@protocol((recv; send)* ; close)` on a channel-end parameter | deadlock goals across modules |

A change to any of these changes the interface hash, so a library whose function starts acquiring a lower-level lock, or stops being `@threadsafe`, no longer loads against a binary built for the old one. The ABI evolution rules apply as before. Interfaces refine safely when a function acquires only higher levels (or none), suspends where it used to block, or becomes `@threadsafe` where it was `@serial`.

The certificate records each race and deadlock goal with its stage: `types`, `presburger`, `smt`, `topology`, `protocol` (with the pattern it matched) or `mc`. Model-checker results also record the state count and the reduction used, and are only recorded when the search was exhaustive. The trust section gains:

- race, deadlock and `relaxed` goals accepted with `--allow-unproved`;
- `@threadsafe` claims on foreign declarations;
- primitives that are still trusted wrappers rather than proved Pia.

The loader checks nothing new at run time. The concurrency facts are part of the interfaces it already matches. `pia-cert audit` and `piac --trust-report` show them alongside the other trust items.

## Prior art

| System | What Pia takes |
| --- | --- |
| Rust (`Send`, `Sync`, `Mutex<T>`, `thread::scope`, `async`) | ownership-based race freedom; locks that own data; scoped tasks |
| Boost.Context, `ucontext`, Lua | a stack switch of a few instructions that saves the callee-saved registers |
| AbsInt StackAnalyzer, `-fstack-usage`, Bound-T | stack bounds from frames and the call graph; Pia's proofs add what they lack, recursion measures and bounds on function references |
| Trio, Kotlin, Swift structured concurrency | tasks joined inside the scope that started them |
| Go, Erlang, Java virtual threads | stackful green threads without colouring; Go's system stack for cgo calls. Pia proves the stack's size instead of growing or copying it |
| Pony (reference capabilities) | race freedom from capabilities checked by the type system |
| Chalice, VeriFast, Iris and RustBelt | lock invariants; the theory for proving primitives built from atomics |
| Linux lockdep, Fuchsia lock levels | static lock ordering |
| GenMC, CDSChecker, Nidhugg, Loom | exhaustive checking with DPOR under C11-style memory models |
| SPIN, TLA+ and TLC | explicit-state model checking of protocols |
| CSP and FDR, occam | channel-only concurrency, and refinement checking of CSP processes for deadlock freedom |
| Go (runtime detector; static checkers such as Gong and Godel) | Go's runtime detects only global deadlock; the static checkers extract channel behaviour and model-check it, as Pia's stages 2 and 3 do |
| Kobayashi's deadlock-free pi-calculus types | the idea that a forest-shaped topology and usage protocols are enough for most programs |
| Eraser, RacerD, TSan | lockset and happens-before race detection, which is dynamic or unsound, so Pia uses TSan only for the trusted boundary |

Two alternatives were considered and set aside. **Lockset analysis** (RacerD, Eraser) finds many races cheaply but is not sound, so it cannot discharge a proof goal. **Full separation-logic annotations** (Iris, VerCors, Viper) are sound and very expressive, but ask every user to write permissions by hand. Pia's types infer the common cases, and the heavier reasoning is kept for the library primitives, which are written once.

## Implementation plan

The order follows what the flagship demo needs, then general programs. Steps 1 to 7 are built, but for the parts their issues still name; steps 8 to 10 are not started:

1. **Race checks in the type checker**: `Sendable` and `Shareable`, task boundaries, module-level state. `spread` over `moved` tiles needs only this.
2. **Disjointness goals** for concurrent slices and footprints, through FPL then Z3, with counterexamples.
3. **Coroutines on proved stacks** ([ADR 0119](adr/0119-coroutines-on-stacks-proved-big-enough.md)): the `stack` counter, frame sizes checked in the object, the switch per target, the stack allocator and the runtime's slots, `wait`, `yield` and `@suspends` inference.
4. **`Pia.Task`**: `scope`, `spawn`, `join`, the work-stealing scheduler, the deterministic mode, and moving `spread` onto it.
5. **`Pia.Io`**: kqueue, timers, `offload` and `@blocking`.
6. **`Pia.Sync` and `Pia.Chan`**: primitives as trusted wrappers first, with lock invariants, lock levels and `@acquires`.
7. **The model checker**: DPOR, SC and release/acquire, deadlock, schedule counterexamples. Then proved Pia implementations of the primitives replace the trusted wrappers.
8. **Certificates**: the concurrency facts in interfaces and hashes, race goal kinds, trust items, `--allow-unproved=race:...`.
9. **RC11 mode** for `relaxed` atomics.
10. **Deadlock freedom for channel communication**: channel topology and the forest lemma, then inferred protocols with compatibility checks and pattern lemmas, then the waits-for deadlock check in the model checker.

Each step is a GitHub issue under the tracking issue [#74](https://github.com/pia-language/pia-lang/issues/74): #75 to #83 for steps 1 to 9, and #111, #112 and #113 for step 10.
