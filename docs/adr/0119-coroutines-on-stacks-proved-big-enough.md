# 119. Coroutines and green threads run on stacks of their own, lent by a stack allocator and proved big enough; the runtime holds the slots they pass values through

Date: 2026-12-06

Status: Accepted (Dean, 2026-12-07). Dean chose, on a decision card (2026-12-06), to keep stackless coroutines beside the stackful ones (section 1a).

Amends [ADR 0027](0027-coroutines-and-race-freedom.md): its stackless coroutines stay, and stackful ones are added beside them, which its first bullet rejected. Dean chose both on a decision card (2026-12-06). The rest of ADR 0027 stands: `wait` and `yield`, the `@suspends` effect, structured `scope`/`spawn`/`join`, `Pia.Task`, locks that own their data, lock levels, channels, the race proof and the deadlock goals.

Builds on [ADR 0100](0100-freeing-allocators.md) (leases, the `Blocks` theory, the `Freeing` concept and the page heap), [ADR 0062](0062-cost-bounds-in-contracts.md) (cost bounds), [ADR 0072](0072-drops-run-in-constant-stack.md) (a drop has a fixed stack bound), [ADR 0042](0042-lifetimes-liveness-and-escape-analysis.md) and [ADR 0103](0103-loans-end-at-writes-unless-kept.md) (loans), [ADR 0065](0065-lowerings-written-in-pia.md) (`@lower`), [ADR 0049](0049-targets-are-theories.md) (targets are theories), [ADR 0052](0052-atomics.md) (atomics), and [ADR 0050](0050-senders-and-receivers.md) and [ADR 0106](0106-senders-and-receivers.md) (senders and receivers). The readable design is in [docs/concurrency.md](../concurrency.md#1-coroutines-on-stacks-of-their-own).

## Context

Dean (2026-12-06): "Now that we can have a runtime with Pia, I'd like a proven runtime that can handle coroutines with individual stacks (not rooted from the caller's), and green threads that use runtime yield mechanisms. The trick here is to model a stack as a background allocator that coroutines use for suspend/resume, and the runtime holds the slots for cross-stack communication."

ADR 0027 (2026-11-21) chose stackless coroutines and rejected stackful ones for one reason: "their stack size is a goal Pia cannot prove in general." Nothing of the coroutine work is built yet (#77, #78), so the choice can be revisited without a migration. Three things have changed since:

- **Pia has a freeing runtime.** ADR 0100 gave the library leases, a `Blocks` theory with an unbounded Lean model, the `Freeing` concept and a page heap that is the default. A stack can now be a block that is taken, lent and given back, proved like any other.
- **Pia has cost bounds.** ADR 0062 proves `costs c <= e` per counter, composing through calls, function arguments and concept requirements. ADR 0072 already names the missing piece: "a whole-program stack bound, if one is wanted later, would be a cost bound on a `stack` counter."
- **Every loop and every recursion is proved to terminate.** A `while` needs a `decreases` measure and `let rec` needs one too. A function's deepest call chain is therefore finite, and its depth is a function of the measures.

Stackful coroutines are what Go, Erlang, Lua and Java's virtual threads have: a suspension can happen in any callee, so there is no function colouring and no rewrite of the call graph into state machines. Their cost, everywhere else, is that the stack is guessed (a fixed size), grown (Go copies it, which needs every pointer into it to be found), or segmented (split stacks, which thrash at a boundary). Pia can do what none of those can: compute the size from a proof.

Dean was asked whether one stackful design should replace stackless coroutines, and chose to keep both (2026-12-06): stackless frames where they suffice, and stacks where a suspension must happen deep in callees.

### Prior art

- **Go** starts goroutines on small stacks and copies them when they grow, which works because Go's collector knows every pointer. Pia has interior borrows and foreign pointers, so it cannot move a stack. Go runs cgo calls on the thread's system stack, which section 6 takes.
- **GCC and LLVM split stacks** (`-fsplit-stack`) and Rust's removed segmented stacks: the hot-split problem, a call at a segment boundary in a loop, made Rust drop them in 2013.
- **Boost.Context, `ucontext`, Windows fibres and Lua** switch stacks with a few instructions that save the callee-saved registers and the stack pointer. Section 5's switch is that.
- **Stack-depth analysers** (AbsInt's StackAnalyzer, GCC's `-fstack-usage`, LLVM's `.stack_sizes` section, Bound-T) bound the stack of embedded C from the object's frames and call graph, and give up at recursion and function pointers. Pia's proofs supply exactly what they lack: recursion measures and the bound in a function reference's arrow.
- **Effect handlers in OCaml 5** run fibres on growable stacks that the runtime reallocates; one-shot continuations are linear, as Pia's handles are.

## Decision

### 1. A coroutine has a stack of its own, and the stack is a lease

A coroutine, and a green thread (a task, ADR 0027), runs on a stack that is not part of its caller's. The stack is a block from a **stack allocator**, `Pia.Coro.stacks`, which is a `Freeing` instance (ADR 0100, section 7) over the default page heap:

- **The stack is a `@linear` lease.** The coroutine handle owns it, and gives it back when the coroutine finishes or is cancelled. A stack is never freed while a frame on it is live, and never handed out twice: that is the `Blocks` theory's `live`, `take` and `give`, with nothing new to trust.
- **Inside the stack, frames are taken and given in order.** A call takes a frame from the top and its return gives it back, which is a stack allocator in the plain sense. Its high-water mark is the `stack` counter of section 2, and the proof is that the mark never passes the lease's length.
- **The stack never moves.** Borrows into a frame stay valid while the frame is live, including across a suspension, because nothing copies or grows the stack. That is why the size must be known before it starts, and why section 2 proves it.
- **Its size comes from the proof, not from the user.** `make` and `spawn` evaluate the coroutine's stack bound with its arguments and take a block of that size, rounded up to the heap's size class. A generator whose bound is 300 bytes gets a 512-byte block from a slab span, not a 64 KiB mapping. A coroutine that recurses over a tree gets a stack sized for that tree.

So the objection of ADR 0027 is answered by what it asked for: the size is a proved goal. A coroutine whose bound cannot be proved does not compile (section 9 names the opt-in).

### 1a. Two kinds of coroutine, one allocator theory

Dean chose to keep both kinds (2026-12-06):

| | Stackless (ADR 0027) | Stackful (this ADR) |
| --- | --- | --- |
| For | generators and `@suspends` functions whose suspensions are all `wait` and `yield` in their own body | green threads, and coroutines that suspend deep in their callees |
| Lowering | a state machine with a frame of known size, which piac splits itself for generators ([ADR 0027's amendment](0027-coroutines-and-race-freedom.md#amendment-2026-12-25-a-generators-frame-is-a-plain-value)) | ordinary code, and the switch of section 5 |
| Memory | for a generator, a plain value that never allocates (Dean, 2026-12-25); for a `@suspends` function, a plain value too, one frame for it and all it waits on, which only `spawn` puts in a block from a `pool` (Dean, 2026-12-25) | a stack of the proved size, a lease from `Pia.Coro.stacks` |
| How suspension shows | the `@suspends` effect, which colours callers | a capability parameter: `yielder t` for a coroutine, `fibre` for a task |
| Made by | calling the function; `spawn s f` when `f` is `@suspends` | `Pia.Coro.make f`; `spawn s f` when `f` takes a `fibre` |

- **The capability is the mark of a stackful suspension.** A function that may switch stacks takes `borrowed inout yielder t` or `borrowed inout fibre`, or calls one that does with one it was given. It is compiled as an ordinary function, with no rewrite, and can be called from any function that holds the capability, so a suspension two calls deep costs nothing more than passing an argument. The race proof and importers see every possible suspension point as a call that passes the capability, so no new effect is needed. `@suspends` keeps its meaning from ADR 0027 and marks stackless functions only.
- **They compose.** A green thread may `wait` on a stackless `@suspends` function: the frame is driven from the task's stack, and when the frame suspends on I/O, the task parks its whole stack. A stackless coroutine cannot hold a `fibre` or `yielder`, since it has no stack of its own to switch.
- **Both refine `Blocks`.** A `@suspends` function's frame is a lease from a pool and a stack is a lease from the stack allocator, so the same theory proves that neither is freed while live or handed out twice. Section 4's slots carry values between stacks; a stackless generator keeps its yielded value in its frame, as ADR 0027 designed.
- **The canonical case for mixing them** is a streaming parser that backtracks (Dean, 2026-12-07): the parser is stackful, because it runs out of input deep in its recursion; the lexer is stackless, because backtracking discards its small frame and starts another at a mark; and the connection is a green thread. [docs/concurrency.md](../concurrency.md#worked-example-a-streaming-parser-that-backtracks) works it through, with what is proved.
- **A second case** is a game engine whose epochs run one fibre per player action against a canonical state shared read-only, then resolve the actions' intents in a canonical order (Dean, 2026-12-07; [docs/concurrency.md](../concurrency.md#worked-example-a-game-engine-whose-epochs-resolve-fibres-against-one-canonical-state)).
- **A third case** is a genetic algorithm over a mesh of machines searching for optimisations, with every candidate proved to refine the original before it is measured, migration between islands that never waits on a neighbour, and resampling of noisy fitness (Dean, 2026-12-07; [docs/concurrency.md](../concurrency.md#worked-example-a-genetic-algorithm-over-a-mesh-of-machines-searching-for-proved-optimisations)).
- **Which to use** follows from the code: a generator over a flat range is stackless, a tree walk that yields from its recursion is stackful, and a server's connection handler that reads through a parser several calls deep is a green thread.

### 1b. How a stack grows: address space up front, memory as it is touched

Dean (2026-12-07) asked whether a stack backed by mapped pages could simply grow as far as the OS allows. It can grow in memory, but not in address space, and the design uses both facts.

- **A stack cannot be extended once it is running.** Frames hold addresses into the stack, and so do borrows of locals, so the stack can never move. Extending a mapping in place needs the addresses next to it to be free: macOS has no `mremap`, and Linux's `mremap` moves the mapping when its neighbour is taken. Copying, as Go does, needs every pointer into the stack found and rewritten, which Pia cannot do for interior borrows or foreign pointers.
- **So the address range is reserved up front, and memory is committed as it is touched.** A stack above one page is a run of pages mapped as a reservation; the OS backs each page with memory only when a frame first writes it, exactly as it does for an OS thread's 8 MiB stack. A coroutine whose bound is 200 KiB but which, on this input, goes 12 KiB deep uses 12 KiB of memory (rounded to pages: 4 KiB on Linux x86_64, 16 KiB on Apple arm64) and 200 KiB of address space. On a 64-bit target, address space is cheap: a million such stacks reserve 200 GiB of the 128 TiB a process has.
- **The proof decides the reservation, not the memory.** The `stack` bound of section 2 is the size of the range. Within it the stack grows and shrinks with its frames, paying a page fault the first time each page is touched, never a copy. The proof's job is that no frame is ever placed past the end of the range, which is what "grows as far as the OS allows" cannot promise: the end of a reservation is where a stack overflows.
- **Small stacks skip the pages.** A stack whose bound is under a page is a block from a slab span (section 1), already in memory, with no fault and no reservation of its own. This is where most generators land.
- **Memory goes back when the stack does.** When a coroutine finishes, the stack allocator keeps the range for the next coroutine of that size and tells the OS, with `madvise`, that the touched pages may be dropped, as the page heap does for free spans (ADR 0100, section 8a). A stack that went deep once does not hold that memory after it ends.
- **Committing memory on touch can fail without an error value.** If the system is out of memory when a fault needs a page, Linux's OOM killer or a signal ends the process; no `Err OutOfMemory` comes back. The page heap has the same property today, since it also commits on touch. Where a program needs every allocation failure to be a value, `make_committed` touches the whole range when the stack is made, so `make` returns `Err OutOfMemory` instead of a later fault. That is the strongest form, at the cost of committing the full bound.
- **An unproved stack is the same mechanism without the proof.** Under `Pia.Coro.on_big_stack n f x` (section 9) the reservation is `n` bytes with a guard page below it, and growth stops at the guard: the program faults there instead of corrupting memory. That is what an OS thread gets, and why it is a trust item, not the default.

### 2. The `stack` counter: a cost bound on the deepest point, not a sum

`costs stack <= e` (ADR 0062) bounds the bytes of stack a function uses beyond its caller's frame, at its deepest point, over every run from a state that meets its `requires`.

- **It is a peak, not a total.** The other counters add up: a loop of ten calls spends ten calls. The stack is given back at each return, so a call contributes at its own site, `frame f + bound(f)`, and the goal is that every site fits under `e`. No loop-carried `spent stack` is needed, and a loop's iterations all meet the same goal.
- **`frame f` is a spec constant**, the bytes of `f`'s own frame on the target, positive and unknown to the proof. Bounds are written over these constants, so the proof does not depend on the code generator's choices, and section 3 checks the constants against the object.
- **Most functions write nothing.** A function whose callees all have bounds and that does not recurse has one inferred: the largest `frame g + bound(g)` over its call sites, plus its own frame. That covers every non-recursive call graph, as ADR 0062 already infers `calls` for loop-free functions.
- **Recursion states its bound over its measure.** `let rec depth_first (t : borrowed in tree) : u32 costs stack <= height t * frame depth_first` is proved at the recursive call by `height c + 1 <= height t`, which the `decreases` clause already establishes, and one lemma of `Pia.Coro.Stack` multiplies it out (`frames_mono`), so the goal stays linear.
- **Function references and concepts carry the bound** in their arrows and requirements (ADR 0062, step 2b). A `box c`'s dispatch is bounded by the requirement's bound, which every instance proves (ADR 0046). A function reference with no stack bound cannot be called on a coroutine stack; that is the error, naming the arrow, not a guess.
- **Why this is not the halting problem** (Dean, 2026-12-07, on calls through a box). Deciding the stack use of arbitrary code is undecidable, as termination is. Pia never decides it for code it cannot see; it checks a bound that was stated and proved where the code was written, as it already does for termination and for `costs`. A box's dispatch, a function reference and an `@opaque` function are each bounded by a contract: the concept requirement, the arrow, or the interface. Each type that meets the concept proves the requirement's bound when its instance is compiled (ADR 0062, step 3), and a value can only be widened into a `box c` if its type's instance carries that proof. So at a call through a box, the caller adds the requirement's bound and never looks behind it. If a requirement states no stack bound, calling it on a coroutine stack is an error that names the requirement.
- **Recursion through a box needs a measure, as any recursion does.** A type that meets `c` and holds a `box c`, such as a node of a heterogeneous list, recurses through the concept (ADR 0072). Its requirement's bound is stated over a measure of the value, such as `costs stack <= depth x * frame_bound`, where `depth` is a spec function of the concept that each instance defines and proves decreasing into the boxed child. Without a measure the bound is not provable, which is the same error as a `let rec` without `decreases`.
- **Hidden recursion through a box or a function reference cannot be proved with a bound that does not shrink** (Dean, 2026-12-07). Suppose `f` calls through a box whose requirement promises `costs stack <= b`, and an instance's method, unseen by `f`'s proof, calls `f` back. Proving `f` needs `frame f + b <= bound f`, and proving the instance needs `frame m + bound f <= b`. Together they say `frame f + frame m <= 0`, which is false, since every frame is at least the return address. So a cycle through any number of boxes, arrows and interfaces, visible or not, fails to prove unless the bound shrinks around it with the arguments, and a bound that shrinks by at least one frame per call is itself a measure: the remaining bound is a natural number that goes down at every call, so the recursion is finite and fits. Each check is local, and soundness is an induction on the remaining bound. That argument joins `tests/lean/CallRule.lean` as a lemma (step 1).
- **The opt-in for code that has no bound** is to run that one call on a stack of its own: `Pia.Coro.on_big_stack n f x` takes a guard-paged reservation of `n` bytes, as an OS thread's stack, runs `f x` there and switches back, and is listed as a trust item. The coroutine's own bound then charges only the switch.
- **Drops** contribute `S(t)` of ADR 0072, already fixed per type.
- **Foreign calls** contribute nothing to the coroutine's stack by default, because they run on another stack (section 6).

The bound of a coroutine is the bound of its body, plus the switch's save area and a per-target margin from `Pia.Target` (section 3).

### 3. The frame sizes are checked in the object

A proof over `frame f` is only as good as the numbers put in for it. They come from the code generator after optimisation, so they are checked where ADR 0104 checks the final object:

- piac runs LLVM's code generator in process, so it reads each function's frame size from the code generator itself (the numbers clang's `-fstack-usage` prints, and ELF's `.stack_sizes` section records), on both targets. It evaluates each proved bound with the measured frames. Code inlined into a function is in that function's measured frame, and its call sites become the caller's: the check walks the call graph of the object, not the source, and charges each inlined body to the function it was inlined into.
- A function with a dynamic frame (an `alloca` whose size is not a constant) fails the check unless its size is a bound the proof stated, as `with_arena n` does (its `n` is in the frame).
- The per-target margin covers what is not in any frame: the x86_64 red zone and arm64's 128-byte one below the stack pointer, and the save area of the switch. It is part of `Pia.Target` (ADR 0049).
- **Signals never run on a coroutine stack.** The runtime gives each worker thread an alternate signal stack (`sigaltstack`) and installs every handler with `SA_ONSTACK`, so a signal's frames are never charged to a coroutine.
- The check fails the build, naming the function, its bound and the measured frames. It is part of the certificate (ADR 0024): an importer's coroutine bound adds the exporter's evaluated bound, recorded per target.

### 4. The runtime holds the slots that values pass through

Values pass between stacks only through **slots that the runtime holds**, outside every stack. A slot is a block of a runtime `pool` (ADR 0100, section 3), so it refines the same `Blocks` theory: a slot is live while it holds a value.

- **`resume g v`** moves `v` into `g`'s in-slot and switches to `g`'s stack. `g` takes it out. **`yield y x`** moves `x` into the out-slot and switches back. `resume` returns `Yielded x` or `Done r`, taken out of the slot.
- **A slot holds a value exactly once.** Put requires the slot not live and takes it; take requires it live and gives it back. Values are `moved` in and out, so a value is never on two stacks at once and never lost: that is the linearity check and the `Blocks` axioms, as for any lease.
- **No stack holds a reference into another stack, with two exceptions, both loans with a proved end.** First, a task spawned in a `scope` may borrow from the stack of the code that opened the scope, because the scope joins every task before its frame can return (ADR 0027). Second, a coroutine may yield a loan of its own memory, `yield y (borrowed x)`. The loan is lent from the handle, and `resume g` is a write to `g`, so the loan ends there (ADR 0103). A lending generator is proved not to leave a reference to a frame that the next step pops.
- **A yielder or a fibre stays on its own stack.** Either one is the capability to switch away from one stack, so it is not `sendable` and cannot be put in a slot, captured by a spawned task or stored past the call it was lent to (it is always `borrowed`). A closure or box that captures one inherits that, so a box handed the yielder can suspend its own coroutine during the call, which its arrow shows, but can never make another stack yield on this one's behalf. Yielding from inside a box adds no stack: the frames stay where they are until the coroutine is resumed.
- **A coroutine cannot resume itself.** Its handle is held `inout` by whoever resumes it, for the whole of the resume, so it cannot be moved into a slot the coroutine could reach. This is the borrow rule, with no new check.
- **Handles are `@linear`.** A coroutine is ended by running it to `Done` or by `cancel g`, which resumes it with every suspension returning `Err Cancelled`, so `?` unwinds it through its `defer`s and drops (ADR 0028) and its stack is given back. A handle cannot be dropped while it is suspended.

A prototype of the handoff, a slot with a linear ticket, proves its 9 goals in 30 ms with the prebuilt piac of main, and piac refuses a second take of one ticket and a ticket never taken, with the errors of the linearity check.

So Dean's model is two allocators of one theory: the stack allocator lends each coroutine its stack, and the slot pool lends each handoff its cell. Both are proved against `Blocks`; neither is trusted.

### 5. The switch is a Pia function lowered per target

`Pia.Coro.switch (from : inout context) (to : inout context)` saves the callee-saved registers and the stack pointer in `from` and loads them from `to`:

- x86_64 SysV: `rbx`, `rbp`, `r12` to `r15`, `rsp`, and the MXCSR and x87 control words.
- arm64 (AAPCS64 and Apple's variant): `x19` to `x28`, `fp`, `lr`, `sp`, and `d8` to `d15`.

It is a Pia function with an `@lower` per target (ADR 0065), not a builtin. Its Pia body is its specification over `Pia.Target`'s register file: after the switch, the callee-saved registers and stack pointer are `to`'s, and `from` holds what they were. The lowering is about twenty instructions of `llvm.inline_asm` per target, listed as a trusted `lowering` item (ADR 0065), because no ISA model is in the proof yet. It is tested by a battery that fills every callee-saved register with a pattern, switches through a chain of stacks and back, and checks each one, on both CI targets. A later step proves it against a formal ISA model, as ADR 0052 does for the atomics tables.

The switch also:

- writes DWARF call-frame information that ends a backtrace at the coroutine's entry, so a debugger's `bt` on a coroutine shows its frames and stops (section 8);
- calls the sanitizers' fibre hooks in sanitizer builds (`__sanitizer_start_switch_fiber` and `__sanitizer_finish_switch_fiber` for ASan, `__tsan_switch_to_fiber` for TSan, ADR 0025);
- is not a fence. Moving a task between threads is ordered by the scheduler's queues, section 7.

### 6. Foreign calls run on the worker's system stack

A foreign function's stack use is not something Pia can prove. By default, a foreign call made on a coroutine stack switches to the worker thread's own stack, runs there and switches back, as Go runs cgo calls on the system stack. The C code gets the stack it would get in a C program, so nothing new is trusted, and the coroutine's bound charges only the switch.

- **`@stack(n)` on an extern** states a bound, as a trusted item listed in the trust report, and lets the call run in place, which saves two switches. `Pia.Sys.Posix`'s thin system-call wrappers carry it.
- **No foreign frame is ever on a stack at a suspension.** A callback from C into Pia may not suspend. So foreign code never sees its stack change thread, and per-thread state such as `errno` stays with the thread that set it.
- `@blocking` calls still go through `Pia.Task.offload` (ADR 0027), which parks the task and runs the call on the blocking pool.

### 7. Green threads: tasks on stacks, on a scheduler written in Pia

ADR 0027's tasks gain a second kind: a green thread is a task on a stack of its own, and a function given its `fibre` may park it from any depth. Tasks made from `@suspends` functions stay stackless frames. `Pia.Task` keeps its design and runs both:

- **Workers and queues.** One OS thread per performance core, each with a work-stealing deque written over `atomic<T>` (ADR 0052) and proved by the model checker under RC11. A task parked on one worker and resumed on another is ordered by the queue: the release that publishes it and the acquire that takes it are the happens-before edge for everything on its stack.
- **Migration needs `sendable`.** A task may move between workers only at a suspension, and only if everything live across that suspension is `sendable`. Each suspending call is a suspension point of its caller too, so the check is local to each function. A task whose live values are not `sendable` is started with `spawn_local`, which keeps it on one worker.
- **Waking is a sender's completion.** `wait s` on a sender (ADR 0106) connects a receiver whose `value` puts the result in the task's slot and makes the task runnable. I/O readiness from kqueue on macOS and io_uring or epoll on Linux (ADR 0050) completes the same way. Timers too.
- **Progress is proved by default.** Every segment of a task between two suspensions terminates, because every loop and recursion is proved to. The run queues are first in, first out, and the scheduler's `Fair` theory says a task made runnable behind `p` others runs after at most `p` segments on its worker, or sooner if stolen. So a runnable task is never starved, without preemption.
- **Latency is an opt-in bound.** How long a segment runs is a cost, not a progress fact. A function may bound the work between its suspensions with `costs iterations <= e` per segment, and a lint, `long_segment`, names segments that loop over unbounded input without a suspension and without a bound.
- **Deadlock.** ADR 0027's goals for locks and channels are unchanged. Resuming a running coroutine is ruled out by section 4.
- **`spread`** (ADRs 0060, 0086) moves onto the same scheduler when `Pia.Task` lands, as ADR 0027 planned: a chunk is a task, and a chunk waiting at a collective parks instead of blocking a thread. Section 7b says how it was built.

### 7a. Thundering herds and starvation

Dean (2026-12-07): "How do we manage thundering herds and starvation of tasks in the queues?" Termination of every segment (section 7) rules out a task that never gives the worker back, but not a herd, a task that is never picked, or a task whose waits all complete at once and so never suspends. Each is designed out, and each design is a fact the proof states.

**Herds: every wake is paid for by something released.**

- **Waking hands over, it does not invite.** Every primitive that tasks wait on (a lock, a channel end, a semaphore, a sender's completion) keeps its waiters in a first-in, first-out queue and wakes only as many as it can satisfy, handing each one the unit it was woken for: the lock, the message, the permit. A woken task never wakes to find another took it, so it never re-contends. The `Wake` theory says it: the waiters woken by a release are at most the units released, and the first of them are woken in arrival order.
- **Broadcasts are batches.** Where a condition really is true for everyone (a barrier, an epoch boundary, a scope's cancellation), the waiters are made runnable as one batch, spread over the workers' queues in one pass, not one wake and one thread each.
- **Idle workers are woken one at a time.** A worker with nothing to do first searches (steals) and then parks. A new task wakes a parked worker only when no worker is searching, and at most one at a time, as Go's spinning threads and Tokio's searching count do. The count of searching workers is an atomic whose protocol (at most one wake per new task, and no lost wake-ups: a task made runnable while every worker parks is always seen by one) is checked by the model checker under RC11 (ADR 0052).
- **I/O readiness is per worker.** Each worker has its own io_uring ring on Linux, and kqueue on macOS; a listening socket is opened once per worker with `SO_REUSEPORT`, so a new connection wakes one worker, not every worker blocked in `accept`. Where one descriptor must be shared, epoll's `EPOLLEXCLUSIVE` wakes one.
- **Timers that fire together are a batch** from one tick of the timer wheel.

**Starvation: every runnable task runs within a bound the proof states.**

- **Local queues are first in, first out.** A worker takes from the head of its own queue, and a thief steals from the head too, the oldest first. Stealing only ever makes a task run sooner.
- **The fast path for message passing is capped.** A task woken by the task now running goes in a one-task slot that runs next, which keeps a request and its reply on one core. A worker takes at most 3 tasks in a row from that slot before it goes back to its queue's head, so two tasks passing a message back and forth cannot starve the rest (Tokio caps its slot the same way).
- **The shared queue is polled on a schedule.** Tasks woken from outside the workers (a timer, a completion on another thread, a spawn from a non-worker) go to a shared injection queue, and every worker takes from it once in every 61 tasks it runs, and whenever its own queue is empty, as Go's scheduler does. So a task in the injection queue cannot be starved by busy local queues.
- **A task whose waits complete at once still yields.** A task reading a socket that always has data never suspends, so termination of its segments does not help the others. Each task has a budget of 128 completed waits; when it is spent, the next `wait` suspends the task and puts it at the back of its queue, even if what it waits for is ready (Tokio's cooperative budget). With a `costs` bound on the work between its waits, that bounds how long a task can hold a worker.
- **Locks hand over in order.** A released lock goes to the longest waiter, so no task can be overtaken forever. Letting a running task barge in ahead of the queue is faster under contention and is an opt-in (`mutex_barging`), with the bound on overtaking it gives stated in its contract, as Go's mutex switches to hand-off after a waiter has waited 1 ms.
- **No priorities by default.** Everything is first in, first out, so nothing can starve behind a higher priority. Priorities, when a program needs them, are an opt-in scheduler with ageing, whose contract states the longest a low-priority task can wait.

**What the `Fair` theory proves.** A task made runnable on a worker with `p` tasks ahead of it runs within `p + 3 * (p + 1) + ceil(p / 61) + 1` of that worker's segments, or sooner if it is stolen: its queue position, the slot's cap for each task ahead of it, and the injection polls among them. A task in the injection queue at position `q` runs within `61 * (q + 1)` segments of every worker. Both are about segments; with the cooperative budget and an opt-in `costs` bound per segment they become bounds on time.

**Overload is backpressure, not an unbounded queue.** Every task has a stack from the heap, so `spawn` is fallible: when memory runs out it returns `Err OutOfMemory` to the code that tried, which can shed load. A scope can also cap how many tasks it holds (`scope_bounded n`), and then `spawn` waits for a slot, which pushes back on whoever is producing work. Channels are always bounded (ADR 0027).

### 7b. What runs a `spread` (amendment, 2026-12-28, #988)

A `spread` is written anywhere, in a task or in a program that has none, and its body is a function of a range. So it needs no coroutine for each part, only workers that have nothing else to do.

- **The loop is a call.** Codegen makes `f.spread(captures, lo, hi)` of the body in `f`, and of the loop a call of `__pia_spread`, a C function that `Pia.Task.Spread` defines, with a record of the captures in the caller's frame. Nothing is allocated.
- **The caller starts at once** and takes part after part, eight for each worker, with an atomic counter. It puts the loop on a board that the process has one of. A worker that finds no task looks there and takes parts too, until none is left or a task can go on. So tasks come before loops, and a loop never waits for a worker to be free.
- **The caller waits only for parts that others are still on.** A task waits at a door, as it does for the end of another task, and its worker runs other tasks meanwhile. It goes on on the same worker, whatever its body holds, since the source has nothing there that says it could move. A thread that runs no task looks for some 20 microseconds and then sleeps.
- **A program with no crew has one for this**, a worker for each processor but the caller's, started by the first spread of a thread that is in no crew. It ends with the process.
- **One place of the board is one atomic word**: the record's address, whether parts are left, and how many threads are in. A worker comes in by one step that sees all three, so none reads the record of a loop that is over. `Pia.Task.Board` has it, proved and with nothing trusted, and `tests/orders/spread_board.pia` tries every order of its steps.
- **Collectives stay phases** (ADR 0086), and the task waits at the end of each. Section 7 said a chunk would wait at a collective. A chunk is many iterations one after another on one stack, so it cannot wait inside one of them for the next. Its caller does, which gives other tasks the worker in the same way.
- **What a spread is to the code around it.** A task may stop there and another run on its thread. So a function may not start one with the lock of a `@locked` state held, nor if it uses a `@per_thread` state itself. piac marks each function that starts one through its calls `@spreads` in the interface. Nothing is asked about other states: they are one task's, or `Pia.Task.Crew` has asked that what crosses is `Sendable`.
- **The stack.** A part runs on its thread's own stack, as a C function does, because the compiler cannot tell a worker's coroutine how deep every loop's body goes. The call itself counts 4,096 bytes.
- **One crew for one program.** `piac --link` puts the modules under `Pia.Task.Spread` in the program's unit when a module of it has a `spread`, so a task that starts one is known for one of its crew. Objects that are linked one by one take them from `libpia_spread.a`.

**Measured** on four virtual processors of an x86_64 cloud machine, the medians of 15 runs, in turn with the old runtime. A loop that writes one word in each iteration:

| Iterations | MLIR's async runtime | `Pia.Task.Spread` |
| ---: | ---: | ---: |
| 1 | 11 ns | 20 ns |
| 8 | 74 µs | 0.6 µs |
| 1,000 | 42 µs | 1.2 µs |
| 100,000 | 112 µs | 21 µs |
| 4,194,304 | 894 µs | 557 µs |

With 2,000 multiplications in each of 1,000 iterations it is 306 µs against 175. The old runtime allocated a task for each block of the loop and woke a thread for it, however short the loop was. Now the caller has often done the whole of a short loop before a worker looks at the board.

The REPL and code that runs at compile time have a small pool of C++ threads under the same name, since the code of a cell may be freed when it has run.

**Alternatives.** *A task for each part*: a stack each, and memory that may run out in a loop that cannot fail. *A pool of its own*, as before: twice as many threads as processors in a program with a crew, and a worker that sleeps while its task's loop runs elsewhere. *Leaving it to the caller which crew helps*, with a `hand` as an argument: a `spread` in a library would then need one in every signature on the way.

### 8. What is proved, and what is trusted

| Property | How |
| --- | --- |
| No stack overflow on a coroutine stack | the `stack` bound (section 2), the frames checked in the object (section 3), signals off the stack, foreign calls off the stack (section 6) |
| A stack is given back once, never while used | the stack is a `@linear` lease of a `Freeing` allocator, refining `Blocks` |
| No reference into a stack outlives its frame | values cross stacks only by moving through slots; the two loans that cross (scope borrows, yielded loans) end at `join` and at `resume` (ADR 0042, ADR 0103) |
| Each handoff delivers once | slots refine `Blocks`; values are `moved` |
| No self-resume, no resume of a finished coroutine | borrow of the handle during `resume`; `Done` consumes the handle |
| No race on migrated stacks | `sendable` at each suspension; acquire/release in the queues, checked under RC11 (ADR 0052) |
| Every runnable task runs | segment termination plus the `Fair` theory of the queues |
| No thundering herd | wake-one hand-off by every primitive (`Wake` theory), batched broadcasts, one searching worker, per-worker I/O and `SO_REUSEPORT`; the wake protocol model-checked under RC11 |
| A runnable task runs within a stated number of segments | FIFO queues, the capped message slot, injection polls every 61 tasks, the cooperative budget (section 7a) |
| Latency of a segment | opt-in `costs` bounds |

Trusted, and listed in the trust report: the switch's lowering per target (section 5), until it is proved against an ISA model; the frame sizes LLVM's code generator reports (cross-checked in tests against the stack adjustment in each function's prologue); `@stack(n)` on externs; the kernel's `mmap`, `sigaltstack` and `sigaction`, as for any Pia program.

The debugger support that #77 asks for follows: a `pia fibres` command for gdb and lldb lists the coroutines, and `bt` on one walks its stack from the saved context through the CFI of section 5. It is taught in [debugging.md](../debugging.md#coroutines).

As built (2026-12-25, #987): the list costs a program three words in each coroutine's block, not a table every coroutine would be linked into. `Pia.Coro` writes a mark, the block's own address and its size when it makes a coroutine, and clears the mark when it frees one. The command, `tools/debug/pia_fibres.py`, reads the static of u64's default heap, looks for marks in the spans it has used, and takes one whose address agrees. It writes nothing to the program and runs none of its code, so it reads a core file as well. In gdb an unwinder makes the chosen coroutine's saved registers the caller of frame 0; in lldb an operating system plug-in shows it as a thread. A kind of coroutine is one reader function, so tasks and stackless frames add theirs beside this one.

### 9. Strongest by default, every relaxation opt-in

- A coroutine or task whose stack bound is not proved is a compile error, naming the call without a bound.
- `Pia.Coro.on_big_stack n f x` accepts one call with no bound, as a trust item (amended by Dean, 2026-12-25: there is no `--allow-unproved=stack:` flag). The call gets a stack of its own of `n` bytes with a guard page below it, so an overflow faults instead of corrupting memory, and the trust report lists each one. The choice is in the source beside the call it is about, and the coroutine that makes the call keeps its proved bound.
- Proved stacks have no guard page by default: the proof says it would never be touched, and a guard costs a page and an `mprotect` per stack. `--stack-guards` adds one to every stack of a page or more, as hardening.

### 10. Syntax

Nothing new in the grammar. `wait` and `yield` are ADR 0027's keywords. In a stackless generator `yield x` suspends its frame as ADR 0027 designed; with a yielder, `yield y x` hands `x` to it and switches stacks. `yielder` and `fibre` are library types. `costs stack` is ADR 0062's clause with a new counter name, which like `iterations` is a name only after `costs` and `spent`. `@stack(n)` is a new attribute on externs. `Pia.Coro` and `Pia.Task` are library modules.

```ocaml
import Pia.Coro { coro, yielder, make, resume, Yielded, Done }

let rec visit (t : borrowed in tree) (y : borrowed inout yielder u32) : unit
  costs stack <= height t * frame visit
  decreases t
= match t with
  | Leaf -> ()
  | Node (l, k, r) -> visit l y; yield y k; visit r y

(* make evaluates visit's bound for t, and takes a stack of that size. *)
let keys (t : borrowed in tree) : result (coro u32 unit) oom =
  make (let (y) => visit t y)
```

## Steps

Steps 1 to 9 are tracked from #980; step 10 is #979. The stackless coroutines of ADR 0027 (#77) are built as that ADR planned, independently of these steps.

1. **The `stack` counter** in the verifier: `frame f` constants, peak semantics, inferred bounds for call graphs without recursion, `costs stack` on recursion with `Pia.Coro.Stack`'s lemmas, bounds through function references and concept requirements, drops' `S(t)`, `@stack(n)` on externs. Tests in `tests/verify/stack_bounds.pia`.
2. **The object check** (section 3): frame sizes from the code generator, the call graph of the object with inlining, dynamic frames, the per-target margin in `Pia.Target`, evaluated bounds in the certificate. Steps 1 and 2 land together: a bound with no check against the object is not a proof.
3. **`Pia.Coro.switch`** with its `@lower` for both targets, the register battery, CFI, and the sanitizer hooks.
4. **`Pia.Coro.stacks`**, the stack allocator as a `Freeing` instance over the default heap, and the slot pool.
5. **`Pia.Coro`**: `coro`, `yielder`, `make`, `resume`, `yield y x`, `cancel`, a green thread `wait`ing on a stackless frame, loans that end at `resume`, the foreign-call switch to the system stack. A generator over a tree, a lending generator, and the errors (self-resume, a dangling yielded loan, an unbounded callee) as tests.
6. **`Pia.Task` running both kinds** (#78): workers, the wake-one primitives and the searching-worker protocol, the capped slot, the injection queue and the cooperative budget (section 7a), the deques under RC11, `spawn` of a `@suspends` function or of one that takes a `fibre`, `spawn_local`, `sendable` at suspensions, `wait` on senders, kqueue and io_uring, `offload`, `sigaltstack`, and the `Fair` theory.
7. **Debugging**: `pia fibres` for gdb and lldb, and the coroutine section of debugging.md with real sessions (#77's acceptance item).
8. **`spread` on `Pia.Task`**, with collectives that park.
9. **Benchmarks**, like for like, with build times: a switch, a spawn and a generator over a tree, against Go's goroutines, Boost.Context and Rust's async on Tokio, and a ping-pong server against Go's `net/http` and Tokio, each starting empty and freeing what it takes.

10. **A pattern catalogue** (Dean, 2026-12-07): `docs/coroutine-patterns.md` and a section of the `pia-language` skill, one page per pattern with its shape, a proved example in `tests/verify`, what the proof guarantees and when to reach for another pattern. It starts with leader and followers, explicit wake-up and hand-off, mixing stackful and stackless coroutines (the parser of docs/concurrency.md), pipelines and fan-out with bounded channels, scatter and gather, worker pools, request and reply, generators and lending generators, epochs over a shared state (the game engine), islands with migration that never waits (the genetic algorithm), supervision and cancellation of a scope, timeouts and deadlines, rate limiting, and backpressure. Each pattern that ADR 0027's deadlock stage 2 matches carries its pattern lemma, so using the pattern is also how the proof goes through. Patterns land with the steps that make them runnable.

Nothing is deferred that leaves a name weaker than it says. Proved stacks without a guard page are not a hollow default: the proof is the guarantee and a guard is extra hardening. Steps 1 and 2 must land together, since a bound unchecked against the object would be a trusted proof.

### As built, steps 1 and 2 (2026-12-24)

- `costs stack <= e` counts the function's own frame, so `e` is the whole need of a call of it. Section 2's `frame g + bound(g)` per callee is this bound of `g`.
- The verifier proves a bound over `frame f` for every frame size from 16 bytes to 2 GiB. A literal bound, `costs stack <= 512`, has no proof over unknown frames, so it makes no goal and is checked in the object alone, `--verify` saying so.
- `ReadFrames` counts what a leaf keeps in the red zone in its frame, so the per-target margin of section 3 has only the switch's save area and foreign code to cover.
- ThinLTO bitcode of a module with stack bounds is refused, since frames would be laid out after the check; `piac --link` checks them again.
- Section 6 is built in codegen (`switchForeignCalls` in `src/codegen/StackCheck.cpp`): in the code that a function with a stack bound can reach, a call of an extern without `@stack(n)` goes through a trampoline, `f.on_thread`, which stores the arguments in the caller's frame and crosses to the thread's own stack. A thread-local word holds where that stack was left, set by `Pia.Coro.Switch.enter` at each resume. It is unset on a thread that runs no coroutine, and the call then runs where it is. A call counts 256 bytes. A function of another module whose interface states no bound goes the same way, since no stack may be left half way there: it must take nothing that can suspend its caller: a function, a box, a coroutine, or a value to write whose type is marked `@waits` or `@migrates`, such as a `hand`. One that takes such a thing states a bound, and calling it without one where a bound is needed is an error.
- `Pia.Coro.on_big_stack n f x` takes the size of its stack at the call and not from a `--stack-size` flag, so the size is chosen by who knows the call. Each use is in the trust report. `make_committed` backs the stack's pages with `MADV_POPULATE_WRITE`, or by locking and unlocking them. Where the system overcommits, its OOM killer may still act first.
- A call through a function reference or a box costs what its arrow or requirement states, on every counter and not only the stack; before, a bound on `calls` or `iterations` over such a call left it out (#1705). Codegen puts the bound on the indirect call, and holds every entry it can reach to it, the box descriptor's and the C ABI adapter's included.
- A box's drop is bounded by its concept's `drop` requirement, `let drop : (x : moved t) -> unit costs stack <= 128`, which a type with nothing to drop meets. Section 2's fixed `S(t)` is then this number for a `box c`, and the drop function's own bound for any other type.
- `@frame(n)` (Dean, 2026-12-24) promises one function's frame. The proof takes `frame f` to be at most n, and the object is refused if it is not, so a bound over frames has a value in bytes that code can compute before there is a stack, and a literal bound of a function that promises its own frame is proved.
- `stack f` in code is the depth of `f` in the object, which is what a coroutine with no recursion is sized by. `stack f n` leaves out the calls whose bounds are over their arguments and adds n for them.
- The hidden-cycle argument of section 2 is `stack_sound`, `stack_descends` and `hidden_cycle` in tests/lean/CallRule.lean.
- An interface's `@frame(n)` reaches importers, so a bound over the frames of a function of another module is a number of bytes there too. The definition must promise as much, which its own object is held to.
- The certificate (format 11) records, for the object's target, the bytes each exported function with a bound needs, and the frame of one whose bound is over its arguments. No importer's proof reads them: a stated bound is in the interface, whose hash the certificate already has, and a function whose interface states none runs on the thread's own stack. So a library may be compiled again with larger frames, within its bounds, and its importers' proofs still stand.
- There is no margin in `Pia.Target`. The red zone is counted in each leaf's frame, the switch's save area is in the frame that switches, and `Pia.Coro.make` adds 64 words to what the body needs, for what no frame counts, beside the 24 the coroutine keeps its state in.
- Piac installs no signal handlers. A thread that runs `Pia.Task.Crew` or `Pia.Task.Fibre` has an alternate stack for signals while it does (`Pia.Coro.Memory.take_signals`). A program that installs a handler installs it with `SA_ONSTACK`, and one that resumes coroutines with neither module gives its thread such a stack itself, since a handler's frames are in no bound.
- The stack an allocator uses to take back a box's out-of-line object has no bound yet; dropping such a box where a bound is needed is an error, never a guess.

### As built, step 3 (2026-12-25)

- `Pia.Coro.Switch` has `prepare c stack f x`, which makes the context of a new stack that runs `f x`, and `switch from to`. A context is 8 words in a buffer. `f` is a borrowed function reference, so it may capture. Its closure lives in the frame that made it, so the first switch to the new stack must come before that frame returns: `start from to stack f x` prepares and switches in one call.
- **The compiler saves most of the registers, not the switch.** The assembly names every register it does not save as overwritten, so LLVM saves the ones that hold something in the caller's frame. The context holds the stack pointer, the frame pointer, the base pointer LLVM may use (`rbx`, `x19`), the address to go on at, and the floating-point control words (`mxcsr` and the x87 control word, `fpcr`). So the switch costs only what is live where it is inlined, and the save area is in a frame that section 3 already measures, not in a margin.
- `@lower` splices a function reference as the function's address, and `$f.env` as its closure, which `prepare` needs.
- A backtrace ends at a stack's first instruction by `.cfi_undefined` and a zero frame pointer. A module with such a block gives each of its functions an unwind table.
- With `--lower=off` there is no Pia body that could move to another stack, so the program stops (`abort`).
- The sanitizers' fibre hooks wait for sanitizer builds themselves ([ADR 0025](0025-sanitizers.md)), which piac does not have yet: there is no instrumented Pia code for them to inform.

### As built, step 4 (2026-12-25)

- `Pia.Coro` lays a coroutine out in one block of u64's default heap: its 24 words, then its three slots, for what it yields, what it is sent and what it ends with, then its stack. So a slot is live as long as the coroutine is, and is no lease of its own, as section 4 had it: making a coroutine took four blocks that way and nearly twice as long (#1862). The slots are still outside the stack, whose bytes start after them, and each still holds a value exactly once, which the module's `put` and `get` say and its `@trusted` stands for.

### As built, step 6, the workers (2026-12-27)

- **`Pia.Task.Crew` is a module beside `Pia.Task.Fibre`, not a change of it.** A `fibre` stays with one OS thread, so its tasks may hold anything. A `hand` may go on in another. The two are different types, so a function says by its parameter which it needs, and nothing is asked of a program that has one thread.
- **`@migrates` is how section 7's rule is said.** It marks the `hand`'s type, and piac checks each call that is lent one to write: what the function uses after it, or in a later turn of a loop around it, is `Sendable`. A generic is asked once, where it is defined.
- **A task's words are in its coroutine's block**: the link of the shared queue, who waits for its end, what it asked when it stopped, and its worker. Only the second is atomic. The one that joins puts itself there after its worker has left its stack, by a compare and swap, and the one that ends swaps in a mark, so whichever is second sees the first and runs the waiter once.
- **One that rests alone is no news.** A worker that puts a task back in its own empty queue wakes nobody, as it takes that task again next.
- **What a task waits at is a door**, one atomic word that `Pia.Task.Finish` has: the end of another task, its turn for a lock, room in a channel. Whoever opens the door has the waiter run next on the same worker, up to three such in a row. `Pia.Task.Crew.Lock` and `Pia.Task.Crew.Chan` keep a line of places on the waiters' own stacks under a spin word, so waiting takes no memory. A lock is handed to the first in the line, and room in a channel is kept for the sender that waited longest.
- **Each worker asks the system for its own tasks' news** (`Pia.Task.Crew.Net`), with epoll on Linux and kqueue on macOS, as `Pia.Io` does. A worker that has such tasks sleeps in that one call, with its bell among the descriptors, until the first timer is due, and it looks without waiting every 61 turns and before it steals. A socket is attached to the worker whose task first waited for it, edge-triggered, and follows its task: once that has waited four times in a row on another worker, the socket moves there. Else the worker that accepted a connection would have its news for good, and the others would come for each piece of it. News that comes between a task's failed call and its wait is not lost: a gate counts the news of each direction, and a task stands at the gate only if the count is the one it read before the call.
- **News of a listener lets in one task**, and each task that took a connection lets in the next. So one listener serves the crew without a herd. Section 7 had one per worker with `SO_REUSEPORT`. It was built and measured (#989) and left out: once sockets followed their tasks, it gave 7% more requests with 64 connections and 2% with 1,000, and the system then fixes each connection to a worker by a hash, however busy that one is.
- **A body may own values that must be consumed** (#1866), such as the sender of a channel or another coroutine. It waits in the coroutine's block until its stack takes it, and `make` and `spawn` give it back when there is no memory for the stack.
- **The budget of 128 waits** is a word of the worker, set when a task's turn begins. A call that found what it wanted there already takes one from it, and the call that takes the last lets the others run.
- **Groups and signals** (`Pia.Task.Crew.Scope`, `.Signal`, `.Promise`). `scope_bounded` is `make_bounded n`. A task that ends leaves its ticket on the scope's list, and the holder is woken once, when as many have ended as it waits for. An event, a barrier and a promise queue all that wait for them as one batch.
- **`offload`** is `Pia.Task.Crew.Offload`, over the same helper threads as `Pia.Io.Offload` (`Pia.Sys.Helper`). A helper has one end of a pair of sockets, so a job's end is news for the worker's poller like any other. `@waits` on a type is the rule for `@blocking` calls said for green threads: who is lent a `fibre`, a `hand` or a `local` may not make one.
- **`spawn_local`** gives its body a `local` in place of a hand. Its type is not `@migrates`, so nothing is asked of what the body holds, and `with_hand` lends a hand for one call. Such tasks are in a list of their worker's own, which no other takes from. Other threads let them go on through the worker's inbox (`Pia.Task.Inbox`), one atomic word that also says whether the worker sleeps, so none is missed.
- **A worker takes in from outside only what it has room for** (#989). Every 61 turns, and when it has run out, it moves up to 64 tasks from the queue of all to the back of its own and then asks for news, unless its own is more than half full. Before that the news of a thousand sockets filled the queue of 256, the rest went to the queue of all, and there each waited for one pick in 61: one request in a hundred took 67 ms, and takes 5 now. A worker whose own queue stays more than half full looks for news every 488 turns all the same.
- **Functions that wait run in the same queues** (`Pia.Task.Crew.Frames`, #78, 2026-12-28). Such a task has the four words that a coroutine's block has, a mark in the last of them, and the address of the function that steps its frame, which runs on the worker's own stack. It names the door it waits at through a word of the worker, and its place in a line is in its cell, since a frame is moved out of the cell while it runs. The function that steps it is `@threadsafe`, so piac looks into the body for what only one thread may use (#2189). A scope of such tasks (`Pia.Task.Crew.Frames.Scope`) may be given the allocator that their memory comes from: an ended task leaves its block on the scope's list, and only the scope's holder calls the allocator. Stacks still come from the default heap (#2217).
- **The three constants stay** (#989). Three tasks in a row through the slot: with one, 64 pairs that send a number back and forth take 20% longer, and with seven 4% less, which is not worth the longer wait of the others. The 61 turns against 31 and 127, and the budget of 128 waits against 64 and 256, made no difference that stood out from the noise in the server of `bench/pingpong`.
- **The `Fair` theory is `Pia.Task.Turns`**, and the scheduler calls it: `first n` says where pick `n` looks first, `may_follow` whether a task that was let go on may run before the next pick. A task with `p` others before it runs within `8 * (p + 1) + 8 * (p / 60) + 19` turns of its worker, and one in the queue of all within `244 * (q + 1) + 3` turns of any worker, or it has been moved by then behind at most 191 others in that worker's own queue. Section 7a had half as much for a worker's own queue, before every other pick went to the tasks that stay, and 61 for the queue of all, which left out the three that may follow each pick. Writing it found a fault: when the tasks that stay had every second turn, a worker whose picks came at each fourth turn never looked in its own queue. The picks have a count of their own now.
- **The `Wake` theory is `Pia.Task.Turns.Units`**: a unit that is given back wakes at most one task, and nobody waits while one is free.

## Consequences

- Two kinds of coroutine, chosen by what the code does: stackless frames where every suspension is in the function's own body, and stacks where suspensions are deep. Deep suspension needs no colouring, only a capability passed down.
- A coroutine costs what its proof says, rounded to a heap size class, so a small stackful coroutine costs little more than a stackless frame, and a deep one is sized for its input instead of guessed.
- Recursive code that runs on a coroutine needs a stack bound over its measure. Most code writes nothing, since bounds are inferred without recursion.
- A function reference without a stack bound cannot be called on a coroutine stack. Library arrows that are called from tasks gain bounds.
- Every stackful coroutine takes and gives back one block of the heap, O(1); a stack is never rooted in its caller's. A generator's frame is a value in its caller's.
- Foreign calls from coroutines pay two switches unless their extern states `@stack(n)`.
- The code generator's frame sizes join the build's checks; a change in LLVM that grows a frame past a proved bound fails the build instead of a run.
- ADR 0027's first bullet is amended: stackless coroutines stay (#77), and stackful ones are new issues filed once this is accepted. docs/concurrency.md section 1 describes both.
