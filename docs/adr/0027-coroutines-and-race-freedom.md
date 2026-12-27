# 27. Stackless coroutines, structured tasks, and race freedom proved from permissions

Date: 2026-11-21

Status: Accepted (2026-11-21, with deadlock freedom for channel communication added at Dean's request). Its first bullet is amended by [ADR 0119](0119-coroutines-on-stacks-proved-big-enough.md) (Accepted 2026-12-07): stackless coroutines stay, and stackful coroutines and green threads on stacks proved big enough join them. The same bullet is amended again by Dean's choice of 2026-12-25: a generator's frame is a plain value that never allocates, which piac splits out of the body itself, rather than an `llvm.coro.*` frame ([amendment](#amendment-2026-12-25-a-generators-frame-is-a-plain-value)).

## Context

Dean wants coroutines or green threads in Pia, locking and synchronisation and communication primitives, and a prover that says whether access to a resource could race. [ADR 0014](0014-concurrency-model.md) made Pia concurrent by default and ruled out races on tiles by moving them to workers, but did not cover tasks, locks, atomics, channels or shared resources in general. [ADR 0004](0004-strongest-guarantee-by-default.md) requires an unproved race to be a compile error. The detail is in [docs/concurrency.md](../concurrency.md).

## Decision

- **Stackless coroutines.** A function that suspends is compiled to a state machine whose frame has a size known at compile time, lowered through LLVM's `llvm.coro.*` intrinsics. Stackful green threads are rejected, because their stack size is a goal Pia cannot prove in general. "Green threads" are tasks on a scheduler written in Pia (`Pia.Task`: work-stealing workers over `Pia.Sys.Thread`, kqueue for I/O, a deterministic mode for tests and counterexample replay). `spread` and the collectives run on the same scheduler.
- **Keywords `wait` and `yield`**, and an `@suspends` effect that is inferred inside a module and written in exported interfaces. Blocking foreign calls are marked `@blocking` and must go through `Pia.Task.offload` from suspending code.
- **Structured tasks.** `spawn` returns a `@linear` `task<T>` that must be joined inside the `scope` that started it, so tasks may borrow from their parent. No detached tasks in the first version. Cancellation is an explicit token.
- **Primitives in the library** (`Pia.Sync`, `Pia.Chan`): `mutex<T>` and `rwlock<T>` own their data and are reached only through scoped `lock` closures that may not suspend, with the data type's refinement as the lock invariant. `atomic<T>`, channels whose `send` takes `moved`, `once`, `barrier`, `semaphore` and `event`. No bare condition variables.
- **Static lock levels.** Each lock has `@level(n)`. A task may only acquire a lock above every level it holds, and interfaces record `@acquires(n)`. Lock-order deadlock is then a type error.
- **Race freedom from permissions.** Every pair of possibly concurrent accesses must be justified by ownership, shared `fixed` reading, proved disjointness, a lock, atomicity, or a happens-before edge. The type checker settles most of these, using the `sendable` and `shareable` concepts (derived over fields) and task boundaries. Disjointness goes to FPL ([ADR 0020](0020-presburger-for-affine-goals.md)), then Z3. The model checker settles the rest: the primitives' own implementations, protocols and deadlock, and user code built from atomics. Non-memory resources (positioned file I/O, `stdout`) carry footprints that are checked the same way.
- **Deadlock freedom for channel communication (CSP).** Every scope that uses channels has a deadlock goal: no reachable state has a set of tasks that are all blocked forever, each waiting on a `send`, `recv`, `join`, barrier or `select` that only another task in the set could complete. This includes partial deadlocks. Both channel ends are `@linear` (more senders come from `clone`), so the tasks able to wake each waiter are known, and channels are always bounded. The goal is proved in three stages. First, the channel topology is extracted from ownership: a forest whose tasks drain their inputs is deadlock-free by a lemma. Second, per-end usage protocols are inferred (and written as `@protocol` on exported parameters), checked for compatibility by the protocol metaprogram, and matched against library patterns with proved lemmas for any number of tasks: pipeline, worker pool, request and reply, scatter and gather. Third, the model checker searches the remaining scopes' protocol automata for a deadlocked state.
- **Memory orders.** Sequential consistency and release/acquire are checked from the start. `relaxed` is accepted where its value orders nothing, and otherwise is an unproved obligation until the model checker has an RC11 mode.
- **The model checker is exhaustive.** It uses DPOR and symmetry reduction. A search that hits a limit is unproved, never proved.
- **Unproved races, deadlocks and `relaxed` uses are compile errors**, with a witness (FPL sample, Z3 model or schedule). `--allow-unproved=race:...`, `deadlock:...` and `relaxed:...` accept them as trust items.
- **Certificates.** `@suspends`, `@blocking`, `@acquires`, `@threadsafe`/`@serial`, `sendable`/`shareable` of exported types, and module-state footprints are part of the interface and its hash ([ADR 0024](0024-published-proof-certificates.md)). The certificate records each race goal's stage and, for the model checker, the exhaustive search size. Accepted races, `@threadsafe` foreign claims and still-trusted primitives are trust items.

## Consequences

- The borrow checker becomes the race checker. Most programs never reach the model checker.
- Function colouring is visible, and generic code over both colours needs effect polymorphism in generics (M9).
- The model checker is substantial work. Until it lands, the primitives are trusted wrappers over `os_unfair_lock` and pthreads, and the trust report says so.
- Races between processes, for example on the file system, are out of scope.
- Channel protocols join the interface, so changing how an exported function uses a channel changes its interface hash.
- Implementation is tracked in [#74](https://github.com/pia-language/pia-lang/issues/74).

## Amendment (2026-12-25): a generator's frame is a plain value

Dean was asked where a stackless generator's frame lives (#77), and chose "a plain value that never allocates" over frames that LLVM lays out and a pool lends. LLVM's coroutine passes fix a frame's size only when they run, long after piac has laid out the types that would hold one, and they take its memory from an allocator unless they can prove it unneeded.

- **The frame.** Calling a generator `f` gives a record: a state, the value it stands at, `f`'s parameters, and a slot for each local that is live across a `yield`. It is copied, stored in a field and passed like any other record, and a copy is a second generator. A frame made from a slice borrows the slice.
- **The proof walks the body once.** The body is proved as one function that writes each value to a buffer only the proof has, `yielded`, against a contract on the whole sequence. Its loops need a `decreases`, so the sequence is finite. That one proof speaks for every way of running the body in steps because the body is pure: it may not write what it is lent, use module state, or reach a foreign function, a function reference or a box.
- **The code is split afterwards.** Once contracts are erased, `src/transforms/Generators.cpp` turns the body into branches, ends a block at each `yield`, and makes one function that enters the body at a frame's state. No `llvm.coro.*` intrinsic is used, so the split does not depend on LLVM's inlining.
- **Walks reason about a place along a run.** A theory made for each generator has a sort of runs, with a length and a value at each position. A frame is a place along one run, and a step moves the place by one, so no goal about a step needs a quantifier. The splitting is trusted, as the outlining of a `spread`'s body is.
- **Modules.** A generator is exported with its body, since an importer must know the frame's size. Its interface carries `@impure` on functions that may reach C ([ADR 0069](0069-pure-and-impure-functions.md)), so that a generator which calls one is refused in the importer too.

**`wait` and `@suspends` functions, as built** (#77, Dean, 2026-12-25). They are split the same way:

- **To the proof, `wait (g a)` is a call of `g`.** The caller goes on only once `g` has ended, and nobody else can reach what either owns or borrows meanwhile, so each function is proved on its own, against its contract, as if nothing suspended.
- **One flat frame.** After the proof, each waited function is inlined into the one that waits on it, and the whole is split at its stops, so a chain of waits is one state machine, and resuming it is one jump, however deep it stopped. A function that waits on itself has no frame of fixed size, and is an error; so is a `wait` in a lambda, a `spread` or a contract.
- **A task is a plain value.** `g a` given to a function that runs tasks is the frame, which has run nothing yet. It is `@linear`: it runs to its end, once. Nothing allocates but `Pia.Task.spawn`, which moves the frame into a slot of its type's object cache, behind a node of the run queue, so waking a task takes no memory.
- **`wait` and `yield` are not reserved.** `wait` means this only on a call of a function that suspends, so a program may have a function of that name, as `Pia.Sys.Process` does.
- **`@suspends` is inferred in a module and written in its interface.** The body goes in the interface, as a generator's does, since an importer lays out the frame; the proof stays with its module.
- **One leaf.** A task stops only where it waits on the foreign function `pia_task_pause`, which is never called: the split makes it the stop. Other C code cannot suspend.
- **Not built yet:** running a function as a task when it is generic, takes an `inout` parameter or uses module state.

## Amendment (2026-12-26): a `mutex` needs no level

The static lock levels above rule out two tasks that each hold what the other wants. As built in `Pia.Sync` (#80), a `mutex` or an `rwlock` cannot be part of such a pair. Taking one is `@suspends`, and the function that runs under a lock is a lambda, which cannot wait. So no task asks for a lock while it has one, and nothing has to be declared. `lock2` holds two and always takes them in the same order.

`@level(n)` and `@acquires(n)` are for `spin_mutex`, whose `lock` does not wait, so that one can be taken inside another (next amendment).

## Amendment (2026-12-26): levels, as built for `spin_mutex`

Dean chose on 2026-12-26 that spin locks nest by level, over never nesting. As built in `Pia.Sync.Spin` (#80):

- **The level is part of the type**, `spin_mutex pool @level(2)`. `@level(n)` is a type without values, so a lock cannot be made or passed without its level, and locks of two levels are of two types.
- **`@acquires(n)` on a function** says that it may take locks of level `n` and up, and that the functions it is given run under one of level `n`. A generic one, such as `lock`, names its lock's level parameter, `@acquires(l)`, and each instance is checked.
- **An interface has the lowest level**, not the highest: a caller that holds level 2 may call what takes 3 and up, and the highest level would not say so. It is inferred in a module, and an exported function whose interface leaves it out, or says a higher one, is an error that gives the number.
- **Under a lock** nothing may block, start a `spread`, or be called through a function reference or a box.
- **Not checked:** what a function of another module calls through a box that it keeps itself.
