# 132. Types share spans through one span pool, proved once as its own theory, and each task has its own heap per type

Date: 2026-12-12

Status: Accepted (Dean, 2026-12-13)

## Context

[ADR 0120](0120-one-default-heap-per-type-in-module-state.md) gives each type its own default heap, so a box of `node` never shares a span with a box of `token`, a proof about `node`'s boxes never sees `token`'s blocks, and each type's objects are packed together. Dean (2026-12-12) asked how this compares with a thread-caching allocator like TCMalloc, whose per-CPU or per-thread caches sit over central free lists shared by every object of a size class, whatever its type.

The comparison ([design note](https://claude.ai/artifact/1zZNmDcycJxBPxRmKyK982)) measured real TCMalloc (google/tcmalloc, Apache 2.0), glibc, real Pia, and C++ models of Pia's policy, on a 4-core Linux x86_64 container:

- **Memory moves between types badly.** With 2M objects of 64 B of one type, 90% then freed at random, and then 2M of another type, a heap per type keeps 258 MiB resident against 136 MiB for TCMalloc and 134 MiB live. The freed slots of the first type can be taken only by that type, and nothing goes back to the system before `close`.
- **Locality is better per type.** When two types of one size are made interleaved, a type's objects cover half the pages under a heap per type that they cover under TCMalloc, and walking them takes 10 ns a node against 15 to 19.
- **As a policy, it is as fast.** One thread making and freeing 64-byte objects: 9.5 ns a pair for the per-type model, 9.9 for TCMalloc's per-CPU caches, 14.4 for glibc. Pia's real `box` takes 145 ns, which is #1376 (the cache's state copied in and out of its static), not the design.
- **Each type pays fixed costs.** Every default heap maps a 2.54 GiB reservation at its first use, and its tiers have a fixed number of spans: tier 0 holds 2 MiB, so boxes of a 64-byte type stop at 32,768 (#1375).

A model where idle spans go back to one pool that every type takes from keeps the locality and the per-type books, and brings the 258 MiB down to 158 MiB when 2% of the first type survives, or 209 MiB at 10%. Dean chose it on a decision card (2026-12-12): "Shared span pool (Spans theory)".

Under four threads each freeing their own 64-byte objects, a pair costs 4.9 ns with TCMalloc's per-CPU caches, 5.8 ns with a heap per thread per type, and 55 ns with one heap per type behind a lock. With two threads making and two freeing, a heap per thread that sends frees home in arrays of 64 costs 38 ns a pair, against 16.9 for TCMalloc, 23 for glibc and 155 for the locked heap. Dean chose on a second card (2026-12-12): "Heap per task, frees sent home" (section 7).

### Prior art

- **TCMalloc** keeps a page heap of spans under its central free lists; an empty span goes back to the page heap and can serve any size class. What it shares is slots: a freed 64-byte slot is the next 64-byte object, of any type.
- **mimalloc** gives each thread its own heap of pages, a page holds one size class, and empty pages go back to a segment shared by the thread; frees from other threads go to the page's own list.
- **Bonwick's slab allocator** keeps a cache per object type over slabs from a shared page allocator, and `kmem_cache_reap` gives a cache's empty slabs back to it. This ADR is that shape: caches per type, spans from one place.

## Decision

### 1. One span pool per process

`Pia.Mem.Spans` is a new module whose static `Spans.pool : mutable` (module state in region `program`, [ADR 0120](0120-one-default-heap-per-type-in-module-state.md) section 1) is the only place a heap's tiers get memory:

- **It reserves address space once** and maps more as it runs out, so no heap has a reservation of its own. A heap made by `Heap.make` and a type's default heap both take their spans from it.
- **It lends runs of spans.** A tier's span is 64 of its units (512 B for tier 0, 32 KiB for tier 1, 2 MiB for tier 2, 128 MiB for tier 3, as today), and the pool lends them in runs: 32 tier-0 spans (16 KiB, one Apple page and four Linux ones), and one span for the other tiers. A run is a `Pia.Mem.Pool.lease` of bytes, `@linear` and sealed to Spans and Heap, so a heap holds its runs as it holds any lease.
- **A heap gives a span back** when the slab retires it (its last block is given back), after keeping one warm span for each class it uses. The warm span is what keeps a loop that boxes and drops one value from paying a trip to the pool on every drop (12 ns a pair with it in the model, 21 without). A tier-0 span goes back inside its run; the pool takes a run back when all 32 of its spans have.
- **The pool releases memory to the system.** An idle run past the pool's budget has its pages released (`Pia.Sys.Pages.release`), as [ADR 0120](0120-one-default-heap-per-type-in-module-state.md) section 4a planned for each heap; the budget, a run count or a share of live bytes, is chosen by measurement, as CLAUDE.md asks of every threshold. Doing it once in the pool replaces section 4a's per-heap reclaim (#1258), and `Heap.trim` becomes `Spans.trim`.
- **Tiers grow** until the pool cannot map more, so a type's default heap holds as many blocks as memory allows. This fixes #1375.

Amendment (2026-12-27): **the pool as built** ([#2026](https://github.com/pia-language/pia-lang/issues/2026)). Dean asked for the pool in this release, and for false sharing and TLB thrashing to be weighed in its design (comments on the [design page](https://claude.ai/artifact/2nUAWGEckCKHHKyQHLYfCm), 2026-12-26). What follows replaces what sections 1, 2, 5 and 6 say where they differ:

- **The pool is itself a slab.** `Pia.Mem.Spans` is one `Pia.Mem.Slab` whose unit is 16 KiB and whose spans are 1 MiB, so its books, its proof and its numbers are the slab's, and it needs no theory of its own beyond `Pia.Mem.Blocks`. A run is 16 KiB, which holds 32 spans of blocks up to 512 B, or 32 KiB, one span of blocks up to 16 KiB.
- **A heap has two tiers on the pool** (`Pia.Mem.Tiers`), and names a run by its place in the pool rather than holding a directory of leases. What it proves of them is that each is lent to it and no two are the same. A tier keeps its last idle run, so a loop that boxes and drops one value makes no trip to the pool.
- **Blocks over 32 KiB come from one heap for the process**, `Pia.Mem.Heap.local.far`, so a large block of one type can be one of another's when it is given back.
- **A type reserves no memory for blocks.** Both tiers' books start in one page. A tier that outgrows them moves the books, never a block, to books sized for the whole pool. Their address space (under 1 GiB a type) is reserved with the first page, so growing makes no system call inside a take.
- **The limit is the program's, not a type's.** `Target.heap_bytes` is 512 GiB for the whole process, half for the pool and half for the heap of large blocks. It was 256 GiB for each type.
- **The pool is mapped with huge pages** where the system has them (Linux), past its first 8 MiB, which is about what a TLB covers with 4 KiB pages. One TLB entry and one page fault then cover 2 MiB, two spans, and a small program neither waits for them nor holds them.
- **Memory goes back by whole spans.** A span of the pool with no run lent is idle. While more than 8 idle spans are charged to the process, each `give` releases the longest idle one. Each release interrupts every core that runs the process, and releasing part of a huge page splits it for good, so the pool never releases one run alone, and it releases the two spans of a huge page together, when both are idle and the second gets its turn.
- **Heaps made with `Heap.make` keep their own mapping**, and so `close` still unmaps it. They can end; the pool, which every type shares, does not.
- **What a static promises is closed.** The statics state `Pia.Mem.Heap.sound`, which is opaque. Without that, every goal of a program that boxes a value also saw the insides of the heap, and one overflow check that takes milliseconds ran for minutes.

What it costs: a type keeps the books of the most it ever had (45 bytes for each 512, about 9%) until `trim`, and the pool keeps up to 8 MiB for the next type. A span with one run still lent stays charged. When the first type's survivors are 2% in groups of 64 KiB, about a third of its spans stay, and the second type then fills them: a million records of a second type end at 1.1 times the live bytes, against the 1.3 that step 3 asks for (`spans_run_test`). When the survivors are scattered one by one, every run has one and none moves, as section 3 says of slots.

### 2. The `Spans` theory, proved once

The pool is a lower layer, and a heap reasons about it only through a theory, as Dean's rule for proofs that run out of memory asks (CLAUDE.md, "Design gaps"):

- **`Spans` refines `Pia.Mem.Blocks`.** A run is a block of the pool: `take` makes it live, `give` makes it free, and a live run is lent to exactly one owner. Its three axioms are Blocks' axioms; the pool adds that two live runs do not overlap and that a run's bytes are the pool's mapped memory from its base for its size. The model is Lean's, like `BlocksProofs.sets`.
- **A heap's books stay its own.** A heap's `Pia.Mem.Blocks` heap is still the blocks it lent, numbered by tier and by the heap's own span numbers, and `agree` still ties it to its slabs. What changes is where a span's memory comes from: a slab's `mem` is a directory of run leases rather than one buffer, and a block's bytes are a slice of its run's lease. The slab proves a block lies inside its span's run, and runs from the pool are apart by `Spans`, so two heaps' blocks are apart without either heap's proof naming the other.
- **Nothing a type's proof states changes.** Owners, `hold`, the handles' books (`tests/lean/Threads.lean`) and `tests/lean/Tokens.lean` keep their statements; a proof about `box.cache node` still sees only `node`'s heap, and calls into the pool show up only as `Spans` facts in the heap's own goals.

### 3. Spans move between types, slots never do

A span holds one type's blocks while it holds any; only an idle span goes back, so memory moves between types a span at a time and every live slot belongs to the heap that lent it. A slot freed by `node` is never `token`'s next slot, as it would be under TCMalloc's shared size classes. That keeps every per-type proof, and the locality, at the memory cost the model measured: 158 MiB against TCMalloc's 126 MiB when 2% of the first type survives, and 209 against 136 at 10%. Closing the rest needs survivors moved, a compaction that linear boxes make possible because every box has one owner; that is not part of this ADR.

### 4. Locality per type

A heap takes fresh tier-0 spans 32 at a time, so a type's new objects share pages with each other and not with another type's (100% of the minimum page count fresh in the model, 112% after churn). A span taken back from the pool may sit in a run another heap also uses, which is the cost of sharing; the measurements above include it.

### 5. What a heap costs

- **No reservation per type.** A program that boxes 200 types reserves one pool, not 200 × 2.54 GiB.
- **Books per heap grow with its spans**: the run directory, as a segmented container keeps its segments' leases (`take_leases`, ADR 0116), and the slab's masks and lists per span as today.
- **Pool traffic is a run at a time**, once every 32 tier-0 spans, not per take.

### 6. `close`

A heap's `close` gives its runs back to the pool, which releases them past its budget. The pool itself is dropped at exit after every state that holds a heap (ADR 0120, section 5), and unmaps its memory. A run lent to a heap still open at exit is the heap's leak and keeps the memory mapped, as a tier with a live block does today.

### 7. Each task has its own heap per type, and frees go home

Dean (2026-12-12, on a decision card): a heap per task per type, with blocks freed on another task sent back to the task that lent them. This replaces [ADR 0120](0120-one-default-heap-per-type-in-module-state.md) section 8's rule that a type's default heap belongs to one task at a time, and is the per-task caches step [ADR 0100](0100-freeing-allocators.md) left for later.

- **A task-local static.** `typed.default t` and `objects.cache t` become task-local: one instance per task per type, made when the task first takes from it, as the default heap is made today on its first take. Its owner is the pair (type, task), so a lease records the heap that lent it. A task's own make and free touch nothing shared, and its proofs see only its own heap, as today.
- **Frees from another task go home in batches.** A lease given back on a task that does not own it goes into that task's outbox for the owner, an array of 64 leases. A full array is pushed onto the owner's inbox with one compare-and-swap, and the owner takes the inbox and gives each lease back to its books when it next takes. Neither side walks memory the other wrote: the array holds the leases, and giving one back writes only the owner's masks. Measured in the model, the array is what took a cross-task pair from 93 ns to 38.
- **Leases may cross tasks.** A lease of a default heap is `sendable`: moving it to another task, by a channel, a slot or migration at a suspension (ADR 0119), moves the right to give it back, and the only way to give it back there is the outbox. A heap itself stays unsendable.
- **Proved under RC11.** The inbox is a single-consumer stack (many tasks push, its owner takes all); its protocol is proved with ADR 0052's atomics and the `Wake`-style theory ADR 0119 uses for its queues. The `Blocks` books stay the owner's alone: a lease in an outbox or inbox is still live in its owner's books, given back only when the owner takes the inbox, so `hold` and every per-type fact keep their statements. A lease's owner names its task, so the outbox can tell its own leases from others' by a compare.
- **A task that ends** gives its runs back to the pool once every lease it lent has come home; until then its heaps stay, held by the pool, and the last lease home ends them. Leases still in outboxes are flushed when their task suspends or ends, so none waits on a task that stopped allocating.
- **The span pool takes a lock** (section 1) around lending and taking back runs, once a run, proved under RC11 with the rest of the pool.
- `make_in` and request-scoped allocators are unchanged; a heap a program makes with `Heap.make` stays its maker's, not sendable, with its runs from the pool.

Amendment (2026-12-27): **what a static of each thread is, as built.** Dean agreed to a heap per worker thread, not per task (comments on the design page, 2026-12-26). `@per_thread` on a state or static gives each OS thread its own ([codegen.md](../codegen.md#a-state-for-each-thread)). It is a table indexed by a number that each running thread has, not C's thread-local storage, for three reasons: another thread can find an owner's inbox by arithmetic on the number in a lease, a thread that ends leaves its heaps in the table for the next thread with that number instead of handing them over, and code that `pia repl` links can use it. A program runs at most 1023 threads that use such a state.

Amendment (2026-12-27): **a block's number is 64 bits.** `Pia.Mem.Pool.lease`'s `i` was a `u32`, which had no room for the thread that owns the block. It is a `u64` below 2^62, and `Pia.Mem.Blocks`' theory is over `u64`, so a number can carry its thread, its tier and its place, and all of a type's heaps share one set of books in the proofs. The bound is in the lease's type, so ghost arrays over every number (the B+ tree's tags) still have a length. A slab's own numbers stay below 2^32 (`Pia.Mem.Slab.low`), so a table that keeps many of them, as `Pia.Mem.SparseHash` does, still spends four bytes on each. A lease in a directory takes 24 bytes in place of 20.

Amendment (2026-12-27): **heaps for each thread, and how a block goes home, as built.** `typed.default t` and `objects.cache t` are `@per_thread`. A block's number carries the slot of the thread whose heap lent it above the block's tier and its place there, so `give` compares one field to know whose block it is. It differs from the plan above in these ways:

- **There is no outbox.** A thread gives another's block back at once, in three writes and no loop: it marks the block's first word as unfinished, swaps the block into the owner's inbox, which is one word on a cache line of its own, and writes what was there into the block's first word. So a chain of blocks grows with no compare-and-swap to retry, a thread that gives a block back never waits for another, and nothing is left to flush when a thread stops allocating. The chain needs no memory of its own, since a freed block holds it.
- **The owner takes at most two blocks home with each take**, so a take's cost does not depend on how many came back. A block whose third write is still on its way is left for the next take, with those behind it.
- **The order is checked, and so is the count.** `tests/memory/inbox.pia` has the orders in the C++ memory model, with the two weaker choices that lose data. `tests/lean/Threads.lean` proves for any number of threads that a block in an inbox is live in its owner's heap, and that a block just lent is in no handle's books, which `Pia.Mem.Heap` and `Pia.Mem.Cache` assume.
- **A heap is made by the first take of its thread**, since a handle may move to a thread that has none. So a take's bound counts making one: `Pia.Mem.Pool.Freeing` allows 128 calls for a take and 16 for a give, where it allowed 23 and 8, and the containers' bounds follow. None of them loops.
- **The next take of the same size gets the last block back.** A heap lends the first block of its mail again without touching the tiers' books, which say it is lent before and after ([#2109](https://github.com/pia-language/pia-lang/issues/2109)). A block that its own thread gives back while the heap has no mail becomes its mail, so making and dropping one object over and over goes that way too ([#1300](https://github.com/pia-language/pia-lang/issues/1300)).
- **Where each block is, is proved** (2026-12-30, [#1300](https://github.com/pia-language/pia-lang/issues/1300)). The blocks a heap has back and has not given to its tiers are a list, linked through their first words, and it may keep a word of 64 free blocks to lend from. `Pia.Mem.Blocks`' theory `Listed` is of such a list, and the heap proves that a block on it, or in the word, is live, in one of the two, and lent to nobody, so it lends each once. It assumes three things that `tests/lean/Threads.lean` proves or that a word in memory says: a block given back was lent, the inbox's blocks were lent and are there once, and a listed block's first word names the next. Before, it assumed at each of five places that the block at hand was live.
- **A thread that ends hands nothing over.** Its heaps, and what is in its inboxes, wait in its slot for the next thread that has it.
- **Blocks over 32 KiB** come from the process's one heap, behind a lock (section 9), whichever thread takes or gives them.

Amendment (2026-12-30, Dean on his decision dashboard): **a word of free blocks, as built** ([#1300](https://github.com/pia-language/pia-lang/issues/1300), PR [#2310](https://github.com/pia-language/pia-lang/pull/2310)). A heap for each thread keeps, beside its mail, one span's free blocks of the smallest tier as a word: `cw`, a bit for each free block, and `cs`, the span and its size class (`(span << 9) | class`).

- **Taken whole.** When the mail is empty and a take is for 512 bytes or less, `carve_word` takes every free block of the class's top span at once: `Pia.Mem.Slab.pick_word` clears the span's mask in the slab's books and `Pia.Mem.Tiers.take_word` passes it up, so the books say all of them are lent, in one write rather than one for each block.
- **Served by bit.** `from_word` lends the word's lowest block (`tzcnt`) and clears its bit (`blsr`), without touching the tiers' books, which already say it is lent. It runs after the mail: the mail is read, and filled again from the inbox, first. With the word first, 64 types took 8% longer, for six more instructions on each take.
- **Given back on tidy.** `tidy` gives each block still in the word back to the tiers (`flush_word`), so a heap that stops allocating keeps none. The proofs see the word through `Listed`, as the list above.
- **Given back whole** (2026-12-31, the other side of the same word). Once the mail holds its 256, a block of the smallest tier that the heap's own thread gives back joins the word when it is of the word's span and class (`into_word`). Otherwise the word goes back to the tier in one step and the block starts a new word: `Pia.Mem.Slab.give_word` sets the span's bits at once and moves the span between its lists, or makes it idle, once, and `Pia.Mem.Tiers.give_word` passes that up. `tidy` uses the same step. A program drops many objects in about the order it made them, so a word goes back for every 64 blocks or so. Measured as below, main then this: 100 rounds of 100,000, 29.1 to 26.6 (glibc 25.9); 1,000,000 at a time, 50.3 to 45.2 (glibc 46.2); one made and dropped, 10.9 to 11.4, since the give path is longer by six instructions. Under callgrind the batch case fell from 213.3M instructions to 191.2M, and `Tiers.give` left it.
- **A heap of one's own** (2026-12-31, [#1300](https://github.com/pia-language/pia-lang/issues/1300)). A heap made with `Pia.Mem.Heap.make` keeps the same word for its smallest tier, in two fields of its record. When the word is empty, `take` fills it from one span of the class it needs with `Pia.Mem.Slab.pick_word`, readying a span first as a take does. A block of the word's span that comes back joins it. `trim` and `close` give the word back to the slab with `give_word`, and `vacant` counts a slab whose only taken blocks are the word's as vacant (`Pia.Mem.Slab.vacant_word`). The heap's `agree` says that the word's blocks are the slab's and not the heap's. In `bench/micro/heap`, a 64-byte take and give went from 31.0 ns and 293 instructions to 6.1 ns and 120 (glibc 8.8 ns and 144), and two at a time from 41.0 ns to 13.3 (glibc 16.3). The larger tiers do four more instructions each.
- **Measured** (`bench/heaps` in a cloud container, medians of 7, nanoseconds an object, before and after, with glibc for comparison): 100 rounds of 100,000 made then dropped, 33.4 to 30.3 (glibc 25.2); 1,000,000 at a time, 51.3 to 47.1 (glibc 43.9); one made and dropped, and four threads, unchanged. Under callgrind, a take of a batch fell from 200 instructions to 111, and the batch case from 268.0M to 229.3M in all.
- **One of each of 64 types got slower,** 20.6 to 23.8 ns (glibc 12.8), with the same instructions: the 64 copies of each type's take conflict in the instruction cache (I1 misses 7.42M to 9.00M), which [#2309](https://github.com/pia-language/pia-lang/issues/2309) tracks.

### 8. Checklist

- **Strongest guarantee by default.** Every default heap and every heap a program makes uses the pool; nothing opts in. The only trusted fact stays `mmap`'s in `Pia.Sys.Pages`. Every block is proved to go back to the heap that lent it and every run to the pool.
- **No version numbers in plans.** Built in a later release unless Dean pulls it in; #1375's fix (tiers that grow) is the part 0.2.0 needs, and it can ship first on the per-heap reservation by growing its tiers (step 1), so the default is not hollow meanwhile.
- **Deferred steps.** Compaction of survivors (section 3) is out of scope and leaves nothing weaker than its name: the heap frees, and memory moves between types. Until step 4 lands, today's rule stands: concurrent tasks that box one type use `make_in`.
- **No workarounds in public APIs.** No API changes: containers still take their allocator once, at construction, and boxes have none. `Heap.make` loses no parameter but stops mapping memory of its own.
- **Benchmarks.** The comparison's harness is `bench/heaps` (section 10): the phase shift, churn, false sharing and thread cases, in Pia, C++ on glibc and C++ on TCMalloc, each freeing everything it makes, with build times on [build-times.md](../build-times.md).

### 9. Module state that several threads use

Amendment (2026-12-27). The span pool's lock and a heap's inbox (section 7) are state of a module that many threads use, and until now a module's state belonged to one task at a time. Two kinds are added to the language, so that the pool and the inboxes are ordinary Pia and any program can write the same.

- **`@locked`.** `let runs.pool : mutable pool @locked invariant ... = <constant>` has a lock of its own. A function that names the state is put behind a wrapper of its name that takes the lock, and the invariant is what the lock protects: assumed when it is taken, proved when it is given back. Callers take no hidden parameter and learn nothing of the state, so a caller's proof does not grow with it, and a contract that names it is refused.
- **Why whole functions, not a block.** A function is what the verifier already proves with a state's invariant on entry and on return, so the lock adds no rule to the logic, and the lock's extent is visible in the source. A narrow critical section is a small function.
- **No deadlock and no long wait.** Each lock is taken in the order the module writes its states, and piac follows every call made with a lock held. It refuses one that takes a held lock again, two orders of the same two locks, a `spread`, a `@blocking` or waiting function, and code it cannot see, which is a function reference, a box or a function given to another module. An imported module's locks come after the importer's, because imports have no cycles.
- **State made of atomic cells.** `let box.inbox (t : type) : [atomic u64; 16384] = zeros` is one table per instance. No function takes it as a parameter, and the verifier knows only its length, as ADR 0052 has it for any cell. A bound on a cell goes in its type.
- **What was left out.** A generic type's static cannot be `@locked` yet, and piac says so. The heaps do not need one: a type's heap is per thread, and what types share is not generic.
- **Trusted code.** The lock's routines, a swap, a wait and a store, are in the compiler (`defineStateLock`), as the ones that number threads are. `tests/codegen/shared_state_run_test.c` runs them on eight threads.

### 10. Measured

Amendment (2026-12-27). `bench/heaps` on 4 cores of an Intel Xeon at 2.1 GHz, Linux 6.18, medians of 5 or 9 runs that vary by up to a third: nanoseconds for each object of 40 bytes of data, or MiB resident.

| | Pia | glibc 2.39 | TCMalloc |
| --- | ---: | ---: | ---: |
| One made and dropped | 20 ns | 21 ns | 10 ns |
| One of each of 64 types, made and dropped | 28 ns | 15 ns | 6 ns |
| 100,000 made, then dropped | 49 ns | 27 ns | 25 ns |
| 100,000 at a time, dropped by another thread | 52 ns | 72 ns | 47 ns |
| 100 at a time, dropped by another thread | 542 ns | 586 ns | 615 ns |
| 32-byte objects dropped by another thread while the owner reads the rest, which share no line with them | 153 ns | 258 ns | 201 ns |
| The same, every second object, on the lines being read | 164 ns | 416 ns | 302 ns |
| 2M of one type, all but 2% dropped in groups of 4,096, 2M of another | 151 MiB | 160 MiB | 134 MiB |
| The same, the 2% scattered one by one | 269 MiB | 159 MiB | 133 MiB |

- **False sharing** costs a dropped object 11 ns. A run belongs to one thread, so only the link that sends a block home is written on a line of the owner's.
- **Page faults.** Making and dropping 100,000 objects 100 times took 167,000 faults when each give past the idle budget released a small-paged span; with the huge pages of section 2 it takes 2,100.
- **Many objects at once** cost twice what they do elsewhere: a take and a give run 510 instructions together against glibc's 280, most of them in the tiers' books (#1300).
- **Scattered survivors** pin every run to their type, as section 3 says, so the second type needs memory of its own.

## Steps

1. **Tiers that grow** (#1375): a tier maps another chunk when its spans run out, before the pool exists, so a type's default heap is no longer capped at 2 MiB of small blocks. Test: a run that holds a million boxes of a 64-byte type.
2. **`Pia.Mem.Spans` and its theory**: the pool, run leases, `Spans` refining `Blocks` with its Lean model, the lock, `trim`, and a run test that lends and takes back runs from four tasks.
3. **Heaps on the pool**: slabs over run directories, the warm span per class, `close` giving runs back, `Heap.make` without a reservation; ADR 0120 section 4a's reclaim moved to the pool. Tests: the phase shift ends below 1.3 times the live bytes at 2% survivors, a program with 200 boxed types reserves one pool.
4. **A heap per task per type** (section 7): task-local statics, owners naming the task, sendable leases, outboxes and inboxes proved under RC11, heaps that end when their last lease comes home. Tests: a `spread` where one task boxes and another drops, run under TSan where the host has it, and a task that ends with leases still out.
5. **`bench/heaps`** against glibc and TCMalloc, with build times, including the four-thread cases.
6. **Docs**: `docs/library.md` row for `Pia.Mem.Spans`, the memory page's section on heaps, and the `pia-language` skill's note on default heaps.

## Consequences

- A type's default heap holds as much as memory allows, costs no reservation of its own, and gives idle memory to other types and back to the system.
- Proofs about a type's boxes and containers keep their statements and their size: the pool is reached only through `Spans`.
- Memory still lags a slot-sharing allocator when a few survivors pin many spans; that is the price of per-type proofs and locality, and compaction is the way to close it.
