# 132. Types share spans through one span pool, proved once as its own theory

Date: 2026-12-12

Status: Proposed

## Context

[ADR 0120](0120-one-default-heap-per-type-in-module-state.md) gives each type its own default heap, so a box of `node` never shares a span with a box of `token`, a proof about `node`'s boxes never sees `token`'s blocks, and each type's objects are packed together. Dean (2026-12-12) asked how this compares with a thread-caching allocator like TCMalloc, whose per-CPU or per-thread caches sit over central free lists shared by every object of a size class, whatever its type.

The comparison ([design note](https://claude.ai/artifact/1zZNmDcycJxBPxRmKyK982)) measured real TCMalloc (google/tcmalloc, Apache 2.0), glibc, real Pia, and C++ models of Pia's policy, on a 4-core Linux x86_64 container:

- **Memory moves between types badly.** With 2M objects of 64 B of one type, 90% then freed at random, and then 2M of another type, a heap per type keeps 258 MiB resident against 136 MiB for TCMalloc and 134 MiB live. The freed slots of the first type can be taken only by that type, and nothing goes back to the system before `close`.
- **Locality is better per type.** When two types of one size are made interleaved, a type's objects cover half the pages under a heap per type that they cover under TCMalloc, and walking them takes 10 ns a node against 15 to 19.
- **As a policy, it is as fast.** One thread making and freeing 64-byte objects: 9.5 ns a pair for the per-type model, 9.9 for TCMalloc's per-CPU caches, 14.4 for glibc. Pia's real `box` takes 145 ns, which is #1376 (the cache's state copied in and out of its static), not the design.
- **Each type pays fixed costs.** Every default heap maps a 2.54 GiB reservation at its first use, and its tiers have a fixed number of spans: tier 0 holds 2 MiB, so boxes of a 64-byte type stop at 32,768 (#1375).

A model where idle spans go back to one pool that every type takes from keeps the locality and the per-type books, and brings the 258 MiB down to 158 MiB when 2% of the first type survives, or 209 MiB at 10%. Dean chose it on a decision card (2026-12-12): "Shared span pool (Spans theory)".

How tasks share a type's default heap (a heap per task with frees sent home, one locked heap per type, or today's rule) is a separate decision card, still open; section 7 says what this ADR needs from either answer.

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

### 2. The `Spans` theory, proved once

The pool is a lower layer, and a heap reasons about it only through a theory, as Dean's rule for proofs that run out of memory asks (CLAUDE.md, "Design gaps"):

- **`Spans` refines `Pia.Mem.Blocks`.** A run is a block of the pool: `take` makes it live, `give` makes it free, and a live run is lent to exactly one owner. Its three axioms are Blocks' axioms; the pool adds that two live runs do not overlap and that a run's bytes are the pool's mapped memory from its base for its size. The model is Lean's, like `BlocksProofs.sets`.
- **A heap's books stay its own.** A heap's `Pia.Mem.Blocks` heap is still the blocks it lent, numbered by tier and by the heap's own span numbers, and `agree` still ties it to its slabs. What changes is where a span's memory comes from: a slab's `mem` is a directory of run leases rather than one buffer, and a block's bytes are a slice of its run's lease. The slab proves a block lies inside its span's run, and runs from the pool are apart by `Spans`, so two heaps' blocks are apart without either heap's proof naming the other.
- **Nothing a type's proof states changes.** Owners, `hold`, the handles' books (`tests/lean/Handles.lean`) and `tests/lean/Tokens.lean` keep their statements; a proof about `box.cache node` still sees only `node`'s heap, and calls into the pool show up only as `Spans` facts in the heap's own goals.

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

### 7. Tasks

The pool is shared by every heap in the process, so it must be safe from many tasks whatever the open card decides about the heaps above it. It takes a lock (ADR 0052's atomics) around lending and taking back runs, which happens once a run, and the lock's protocol is proved under RC11 with the rest of the pool. If Dean chooses a heap per task, each task's heaps take runs from this pool; if one locked heap per type, the heap's lock is above the pool's. Either way nothing in sections 1 to 6 changes.

### 8. Checklist

- **Strongest guarantee by default.** Every default heap and every heap a program makes uses the pool; nothing opts in. The only trusted fact stays `mmap`'s in `Pia.Sys.Pages`. Every block is proved to go back to the heap that lent it and every run to the pool.
- **No version numbers in plans.** Built in a later release unless Dean pulls it in; #1375's fix (tiers that grow) is the part 0.2.0 needs, and it can ship first on the per-heap reservation by growing its tiers (step 1), so the default is not hollow meanwhile.
- **Deferred steps.** Compaction of survivors (section 3) is out of scope and leaves nothing weaker than its name: the heap frees, and memory moves between types. Per-task heaps wait on the open card (section 7); until it is answered, today's rule stands (concurrent tasks that box one type use `make_in`).
- **No workarounds in public APIs.** No API changes: containers still take their allocator once, at construction, and boxes have none. `Heap.make` loses no parameter but stops mapping memory of its own.
- **Benchmarks.** The comparison's harness becomes `bench/micro/heaps`: the phase shift, locality, churn and thread cases, in Pia, C++ on glibc and C++ on TCMalloc, each freeing everything it makes, with build times on [build-times.md](../build-times.md).

## Steps

1. **Tiers that grow** (#1375): a tier maps another chunk when its spans run out, before the pool exists, so a type's default heap is no longer capped at 2 MiB of small blocks. Test: a run that holds a million boxes of a 64-byte type.
2. **`Pia.Mem.Spans` and its theory**: the pool, run leases, `Spans` refining `Blocks` with its Lean model, the lock, `trim`, and a run test that lends and takes back runs from four tasks.
3. **Heaps on the pool**: slabs over run directories, the warm span per class, `close` giving runs back, `Heap.make` without a reservation; ADR 0120 section 4a's reclaim moved to the pool. Tests: the phase shift ends below 1.3 times the live bytes at 2% survivors, a program with 200 boxed types reserves one pool.
4. **`bench/micro/heaps`** against glibc and TCMalloc, with build times.
5. **Docs**: `docs/library.md` row for `Pia.Mem.Spans`, the memory page's section on heaps, and the `pia-language` skill's note on default heaps.

## Consequences

- A type's default heap holds as much as memory allows, costs no reservation of its own, and gives idle memory to other types and back to the system.
- Proofs about a type's boxes and containers keep their statements and their size: the pool is reached only through `Spans`.
- Memory still lags a slot-sharing allocator when a few survivors pin many spans; that is the price of per-type proofs and locality, and compaction is the way to close it.
