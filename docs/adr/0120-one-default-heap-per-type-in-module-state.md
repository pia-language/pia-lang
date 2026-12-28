# 120. One default heap per type, held in module state, and boxes that give their slots back

Date: 2026-12-07

Status: Accepted (Dean, 2026-12-08)

## Context

[ADR 0100](0100-freeing-allocators.md) makes `Pia.Mem.Heap` the default allocator for the library's containers, with "one `heap` per element type per region" (section 9), and step 3 says a box's `drop` gives its slot back. `vec` now owns its allocator (PR #1046): a `vec t a r` holds an `a` it took at construction. `box t r` ([ADR 0046](0046-box-over-a-type-or-a-concept.md)) still takes a slot from an allocator that never frees, and its drop gives nothing back.

Dean (2026-12-07) chose that a box owns its allocator, like `vec`, and then set the rule this ADR builds: "we need to be able to provide a default allocator and still be able to prove things about that default allocator just for boxes of a specific kind or type. There's no one heap. There has to be one heap for all boxes of the same type." A heap inside every box would be one heap per box, and one global heap for every type would make every box's proof reason about every other type's blocks. What is wanted is one heap per type, shared by all boxes of that type, with its own facts.

A heap shared by every box of a type has to live somewhere that is not a box: module state. [ADR 0006](0006-contracts-and-module-state.md) and [ADR 0039](0039-module-and-interface-syntax.md) section 7 decided its form (a top-level `let s : mutable t invariant P = e`, private unless exported as `fixed`), and [ADR 0033](0033-module-initialisation-and-registries.md) decided `@init`, `initialised M` and the launch sequence. None of it is built in `piac`: state exists only in the REPL, for integers and `bool` ([ADR 0031](0031-verified-repl-and-live-environment.md)), and issues #101 and #102 were planned for a later release. Dean chose on 2026-12-07 to build them for 0.2.0, for this.

Two compiler limits rule out the other ways for a box to reach a shared heap. A record field may not be `borrowed(r) inout` (refused in `src/irgen/Regions.cpp`), and a write through a `borrowed(r) mutable` cell field fails with "only a field of a named record can be assigned". Either way, every box would carry a pointer that the state makes unnecessary.

### Prior art

- **C++** `std::allocator<T>` is stateless and per type in name only: every instance shares `::operator new`. Stateful per-type pools, such as `boost::object_pool<T>` held in a `static`, give one pool per type, but the static's construction order is unspecified and nothing proves a pointer goes back to the pool that made it.
- **Rust** has one `#[global_allocator]` per program. The `allocator_api` work makes `Box<T, A>` carry its allocator, so a shared pool is an `&'static Pool` field in every box.
- **Zig** passes `std.mem.Allocator` explicitly to every container that allocates, and often stores it in the container.
- **Slab caches** (Bonwick's `kmem_cache_create` in Solaris and Linux) keep one cache per object type, which is the shape this ADR takes: objects of one type share one cache, and caches of different types never mix.

## Decision

### 1. Module state in compiled programs

`piac` builds ADR 0039 section 7 as written: a top-level `let s : mutable t invariant P = e` in a module is state, of any type, records and linear types included. As in the REPL, every function that uses a state, directly or through a call, takes it as an implicit `inout` parameter, requires its invariant and ensures it, keeps it as an invariant of each loop, and ensures it unchanged if it never writes it. Importers never write state; an interface may export it as `fixed`, publish its invariant (or a weaker one), and say through `ensures` with `old` how an exported function changes it.

A function's **footprint**, the states it reads and writes, is inferred and printed in its canonical interface (`piac --emit=interface`). An importer's call threads exactly those states, so an importer's goals mention another module's state only through the contracts that module exported.

As built (2026-12-25, #1840, #1841): an importer's call cannot thread a static of a generic type that both sides hold, since the exported function binds the global itself. So the interface says what the call does to it. `@changes("M.type.static")` names the families the function may change, itself or through its calls and drops, and `@reenters` says that it may run code nobody can name, through a function reference, a box over a concept or another stack. `@reads("M.type.static")` names those it only reads, so a function with no mark touches none, which code generation may rely on. The caller lends the instances it holds of those families, or all of them, for the call: each meets its invariant before it, and after it its value is any that does. The marks are read from the syntax tree when the interface is written, so they may say more than the function does, never less: piac checks them against the generated code's call graph when it proves or compiles the module, and refuses one that says too little. They name families, not instances, because the syntax does not give the type arguments.

A module's own state is lent the same way (#1892). A state that a function uses which may run such code meets its invariant before the call, and only that is known after it. Refusing a reference to any function that uses state would be sound too, but it would reject callbacks that are right.

### 2. State that belongs to a type: statics

Dean (2026-12-07): "This might be showing that we need the same concept as `static` member variables in C++, where it's associated with the concrete type instead of an instance." So state may belong to a type, as a C++ `static` data member belongs to its class. It is written with the type's name before its own, needs no new keyword, and may be declared only in the module that defines the type:

```ocaml
\ in Pia.Mem.Box
let box = let (t : type) => type { slot : Pia.Mem.Pool.lease t program }

let box.cache (t : type) : mutable Pia.Mem.Cache.objects t program
  invariant Pia.Mem.Cache.ready (box.cache t)
= Pia.Mem.Cache.vacant t
```

- **A static of a generic type is one per instance**, as `template <class T> struct box { static cache objects; };` is one `objects` per `T`. There is one `box.cache t` for each type `t` the program uses it at. Instances at different types are different states: `box.cache u8` and `box.cache node` share nothing, and a function's footprint names the instances it touches, so a proof about boxes of `node` never sees `box.cache u8`.
- **A static of a concrete type is one state**, such as `let node.pool : mutable Pia.Mem.Pool.pool node program ...` in the module that defines `node`.
- **Statics are module state** in every other way (section 1): private unless the type's interface lists them, exported only as `fixed`, written only by the defining module's functions, and threaded through the functions whose footprints name them. An interface lists a static beside its type, so importers see `Pia.Mem.Box.box.cache t` with its published invariant.
- **One instance per program.** Two images that use `box.cache node` share one state: the instance is emitted once per image as a weak symbol keyed by its mangled name and the type's layout hash ([ADR 0030](0030-published-object-layouts.md)), and the linker keeps one.

Distinct types ([ADR 0064](0064-distinct-types.md)) are different types, so `type handle = u64` gets its own `box.cache handle`. A type can also choose its boxes' allocator itself (section 6).

### 3. The `program` region

`program` is a region that outlives every other: the region of state. A value borrowed from `program` may be held anywhere, and state may hold only `program` loans. It ends after the last state's drop at exit (section 5).

**As built ([#1941](https://github.com/pia-language/pia-lang/issues/1941)).** The rule holds wherever the loan comes from, not only for a local's storage in the function that writes the state. A type that names `program`, as in `(v : view program)` or a field `l : lease t program`, is a promise that is checked where the value is given: at the call, in the record literal, and at an assignment of the field. So a value whose type's fields are all in `program` lasts, whoever holds it. For a type that names no region, a parameter says it with `borrowed(program)`, also before `moved`: `(x : borrowed(program) moved t)`. In the body of a generic function this is checked once, over its unknown types.

### 4. A heap that maps nothing until it is used

The initial value of a generic state must be a constant, so that no instance needs code at launch. `Pia.Mem.Cache.vacant t` and `Pia.Mem.Heap.vacant t` are an object cache and a heap that have mapped nothing: `ready`, with no live blocks and no spans, whose first `take` in each tier maps that tier's books and first span, as a grown tier does today. Its `owner` is the spec value `type_id t` (paired with which static it is), which differs for every two types, so a lease from `box.cache node` cannot be given to `box.cache u8`. `close` on a vacant heap unmaps nothing ([#945](https://github.com/pia-language/pia-lang/issues/945)'s rule already unmaps only what is mapped).

**As built ([#1257](https://github.com/pia-language/pia-lang/issues/1257)).** The default heap is the static `Pia.Mem.Heap.typed.default t : made t program`, a variant that starts as `Unmade { k = 0 }`, a constant that maps nothing, and becomes `Made m` when `take_default` first takes from it. `Unmade` holds a `permit`, `@linear @sealed`, which only `Heap.start` spends, so each type's default heap is made once. Every default heap has the one spec owner `home`, below every owner `make` mints, instead of a `type_id t` per type: a `lease t` is given back only to a heap of `t`, so two types' default heaps never meet without a number per type. `tests/lean/Tokens.lean` keys each default heap by its type and proves `hold` sound for them, and that no lease of a type's default heap exists before it is made, which `give_default` relies on. The object cache of step 8 follows the same pattern. Since [#2026](https://github.com/pia-language/pia-lang/issues/2026) a default heap and an object cache are a `Pia.Mem.Heap.local`, two tiers on the pool that every type shares, and take no address space for blocks of their own ([ADR 0132](0132-types-share-spans-through-one-span-pool.md), section 1, "the pool as built").

### 4a. Free spans go back to the system

Dean (2026-12-07): "what I want is a way to not pin too much memory. I want the free slabs to be reclaimed or unmapped." One heap per type multiplies the memory a program can pin: a span that one type freed is reused only by that type. So a heap gives memory back while it runs, not only at `close`. This section and the next two apply alike to the object caches of section 6, the simpler case with one class of spans, and to the heaps of section 7:

- **A span is the unit of reclaim.** When a span's last block is given back, the slab retires it to its idle list, as today. The heap then releases the idle span's pages to the system (`Pia.Sys.Pages.release`, `madvise`), so they stop counting against the process's resident memory. That needs `release` to free memory on both targets: on macOS `MADV_DONTNEED` frees nothing, while `MADV_FREE_REUSABLE`, with `MADV_FREE_REUSE` before a released span is lent again, does ([#1074](https://github.com/pia-language/pia-lang/issues/1074); on an M3, 512 MiB released drops the footprint from 513 MiB to 1.3 MiB). Tier 0's spans are 512 B, 32 to a 16 KiB page, so tier 0 counts idle spans per page and releases a page when all 32 of its spans are idle.
- **A heap keeps a few spans warm.** Releasing on every retire would make a loop that boxes and drops one value pay a system call each time. Each tier keeps idle spans committed up to a budget, and releases the oldest beyond it. The budget's shape (a fixed count, a fraction of live bytes, or a decay over time) and its numbers are chosen by measurement with Pia.Bench and the hash map and B+ tree benchmarks, as CLAUDE.md asks of every threshold, not guessed here. `Heap.trim h` releases every idle span at once.
- **Released, then unmapped.** Inside a tier, released pages stay mapped and reserved, which costs address space but no memory, and an idle span is reused before a new one. A tier with no live block is unmapped, memory and books, as `close` does today (#945); with this ADR a heap does that while it runs too, so a type whose boxes are all gone holds no memory and no mapping. Blocks over 128 MiB are mapped and unmapped on their own, as today (#1030).
- **What is proved.** A released span has no live block (`Pia.Mem.Blocks`), so no lease views it. Its bytes are unknown after release, which the slab's books already allow, since a block's elements are written before they are read (ADR 0100, section 8b).

**As built (2026-12-24, [#1258](https://github.com/pia-language/pia-lang/issues/1258)).** Since #2026 this is how a heap that a program makes gives memory back. The default heaps and the object caches give theirs to the pool, which releases it 1 MiB at a time past 8 MiB ([ADR 0132](0132-types-share-spans-through-one-span-pool.md)).

- **The budget is a fixed count of pages for each of the two tiers of small blocks**, held in a queue: 64 pages of 16 KiB for tier 0 (blocks up to 512 B) and 32 spans of 32 KiB for tier 1 (blocks up to 32 KiB), 1 MiB each. A page joins the queue when its last block is given back; when the queue is full its oldest page is released if it is still idle, and if it was used since it goes round once more. An idle page is in the queue or released, so the memory a tier keeps warm is bounded by the queue's length, not by an estimate. Freed blocks of whole pages, in tiers 1 to 3, keep the 4 MiB budget of #1153.
- **The numbers come from boxing and dropping k values of 64 bytes in a loop**, on a shared 4-core cloud machine, in nanoseconds a pair, the best of three runs. Slots are 128 bytes, so 64 pages hold 8,192 of them. The rows for 16 and 256 pages were measured on an earlier build, about 3 ns slower a pair inside the budget:

  | k | 1,000 | 4,000 | 16,000 | 64,000 |
  | --- | ---: | ---: | ---: | ---: |
  | no reclaim | 24 | 25 | 29 | 31 |
  | 16 pages (256 KiB) | 29 | 37 | 50 | 59 |
  | 64 pages (1 MiB, as built) | 26 | 27 | 39 | 52 |
  | 256 pages (4 MiB) | 30 | 31 | 34 | 55 |

  A loop inside the budget makes no system call, and one well past it pays about 20 to 25 ns more a pair. 64 pages is where a loop over 4,000 live boxes stays free while a type pins no more than 1 MiB; 256 pages would let every type of a program pin four times that.
- **Tier 0 goes in one call when it empties.** A tier 0 that has used 4 MiB of spans and lends no block forgets its spans and releases its memory and its books with one `madvise`.
- **`trim`** releases every idle page of a heap, a `typed`, a `global t` or a type's box cache (`Pia.Mem.Cache.trim<t>`), with a proved cost bound in the heap's spans.
- **A tier is not unmapped while its heap runs**, which differs from the text above. A heap has one mapping for all its tiers (#1072), and since #1375 a reservation costs address space only. An empty tier holds no memory, and its addresses stay reserved until `close`, so the next take needs no `mmap` that could fail.
- **Each heap still has a budget of its own**, so a program with many types can keep 2 MiB warm for each, plus #1153's 4 MiB. One budget for the process is [ADR 0132](0132-types-share-spans-through-one-span-pool.md)'s span pool, which replaces this section's queues when it is built.

### 4b. Counters for fragmentation

Reclaiming spans leaves the failure that matters: a span held by one live block of 64 pins the whole span. Each heap keeps counters, exact and proved so, updated in `take`, `give` and reclaim, so a program can see when it is not freeing large blocks of memory:

- **Bytes**: requested by callers, lent (rounded to a class), committed (spans in use or warm), released, mapped, and large blocks' bytes.
- **Spans per tier and class**: in use, full, idle and warm, idle and released, and a histogram of occupancy (live blocks out of the span's blocks, in eighths). Spans in the lowest buckets are the ones fragmentation pins.
- **Events**: takes, gives, retires, releases, unmaps, and the high-water marks of lent and committed bytes.

The counters are real fields, not spec-only state, and the heap's invariant ties each to the `Blocks` theory and the slabs' books (lent bytes are the sum over live blocks, committed spans are the spans with a class and not released), so a counter cannot drift from the truth. Their cost is a few adds per `take` and `give`, measured on the gated micro benchmarks (ADR 0117), and their proof cost on the proof bench.

### 4c. Inspecting heaps through the Pia runtime

`Pia.Rt.Mem` is part of the Pia runtime, and only Pia programs have it:

- `Pia.Rt.Mem.heaps ()` returns a snapshot of every default heap in the program: for each, its type's name and layout hash and the counters of section 4b. The linker's table of generic state instances (section 2) is what lets the runtime find them all, with no registration by hand.
- `Pia.Rt.Mem.stats h` gives the same counters for one heap a program made itself, such as a container's explicit allocator.
- `Pia.Rt.Mem.trim ()` runs `Heap.trim` on every default heap.
- Reading a snapshot reads the heaps' state as `fixed`, so it never changes what a proof relies on, and its contract states each counter's meaning in terms of the heap's spec views.

Around them, for diagnosis without changing the program:

- `PIA_HEAP_STATS=exit` (or `=<seconds>`) makes the runtime print every default heap's counters at exit (or on that period) to standard error, one line per type, worst-pinned first.
- A `pia heaps` command for gdb and lldb, beside ADR 0119's `pia fibres`, reads the same table from a live or crashed process.
- The REPL's `:heaps` shows the session's heaps.

### 5. `@init`, the order and the launch (ADR 0033 as decided)

State whose initial value is not a constant gets it from the module's `@init`, with the rules, the proved order, `__pia_init`, and the launch sequence of ADR 0033 and [docs/init.md](../init.md), unchanged. Generic instances need no init, by section 4, so the init order is a function of the program's modules alone, as ADR 0033 requires. At exit the runtime drops every state in reverse init order, and constant-initialised instances after them, in reverse order of their mangled names: a heap's drop is `close`, which unmaps it.

### 6. `box t` on its type's heap

Dean (2026-12-07): "in the general case of a box t, without an explicit allocator, it will use the default object pool/cache for t as a static member of the type box t". So `box t` takes its slot from `box.cache t`, the static of section 2, which `Pia.Mem.Box` declares and alone writes. `Pia.Mem.Cache.objects t r` is an object cache in the sense of Bonwick's slab allocator: slots of exactly one `t`, in spans of 64 over pages it maps itself, a free mask per span, reclaim and counters as in sections 4a to 4c, and no size classes, since every slot is the same size:

- `box t` is one lease, one pointer at run time, with the spec-only `full` state. It has no region parameter and no allocator field, since its allocator is a static.
- `make v : result (box t) oom` takes one slot from `box.cache t`. `drop`, `free` and the drops through a `box c`'s descriptor give it back. A box's drop requires it full, as today.
- `ok b` says `b`'s lease is live in `box.cache t` and owned by it. Box's own functions keep the cache's invariant, which nothing else can break because only Box writes its statics.
- The interface exports `box.cache t` as `fixed`, with its invariant and its spec views (`blocks`, `spans`, `closing`), so a program can state and prove facts about the heap of one type: that every box of `node` it made was given back, or a cost bound in `closing (box.cache node)` ([ADR 0062](0062-cost-bounds-in-contracts.md)).
- **A type may choose its boxes' allocator.** The module that defines `node` may give it a static allocator of any `Freeing` kind, such as a pool sized for `node`, and an instance of `Pia.Mem.Box.Home node` whose `take` and `give` are its own functions over that static. Then `box node` takes its slots there instead of from `box.cache node`: Box's functions are overloaded on `Home t` ([ADR 0034](0034-concepts-and-overload-resolution.md)), and the more constrained overload wins. Writes still go only through the module that owns the static, as section 1 requires, and the instance's contracts are what Box's proofs see.
- **A box can still carry its own allocator** (Dean, 2026-12-07): "use case is in a stackless routine where it wants an existing heap allocator that's dedicated to objects with a certain budget, like a request scoped allocator". So `box_in t a r` is a box over an allocator that already exists and that many boxes share, such as a heap or pool a request handler makes when the request starts, sized to the request's budget:
    - **The box carries the allocator's address.** The allocator lives in a lease cell (the design Dean chose for ADR 0046's lease, 2026-11-30, issue [#638](https://github.com/pia-language/pia-lang/issues/638), pulled into 0.2.0 by this ADR), laid out at one address in the request's frame or a block. A `box_in t a r` is two words, the slot and the cell's address. It does not own the allocator, so a thousand boxes share one.
    - **The region proves the allocator outlives its boxes.** The cell is in region `r`, and every `box_in t a r` is borrowed from `r`, so no box escapes the request, and the allocator's `close` at the end of the request type-checks only when every box of it is gone.
    - **The cell's state is threaded like a static, scoped to its region.** Every function that takes boxes of region `r` has the cell in its footprint (section 1), so `take` and `give` through the cell are proved against the allocator's `Blocks` state, with the same owner check as the default heap. The budget is the allocator's own: a pool of n slots, or a heap whose tiers are capped, and `make_in c v` returns `Err OutOfMemory` once it is spent. A cost bound in the allocator's terms (ADR 0062) states the budget in the routine's contract.
    - **A stackless routine** keeps the cell in its frame, which has a size known at compile time ([ADR 0027](0027-coroutines-and-race-freedom.md)), and its boxes are borrowed from the frame's region, so they live across its suspensions and die with it. The allocator is not `send`, so its boxes stay with the task that runs the routine.
    - `make_in c v`, `drop`, `free` and the `box c` descriptor's drop work as for `box t`, through the cell's `take` and `give`. A `box_in` and a `box` of one type differ only in where the slot came from.
    - What this needs from the compiler: a record field that holds a cell's address in a region, and calls through it that write the cell, which are refused today (`borrowed(r) inout` fields in `src/irgen/Regions.cpp`, and "only a field of a named record can be assigned" for writes through a `borrowed(r) mutable` field).
- **Amendment (Dean, 2026-12-10): leases are tokens.** Threading the cell's state, as above, is not enough when many boxes share one allocator: giving box 1's block back loses the fact that box 2's block is still live, since the prover does not know the two blocks differ. Containers keep their own books (`owned` in `Pia.Mem.Rows`, `Cells`, `Nodes`) for that; a box has none. Dean chose, on a decision card, to make holding a lease the proof instead ([design note](https://claude.ai/artifact/EYbN2GA6BeBWno2vscjkyk)):
    - `Pia.Mem.Pool.lease` is `@sealed("Pia.Mem.Slab", "Pia.Mem.Heap", "Pia.Mem.SparseHash")` (and since #78 `"Pia.Task"`, which keeps a task's lease as an address and a block number): no other module can build one or change its fields (`@sealed`, `tests/modules/sealed.pia`), so every lease came from an allocator. It was already `@linear`, so it is never copied.
    - A heap is `@linear @sealed`, and `Heap.make` no longer takes an id: it takes the heap's owner from the counter `minted`, a module state, as `-1 - minted`, so no two heaps share one. Pools' and slabs' ids, picked by their makers, are at least 0 (`Pool.ok`, `Slab.shape`), so a pool or slab never lends under a heap's owner. The migration rule `heap-makes-owner` drops the id from `make`'s calls.
    - The concept `Pia.Mem.Pool.Lease a t r` is `Freeing a t r` and `hold m b`: given `ready m` and `b.owner = owner m`, it writes nothing and ensures `live (blocks m) b.i`. Its one instance is `Pia.Mem.Heap.typed`, whose `hold` is the single `assume` in `Heap.pia`, which is marked `@trusted` for it. `tests/lean/Tokens.lean` proves the fact it assumes: in every state the protocol can reach, a lease of an open heap's owner names a live block of it. SparseHash, which takes leases apart into a tag and rebuilds them only to give them back, is trusted not to rebuild a block it still holds a lease of.
    - Pools and slabs do not meet `Lease`: they are copyable, so two copies can lend one block twice, and `reset` makes every block free while leases of it exist.
    - So a cell is an address with a fixed invariant, and a box over it needs no threaded state: `give` through the cell is proved by `hold` on the box's own lease. This also serves `box t` on `box.cache t` (step 8).
    - **Built as `Pia.Mem.Shared`.** `share s` takes a one-element buffer holding the allocator and returns a `maker`, `@linear`, the only handle that takes, and a `giver`, which every `box_in t a r` copies to give its block back. Both are `@sealed`, so only Shared writes the cell, and each of its functions leaves the allocator ready with its owner; reading the cell assumes that, the file's one trusted fact. `make_in`, `get_in`, `set_in` and `drop_in` replace `make_in c v` above, taking the maker and a giver.
    - **Ending a share** (Dean, 2026-12-10, on a decision card): `unshare` consumes the maker and hands the allocator back only when it is `vacant`, a check at run time that no block is live (a new `Lease` requirement; `Heap.vacant` checks the four tiers and the big blocks). Then no lease of it is left, so no box or giver can reach it again. Otherwise it returns the maker. Boxes are linear, so a program that drops them all before `unshare` always gets the allocator back. A scoped closure, or spec books threaded through every box, were the options not taken. `leak` ends a maker without handing the allocator back, for a path the program knows cannot run.
    - **Boxes over a concept in a shared allocator.** With Shared imported, `S.box_in C a r` is a record of a `box C` and a `box_in u64 a r`, Shared's block of the allocator's words (`block_in`), `@linear` and borrowed from the cell's region like every `box_in`. `make_in c g v` takes a block as large as the object, lays the object out in it when it does not fit the line (`pia$l$held`, a lease whose `take` does nothing), and returns both; each requirement of `C` is forwarded to the box with its contract, and `x.b` lends the box to anything else that takes a `box C`. `drop_in` drops the box, which drops its object through the descriptor, and then gives the block back through the cell (`free_block`). The record is not a `box C`: the two kinds of box are distinct types, as `box_in t a r` and `box t r` are. An object that fits the line still takes a block of one word, unused, so that every `box_in` holds one.
- The never-freeing `Allocator` form goes.

**As built (#1255).** The object cache is `Pia.Mem.Cache`, and the static is `Pia.Mem.Cache.objects.cache t`. Cache declares it rather than Box, because each type's static starts with a `Pia.Mem.Heap.permit`, and only the modules the permit is sealed to (Heap and Cache) can write one. Each cache is a `Pia.Mem.Heap` that lends only one-element blocks of `t`, so its slots are tier 0's spans of 64 same-sized slots, each with a free mask: Bonwick's object cache, built on the heap's proved tiers instead of a second allocator. Its owner is `Cache.home`, one below the default heaps' owner, so a box's lease never goes to a default heap. `box t` is `{ l : lease t program; state : int }`; `make v`, `unbox`, `free` and the drop give the slot back. A box of a recursive type works because `cast` lays out variants (#1295). `Home t` is not built yet: it moved to a later release (#1305, Dean 2026-12-11).

### 7. The other containers

`vec`, the hash maps and sets, and the ordered maps already own their allocator. Their buffers vary in size, so a constructor that names none, such as `Vec.empty t`, uses a heap rather than an object cache: the static `Pia.Mem.Heap.typed.default t`, one per element type, as ADR 0100 section 9 says, through functions Heap exports for it, since only Heap writes it. Boxes keep to their own cache, so a vec's buffers never fragment the spans that boxes of the same type use. A constructor that names an allocator is unchanged.

**As built ([#1256](https://github.com/pia-language/pia-lang/issues/1256)).** Heap exports a handle to each type's default heap, `global t`, made by `share<t>`, `@linear @sealed`, and a `Freeing` instance, so a container takes it once at construction like any other allocator. The handle carries spec-only books, a `Pia.Mem.Blocks` heap of the blocks it took and has not given back, so a container's proofs that its leases are live hold as they do over `typed`. Its `take` and `give` assume what the books cannot see, that a block taken from the shared heap is fresh in the handle that took it and a block given was held by it; `tests/lean/Threads.lean` proves both, of any number of threads, which needs every lease of the default heaps' owner to pass through a handle, so step 4's `take_default` and `give_default` are gone. `Vec.empty<t>`, `HashMap.empty<k, v>` and `empty` for the node and sparse hash maps and sets make a container on handles of their element types. A generic constructor passes `global t` where a `Freeing` allocator is wanted with no constraint on it: a concept at a record type built from type parameters is decided from the record's module's generic functions (the narrow form of [#849](https://github.com/pia-language/pia-lang/issues/849), pulled in by Dean 2026-12-11), while a type parameter as the subject still needs a constraint. A static read lends from the region `program`, so a function can return a lease taken from a static. The flat map and set get theirs from `Pia.Mem.Flat.empty` ([#1331](https://github.com/pia-language/pia-lang/issues/1331)), a module beside `Pia.Mem.Map`, so that Map and the trees built on it need not import Heap; the B+ tree's comes with its move to segmented storage.

### 8. Tasks

The heap is for one thread (ADR 0100). A state used by a task belongs to that task until it finishes, as in the REPL (ADR 0031), so two tasks never use one type's heap at once: a program whose tasks both box `node` concurrently gets a race-freedom goal that fails, naming `heap node`. Such a program gives each task its own allocator in a cell and boxes with `make_in` (section 6). Per-task caches for the default heap are the later step of ADR 0100 and are not in this ADR.

### 9. Checklist

- **Fewer keywords.** Statics take no keyword: the type's name before the static's says what it belongs to.
- **Strongest guarantee by default.** Free spans go back to the system by default, and the counters are proved exact. Every box frees its slot, into the heap that made it, proved by `type_id` owners. The heap's invariant is proved at every function that touches it, and importers cannot write it. Init order stays a proof goal. Nothing is trusted that is not trusted today (`mmap` in `Pia.Sys.Pages`).
- **No version numbers in plans.** Everything here is in 0.2.0, the release being cut, by Dean's decision of 2026-12-07.
- **Deferred steps.** Default heaps shared between tasks (section 8) are left to the per-task caches of ADR 0100. What ships without them: concurrent tasks that box the same type at once need `make_in`. The default heap still frees, so no abstraction is weaker than its name. `Pia.Dyn` (#103, #104) stays where ADR 0033 put it; generic state instances loaded by `Pia.Dyn.open` follow it there.
- **No workarounds in public APIs.** `box t` loses its region and allocator parameters instead of gaining a stand-in. Each container still takes its allocator once, at construction, and the default is a state, not a parameter.
- **Benchmarks.** None promised here. The box benchmark, if one is added, frees every box, as the C++ and Rust sides do.

## Steps

1. **Module state in `piac`**: `let s : mutable t invariant P = e` with constant initial values, the implicit `inout` threading of the REPL, footprints in interfaces, `fixed` exports and published invariants (ADR 0039 section 7; #101 in part). Tests: `tests/verify/module_state.pia`, an importer in `tests/std`, errors for an importer's write and a broken invariant.
2. **Statics and the `program` region** (sections 2 and 3): `type.name` declarations in the type's module, one weak instance per type of a generic type's static, footprints per instance, the link check. Tests: two types' heaps apart in one proof, two images sharing an instance.
3. **`@init`, `initialised M` and the order** (#101), then **`__pia_init`, the launch and the drops at exit** (#102), as ADR 0033 decided.
4. **`Heap.vacant` and `type_id`** (section 4), with tests that a vacant heap maps on first take and closes cleanly.
5. **Reclaim** (section 4a): release retired spans past the warm budget, tier 0 by page, `trim`, and unmapping a tier with no live block while the heap runs. Tests: a run that boxes and drops a million values ends with no more committed memory than the warm budget; the budget measured on the benchmarks, with build times.
6. **Counters** (section 4b), proved exact against the `Blocks` theory, with their cost on the micro benchmarks.
7. **`Pia.Rt.Mem`** (section 4c): `heaps`, `stats`, `trim`, `PIA_HEAP_STATS`, `pia heaps` for gdb and lldb, and `:heaps` in the REPL. Test: a run that pins spans with one live block each shows them in the lowest occupancy bucket.
8. **`Pia.Mem.Cache` and `box t` on `box.cache t`** (section 6): `make`, `drop`, `free`, the `box c` descriptor's drop, `Home t`, cost bounds, and a migration rule (`box-takes-type-heap`) that drops the region and allocator arguments of `box t r` and `make`.
9. **Boxes that carry an allocator** (section 6): lease cells and their regions (#638), cell fields written through, `box_in t a r`, `make_in`, and a test of a request-scoped pool whose boxes die with the request and whose budget is a cost bound.
10. **Containers' default constructors** on `Pia.Mem.Heap.typed.default t` (section 7).
11. **Docs and skills**: `docs/tour.md` (state, `box`), `docs/library.md`, `docs/init.md` status, `docs/features.md`, `pia-language`, `pia-porting` (static locals and `static` pools map to state).

## Consequences

- A box is one pointer, and frees. A box that carries an allocator is two, and shares it with every other box of that allocator.
- A heap holds memory only for what it lends, a measured warm budget, and the spans fragmentation pins, and the runtime shows which types pin how much.
- A program can prove facts about the heap of one type, and those facts are untouched by other types' boxes.
- Module state arrives in compiled programs, which other library work has waited for: registries' neighbours, caches, and Pia.Rt's own state.
- A proof that touches many types' boxes threads many states, one per type. That is the price of facts per type, and the footprint in the interface keeps it to the types a call really uses.
- Generic state is new: one instance per type is the same rule as for generic functions, but an instance is shared mutable data, so the link check that keeps one per program is new trusted-free machinery to test with images built separately.
