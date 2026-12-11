# 100. Freeing allocators: a pool of fixed blocks and a slab of size classes, handing out linear leases

Date: 2026-12-01

Status: Accepted (Dean, 2026-12-01); amended 2026-12-03 (Dean): steps 2 and 4 in 0.1.1, a coercion theory over mapped bytes, and the page heap is the default

Note ([ADR 0118](0118-versioning-and-a-roadmap-without-version-numbers.md), 2026-12-06): the release this ADR calls 0.1.1 is 0.2.0, and a step outside 0.2.0's [cut](../roadmap.md#020-the-cut) goes to the next minor release. Where it names a later release, read the [roadmap](../roadmap.md)'s milestones.

Builds on [ADR 0026](0026-memory-manager.md) (explicit, fallible allocators and the free-list reuse test), [ADR 0041](0041-allocator-semantics-as-a-theory.md) (allocator semantics as laws, spec-only state, owners), [ADR 0042](0042-lifetimes-liveness-and-escape-analysis.md) (loans end at last use) and [ADR 0048](0048-buffers-whose-elements-hold-slices.md) (values that own their slices).

## Context

Dean asked for freeing allocators in 0.1.1 (2026-12-01): allocators that take memory back one block at a time and hand it out again, beyond the bump allocator that `Pia.Mem.Alloc` ships today.

What exists:

- **The library has only `bump t r`.** It never gives memory back. What it lends lasts as long as its region. `vec`'s growth abandons the old buffer in that region, and a box's slot is never reused.
- **Freeing allocators exist only as tests.** `tests/verify/pool.pia`, `pool_alloc.pia` and `size_classes.pia` prove a pool with a free stack, its refinement of the `Alloc` theory with spec-only owners, and two size classes over two pools. They hand out block numbers, not memory: reads and writes go through the pool, and the slots are 16 bytes of one buffer.
- **The sparse hash tables of ADR 0092 (#664) need one.** A sparse group holds only its occupied slots, between 1 and 64 of them, and grows by one slot at a time. Over a bump allocator, every growth leaks the group's old block. They need blocks of up to 64 slots that are freed and reused.
- **A slice read out of a record could outlive the record.** `let s = l.slot in give p l; s.[0]` was accepted. Over a bump that is harmless, since the memory lasts as long as the region. Over a freeing allocator it is a use after free.
- **`Alloc`'s model is finite.** The theory's sorts need a model, and today's models are a `u64` bitmask (64 blocks) or a spec comprehension, which takes at most 1024 elements. A library allocator has millions of blocks. A Lean model (ADR 0061) has no such bound.

Prior art: TCMalloc's size classes and spans, the Linux slab allocator, mimalloc's per-page free lists, sparsehash's groups (which call `realloc` on every insert), and Rust's `slotmap` for handles that cannot be forged into live memory.

## Decision

### 1. A freeing allocator hands out a lease: a slice, its block, and a spec-only owner

```ocaml
let lease = let (t : type) (r : region) => type { slot : borrowed(r) mutable [t]; i : u32; owner : int } @linear
```

- `slot` is the memory, `len slot` elements from the region `r`, and comes back `out`, so the old owner's data cannot be read.
- `i` names the block for the allocator. It is the only run-time cost a lease adds to a slice.
- `owner` is spec-only (ADR 0041, step 4), so a block goes back only to the allocator that handed it out, at no run-time cost.
- A lease is `@linear`, so it is given back exactly once, or the program does not compile. `give` takes it `moved`, so no stale owner can give it back twice.

Code writes through `l.slot` while it holds the lease, by passing it to a kernel that takes `inout mutable [t]`, as `vec` and the sorted-run kernels already do.

### 2. A slice read from a lease is lent from the lease

A field that holds a slice, read from a local whose type owns its slices (`@linear`, or with a `drop`, ADR 0048), is lent from that local. So `let s = l.slot in give p l; s.[0]` is now an error, "'l' is lent to 's', so it cannot be moved here", by the borrow rule of ADR 0042. This closes the use after free above for every freeing allocator, and for boxes too. It needs no new syntax.

### 3. `pool t r`: blocks of one size

A pool hands out blocks of `size` elements from `mem`, block `i` being `mem.[i * size .. i * size + size]`. Its free list is side metadata, as ADR 0026 requires: `free.[0 .. top]` is a stack of free block numbers and `pos` its inverse, the design proved in `tests/verify/pool_alloc.pia`. Metadata is 8 bytes per block. `take` and `give` are O(1). Use it for many values of one type: nodes, entries, coroutine frames.

### 4. `slab t r`: size classes of 1 to 64 slots over 64-slot spans

A slab serves blocks of 1, 2, 4, 8, 16, 32 or 64 slots: `take p k` rounds `k` up to the next power of two. Memory is `n` spans of 64 slots. A span is given a class the first time that class needs room, and then holds `64 >> c` blocks of `2^c` slots, with a `u64` mask of its free blocks.

- **Each class lists its spans.** `lst.[k * 8 + c]` for `k < cnt.[c]` lists class `c`'s spans, interleaved so that every index is linear in `k`. Those below `tops.[c]` have a free block, and the rest are full. `pos.[s]` is span `s`'s place in `lst`.
- **No counting argument is needed.** A span moves between the two parts of its own class's list by a swap, as a pool block moves between free and live. So no list can overflow, and the proof needs no pigeonhole argument.
- **O(1) for `take` and `give`.** `take` takes the lowest free block of the top span with a free block (`ctz`, then clearing the bit), or gives a new span to the class. `give` sets the block's bit and, if its span was full, swaps the span into the free part.
- **Blocks are apart by arithmetic.** A block is `s * 64 + j * 2^c` to `+ 2^c`, with `j < 64 >> c`, so two different blocks never overlap (the `apart` lemma).
- **Waste and metadata.** Rounding up wastes less than half a block, a quarter on average. Metadata is 45 bytes per span: the mask, the class, the place, and eight list entries, one per class and a spare that keeps the index arithmetic a shift.
- **Memory never moves between classes.** A span keeps its class. TCMalloc returns empty spans to a page heap, and the slab will do the same when it gets one (step 4).

This is what a sparse group needs: a group of `k` entries holds a block of class `ceil(log2 k)`, grows in place until the block is full, and then takes the next class's block, copies, and gives the old one back.

### 5. The protocol is a theory, `Blocks`, modelled in Lean, and each allocator refines it

Dean asked for the protocol to be modelled explicitly as a theory (2026-12-01). `Pia.Mem.Blocks` is that theory:

```ocaml
let theory Blocks = sig
  let sort heap
  let spec none : heap
  let spec live : (h : heap) -> (b : u32) -> bool
  let spec take : (h : heap) -> (b : u32) -> heap
  let spec give : (h : heap) -> (b : u32) -> heap
  let axiom none_live (b : u32) ensures live none b = false
  let axiom take_live (h : heap) (b : u32) (c : u32)
    ensures live (take h b) c = (c = b || live h c)
  let axiom give_live (h : heap) (b : u32) (c : u32)
    ensures live (give h b) c = (c <> b && live h c)
end
let model sets : Blocks = by lean BlocksProofs.sets
```

A block is free in `none`, live after `take`, and free again after `give`; nothing else changes at either step. The model is a set of block numbers, `Int → Bool`, proved in Lean (`lib/Pia/Mem/BlocksProofs.lean`). So the theory has no bound on the number of blocks, which is what kept ADR 0041's `Alloc` sort out of a library allocator (Context). Blocks are `u32`, as leases name them: the Lean translation takes a machine integer argument as an `Int` whose range the axioms carry, and so Z3 never converts a quantified `u32` to `int`, which it handles badly.

Each allocator holds the theory's state as a spec-only field, `heap : Blocks.heap`, at no run-time cost, and states its operations as the theory's:

| Step | Contract |
| --- | --- |
| `reset` | `ensures p.heap = Blocks.none` |
| `take` | `Ok b -> Blocks.live (old p.heap) b.i = false && p.heap = Blocks.take (old p.heap) b.i`; `Err _ -> p.heap = old p.heap` |
| `give` | `requires Blocks.live p.heap b.i && b.owner = p.id`; `ensures p.heap = Blocks.give (old p.heap) b.i` |

The axioms then give every law of ADR 0041 to users: the block was not live and is now, no other block changes, a failed take changes nothing, a give frees exactly its block, and owners keep a block to its allocator. Users reason with `Blocks.live p.heap` alone.

Inside each allocator, `ok` says the heap agrees with its arrays: `agree p`, `forall (x : u32). Blocks.live p.heap x = taken p x`, where `taken` reads the free stack (pool) or the masks (slab). `agree` and `taken` are opaque, and four small lemmas (`fresh`, `took`, `gave`, and for the slab `kept`) are the only places that reveal them, one per kind of step, so the proofs stay as cheap as before: the pool proves 69 goals in about 5 seconds and the slab 280 in about 17.

A later `Freeing` concept (step 2) names the theory in its laws, so containers proved against it hold for every allocator that refines `Blocks`.

### 6. Memory comes from the caller

Both allocators work over buffers that their caller passes in: `mem`, and the metadata. The buffers can come from any region: a `with_arena`, a bump, a caller's static array, or pages mapped by `Pia.Sys`. Neither calls `malloc`, and neither is trusted. `make_pool` and `make_slab` set up the metadata and require only the buffers' lengths.

## Steps

1. **`Pia.Mem.Blocks`** (the protocol as a theory, modelled in Lean), **`Pia.Mem.Pool`** (`lease` and `pool`) and **`Pia.Mem.Slab`** (`slab`), both refining it, and the borrow rule of section 2. Tests in `tests/std/pool.pia` and `slab.pia` (goals), `pool_edges.pia` (an importer) and `pool_errors.pia` (the use after free refused). The slab is what #664 needs, in 0.1.1.
2. **A `Freeing a t r` concept**, with `take`, `give` and a `heap` of the `Blocks` theory of section 5, so generic containers are proved once against it (ADR 0043).
3. **`vec` and `box` over a freeing allocator**: a growth gives the old buffer back, and a box's `drop` gives its slot back (ADR 0046). 0.1.1, by the amendment below.
4. **Spans from pages**: a slab that grows by mapping pages, and returns empty spans, which is ADR 0026's `general`. 0.1.1 by the amendment below. The per-task caches and `shared` stay in 0.2.0.

## Consequences

- Programs can free and reuse memory one block at a time, proved free of double frees, use after free (by the borrow rule), frees into the wrong allocator (by owners), and overlap (by arithmetic), with O(1) operations and no trusted code.
- Sparse groups, B-tree nodes and segmented containers stop leaking their old blocks.
- Users of any freeing allocator reason with one theory, `Blocks.live p.heap`, whose model is unbounded and checked in Lean. A theory modelled in Lean may now take machine integers as arguments, which keeps quantified goals over `u32` free of conversions to `int`.
- Freeing allocators need the caller to size them up front, until step 4.
- A lease can still be forged by a record literal that copies a live lease's fields, since the owner is spec-only and the type's fields are public. That needs abstract types that importers can hold (ADR 0039), which closes it for leases and boxes alike.
- The borrow rule of section 2 rejects some programs that it accepted before: a slice read from a linear or dropped record and used after the record is moved. None in the repository did.

## Amendment, 2026-12-03: steps 2 and 4 in 0.1.1, a coercion theory over mapped bytes, and the page heap is the default

Dean (2026-12-03), on the B+ tree benchmark that compared a Pia map over a bump allocator with `std::map` and Rust's `BTreeMap`: "Not using an allocator that frees is cheating", and then "I thought we already completed an allocator that worked like TCMalloc with size classes and a freelist? Why isn't that the default heap allocator, backed by mmap'ed pages?" He chose, on a decision card, to build the `Freeing` concept (step 2) and the page heap (step 4) in 0.1.1, and to make that heap the default.

The slab of section 4 already has TCMalloc's size classes and free masks. Three things kept it from being a heap: it carves one buffer that its caller sizes and never grows, its largest block is 64 slots, and generic code cannot call `give`, because the `Allocator` concept has only `alloc`.

### 7. The `Freeing` concept

```ocaml
let meta Freeing (a : type) (t : type) (r : region) : concept = sig
  let spec heap : (m : a) -> Pia.Mem.Blocks.Blocks.heap
  let spec id : (m : a) -> int
  let take : (m : inout mutable a) -> (n : usize) -> result (lease t r) oom
  let give : (m : inout mutable a) -> (l : moved lease t r) -> unit
end
```

Its laws are the table of section 5, with `heap m` and `id m` for `p.heap` and `p.id`, and `take` also ensures `len l.slot >= n`. `pool`, `slab` and `heap` are its instances. A generic container is proved once against the concept (ADR 0043), so it frees through any of them, and a test can still run it over a pool of a fixed size.

*Built (PR #835):* the concept in `Pia.Mem.Pool` names the spec functions `ready`, `blocks` and `owner`, since `heap` and `id` are already field names, and states the laws of section 5 on them. `ready m` is the allocator's own invariant, which `take` and `give` require and keep. A failed `take` leaves every block as live as it was, which is weaker than `blocks m = old (blocks m)` only because the `Blocks` theory has no extensionality. Its first instance is `Pia.Mem.Heap.typed t r`, the heap of section 8a lending elements of `t`: `take m n` takes `n * size_of t` bytes and casts them, and `give` casts them back to bytes. `tests/std/heap_edges.pia` proves code generic over `Freeing` and instantiates it with `typed u64`, and `mem_heap_run` runs it. A generic that calls a concept's `take`, or casts to a type parameter, is proved at each instance rather than once, since the size of `t` is known only there. `pool` and `slab` become instances when the containers move onto the concept (step 7).

*Linear heaps (Dean, 2026-12-04, #850):* `Pia.Mem.Heap.heap` is `@linear`, and so is `typed`, which holds one. A copy would share the heap's mapped bytes but keep its own free lists, so two copies could lend the same block; now a heap is handed on only by moving it. The concept gains `close : (m : moved a) -> unit`, which ends an allocator: the heap's gives its tiers' whole pages back to the system. A container takes its allocators by move, closes them when its making fails, and `free` closes them after giving every node back. Leases are linear too, so every block was given back before the allocator could be moved to `close`. The borrow checker counts only the slices a linear value holds itself, or in a part that owns them, as lent from it: a heap's slabs are its region's, so a lease taken from `m.bytes` is lent from the region, not from `m`. An `inout` parameter may also be taken apart if it is put back whole before every exit, which is how a container swaps in new pools.

### 8. Mapped memory is bytes, and a coercion theory retypes it

Dean (2026-12-03): "raw mapped memory is a byte range, we need a way to alias or re-type or at least tag memory (even just during compilation for proof purposes) with a coercion theory." So the heap does not widen `unsafe view`, and it adds nothing to what Pia trusts:

- **`Pia.Sys.map n` is an ordinary contracted function.** Its postcondition says it returns `n` bytes, `out`, or an error. That the bytes are fresh and overlap no live buffer is not an extra assumption, because the verifier gives every buffer a function returns its own array, and overlap cannot be stated. At run time the body is the `mmap` call, so the contract rests on the kernel, exactly as `read` and `write` in `Pia.Sys` do. At compile time the body is proved Pia code (section 10).
- **`cast t n b` retypes a byte block as `[t]`.** It is a Pia function lowered by `@lower` (#487), so there is no new keyword. It requires `len b >= n * size_of t` and that the block's address, spec-only state at no run-time cost, is a multiple of `align_of t`. The result is `out`, so nothing is read before it is written. That makes the cast sound for every type, including `bool` and ranged integers, whose bit patterns are not all valid. *Built first (PR #835):* `cast b` for whole integer types and floats, of which every bit pattern is a value, so its result need not be `out`. It is a core builtin rather than an `@lower` function, since its view is a loan of the bytes and no Pia body can make one. The whole number of elements is a goal; alignment is checked when it runs (a mask and a compare per cast), and bytes not aligned give an empty view, until the verifier follows addresses. `bool`, ranged integers and the other types with invalid bit patterns are filled with the type's default value as they are cast, so no invalid value is ever read; `size_of t` gives the element size in code. Records and `uncast` come next.
- **Layout follows ADR 0030.** A buffer of records is one buffer per field. `cast` splits the byte range into one range per leaf field, largest first, so that each field is aligned, and the compiler and the proofs read the same `layout t n` spec for the offsets.
- **Aliasing is ruled out by ownership.** `cast` takes the byte lease `moved` and lends the `[t]` from it, by the borrow rule of section 2, so the bytes and the typed slice are never both live. `uncast` gives the bytes back once the typed lease comes back. Only then can the block be freed or cast to another type.
- **The theory.** `Coerce`, modelled in Lean like `Blocks`, says that `uncast (cast b) = b` on the block, gives the lengths and the layout, and says that casts of disjoint blocks are disjoint. A typed lease carries a spec-only tag, its byte block and `t`, and `give` requires it.

### 8a. `Pia.Mem.Heap`: one byte heap per process, like TCMalloc

- **Size classes are in bytes,** powers of two up to a span, over spans carved from one large reservation of mapped pages that never moves. A block of `2^c` bytes at a multiple of `2^c` is aligned to `min(2^c, page)`, which proves `cast`'s alignment by arithmetic.
- **Large blocks are runs of spans.** Empty spans and freed runs go back to a list of free runs, merged with their neighbours, and `madvise` tells the system that their pages may be dropped. A span keeps its class only while it holds a block. The reservation is never unmapped while the process runs: after `madvise(MADV_DONTNEED)` a read sees zeros and a write faults a fresh page in, so a slice into a freed span is still memory, never a fault. `munmap` waits for a `@linear` mapping record, since moving a slice does not end its caller's use of it, and a slice that outlives `munmap` would fault. *Built (issue #945):* the heap as built maps its tiers in `make`, one heap per allocator rather than one per process, so a heap that never unmapped leaked its reservation at `close`, and a program that made and freed maps ran out of address space. `close` now requires the heap well formed and unmaps each tier whose slab lends no block, which `Pia.Mem.Slab.vacant` checks in one pass over its spans and proves means no block is live. Leases are `@linear` and go back only to the heap that lent them, so a tier with no live block has no lease out, and nothing views its memory once the heap is moved into `close`; the `munmap` extern is private to the heap. A tier that still lends a block, a program's bug, keeps the `madvise` path and stays mapped. `Freeing.close` requires `ready`, which every container's invariant already gives. *Built (issue #946):* each tier is one mapping, its memory and then each array of its books on a page of its own, cast from ranges of the bytes; a record's fields may be views of one buffer when they are proved not to overlap (#1018). So a heap makes four `mmap` calls rather than 28, and `close` still unmaps each piece alone, since each starts on a page and the rest of its last page views nothing. *Built (issue #1030):* a block over 128 MiB, the largest size class, is mapped on its own when it is taken and unmapped when it is given back, numbered by one of 64 bits the heap keeps, so a container grows until memory, not the size classes, runs out; tier 3 keeps at most 2^20 spans so its block numbers stay below those.
- **Freed pages a heap keeps** (Dean, 2026-12-11, on a decision card, #1153). `give` released a freed block of whole 16 KiB pages to the system every time, and the `madvise` and the page faults after it made a take and give of 64 KiB cost about 1.6 µs, 85 times malloc's. Now a heap keeps up to 4 MiB of freed whole-page blocks charged to the process, which `take` lends again with no system call, and releases a block's pages only once that much is kept. Each of tiers 1 to 3 has one `u64` a span, a bit for each unit kept, in the pages after its slab in the heap's mapping, and the heap counts their bytes in `cached`, which `ok` bounds by 4 MiB. A block taken again leaves the count; if any of its pages may have been released, `Pia.Sys.Pages.reuse` charges them again first, as before (#1074). A map that shrinks, or is compacted, still gives back all but those 4 MiB, and `close` gives back everything. The release reads the tier's memory rather than writing it, through `madvise` contracted to take a read-only slice: a freed block is viewed by no lease, and no contract states its bytes, while a write through the tier's memory would leave the verifier unsure of the slab's books, which it cannot tell apart from the memory once both are fields of one record. A take and give of 64 KiB or 1 MiB costs about 45 ns, against 18 ns for glibc's malloc and free (`bench/micro/heap`).
- **Typed use.** `take t n` takes `n * size_of t` bytes at `align_of t` and casts them. That is the `Freeing` instance (section 7) that `vec`, `box` and the B+ tree use. The block numbers, `base` and `size`, are also available for containers that lay out many small blocks in one buffer, such as the sparse hash groups of ADR 0092. Those containers cast one byte buffer for each element type.
- A failed map, or a used-up reservation, is `Err OutOfMemory`.

### 8b. Unwritten elements are tracked, not filled

Dean (2026-12-03), on a decision card, chose tracking over the fill that was built first: a `cast` to a type whose bit patterns are not all values, such as `bool`, a ranged integer or a record holding one, costs nothing at run time, and the verifier proves that no element is read before it is written.

- **`out [t]` is a slice whose elements may not hold values yet.** It is the type of such a `cast`'s view, of an `out` parameter (ADR 0005), and of a record field or result declared so. `Pia.Mem.Pool.lease t r` keeps `slot : [t]`, and `take` returns an `out` lease, so nothing a container holds can be read unwritten.
- **The verifier keeps a spec-only `set xs i` for each tracked slice,** false everywhere after the cast or on entry to an `out` parameter. Writing element `i` makes it true; reading element `i` is a goal that it is true. Slices that are not tracked, every other slice, have `set` true everywhere and add nothing to a query.
- **`set` is a spec function,** so contracts and invariants can say which elements hold values, as `forall (i in 0 .. n). set xs i` in a loop that writes a prefix, or as an invariant on a record whose `out [t]` field holds values below its length, as `vec`'s spare capacity does.
- **An `out [t]` becomes a `[t]` where every element is set.** Passing it as an `in` or `inout` slice, storing it in a `[t]` field or returning it as `[t]` is a goal `forall (i in 0 .. len xs). set xs i`. Passing it as an `out` parameter is not: the callee must set every element before it returns, which is ADR 0005's rule for `out`, now proved rather than assumed, and the caller then knows every element is set.
- **Loops** that write a tracked slice havoc its `set`, as they havoc its elements, and their invariants say what stays set.
- **The fill goes.** `Heap.typed`'s `take` and the `cast` builtin stop writing defaults. A container that needs a whole array of values, such as the B+ tree's node pools, writes it where it already sets the array up (`pool_init`, and the new part after a `widen` copy). Code that reads an element it never wrote no longer compiles.

### 9. The default

The library's containers that make their own storage take the heap when the caller names no allocator: `vec`, `box`, the hash maps and sets, and the B+ tree map and set. One `heap` per element type per region serves them. An explicit allocator stays available everywhere (ADR 0026), and the bump stays for arenas that are freed all at once. Per-task caches and `shared` stay in 0.2.0. The 0.1.1 heap is for one thread, and a heap is not `send`.

### 10. The heap works in metaprograms

Dean (2026-12-03): "unsafe view will never allow heaps to be used in metaprograms which doesn't make sense." A metaprogram calls proved, compiled code at compile time (ADR 0097), so the heap, `cast` and everything built on them run there unchanged, since none of it is `unsafe`. Only `Pia.Sys.map` needs a compile-time backing:

- **At compile time, `map` takes its bytes from the expansion's arena,** the fresh mapping that ADR 0097 gives each compile-time call. It is bounded by `--meta-memory`, and an exhausted arena is `Err OutOfMemory`, as at run time. Its contract is the same, so no proof changes, and there it is proved, not resting on the kernel: `map` carves the arena like a bump.
- **Nothing outlives the expansion.** A heap made in a compile-time call dies with its arena. Values come back to the metaprogram as lists and records, as today, never as leases or addresses, so no address leaks into the program being compiled.
- **Tests.** A compile-time call builds a B+ tree map on the default heap, inserts, erases and walks it, and returns its keys. Its proofs are the same proofs as at run time.

### Steps for this amendment

5. **The `Freeing` concept** (section 7), with `pool` and `slab` proved as instances.
6. **`Pia.Sys.map`, `cast`/`uncast` and the `Coerce` theory** (section 8), then **`Pia.Mem.Heap`** (section 8a), with tests for growth, the return of an empty span, a large block's run reused, a cast record buffer, and an importer.
7. **Containers on the heap**: `vec` and `box` (step 3), then the B+ tree. Its node pools grow through `take` and `give`, and erase reuses dead nodes through a free stack in the pools., and the sparse hash map through block numbers. Then the other hash maps.
8. **Unwritten elements** (section 8b): `out [t]`, the spec `set`, and the `cast` and `take` fills removed.
9. **The heap in a compile-time call** (section 10).
10. **The B+ tree benchmark (#666) rerun**: Pia on the default heap, from capacity 1, against `std::map` and Rust's `BTreeMap`, with build times (ADR 0032).
