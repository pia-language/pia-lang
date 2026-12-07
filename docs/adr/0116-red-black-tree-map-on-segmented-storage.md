# 116. A red-black tree map on segmented storage, beside the B+ tree

Date: 2026-12-06

Status: Accepted (Dean, 2026-12-07)

Builds on [ADR 0092](0092-maps-and-sets.md) (maps and sets, and its step 6, segmented storage, [#665](https://github.com/pia-language/pia-lang/issues/665)), [ADR 0100](0100-freeing-allocators.md) (freeing allocators and the default heap), [ADR 0048](0048-buffers-whose-elements-hold-slices.md) (buffers whose elements own slices), [ADR 0103](0103-loans-end-at-writes-unless-kept.md) and [ADR 0105](0105-ranges-walks-and-set-operators.md) (access, spots, walks and ranges), [ADR 0112](0112-core-tuples-and-multiple-results.md) (insert returns a spot and a flag), [ADR 0061](0061-lean-proved-facts.md) (Lean-proved lemmas) and [ADR 0062](0062-cost-bounds-in-contracts.md) (cost bounds).

## Context

Dean, 2026-12-06, after the B+ tree caught up with `std::map` (PR #930):

> I think we need a different container that's a red-black tree on segmented storage

ADR 0092 gives every ordered map one shape: a B+ tree, entries in leaves of up to eight, nodes in pools that double as the map grows. That shape is fast to search and to walk, and PR #930 put it ahead of `std::map` at 2M and 4M keys. It also has costs that a red-black tree does not:

- **Entries move.** An insert that splits a leaf moves half its entries, an erase that merges moves them back, and a pool that doubles copies every node into new arrays. A spot (ADR 0103) is good only until the next insert or erase, and a large value is copied on every split, merge and doubling.
- **Growth is a copy.** Doubling a pool copies the whole tree, so one insert in a million costs a million moves, and for that moment the old and new arrays are both held. That is the latency spike ADR 0092 named as the reason for segmented storage.
- **Rebalancing touches many slots.** A split or merge shifts up to eight keys and values in two or three nodes. A red-black insert recolours and makes at most two rotations; an erase makes at most three. Each rotation rewrites a handful of links and moves no entry.

A red-black tree keeps one entry per node and never moves it: an entry stays at its node from insert to erase. On storage that grows by adding segments and never copies, nothing moves at all, so a spot stays valid across every insert and every erase of another key, and the worst insert is O(log n) with no hidden copy. `std::map` is this container, so it is also the fairest benchmark Pia has against C++.

What exists to build on:

- **`Pia.Mem.Heap`** (ADR 0100, amended) is the default heap, and `Pia.Mem.Heap.typed t r` the `Freeing` allocator containers take for each element type. It lends `Pia.Mem.Pool.lease t r`, a linear record owning a slice.
- **Buffers whose elements own slices** (ADR 0048): a buffer of `@linear` records holding slices can be indexed, written through one element without touching another, and filled only where it is empty. A prototype with the prebuilt piac (2026-12-06) proved a directory of leases, `dir : [Pia.Mem.Pool.lease t r]`, read and written at `dir.[i >> s].slot.[i & mask]`, with a write to one segment proved to leave every other element as it was, in a quarter of a second.
- **What the B+ tree's proofs taught** (`lib/Pia/Mem/Btree*.pia`): per-node key ranges (`covers`, `span`), an opaque `has` model with `sub_all`, opaque specs about neighbours rather than every pair, and generic records proved at each instance with their checks split into small functions.

One gap was found: `Pia.Mem.Heap.typed` cannot lend a buffer of leases. `size_of t` is known only for integers, floats and `bool`, so `typed (lease u64 r) r` is rejected, and a directory has nowhere to live.

## Decision

### 1. A new ordered map and set, `Pia.Mem.RbMap`

`rb_map k v` and `rb_set k`, in a new module `Pia.Mem.RbMap`, are red-black trees whose nodes live in a segmented pool (section 2). They sit beside the B+ tree; they do not replace it. Plain `map k v` stays the B+ tree.

They meet the same `Map` and `Set` concepts as every container in ADR 0092, against the same model (`holds`, `size`), so code proved against the model runs on either tree. They have the B+ tree's whole surface, with the same names and contracts:

- `with_capacity`, `open_map`, `free`, `size`, `contains`, `get`, `find` (a loan, ADR 0103), `update`, `take`, `consume`.
- `insert m k v : result (Pia.Mem.Map.spot, bool) oom`, as every map's insert is (ADR 0112, section 8): the spot of k's entry and whether k was absent. `assign`, `entry` and `put_at`, and indexing (`m.[k]`).
- `erase`, which frees the node (section 2).
- `first`, `last`, `next`, `prev`, `lower`, `upper`, and the walk protocol, so `for e in m` and `for e in m.[lo .. hi]` work (ADR 0105). A walk steps to the in-order successor through parent links, so a whole walk is O(n), not O(n log n).
- `from_entries`, `from_keys`, `from_sorted`, and the set operations as walk forms (`for x in a & b`).

In ADR 0092's table this is the ordered, segmented cell: `segmented_map` and `segmented_set` name `rb_map` and `rb_set`, in place of the "B-tree over a segmented node pool" that the table sketched, and the 0.2.0 builder's `map [segmented] k v` is this tree. ADR 0092 gets an amendment saying so when step 2 lands.

### 2. Segmented storage: `Pia.Mem.Segments`

The nodes live in `segs t a r`, a pool of elements of `t` in a new module `Pia.Mem.Segments`, which the other segmented variants of #665 reuse.

- **Segments are equal, and never move.** Every segment holds `2^b` elements, for a `b` fixed when the pool is made (section 5), so element i is at offset `i & (2^b - 1)` of segment `i >> b`: a shift and a mask, which the prover handles as two opaque functions with three lemmas, so no quantified goal reasons about bits. Growing takes one new segment from the allocator and copies no element; an element keeps its id, and so its address, for its whole life.
- **The directory is a buffer of leases**, one per segment, with an empty slice where no segment is held (ADR 0048's rule: a segment can be stored only where the directory is empty, so none is lost). When it is full it doubles: the leases move to a directory twice as long, and the old one goes back to the heap. That moves a handful of handles, one per segment, never an element.
- **Erase frees.** The map keeps a free list of nodes and a count of live nodes per segment. Free gives a node back to the list; take hands out the free node of the lowest segment that has one, so live nodes gather in the low segments and the high ones empty first. The highest segment, once it holds no live node, goes back to the allocator, and so on down, so a map that grows to a million entries and shrinks to ten gives back every segment above its live nodes, and the heap gives whole pages back to the system. A segment below the highest that empties stays held until those above it go, as in a slab allocator's spans; it is the first reused.
- **The model** is the set of live ids and a spec-only `at p i : t` over them. Take, free, read and write are stated over that model, so the map's proofs never see segments, only ids. The segment arithmetic is proved once, in this module, against the model. This is the layering the proof-memory rule asks for: the lower layer proved against its theory once, the upper layer reasoning only through it.
- **One allocator per element type, taken once.** `segs` holds its `Pia.Mem.Heap.typed` allocator, moved in at construction, and the directory comes from the same heap (`take_leases`, step 1). No call takes an allocator.

### 3. The tree, and what is proved

A node is a key, a value, two child links and a parent link with the colour in its top bit. The pool is struct of arrays, as the B+ tree's: keys `[k]`, values `[v]`, links `[u32]` (two per node, left and right side by side, so a descent picks a child by `links.[2 * c + d]` without a branch), and parents `[u32]`. A descent reads two arrays per level, keys and links. Id 0 is the nil node.

Every operation is proved against the model, and the invariant is proved to hold after every operation:

- **Search-tree order and the model.** Each node has a spec-only key range, as the B+ tree's nodes do: a node's key lies in its range, and its children's ranges are the two halves of its range split at its key. Where a child link is nil, no live key lies in that half. So a descent that ends at nil has proved the key absent, and one that finds it has found the only entry with it. Rotations change the ranges of the two nodes they turn and nothing else.
- **Red-black colouring.** No red node has a red child, and every path from a node down to nil passes the same number of black nodes, its black height. Both are stated per node, over the node and its children, with a spec-only black height for each node.
- **Height.** A tree of n entries meeting the colouring is at most `2 * log2(n + 1)` high. This is a lemma about the invariant, proved once in Lean (ADR 0061) over a model of the colour rules, so no operation keeps a size per node. From it, `find`, `insert` and `erase` state a cost bound in comparisons (ADR 0062): at most `2 * log2(n + 1) + 1` calls of `less`.
- **Links agree.** A node's parent link names the node whose child link names it, and the root's parent is nil, so `next` and `prev` are proved to step to the in-order neighbour.
- **Nodes are freed.** Every erased node goes back to the pool (section 2), and `free` gives every segment back. The map owns exactly the nodes it holds plus the free ones in its segments, which the pool's model says.

Insert and erase are the textbook bottom-up algorithms (Cormen et al., chapter 13): one descent, then a fix-up that walks up recolouring, with at most two rotations for an insert and three for an erase. Erasing a node with two children relinks its in-order successor into its place rather than copying the successor's entry, so no other entry moves and every other spot stays valid.

### 4. Spots stay valid

A spot from `rb_map` names a node, and a node holds its entry until that entry is erased. So `rb_map`'s contracts say more than the B+ tree's: a spot stays good across an insert and across an erase of any other key, and the map's functions state that they keep every live node's key and value. A caller holding spots into a map can keep writing through them while others are added or removed, which the B+ tree cannot allow.

### 5. The segment size is measured, not guessed

`2^b`, the segment size, sets how much a small map holds before it grows and how many segments a large one needs. It is chosen by measurement, per the rule that layout constants are data-driven: the benchmark of step 4 runs at 10^3 to 10^7 entries for segments of 16 to 4096 elements, and the smallest within 2% of the best run time at every size is the default. The choice and its numbers go in the benchmark README.

### 6. Benchmarks

`bench/codegen/btree` gains `btree_rb`, the same workload over `rb_map`, beside the B+ tree, `std::map` and Rust's `BTreeMap`: n inserts, n hits, n misses, a walk in order, and an erase of every even key, at 1M, 2M and 4M keys. Like for like: the Pia map starts empty with room for one entry, takes nodes from the default heap, frees every erased node, and gives everything back at the end, as `std::map` calls `malloc` and `free` per node. The README gives run times, peak memory, and build times (proving, front end, code generation and link, clean and with proofs cached, beside each other compiler's flags and version), and `tools/bench/build_times.json` gains its line.

## Checklist (docs/adr/README.md)

- **Strongest guarantee by default.** The model, the order, the colouring, the height bound, the links and freeing are all proved; nothing is trusted. The one fact from outside Pia's solver, the height lemma, is proved in Lean.
- **Deferred steps.** None. Every function in section 1 ships in the step that builds the map, and freeing ships with the pool.
- **No workarounds in public APIs.** The directory's storage is built as a concept (step 1), not passed in. The map takes its allocators once, at construction.
- **Benchmarks do like-for-like work.** Section 6.

## Steps

One issue per step, each one PR (step 3 may be several, as the B+ tree's was), each proved in full with its docs and skills.

1. **Buffers of leases from the heap.** `Pia.Mem.Heap.typed` lends buffers of `@linear` records whose fields are slices and integers, each element starting empty (an empty slice, zero integers), as ADR 0048's fresh `out` buffers do. This needs `size_of` and the cast of ADR 0100 to cover such records, laid out as codegen already lays out a buffer of slices (an address and a length per slice).
2. **`Pia.Mem.Segments`.** The pool of section 2, its model and proofs, `tests/std/segments.pia`, and a run test.
3. **`Pia.Mem.RbMap`.** Insert and the invariant first, then erase, then walks, ranges and access, then the set.
4. **Benchmark** (section 6), with the segment size measured (section 5).
5. **Docs**: `docs/library.md`'s row, `docs/features.md`, the tour's maps section, `docs/cpp-std.md` (`std::map` maps to `rb_map` too), the skill pack's `pia-language` and `pia-porting`, and the ADR 0092 amendment.

## Consequences

- Pia gets an ordered map whose entries never move, whose spots survive inserts and erases, and whose worst insert does no hidden copy. The B+ tree stays the default for search-heavy maps.
- The segmented pool is the base #665 asked for: the segmented hash maps and sets reuse `Pia.Mem.Segments`.
- `Pia.Mem.Heap` learns to lend buffers of leases, which `vec (box t)` and every other container of owned slices can use too.
- No source changes meaning: `no-migration: new library modules, and the heap lends more element types; nothing accepted today is rejected or changes meaning`.
