# 92. Maps and sets are one family over shared concepts, chosen by words in brackets, with a B-tree as the default

Date: 2026-11-30

Status: Accepted (with Dean's answers of 2026-11-30 below). The flat, B+ tree, dense and sparse containers shipped in 0.2.0; the builder ([#662](https://github.com/pia-language/pia-lang/issues/662)), segmented storage for every container ([#665](https://github.com/pia-language/pia-lang/issues/665)) and the literals ([#669](https://github.com/pia-language/pia-lang/issues/669)) are still to come.

Note ([ADR 0118](0118-versioning-and-a-roadmap-without-version-numbers.md), 2026-12-06): the release this ADR calls 0.1.1 is 0.2.0, and a step outside 0.2.0's [cut](../roadmap.md#020-the-cut) goes to the next minor release. Where it names a later release, read the [roadmap](../roadmap.md)'s milestones.

Builds on [ADR 0040](0040-cpp23-standard-library-in-pia.md) (the C++23 library in Pia, phase 2), [ADR 0026](0026-memory-manager.md) and [ADR 0041](0041-allocator-semantics-as-a-theory.md) (explicit, fallible allocators), [ADR 0034](0034-concepts-and-overload-resolution.md) and [ADR 0043](0043-generic-definitions-proved-once.md) (concepts, and generics proved once), [ADR 0035](0035-substitution-failure-and-total-constraints.md) (type-level metaprograms) and [ADR 0080](0080-release-0-1-0-gates.md) (libraries ship in a release, tracked by label).

## Context

Dean asked for the associative containers on 2026-11-30, for 0.1.1:

> Looks like we also need some more containers for 0.1.1 like ordered and unordered map, dense and sparse unordered maps, ordered and unordered sets, flat variants of each, segmented variants of each, a btree backed map which would be the default with a mnemonic builder using the […] constructor

ADR 0040 already places them. [docs/cpp-std.md](../cpp-std.md) maps `<map>` and `<set>` to B-trees with nodes in a pool, `<unordered_map>` and `<unordered_set>` to open addressing over `Hash` and `Eq`, and `<flat_map>` and `<flat_set>` to sorted vectors. ADR 0040 also says node-based containers expose a cursor of their own, an index into their pool proved valid by the container's invariant, instead of an iterator.

What exists to build on:

- **`Pia.Mem.Vec`** (`vec t a r`): a growable vector that holds its allocator, every growth fallible, and a failed push leaves it as it was.
- **`Pia.Mem.Alloc`**: the `Allocator a t r` concept and `bump t r`. An allocator hands out buffers of one element type.
- **`Pia.Core.Order`** (`Eq`, `Ord` with the strict weak order laws) and **`Pia.Core.Hash`** (`Hash`, whose law is that `same` values hash alike, with SplitMix64's `mix` on integers and FNV-1a on bytes).
- **`Pia.Core.Algo.BinarySearch`**: `lower_bound` and friends, over `Ord` or a `less` argument.
- **The tokenizer's index** (`lib/Pia/Llm/Tokenizer.pia`, PR #636): an open-addressed table of `id + 1`, 0 for empty, linear probing, built by the caller over a buffer twice the vocabulary. `find` checks every candidate against the key, so it is proved to return only matches; "absent means not in the table" is not proved, since a miss is safe for BPE. It is specific to byte-string keys, so it is a pattern to lift, not an API to reuse.

A prototype with the latest prebuilt `piac` (2026-11-30, `/mnt/project-files/containers/`) measured what the language gives today:

- **Search over a sorted slice proves once.** `lower` and `find`, generic over `Ord k` with keys compared by equivalence (`less a b = false && less b a = false`), proved 51 goals in 5.3 s, every one `[generic]`, and the `u32` instance was discharged by the generic proof.
- **Insertion with a shift proves, except sortedness.** Shifting `ks.[p .. n]` right and writing `x` at `p` proved every frame, but `ensures sorted ks (n + 1)`, stated as "every earlier key is less than every later one", gave up after 6 minutes. Sortedness needs a cheaper form, below.
- **Generic recursive types are not supported** (docs/tour.md), so a B-tree cannot be a `let rec` over `k` and `v` yet. Nodes in a pool, named by index, need no recursion.
- **A type-level metaprogram cannot name a generic type or take a list of words.** `let meta pick (k : type) (v : type) : type = btree_map k v` fails with "unknown name 'btree_map' in a metaprogram", and `map [] u32 u64` with "only a generic type can take type arguments".
- **A buffer of records with fixed-array fields cannot be indexed.** `m.nodes.[0].keys.[3]` fails its bounds goal even under `requires len m.nodes > 0`: the per-field buffers' lengths are not tied to the record buffer's. A struct-of-arrays pool avoids it, and it is filed as a bug ([#667](https://github.com/pia-language/pia-lang/issues/667)).
- **A generic record over a type parameter is proved per instance** (ADR 0043, step 1 as built), so a function that takes a `flat_map k v` is re-proved for each `k` and `v`. A function over slices of `k` is proved once.

## Decision

### 1. The family: two kinds of order, three ways to store, maps and sets

Every container is chosen by three independent choices, and a set is a map whose value is `unit`:

| Choice | Words | Default |
| --- | --- | --- |
| **Order.** Ordered containers keep keys in `Ord` order and can walk a range; unordered ones find a key by its `Hash`. | `ordered`, `unordered` | `ordered` |
| **Density, for unordered.** A dense table has one slot per bucket. A sparse table packs each group of 64 buckets as a 64-bit occupancy bitmap and only the occupied slots, found by `popcount` of the bits below, as Google's sparsehash does: about one bit per empty bucket, for big, mostly empty tables. | `dense`, `sparse` | `dense` |
| **Storage.** Node containers keep entries in a pool and never move an entry once placed, so a cursor stays valid across inserts. Flat containers keep entries inline, in sorted vectors or in the probe table itself: fastest to search, and a growth moves everything. Segmented containers grow by adding a fixed-size segment and never copy or abandon a buffer: no latency spike, and nothing left behind in a bump allocator's region, which never frees. | `node`, `flat`, `segmented` | `node` |

That gives these containers, all in `Pia.Mem`:

| | node (default) | flat | segmented |
| --- | --- | --- | --- |
| **ordered** | B-tree, the default `map k v` and `set k` | sorted key and value vectors, binary search (C++ `flat_map`) | B-tree over a segmented node pool |
| **unordered, dense** | probe table of entry ids, entries in a pool (C++ `unordered_map`'s stable references) | entries inline in the probe table, with a byte of hash per slot (Abseil's and Folly's flat tables) | probe table grown by splitting one segment at a time (linear hashing), entries in a segmented pool |
| **unordered, sparse** | sparse groups of entry ids, entries in a pool | sparse groups holding the entries (sparsehash's `sparse_hash_map`) | sparse groups in segments, entries in a segmented pool |

The ordered default is a B-tree rather than a node per entry, because its node holds many keys in a cache line or two and its height is a few levels. Its cursor is (node, slot): an insert that splits a node invalidates cursors into it, and the B-tree's contract says which ones.

A word that makes no sense for a choice is an error at the type, from the metaprogram's `fail` (section 4): `sparse` with `ordered`, say.

### 2. One pair of concepts, `Map` and `Set`, and one model

Each container meets `Map m k v` (or `Set s k`), whose contracts are stated over a model, not over the container's layout. The model is a spec-only association: keys `keys m`, values `vals m` and a count `size m`, keys pairwise inequivalent. An ordered container's model also has its keys in order, which is what its range functions promise.

The requirements, each with a contract over the model:

- `empty a` makes an empty container over the allocator `a`, and `with_capacity a n` one with room for `n` without growing.
- `size`, `contains m x`, `get m x : option v`, and `find m x`, a cursor or none.
- `insert m x v : result inserted oom`, which adds `x` if no equivalent key is there and otherwise leaves the map as it was and says so; `assign` adds or overwrites; `erase m x : bool`. **A failed allocation changes nothing**: the model after `Err OutOfMemory` is the model before, as `vec`'s `push` promises.
- Cursors: `first`, `next`, `key c`, `value c`, `set_value m c v`, each proved valid by the container's invariant. A walk visits each entry of the model once; an ordered walk visits them in order.
- Ordered containers add `lower_bound`, `upper_bound`, `first_key`, `last_key` and a range walk. Unordered ones add `reserve` and `load`.

The concepts' laws relate the requirements to the model, so a generic algorithm over `Map m k v` is proved once against the model and runs on every variant. A test proves that one sequence of operations gives the same model on every container in section 1.

Keys are compared by equivalence under `Ord` (`less a b = false && less b a = false`), as `std::map` does, and by `same` under `Hash` for unordered containers, whose law already says equal keys hash alike. Nothing compares a type parameter with `=`, which a generic body cannot do.

### 3. How it is proved: kernels over slices, proved once; thin records

A generic function over slices of `k` is proved once over the sort `k` (the prototype's search), but one that takes a record over `k` is proved per instance. So the work is split:

- **Kernels** take slices and counts: search in a sorted run, insert with a shift, probe a table, split a B-tree node, rank in a sparse group. Each is generic over `Ord k` or `Hash k`, proved once, and exported generic (ADR 0043, step 5).
- **Containers** are records of a few slices and counts, whose functions call the kernels and prove only that the record's invariant passes the kernels' preconditions. Re-proving them per instance is cheap. When ADR 0043 encodes generic records over sorts, they become proved once too, with no change to their source.

Two shapes keep the proofs fast:

- **Sortedness is stated on neighbours**, `forall (i in 1 .. n). less ks.[i - 1] ks.[i]`, with a lemma that gives any earlier key less than any later one by transitivity when a search needs it. A shift then moves a pair of neighbours rather than every pair, which is what timed out in the prototype.
- **Nodes and tables are structs of arrays.** A B-tree's pool is `keys : [k]`, `vals : [v]`, `kids : [u32]` and `fill : [u8]`, with node `i`'s keys at `keys.[i * b .. i * b + b]` for a literal order `b`. That avoids the buffer-of-records bug, keeps the index linear, and is the layout a cache wants. The B-tree's invariant (keys ordered in each node, separators bound each child, every leaf at the same depth, each node at least half full except the root) is a spec function over the pool, and its model is the in-order walk, defined by a spec function over the depth.

Hash containers take the tokenizer's pattern and finish its proof: a lookup is proved to find a key exactly when the model has it. The table invariant that makes "absent" provable is the linear-probing one: every entry sits at or after its home bucket, with no empty slot between. Erasure shifts entries back (backward-shift deletion) to keep it, so there are no tombstones. Hashes come from `Pia.Core.Hash`; the probe uses the high bits for the bucket and keeps one byte of the hash per slot to skip most key comparisons.

Every container holds its allocator and takes it as a value, as `vec` does, and every growth returns `result _ oom`. A container stores more than one element type (keys, values, entry ids), so its allocator must meet `Allocator a t r` at each of them. Step 1 settles how: a record of typed bumps that meets the concept at each type by overloads needs no compiler change, and an untyped arena meeting it at every `t` would need typed views of bytes.

### 4. Plain names in 0.1.1; in 0.2.0, words in brackets and a literal

In 0.1.1 each container has a plain name in `Pia.Mem.Map`. Each set is named the same way, with `set` for `map`:

| | node | flat | segmented |
| --- | --- | --- | --- |
| ordered | `map` (the B-tree) | `flat_map` | `segmented_map` |
| unordered, dense | `hash_map` | `flat_hash_map` | `segmented_hash_map` |
| unordered, sparse | `sparse_hash_map` | `flat_sparse_hash_map` | `segmented_sparse_hash_map` |

In 0.2.0 the builder below names the same types, and plain `map k v` stays the B-tree.

Every container is also built from a list at construction time, in 0.1.1, with today's syntax (Dean, 2026-11-30: "They should work with lists of tuples though at construction time"). A map's `from_entries a xs` takes a slice of key and value pairs, and a set's `from_keys a xs` a slice of keys. Each returns `result _ oom`, and its model holds every key of `xs`; a key that appears twice keeps its first value, as repeated `insert`s would. `from_sorted` skips the sort when `xs` is proved to be in order already. Pia has no tuples yet ([ADR 0040](0040-cpp23-standard-library-in-pia.md), section 9, designs them), so a pair is a library record, `entry k v = type { key : k; value : v }`, written `[{ key = 1; value = 10 }; { key = 2; value = 20 }]`, which proves and compiles today. When core tuples land, `from_entries` takes `[(1, 10); (2, 20)]` as well.


`map` and `set` are type-level metaprograms over a list of words, and plain `map k v` and `set k` are the B-tree:

<!-- untested: a sketch of the surface this ADR designs -->
```ocaml
let index : mutable map u32 u64 = empty heap_pair in             (* B-tree *)
let ids : mutable map [unordered] u64 u32 = empty heap_pair in   (* dense, node *)
let seen : mutable set [unordered; sparse; flat] u64 = empty heap_trio in
let sorted_names : map [flat] u32 str = from_sorted names_a names_b in
let log : mutable map [segmented] u64 entry = empty arena in      (* B-tree, segmented pool *)
```

The words are the constructors of a library variant (`| Ordered | Unordered | Dense | Sparse | Node | Flat | Segmented`), each at most once, in any order, each choice defaulting as in section 1. The metaprogram returns the container's type, so every variant is an ordinary type with ordinary functions, and nothing is chosen at run time.

This needs two things the compiler lacks (the prototype's findings): a type-level metaprogram that returns an instance of a generic type, and one that takes a list literal of constructors as an argument in a type. Both are general features of ADR 0035's metaprograms, not container builtins. A map literal, `[1 => 10; 2 => 20]`, makes whichever map the context expects, and `[a; b]` makes a set (step 8).

The literal exists for speed, which a call of `from_entries` cannot match (Dean, 2026-11-30: "The only advantage of the dedicated map syntax is pre-hashing keys and static layout which will always beat runtime generation"). Its keys are constants, so the compiler builds the whole container at compile time: it hashes and places every key of a hash table, sorts a flat map, and lays out a B-tree's nodes. It proves the container's invariant and its model there, and emits the result as static data, so at run time there is no hashing, no sorting, no allocation and no `oom`. A literal whose keys are not all constants is built at run time, as `from_entries` would build it.

### 5. Speed is measured against C++ and Rust

The containers join the codegen benchmarks of [ADR 0075](0075-codegen-benchmarks-against-c-cpp-rust-zig.md) as a report, not a gate: `std::map`, `absl::btree_map`, `absl::flat_hash_map`, `ankerl::unordered_dense`, sparsehash's `sparse_hash_map`, `boost::container::flat_map` and Rust's `BTreeMap` and `HashMap`, on inserts, hits, misses, erasures and walks at 10^3 to 10^7 entries. Optimisation follows the project rule: on principle, never for one benchmark.

## Steps

Each step is one issue labelled `release: 0.1.1`, except steps 3 and 8, the syntax, which are `release: 0.2.0`. Each is one PR, proved in full, with its `docs/library.md` row, `docs/cpp-std.md` status, a tested example on the site and the skill pack updated.

1. **Concepts and the flat ordered map and set.** ([#660](https://github.com/pia-language/pia-lang/issues/660)) `Map`, `Set` and the model in `Pia.Mem.Map`; construction from a list (`from_entries`, `from_keys`, `from_sorted`), which every later container meets too; the sorted-run kernels, proved once; `flat_map` and `flat_set` over two vectors; how the allocator serves several element types.
2. **The B-tree map and set** ([#661](https://github.com/pia-language/pia-lang/issues/661)), the default: struct-of-arrays node pool, insert with split, erase with merge or borrow, cursors, ordered and range walks.
3. **The builder, in 0.2.0.** ([#662](https://github.com/pia-language/pia-lang/issues/662)) Compiler: type-level metaprograms that return generic type instances and take a list of words in a type; then `map [...]` and `set [...]` in `Pia.Mem.Map`.
4. **Unordered dense map and set, node and flat.** ([#663](https://github.com/pia-language/pia-lang/issues/663)) The tokenizer's probe lifted to a generic kernel over `Hash k`, with "absent" proved, backward-shift erase, and growth.
5. **Unordered sparse map and set, node and flat.** ([#664](https://github.com/pia-language/pia-lang/issues/664)) Sparse groups ranked by `popcount`, from `Pia.Core.Bit`.
6. **Segmented storage.** ([#665](https://github.com/pia-language/pia-lang/issues/665)) A segmented pool, and the segmented variant of every container, including linear hashing for the flat tables.
7. **Benchmarks** ([#666](https://github.com/pia-language/pia-lang/issues/666)) against the libraries in section 5, as a report.
8. **Map and set literals, in 0.2.0** ([#669](https://github.com/pia-language/pia-lang/issues/669)): `[k => v; ...]` and `[a; b]`. With constant keys, the container is hashed, laid out and proved at compile time and emitted as static data (section 4).

Steps 2 and 4 to 6 can go in any order after step 1. Steps 3 and 8 follow in 0.2.0.

## Consequences

- Every container proves against the same model, so code can change containers by changing a word in brackets and keep every proof that depended only on the model.
- The kernels are proved once in the library, so an importer's build proves only its own calls.
- Two general compiler features arrive with the builder, and a bug is fixed on the way: metaprograms over generic types and word lists, and indexing a buffer of records with array fields.
- Nothing is chosen at run time. A program that wants a container picked at run time puts it behind a `box` over `Map` (ADR 0046), which is what boxes are for.
- 0.1.1 adds library modules only. 0.2.0 adds the builder and the literals, and breaks nothing, because the words name the 0.1.1 types: `no-migration: new modules, new metaprogram forms and a new literal; no accepted source changes meaning`.

## Dean's answers (2026-11-30)

1. **Dense and sparse** mean what section 1 says: a slot per bucket, and sparsehash's bitmap groups.
2. **The `[…]` builder builds both**: words in brackets choose the type, and a literal, `[1 => 10; 2 => 20]`, fills it.
3. **Construction from a list stays in 0.1.1**: "They should work with lists of tuples though at construction time" (section 4). Until core tuples arrive with the rest of the syntax in 0.2.0, the pairs are `entry` records (Dean's choice on a card, 2026-11-30).
4. **The syntax waits for 0.2.0**: "we should make the syntax changes in 0.2.0 instead". The containers ship in 0.1.1 under the plain names of section 4, and the builder (step 3) and the literal (step 8) come in 0.2.0. Then the words name the same types, so nothing written in 0.1.1 changes meaning.
5. **Sparse tables wait for an allocator that frees** (Dean's choice on a card, 2026-12-01, then "Let's bring in freeing allocators for 0.1.1"). A sparse group grows by one slot at a time, and over an allocator that never frees, such as a bump, every growth would leave its old block behind, which defeats the point of a sparse table. Step 5 builds on the freeing allocator that 0.1.1 gains.

## Amendment (2026-12-01): the dense tables as built (step 4)

The flat dense tables are `Pia.Mem.HashMap` (`lib/Pia/Mem/HashMap.pia`), a module of their own beside `Pia.Mem.Map`, so that the B-tree and the hash tables are built and proved in parallel. They are `flat_hash_map k v ka va ga r` and `flat_hash_set k ka ga r`; the third allocator gives the tag bytes.

- **Linear probing with no wrap.** A key's bucket is its hash modulo the bucket count, and the table has a quarter more slots than buckets, plus 16, past the last bucket. A search never wraps to slot 0, so every interval in the invariant is an ordinary range and no proof reasons about a modulus. A search that runs off the end makes the table grow, as a load over three quarters does.
- **The invariant** (`spot`, `table`): every full slot is at or after its bucket, with no empty slot between, and its tag byte is the top seven bits of its key's hash with the high bit set (0 is an empty slot). From it, `probe` proves "absent": a search that meets an empty slot, or the end, having met only other keys, has missed nothing, because a key `same` as the one sought hashes alike (`Hash`'s law) and so sits in the same run.
- **Erase is backward-shift deletion** (`vacate`): every key after the hole whose bucket is at or before the hole moves back into it, until an empty slot, so no tombstone is left. Its proof keeps the hole as a full slot until the end, so the run invariant needs no exception during the shift.
- **The model** is `stored ks tags x` (a full slot holds a key `same` as x) and `paired`, the same with its value; keys are unique (`unique`), and `len` is the count of full slots (`full`), so `size` is exact. Growth places every entry afresh in a table of twice the buckets (`place_all`) and proves both models unchanged.
- The kernels take slices and are proved once for every `Hash` key type; the records over them are proved at each instance, as in step 1.

- **Two compiler rules it needed.** A generic lemma's instance is discharged by the lemma's proof, so a kernel that calls lemmas stays one proof at every instance. A record's borrowed buffers are apart: a record literal, or an assignment to a buffer field, that would give two fields one buffer is an error, so a kernel may take a table's keys, values and tags together under #677's overlap check. And a concept checked at a record also finds the functions of the record's module, so an importer's `flat_hash_map` meets `Map` and `Set`.
- **References and motion follow** (Dean's choice on a card, 2026-12-01: "Next PR, after the tables"). Today `get` returns a copy. Next, `find` returns a view borrowed from the map, so an insert, erase or rebuild is rejected while one is live, and each operation states which slots it moves.

The node `hash_map` and `hash_set`, with entries in a pool and the table holding their ids, follow in a second change (built: see the amendment of 2026-12-07).

## Amendment (2026-12-03): the flat sparse tables as built (step 6, #664)

The flat sparse tables are `Pia.Mem.SparseHash` (`lib/Pia/Mem/SparseHash.pia`), over the freeing allocator of [ADR 0100](0100-freeing-allocators.md). They are `flat_sparse_hash_map k v ba ia r` and `flat_sparse_hash_set k ba ia r`: `ba` gives the groups' bitmaps and `ia` their block ids. The node `sparse_hash_map` and `sparse_hash_set` follow with the node dense tables (Dean's choice on a card, 2026-12-03: "Flat first, node next PR").

- **Groups over a slab.** Slots come 64 to a group, each a `u64` bitmap of its full slots and the id of a `Pia.Mem.Slab` block holding just those entries, packed by rank (the popcount of the bits below). Keys and values live in buffers as long as the slab's bytes, at the slab's offsets. The slab is a parameter of every call that may take or give a block, not a field, so several maps can share one, and the record keeps an empty slice of it to rebuild a lease to give back.
- **Probing as in the dense table**: linear, with no wrap, over the logical slots, so the dense table's run invariant and its proof of "absent" carry over with `on` (bit set) for "full" and `kat`, `vat` (the key and value at a slot's rank in its block) for the slot's contents.
- **A group grows in place or moves.** An insert into a group whose block has room shifts the later entries up one; otherwise it takes a block of the next size class, copies the entries across with the new one at its rank, and gives the old block back. Erase shifts the run after the hole back with the hole kept full, then cuts one slot from the last group touched, so it never allocates; a group that empties gives its block back. Growth fills a new table of twice the buckets with new blocks while the old ones stay lent, then gives the old ones back; a failure gives the new ones back and leaves the old table as it was.
- **Blocks proved live and apart.** `laid` says each nonempty group's block fits its count and no two blocks share a slot, and `owned` that each is live in the slab's heap (the theory `Pia.Mem.Blocks`), so a take never hands out a block a group holds. Popcounts are split by halves (`p8` to `p64`, opaque), which took a rank lemma from 45 seconds to under one.
- **The set is the map with one unused byte per slot**, because piac cannot yet build buffers of `unit` (#828). When it can, the set becomes the map with `unit` values (Dean's choice on a card, 2026-12-03).
- **Indexing** (ADR 0103, #825) works as in the dense table: `index`, `value`, `read` and `set`, with a ref's `at` the logical slot. `at_key` names the full slot holding x, and `only_slot` shows that slot is unique, so a fact about the slot carries over to the map at the caller.

## Amendment (2026-12-05): the sparse tables own their slab (#664)

Containers take their allocators once, at construction, and never per call (Dean, 2026-12-03, [ADR 0100](0100-freeing-allocators.md), amended), so the slab of the previous amendment stops being a parameter of every call. The map is now `flat_sparse_hash_map k v ka va wa ua ca r` and the set `flat_sparse_hash_set k ka va wa ua ca r`, after BtreeMap's precedent:

- **Five `Freeing` allocators, one per element type**, moved in by `with_capacity`: keys (`ka`), values (`va`), `u64` words for the groups' bitmaps and the slab's span masks (`wa`), `u32` words for block ids and the slab's books (`ua`), and bytes for the slab's memory and classes (`ca`). By default each is a `Pia.Mem.Heap` `typed`.
- **The map owns a table of leases**: keys, values, bitmaps, ids and the slab's empty slice, and a linear box holding the slab built over leases of its own, with a tag (block id and owner) for each lease so it can be given back. `owns m` says every lease is live in its allocator; `lent m` that the slab lends every nonempty group's block.
- **Growth rebuilds into fresh leases.** More buckets, or a full slab (an insert whose group cannot get a block), builds a new table, and a slab of twice the spans for the latter, moves every entry across, and gives every lease of the old table back; a failure gives the new table back and leaves the old one as it was. `free` gives every lease back and ends the allocators.
- **A compiler change made it expressible**: a call may pass a lease's slice together with the slab of the record that owns it, since a linear record's slices and a nested record's slab are apart (IRGen's alias check, `tests/irgen/owned_records_apart.pia`).
- Old calls with a slab argument are rewritten by the migration rule `sparse-takes-no-slab`.

## Amendment (2026-12-06): the dense tables free (ADR 0100, step 7)

The dense tables move from `Pia.Mem.Alloc.Allocator`, which never frees, to `Pia.Mem.Pool.Freeing`, after BtreeMap's precedent (#835). `flat_hash_map k v ka va ga r` and `flat_hash_set k ka ga r` keep their parameters:

- **Allocators taken once, by move**, in `with_capacity`, `from_entries`, `from_keys` and `copy`, and never passed per call. By default each is a `Pia.Mem.Heap` `typed`. A failed construction gives back what it took and closes them.
- **The keys, values and tags are leases** (`Pia.Mem.Pool.lease`), read through `.slot`, so the model and its kernels are unchanged: `stored m.keys.slot m.tags.slot x`.
- **Growth gives the old table back.** `rebuild` takes three new leases and refills them; on success it gives the old ones back, and when the refill runs off the new table's end, the new ones. A failed take gives back the leases already taken. `free` gives every lease back and closes the allocators.
- **The invariant says the leases are held.** `valid` adds `held`: the allocators are `ready`, and each lease is live in its allocator and owned by it, so `free`'s gives meet `give`'s precondition. `held` is opaque and over the allocators and the leases' numbers and owners alone, which only making, growing and freeing change, so the table's goals carry it as one fact and never reason about the allocators' theory.
- What the keys and values themselves hold is not given back yet: element release is a later step.

## Amendment (2026-12-07): the node dense tables as built (step 4, #663)

The node tables are `Pia.Mem.NodeHash` (`lib/Pia/Mem/NodeHash.pia`), laid out as Dean chose on a card (2026-12-03): the table holds the key and the entry's id. They are `hash_map k v ka va ia ga r` and `hash_set k ka ia ga r`.

- **The table is the flat table at `u32` values.** Keys, ids and tags are probed by `Pia.Mem.HashMap`'s kernels (`probe`, `fill`, `vacate`, `refill`) with the ids as the values, so "absent", backward-shift erase and growth come proved. Each entry is a key and a value at its id in two buffers, `ekeys` and `vals`, from the key and value allocators.
- **Entries never move.** An erased entry's id goes on a stack of free ids, `frees.[0 .. top]`, and the next insert takes it before `hi`, the first id never used; `top + len = hi`. A rehash moves keys and ids, not entries, and when every id is used the entry buffers grow by copying under the same ids (to `2n + 1`, at most `2^32 - 1`).
- **A layered theory keeps the records' goals small.** `linked` says every pair the table holds (`Pia.Mem.HashMap.live`) names an entry below `hi` with the pair's key, and `spare` that the free ids are below `hi`, different, and named by no pair. The kernels are proved against them once for every `Hash` key type; `valid` holds them only through the opaque `shaped`, opened and closed by lemmas, so every record function is proved once, generically (1,408 goals in about a minute). Without it, a record function's goals exhausted 12 GB.
- **The model** is `stored` and `valued` (x's key is paired with an entry whose value is y). `insert` returns the key's `spot` and whether it added the key, and `entry` and `put_at` upsert in one search, as in the flat tables.
- **Four allocators, taken once**: keys (`ka`, for the table's keys and the entries' keys), values (`va`), `u32` ids (`ia`, for the table's ids and the free stack) and tag bytes (`ga`). As for the flat tables, an element passed in must hold nothing for now.
- `find`, indexing, `update`, `retain`, `extend`, the set operators, `from_entries`, `from_keys` and `copy` follow, then the node sparse tables.

## Amendment (2026-12-08): node tables give an entry's segment back (#1075)

Dean decided (2026-12-07) that flat containers keep their capacity after an erase, as C++'s do, and shrink only through an explicit `compact`, while node containers hand a node back to the allocator as soon as an erase leaves it unused; what happens to that memory next is the allocator's job. The flat tables have `compact` (`HashMap`, `SparseHash`, `Map`). The node tables (`NodeHash`, `NodeSparse`) kept every entry slot they ever grew: an erase freed an id, never memory, so a node hash map that erased all its keys stayed charged for 116 MiB. The design was published as a visual note first ([node tables give nodes back](https://claude.ai/artifact/VWaobsbz2KsNwSwMkzfmRw)), and Dean chose the segment size on a card (2026-12-08): 64 entries now, the size a parameter of the container, and a benchmark across sizes to settle the default.

- **Entries live on segments.** Entry `i` sits at offset `i & (2^b - 1)` of segment `i >> b` of a `Pia.Mem.Segments` directory, one for keys and one for values. Each segment has a live count and a `u64` mask of its free slots. `b` defaults to 6 (64 entries).
- **An erase that empties a segment gives it back.** It sets the id's bit and drops the count, and at zero gives the segment's key and value leases back and leaves a hole in the directory, a zero-length lease. Ids keep their numbers; an insert takes the lowest free bit of a segment on the `open` stack, refills the newest hole, or grows the directory, in that order. Entries never move, so the `spot` an insert returns stays as stable as its id.
- **The segment size is taken once, at construction**, like the allocators (`with_capacity`'s `bits`, 0 to 6). At 0 every entry is its own segment, as `std::unordered_map`'s nodes are, at two allocator calls per insert and per erase; at 6, one per 64. It is never a per-call argument. The default follows a benchmark across sizes (insert, erase, lookup, and bytes charged after erasing), run with build times as ADR 0032 asks.
- **The probing table stays flat.** The table of keys, ids and tags keeps its capacity after an erase, and `compact m ?` shrinks it, as for the dense tables.
- **Segments gains holes, opt in.** `vacate g s` gives segment `s` back and leaves a hole; `refill g s` takes a segment into one. A fact `solid g` (no holes) is kept by `make`, `grow`, `put` and `shrink`, so the red-black tree's modules, which build on `Segments`, are unchanged; only `vacate` drops it, and `at g i` asks that `i`'s segment is live.
- **Segments on any freeing allocator.** `Segments` is built on `Heap.typed`, and the node tables are generic over `Freeing`, so `Freeing` gains `take_leases` and `give_leases`, the lease-directory calls `Heap` already has, with `Heap` and `Pool` instances.
- **The theory stays layered.** `spare` is restated over the masks (an id is free exactly when its bit is set or its segment is a hole), and `linked` adds that every id a pair names is in a live segment; record functions still see only the opaque `shaped`. `erase`'s contract gains that the allocators' live blocks are the old ones less any segment that emptied, so a program can prove it holds no more than its live entries need.
- Not taken: trimming only the top segment (an emptied segment in the middle stays held), and moving entries to fill holes (ids and spots would stop being stable).
- Steps, each its own PR with a run test that erases a million keys and measures what the process is charged: `Segments` holes and the `Freeing` lease calls; `NodeHash`; `NodeSparse`; the size benchmark. The B+ tree's node pools move onto the same segments after the B+ tree surface work (#1087).

## Amendment (2026-12-10): the dense table's layout follows its traits (ADR 0125)

[ADR 0125](0125-hash-map-layout-from-key-value-and-target-traits.md) replaces the single dense layout with three, chosen from the key's and value's sizes and whether the key holds bytes, and from the target's cache line: entries inline up to a line, behind an index above it, and a hash column for costly keys. Public contracts move from the columns (`keys.slot`, `vals.slot`) to the model of section 2, and a map takes one byte heap rather than one allocator per column. Tracked by [#1176](https://github.com/pia-language/pia-lang/issues/1176).

## Amendment (2026-12-10): dense and node tables wrap their probes (#711)

Dean chose (card, 2026-12-10) to make one growth always enough, so an insert's cost bound (ADR 0062) is its real worst case and not 48 growths. Without wrap, a search that ran off the end of a table at under three quarters' load made the table grow again, and `room` tried up to 48 times.

- **Probes wrap.** A table of b buckets has b slots, and a search that reaches the last slot goes on at slot 0. The run from slot b up to slot j is `on b j i` (b, ..., the last slot, 0, ..., j - 1), and `spot`, `chain`, `miss`, the backward shift of `vacate` and `place_all` state the invariant over it instead of an ordinary range. The quarter plus 16 slots past the last bucket (`span`) are gone.
- **Load is part of `valid`.** A map or set holds at most three quarters of its buckets (`len * 4 <= buckets * 3`), so every table has an empty slot and every search ends at one. A search counts the full slots it steps over (`run`, opaque, with `run_start` and `run_step`), which bounds it by the table's entries and proves it never comes back round.
- **Growth never fails to place.** `place_all`, `refill`, `rebuild` and the node tables' `retable` always succeed once their allocations do, so `rebuild` returns `result unit oom`, and `room` grows once, to twice the buckets: the new table is at most three eighths full. `compact` makes one rebuild, to `len + len / 3 + 8` buckets.
- Each search step pays one select for the wrap.
- **The sparse tables wrap too.** `Pia.Mem.SparseHash` and `Pia.Mem.NodeSparse` probe logical slots `0 .. 64 * groups` and wrap at the last one. Their run is `around b j i`, the count of full slots is `filled` (the groups' bits one by one, equal to `tally` by `filled_tally`), and `valid` (`tvalid` for the node tables) gains the same load bound, so `probe` and `vacate` ask for an empty slot (`filled bs n < n`, from `spare`). `refill_into` and `rebuild` fail only when the slab or an allocator does; `room` grows once, to twice the buckets, and still moves to a slab twice the size when the slab is what is full. `compact` rebuilds once into `len + len / 3 + 8` buckets, retrying only with more slab spans.
