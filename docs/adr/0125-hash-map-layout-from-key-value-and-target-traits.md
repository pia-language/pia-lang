# 125. A hash map lays out its table from its key's and value's traits and the target's cache line: entries inline up to a line, behind an index above it, a hash column for costly keys, one byte heap, every layout proved against one model

Date: 2026-12-10

Status: Accepted (2026-12-10, Dean, with his answers below). Planned for the next minor release, tracked by [#1176](https://github.com/pia-language/pia-lang/issues/1176). The design was reviewed as a visual document first: [Hash map layout from traits](https://claude.ai/artifact/QwrWv6j8pPEEo91Wamn3JV). Amends [ADR 0092](0092-maps-and-sets.md).

## Context

Dean (2026-12-10): "For the next release, we need to make the hash map be parametric on the size and other properties of the elements and the keys. Some keys we can afford to keep copies of, some we need to have offline storage for (strings, structures, etc). Then we can decide how the storage is laid out and depend on the target properties like cache and page sizes."

`flat_hash_map k v ka va ga r` ([ADR 0092](0092-maps-and-sets.md), section 1, as amended) has one layout for every `k` and `v`: three columns, tags, keys and values, each its own lease from its own allocator. #1173 asked whether keys and values in one array would close the rest of the lookup gap to absl and ankerl after #1171. Neither question could be answered without measuring the layouts against each other across key and value sizes, key kinds and table sizes, so that came first.

### What a model of the layouts measured

A C++ model of `Pia.Mem.HashMap`'s probe (linear probing with no wrap, a multiply-shift bucket on the hash's low 32 bits, a 7-bit tag per slot, growth at three quarters' load, backward-shift erase), built with clang 18 at `-O2 -march=x86-64-v3`. It swept keys of 4 to 64 bytes, values of 0 (a set), 8, 32 and 128 bytes, string keys of 4 to 24 and 24 to 64 bytes (as a pointer and length, and as ADR 0114's 32-byte `string` with 30 bytes inline), at 4K, 64K, 1M and 8M entries, on one core of a 4-core Xeon VM (2 MiB L2, 260 MiB L3), medians of 5 runs (3 at 8M). The VM's noise is up to 30%, so a difference under 10% counts as a tie and only what held at more than one size is claimed. Source and data: `/mnt/project-files/design/hash-layout/model/` in the project's shared files.

| | inline (today) | index over dense entries | hash column |
| --- | --- | --- | --- |
| A lookup that waits on the one before it | best | 1.3 to 2 times as long | unchanged |
| Independent lookups and misses | best or tied | 0.7 to 1.0 of inline | unchanged |
| Erase | best | 1.3 to 2 times as long: the last entry moves into the hole, a second probe | 1.0 to 1.2 times faster |
| Walk | reads every slot | 2 to 30 times faster | unchanged |
| Memory | `1 + k + v` bytes a slot | 1.5 to 2.3 times less from about 24 bytes an entry | 4 bytes a slot more |
| Insert | best for small entries | 1.2 to 2 times faster for big entries | 1.2 to 1.5 times faster for string keys |

The index's lookup penalty does not shrink with the entry (about 1.5 times at 1M entries from 16 to 136 bytes), while the memory it saves grows with it. Three other layouts were measured and dropped:

- **Keys and values interleaved in one array** (#1173's idea) stayed within noise of inline on every lookup. The remaining gap to absl is not this layout question; why absl is faster (its probe, its 7/8 load, overlap across independent lookups) is the layout suite's first measurement (step 1).
- **The key in the table beside an id**, as the node tables do, looked up no faster than a plain index and took more memory.
- **A `{hash, id}` slot**, as ankerl uses, scanned eight bytes a slot rather than one and lost every miss (0.5 to 0.8 of inline at 8M).

## Decision

### 1. Three layouts, chosen by a rule from the types and the target

- **Inline**: tags, keys and values in columns, as today. The value is read beside the key compare, so a hit waits on two lines.
- **Inline with a hash column**: the same, plus a `u32` column of each full slot's hash, read only by growth and erase, so neither ever rehashes a key. A lookup still scans only tags.
- **Index**: tags and a `u32` id per slot (and a hash column when the key is costly), with the entries, key and value, in dense columns indexed by id. A hit waits on three lines; growth moves five bytes a slot (nine with the hash), and a walk reads only live entries.

The rule is a type-level metaprogram in `Pia.Mem.HashLayout`, evaluated where an instance is formed, as `Pia.Simd` sizes vectors by `target_value "vector_bits"`:

```text
let layout = type | Inline | Index

let meta costly (k : type) : bool =
  plain k = false || size_of k * 4 > target_value "cache_line"

let meta entries (k : type) (v : type) : layout =
  if size_of k + size_of v <= inline_max then Inline else Index
```

- **Entries inline up to a cache line, behind an index above it** (Dean, card 2026-12-10, "Inline up to a cache line"). Small entries pay the index's lookup penalty to save little memory; large ones pay the same penalty to save more than half.
- **A hash column when the key is costly**: it holds bytes out of line (`plain k` is false: its `Release` instance can hold a lease, as `string`'s does) or spans more than a quarter line.
- **The thresholds are measured, not chosen.** `inline_max` (a line) and the quarter line are where the x86 model puts the crossovers. They are the parameters of a per-target cost model, fitted from the layout suite (step 1) on both targets and published per target with the data they came from, as ADR 0114 does for `string`'s sizes, and refitted when a target or a pattern is added. arm64 macOS, with 128-byte lines, has not been measured yet.
- **Explicit beats automatic.** A word in brackets picks a layout outright (`map [inline] k v`, `[index]`, `[hashed]` for the column), for a workload the types cannot show: a table that is only looked up wants inline whatever its entry size; one that is mostly walked wants an index. The rule is the default; an override is opt-in and visible in the type.

### 2. Every layout meets one model, so no user's proof sees the choice

- **One table theory.** The model's facts, `stored`, `paired`, `unique` and `full`, are stated once over abstract slots, `key_at i` and `value_at i`, with the lemmas each change needs. Each layout defines those through its columns and proves its kernels against the theory once, generic over `Hash k` ([ADR 0043](0043-generic-definitions-proved-once.md)). Its records see the theory through one opaque fact, as the node tables' `shaped` does, so they are proved once too, not at each instance. Choosing a layout picks an already-proved record and adds no goal to the program that uses the map. This is the layering rule for proofs that would otherwise balloon: prove the lower layer against a theory once, and reason above it only through the theory.
- **The index layout's new obligation** is that the ids in full slots are exactly `0 .. len`, each once. The node tables already prove that shape (`linked`, `spare`), so its lemmas are reused. A hash column adds `hash.[i] = hash (key_at i)` for every full slot.
- **Contracts move to the model.** Today's public contracts name the columns (`stored m.keys.slot m.tags.slot x`). They move to the map's model (ADR 0092, section 2), so a program proves the same whichever table it gets, and a layout change is a relink, never a re-verification ([ADR 0030](0030-published-object-layouts.md)). A caller whose contracts named the columns is rewritten by a migration rule.
- **Costs are contracts.** Each layout publishes its bytes per entry and its probe bounds as [ADR 0062](0062-cost-bounds-in-contracts.md) cost bounds, so a program that needs a memory bound can require it and have the choice checked.

### 3. One byte heap per map

A map takes one `Freeing a u8 r` heap, by move, once, at construction, and carves every column from it with `cast` (Dean, card 2026-12-10, "One byte heap per map"). Its type names the key, the value and the heap, never the layout:

```text
let m : mutable Pia.Mem.HashMap.hash_map string u64 (Pia.Mem.Heap.heap r) =
  Pia.Mem.HashMap.with_capacity heap 1024 ?
```

One allocator per column would give each layout a different list of allocator parameters and so put the layout in every map's type, the workaround that CLAUDE.md's design-gap rule forbids. This needs [ADR 0100](0100-freeing-allocators.md)'s `cast` to cover buffers of records (section 8). ADR 0114's string keys already copy into the map's byte heap, so a map of strings has one heap either way. The node and sparse tables take the same signature.

### 4. A walk promises no order

An index layout walks its entries in insertion order only until an erase moves the last entry into the hole, and the walk promises no order (Dean, card 2026-12-10, "Promise no order"), as the inline table promises none today. Erase stays one move. An ordered walk is the B+ tree's job.

### Dean's answers (2026-12-10)

| Question | Answer |
| --- | --- |
| What should the default trade when the traits alone don't decide? | Inline up to a cache line, an index above it, thresholds fitted per target |
| Should a map take one byte heap for all its tables? | Yes, one byte heap per map |
| Should walking an index-layout map promise insertion order? | No order |

## The checklist (docs/adr/README.md)

- **Strongest guarantee by default.** Every layout meets the same proved model, with its kernels and records proved once, so the default loses no guarantee; the rule only changes speed and memory, and each layout states its costs as contracts. An override word is explicit and changes no guarantee either.
- **No version numbers in plans.** Planned for the next minor release.
- **Deferred steps, and what ships without them.** Nothing here ships before the steps below are done; until then the dense map stays as it is today, inline for every type, which is all its name promises. The per-target thresholds for targets other than x86_64 Linux and arm64 macOS come with those targets.
- **No workarounds in public APIs.** One byte heap, taken once at construction, never per call; the layout never appears in a signature; the missing concept (`cast` for records) is built, not stood in for.
- **Benchmarks do like-for-like work.** The layout suite starts every table empty, does not presize, frees what it allocates, runs the same key and query streams through Pia, absl, `boost::unordered_flat_map` and ankerl, and reports build times beside run times.

## Implementation order

Each step is a PR with tests, docs and skills, tracked on #1176.

1. **The layout suite.** `bench/micro/hash_map` gains the key and value matrix, string keys, dependent and independent lookups, walks and bytes per entry, at 2^10 to 2^24 entries, on both CI targets, beside absl, `boost::unordered_flat_map` and ankerl. It fits the thresholds and answers #1173's question of why absl is faster.
2. **Contracts over the model**, the table theory, and the migration rule for callers that named the columns.
3. **`cast` for buffers of records**, then maps that take one byte heap.
4. **The hash column and the index layout**, proved once against the theory.
5. **`plain k`** as a type-level query, `Pia.Mem.HashLayout.entries`, the override words and the fitted thresholds.
6. **Docs and skills**: `docs/library.md`, the tour's containers section, `pia-language`'s map section.

## Consequences

- A map of large records takes about half the memory it does today and walks several times faster, and a map of strings inserts faster, with no change to the program that uses it and no new goal in its proofs.
- A map of large entries pays about 1.5 times on a lookup that waits for the one before it. A program that cares writes `[inline]`.
- The same source has different layouts on targets with different cache lines. Each is published (ADR 0030), and the proofs are the same.
- The map's type loses its per-column allocators, which is a breaking change with a migration rule.
