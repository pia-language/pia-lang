# 114. Owned strings, and maps that give back what they hold: erase releases a key and its value, and freeing a map releases every one

Date: 2026-12-05

Status: Accepted (Dean, 2026-12-06, on his decision dashboard). Erase and drop are promised in the 0.1.1 maps.

Note ([ADR 0118](0118-versioning-and-a-roadmap-without-version-numbers.md), 2026-12-06): the release this ADR calls 0.1.1 is 0.2.0, and a step outside 0.2.0's [cut](../roadmap.md#020-the-cut) goes to the next minor release. Where it names a later release, read the [roadmap](../roadmap.md)'s milestones.

Builds on [ADR 0100](0100-freeing-allocators.md) (the `Freeing` concept, `Pia.Mem.Heap` and linear leases: its section 7 and 2026-12-04 amendment, on PR #835), [ADR 0092](0092-maps-and-sets.md) and [ADR 0103](0103-loans-end-at-writes-unless-kept.md) (the maps and their access), [ADR 0040](0040-cpp23-standard-library-in-pia.md) (`str` and `string`) and [ADR 0072](0072-drops-run-in-constant-stack.md) (drops). Serves the count-words showcase ([ADR 0105](0105-ranges-walks-and-set-operators.md)).

## Context

Dean chose, on decision cards on 2026-12-03 and 2026-12-04:

- count-words, the first showcase, keys its map by **an owned string, `Pia.Text.string`**: "UTF-8 bytes from an allocator, hashed and compared by content, freed by the map", and each word is copied in, as the C and Rust versions of [benhoyt/countwords](https://github.com/benhoyt/countwords) do.
- **maps give back their keys and values on erase and drop**, built before count-words.

Today none of that holds:

- **No container gives back what its elements hold.** The hash maps copy keys and values in and out by value (`ks.[p]`), which is sound only for types that own nothing. A key that holds a lease would be duplicated on every read and never given back on erase. Nothing stops it today except that no such key type exists.
- **`string` does not exist.** ADR 0040 decided that `str` is `[u8]` refined to UTF-8 and that `string` is a `vec u8` with the same invariant in `Pia.Text`. Neither `Pia.Text` nor `string` is built.
- **The maps take three allocators that never free.** ADR 0100, step 7, moves every container onto `Freeing` allocators taken by move at construction, one heap per element type (its section 9). For the B+ tree that was PR #835; for the hash maps it is not started. This ADR does it for the dense hash map and set, since giving back an element's memory needs an allocator that frees.
- **A `vec` owns its heap.** Since the 2026-12-04 amendment a container takes its allocator by move and closes it when freed. A vec per key, each with its own heap, would cost a heap per word, so a map's keys cannot each be a vec.

## Decision

### 1. `Pia.Text.string`: small strings inline, larger ones in cache-sized buffers

Dean (2026-12-05): "What I do want is a string with the small-buffer optimisation and a minimum buffer length that's cache friendly. Cache-line and multi-layer cache awareness is going to be important for sizing the buffers, and for concatenation to be smart about whether it uses a tree node or just appends to a sized buffer that's not filled yet."

```ocaml
let string = let (r : region) => type
  | Inline of { bytes : [u8; inline_max]; len : u8{0..inline_max} }
  | Held of { bytes : Pia.Mem.Pool.lease u8 r; len : usize }   (* capacity = len bytes.slot *)
  @linear
```

- **The value is 32 bytes**, so two strings share a 64-byte line and four a 128-byte one (`Target.cache_line`, [ADR 0049](0049-targets-are-theories.md)). That leaves `inline_max = 30` bytes inline after the tag and the length. Most words, identifiers and header names fit, so they need no allocation at all. The variant's tag lives in the value's layout ([ADR 0030](0030-published-object-layouts.md)), and the published layout is the same on both targets.
- **A held buffer is never smaller than a cache line, and always a whole number of lines.** It is aligned to a line, so a string's bytes never straddle a line they do not fill. Above that, capacities follow the heap's size classes, which `Pia.Mem.Heap` lays out by the target's cache levels: line multiples up to a fraction of L1, then L2-sized steps, then whole pages. `Pia.Target` gains the cache facts this needs, `l1d_bytes` and `l2_bytes` beside `cache_line`, as an amendment to ADR 0049 with each target's values. Sizing is a function of these facts, `capacity_for n`, proved monotone and at least `n`. It is not a table tuned to a benchmark.
- **The numbers are measured, not chosen** (Dean, 2026-12-05: "This has to be a data-driven decision. We can measure first and use that for a cost model just for this type, and we can have different benchmarks following different patterns."). The value's size, the inline limit, the steps of `capacity_for` and the point at which a concatenation makes a tree node rather than appending are the parameters of a cost model for this type. They are fitted from a suite of benchmarks, each a different pattern of use, run on both targets, and the 32 bytes and 30 inline bytes above are only the starting point to measure from. The patterns:
  - **map keys**: count-words' words, and short identifiers and header names;
  - **appends**: building a line from many small pieces, and from a few large ones;
  - **network assembly**: text arriving in fixed-size reads, joined, then parsed;
  - **substring search**, over contiguous strings and over text in pieces, including a match that crosses a boundary between pieces;
  - **hashing and comparing**, the map's own work.
  - **random substring access**: taking the text at random byte offsets and lengths, which a tree answers by descending to a piece;
  - **iteration forwards and backwards**, by bytes and by code points, over contiguous strings and over pieces, including code points split across pieces.
  The suite is part of ADR 0099's codegen benchmarks, so a change to the model is measured on every PR. Its counters gate, and its clocks trend, as for every other benchmark. The model and its fitted values are published per target, with the data they came from, and refitted when a pattern or a target is added.
- **What it holds.** The first `len` bytes are valid UTF-8 (`Pia.Core.Utf8.valid`), the invariant `ok s`. `view s` lends them as a `str`, `borrowed(s)`, with no copy, in either form.
- **Making one.** `copy a w ?` copies the `str` `w` inline when it fits, and otherwise into a buffer of `capacity_for (len w)` bytes from `a`, any `Freeing a u8 r`. It fails only with `OutOfMemory`, and never when `w` fits inline.
- **Appending fills spare room, and never moves bytes.** `append a s w` writes `w` into the room left in `s`'s buffer (inline or held) when it fits, and keeps it valid UTF-8. When `w` does not fit, the string is not reallocated and copied. Joining it to `w` makes a node of a concatenation tree instead, the type that Dean asked for to carry text that need not be contiguous, such as text read from network buffers. That type, its balance, the point at which a node is better than an append (from the cost model above), `flatten`, which copies a tree once into one `string`, and substring search over it, are their own ADR. Search is the hard case Dean named: a match inside one piece can lend a `str` slice of it, but a match across two pieces has no contiguous bytes to lend, so search returns a span of the tree, which can be walked or flattened, rather than a slice. This one fixes only that `string` never grows by copying.
- **Giving it back.** `free a s` gives a held buffer back to `a`, and requires that `a` is the allocator it came from (`s.bytes.owner = owner a`), as `give` does. An inline string gives back nothing, and `free` compiles to nothing for it. A string is `@linear` either way, so one that is neither freed nor moved into something that will free it is a compile error, not a leak. That is the strongest guarantee, and it costs nothing at run time.
- **Comparing and hashing** go by content: `Eq` and `Hash` instances over `view s`, with the same hash as the `str` (section 3), so the two forms of the same text are equal.
- **Why a lease and not a vec.** A string does not hold an allocator, so it is a part of whatever holds the allocator: a map's key strings all come from the map's byte allocator, as its tag table does. That is how ADR 0100's `lease` already works, and why `string` is linear like it.

### 2. `Release a t`: what a container calls to give back what an element holds

```ocaml
let meta Release (a : type) (t : type) (r : region) : concept = sig
  let spec held : (x : t) -> Pia.Mem.Blocks.Blocks.heap      (* the blocks x holds *)
  let release : (m : inout mutable a) -> (x : moved t) -> unit
    requires ready m && (* every block x holds is m's and live *) ...
    ensures blocks m = Pia.Mem.Blocks.Blocks.minus (old (blocks m)) (held x)
end
```

It sits beside `Freeing` in `Pia.Mem.Pool`:

- **Types that hold nothing** (integers, floats, `bool`, records and variants of them, spots) get an instance from the compiler: `held x` is empty and `release` does nothing, so codegen erases it. Generic code over a `u64` key pays nothing.
- **`string`** releases its bytes (`free`).
- **A record or variant** releases its fields in declaration order, ADR 0072's order, and its instance is generated, as `@derive(release)` writes it.
- **A type that holds its own allocator**, a `vec` or a `box` on its own heap, releases by its own `free`, which closes that heap. The map's allocator gains nothing back, and the law says so: `held x` is empty in `m`'s heap.

A container requires `Release a k r` and `Release a v r` of its keys and values. Without an instance, an element type that owns memory cannot be put in a container at all, so no container can leak it.

### 3. Lookups by a borrowed key: `Keyed k b`

A map whose keys are linear cannot take a key by value to look one up: the caller would have to build a string, and give it back, for every `find`. As C++'s transparent hashing and Rust's `Borrow` do, a key type names a borrowed form it is looked up by:

```ocaml
let meta Keyed (k : type) (b : type) : concept = sig
  let view : (x : borrowed k) -> borrowed(x) b
  (* laws: same x y = same (view x) (view y), and hash x = hash (view x) *)
end
```

- Every type is `Keyed t t` with `view x = x`, so code over `u64` keys reads as it does today.
- `string` is `Keyed string str`.
- `find`, `has`, `.[ ]`, `erase`, `take`, `consume`, `entry` and `update` take `(x : borrowed b)`. `insert m w v` with `w : borrowed b` copies `w` into a key from the map's allocator **only on a miss**, through a third concept, `Make a k b` (`make : (m : inout mutable a) -> (w : borrowed b) -> result k oom`, law `view (make w) = w`). One probe, as `entry` is (ADR 0103, section 4). `insert m x v` with an owned `x : moved k` stays.

### 4. The maps hold their allocators and give back every element

The dense `flat_hash_map` and `flat_hash_set` move from the never-freeing `Allocator` concept to `Freeing`, as ADR 0100, step 7, says and as the B+ tree did in #835: one heap per element type (ADR 0100, section 9), for the key table (`Freeing ka k r`), the value table (`Freeing va v r`) and the tag table (`Freeing ga u8 r`), each taken by move at construction and never passed again. The byte heap `ga` is also the allocator `Release` gives element bytes back to, so a map of `string` keys copies its words into the same heap as its tags. One byte heap cast to every table waits for `cast` to cover records (ADR 0100, section 8). Then:

| Operation | What it gives back |
| --- | --- |
| `erase m x` | the key and the value, through `release` |
| `take m x`, `consume m x` | the key; the value is the caller's |
| `insert m x v` when a key the same as `x` is there | the `x` and `v` passed in, since the map keeps its own (insert does not replace) |
| `e <- v`, `m.[x] <- v`, `update m x {val}` | the value it overwrites |
| `retain m f` | every key and value it erases |
| growing | nothing: elements move to the new tables and the old tables are given back |
| `free m`, and the map's `drop` at the end of its scope | every key and value, then the tables, then it closes the allocator |

The map's invariant gains one fact, proved on every operation: **the allocator's live blocks are exactly the tables' and the live elements' held blocks.** `free` then ends with no block live, so a map provably leaks nothing, whatever its keys and values hold. With `u64` keys and values every `release` is erased, so the code is what it is today plus the gives that the tables need.

`free` walks the tables once in a loop, so it runs in constant stack (ADR 0072, section 2), and releasing an element that is itself a container is one step of that walk.

### 5. The other maps

The same rules apply to every map and set. The sparse hash map follows in its thread, after its port to the heap (ADR 0100, step 7), and the B+ tree map in the ordered-maps thread, after #835 merges. The node tables (`pia-node-hash`) are built on these rules from the start. Each one's thread is told the concepts and the PR that lands them.

### 6. Count-words

The showcase reads its input in chunks, splits it into words, lowercases each word into a scratch buffer, and counts it with `insert m w 0` followed by a write through the returned spot. Each new word is copied in once, as in C and Rust. It also counts bigrams, proving that each conditional distribution sums to 1 and that the counts sum to the number of tokens. At the end the map is freed. It runs against benhoyt/countwords' C, C++, Rust, Go and Zig versions on the same input, with build times (ADR 0032): Pia starts empty, does not presize, and frees what it allocates.

## The checklist (docs/adr/README.md)

- **Strongest guarantee by default.** A string is linear, so not giving it back is a compile error. Every container requires `Release` of what it holds, and proves that its allocator holds exactly its tables and its elements, so `free` provably leaks nothing. Nothing about this is opt-in.
- **Deferred steps, and what ships without them:**
  - **Concatenation trees** (Dean, 2026-12-05: "Growable text/strings are a performance minefield. I'm more keen to think about the concept of concatenation trees of strings that can be flattened."). Without them, a `string` appends only into the room its buffer has left, and joining two strings that do not fit is `copy` into a new one. That is everything count-words and map keys need, and nothing named `string` claims more. The trees are their own ADR, next after this one.
  - **The cache facts on targets other than arm64 macOS and x86_64 Linux** come with those targets.
  - **The sparse hash map and the B+ tree** on these rules (section 5), in their own threads and PRs, for 0.1.1 as well.
- **No workarounds in public APIs.** A map takes its allocators once, at construction, one heap per element type as ADR 0100 says, and never per call. A string takes the allocator it comes from to be made and freed, as a lease does, because it is a part of the container that holds that allocator, not a container. Lookups take the key's borrowed form through a concept, not a stand-in parameter.
- **Benchmarks do like-for-like work.** Section 6: empty, not presized, every word copied in, everything freed, build times reported.

## Implementation order

Each step is a PR, with tests in `tests/std` and `tests/verify`, docs and skills updated as it lands. Steps 2 to 4 stack on #835 until it merges.

1. **`Release`, `Keyed` and `Make`** in `Pia.Mem.Pool`, with the compiler's instances for types that hold nothing, `@derive(release)` for records and variants, and the lint that names an element type with no `Release` instance.
2. **`Pia.Target`'s cache facts** (`l1d_bytes`, `l2_bytes`) and `capacity_for`, then **`Pia.Text.string`** with its inline and held forms: `copy`, `append`, `free`, `view`, `Eq`, `Hash`, `Keyed string str`, `Make`, and `tests/std/text_string.pia`.
3. **The dense hash map and set on `Freeing` allocators**, releasing as section 4 says, with the invariant proved and `free`'s "no block live" ensured, and a migration rule from `Allocator` to `Freeing` allocators.
4. **Borrowed lookups and insert by a borrowed key** (section 3).
5. **Count-words** with bigrams, its proofs, and the benchmark with build times.
6. The sparse hash map and the B+ tree, in their threads (section 5).

## Consequences

- A map of strings, or of anything that owns memory, provably gives all of it back, and the cost for maps of plain values is zero.
- Strings are linear, so string-handling code says where each one ends. That is the price of no leaks without a garbage collector, and it is the same price leases already have.
- Lookups by `str` against `string` keys need no allocation, as in C++ and Rust.
- Three concepts join `Freeing`. Their instances for plain types are generated, so code over `u64` keys does not change, apart from the map taking freeing allocators.

## Amendment, 2026-12-06: `Release t r` hands the lease back

As built, section 2's concept takes the element alone, not the allocator:

```ocaml
let meta Release (t : type) (r : region) : concept = sig
  let holding : (x : t) -> bool
  let holder : (x : t) -> int
  let held_at : (x : t) -> u32
  let release : (x : moved t) -> Pia.Core.Option.option (Pia.Mem.Pool.lease u8 r)
    ensures (match result with | None -> holding x = false | Some l -> holding x && l.owner = holder x && l.i = held_at x)
end
```

- **Why.** `release (m : inout mutable a) (x : moved t)` needs, for `u64`, an instance generic over every allocator `a`, and blanket instances were not built when this was decided ([#849](https://github.com/pia-language/pia-lang/issues/849) has built them since). Handing the lease back to the container, which gives it to its own allocator, needs no instance per allocator, so the instances for plain types are ordinary functions. The concept lives in its own module, `Pia.Mem.Release`, not in `Pia.Mem.Pool`, so that importers of the pool do not need `Pia.Core.Option`: every integer, float and `bool` releases nothing (`None`).
- **What it proves.** `holding`, `holder` and `held_at` are spec functions naming the block an element holds, so a container proves `give`'s precondition from its invariant: every element it holds that is `holding` has `holder x = owner m` and `held_at x` live in `blocks m`, each at a different block.
- **What it does not cover yet.** An element holds at most one lease, which is enough for `Pia.Text.string` and for every map key and value count-words needs. A record holding two strings has no instance, so it cannot be put in a container at all: that is a compile error, not a leak, and nothing ships weaker than its name. Several leases per element come with `@derive(release)` (section 2), which returns them one at a time.
- **As built: `capacity_for`.** `Pia.Target` has `l1d_bytes` and `l2_bytes`, with axioms that each step of the sizes is a whole number of the one before (ADR 0049, amended), and [`Pia.Mem.Capacity`](../../lib/Pia/Mem/Capacity.pia) has `capacity_for n`: n rounded up to a whole cache line up to a quarter of L1 data, to a whole page and then a line up to L2, and to a whole eighth of L2 and then a line past it. It is proved at least n, at least a line and a whole number of lines, and to grow with n (`capacity_grows`), for any line, page and caches that meet the axioms (`sized`, `sized_grows`), so on every target. The quarter and the eighth are where the cost model of section 1 starts, not where it ends.
- **As built in the dense map and set.** `valid` gains two opaque facts about the entries live in the table, named by identity (`live`) so they survive a rehash. `kept` says what each entry holds is a live block of `ga` other than the tag table's, and `apart_held` says different entries hold different blocks; a set has `keys_kept` and `keys_apart`. `erase`, an overwrite (`set`, `update`, `e <- v`), `retain`, a set's `update` and `free` give back what they drop, and `take` hands the key to its caller. This proves one side of section 4's fact, that every held block is live in `ga`; that `ga` holds no other block waits for ADR 0100's blocks to count what each owner has. What an element passed in holds is not yet proved to be `ga`'s, so `insert`, `put`, `update`, `e <- v` and their set forms require `holding x = false`, which every number meets, and `extend`, `copy`, `from_entries` and `from_keys` take entries that hold nothing (`plain`, `plain_entries`, `plain_keys`). A map that would be given memory it could not give back is rejected at proof time, so none is weaker than its name; `Pia.Text.string` lifts the restriction with the step that copies a key into `ga` (section 3). `Freeing`'s `give`, and the heap's, pool's and slab's, are `@keeps` on the allocator, so a map gives back while its other loans are live.
