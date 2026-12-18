# 133. Text that arrives in pieces goes into a rope of page-sized leaves on a spine

Date: 2026-12-15

Status: Accepted (2026-12-15, Dean). Part of count-words ([#1141](https://github.com/pia-language/pia-lang/issues/1141), `release: 0.2.0`). This ADR is the concatenation tree that [ADR 0114](0114-owned-strings-and-maps-that-give-back-what-they-hold.md), section 1, defers to its own record. The design was reviewed first as a visual document: [Concatenation trees of strings](https://claude.ai/artifact/Q87Q1Ub5UnHTB6HwxZSETq). Dean chose the spine over a balanced tree on a decision card (2026-12-15). Amended 2026-12-16: every leaf is the same power-of-two size (Dean, on a decision card); see [Amendment: same-size leaves](#amendment-same-size-leaves-2026-12-16).

## Context

`Pia.Text.string` never grows by copying (ADR 0114). `append s w` writes `w` into the room left in `s`'s buffer and returns `false` when it does not fit. Dean (2026-12-05): "Growable text/strings are a performance minefield. I'm more keen to think about the concept of concatenation trees of strings that can be flattened." Three uses need somewhere for text to go once a string is full:

- **Network reads.** A message arrives in reads of any size, and a header or token can straddle two reads.
- **Count-words.** The reader takes a file in chunks, and a word can straddle two chunks. Today the reader cuts each chunk at its last space to avoid that.
- **Building output.** Text is joined from many small pieces, then written once with `writev` or flattened into one `string`.

None of them edits in the middle, as an editor buffer would. Each appends, reads by offset, searches, walks or flattens.

The sizing study for #1141 (`rope.cc`, a C++ model of this design, on the first 4 MiB of `kjvbible.txt`) measured how the smallest leaf affects each operation:

| Smallest leaf | Build, 16-byte pieces (ns/KiB) | Build, 64-byte pieces (ns/KiB) | Random access, 64-byte pieces (ns) |
| --- | --- | --- | --- |
| 64 B | 1,832 | 1,565 | 133 |
| 1 KiB | 989 | 569 | 82 |
| 4 KiB | 853 | 500 | 68 |
| 64 KiB | 795 | 495 | 39 |
| doubling buffer (forbidden) | 1,200 | 804 | - |

Leaves of a line, one per small append, cost more than the doubling buffer that Pia forbids. From a page up the build curves are flat, search stays within 7% of its best, and pieces of 512 bytes or more stop depending on the leaf minimum at all.

## Decision

### 1. A rope is a spine of string leaves

`Pia.Text.Rope.rope r` is `@linear` and holds:

- **Leaves.** Each leaf is a held `Pia.Text.String.string r` of at least the leaf minimum (below), so it carries the string's guarantees: a lease from the rope's byte heap given back by `Release`, and `append` into spare room. A string's `append` is ADR 0114's step that has not landed yet; it comes first (Steps, below). Text is bytes, as a string's is today: when `string` gains UTF-8 validity as an invariant (also not yet, ADR 0114), the rope gains it by cutting pieces only at character boundaries.
- **The spine.** A `Pia.Mem.Vec` of the leaves, beside a `Pia.Mem.Vec` of their start offsets. Today a `vec` holds only elements that hold nothing (`plain`), so it must first move owned elements, as the dense hash map moves owned keys (Dean, 2026-12-11: maps first, then `Vec` and the rest).
- **One byte heap**, taken by move at construction (`empty a`) and given back by `free`, as every container takes its allocator (ADR 0100).

`append t w ?` writes as much of `w` as fits into the last leaf's room. The rest starts one new leaf of `max (capacity_for rest) leaf` bytes, where `leaf` is the rope's leaf minimum. No byte already in the rope moves, so a slice lent from a leaf stays valid while the rope grows. A rope of n bytes has at most n / leaf + 1 leaves, plus one for each piece larger than that.

The leaf minimum is its own tuned value, `Pia.Target.rope_leaf`, not the page size itself (Dean, 2026-12-15: it depends on whether huge pages are enabled). With Linux transparent huge pages (2 MiB) the heap's spans grow, but nothing in the study says a leaf should. `rope_leaf` defaults to the base page (`Pia.Target.page_size`: 4 KiB on x86_64 Linux, 16 KiB on arm64 macOS), and the pattern suite measures it on each target with huge pages on and off, as the cache facts are measured. A program that knows its pieces can name the minimum at construction, `empty_with a leaf`; it is a tuning, not a relaxation, since every contract holds for any minimum. A plain `copy` into a `string` keeps `capacity_for n`. Only a rope's new leaves get the minimum.

### 2. Importers see one sequence of bytes

The module exports two spec functions, `size t` and `byte t i` (`@opaque`: leaf k at i minus its start). Every contract is stated in them, so no goal outside the module sees a leaf, a start offset or a binary search. The module proves its leaves against `byte` once, and clients reason through `byte`, as clients of `Pia.Mem.Map` reason through `has`. This is the layering CLAUDE.md asks for when proofs grow: the lower layer is proved against a small vocabulary, and the upper one reasons only through it.

| Operation | Contract, in `size` and `byte` | Cost |
| --- | --- | --- |
| `empty a`, `empty_with a leaf` | `size result = 0`; the second names the leaf minimum | constant |
| `append t w ?` | on `Ok`, `size` grows by `len w`, the old bytes are unchanged and the new ones are `w`; on `Err`, nothing changes | `len w`, plus the spine's amortised push |
| `at t i` | `result = byte t i`, for `i < size t` | `bits leaves` (binary search) |
| `leaves t` | a walk of the leaves as `str` slices, in order, covering `0 .. size t` | one step a leaf |
| `find t p` | the first span holding `p`, across leaf boundaries too | `size t * len p` at most |
| `piece t s`, `pieces t s` | the span as one `str` when it sits in one leaf, else `None`; or as one `str` per leaf it touches | `bits leaves`, then one step a leaf |
| `flatten t a ?`, `flatten_span t s a ?` | one `string` whose byte `i` is `byte t i` (or `byte t (s.lo + i)`) | the bytes copied |
| `free t` | every leaf and both spine buffers go back to the heap | one step a leaf |

### 3. Search returns a span

A match that crosses two leaves has no contiguous bytes to lend, so `find` returns a `span` (`lo`, `hi`), not a slice. It ensures `forall (j in 0 .. len p). byte t (s.lo + j) = p.[j]` and that no match starts before `s.lo`. With leaves of a page or more, nearly every match sits in one leaf and `piece` lends it whole; `pieces` lends a crossing match as one `str` per leaf; `flatten_span` copies only when the caller asks.

Words over a rope work the same way. A word inside a leaf is lent as a `str`, and only a word that straddles a boundary is copied, into the caller's scratch buffer. With 4 KiB leaves and 7-byte words, about one word in 500 straddles. Count-words reads its file into a rope and stops cutting chunks.

### 4. A balanced tree waits for a workload that joins large ropes

The spine gives the cheapest append and a binary-search lookup. Joining two large ropes moves the right rope's leaves onto the left spine, one step per leaf, where a balanced tree of byte counts would take a logarithmic number of steps. No planned use joins or splits large ropes. Dean chose (2026-12-15, on a decision card) to build the spine now and add a B+ tree of byte counts when a workload needs it. Nothing named `rope` claims a logarithmic join, so the spine does not leave the type weaker than its name.

## Amendment: same-size leaves (2026-12-16)

Building step 2 showed that leaves of different sizes cost the proof and the reader more than they gain. With a table of start offsets, every byte fact goes through a binary search over the starts, and every append re-proves the starts' order. Dean chose on a decision card (2026-12-16): **every leaf is a block of exactly 2^`shift` bytes**, and every leaf but the last is full. This replaces parts of sections 1 and 2:

- **No start offsets.** Byte `i` is in leaf `i >> shift` at offset `i & (2^shift - 1)`. The spine is one `Pia.Mem.OwnedVec` of strings, with no second vector. `at t i` takes constant time, not `bits leaves`.
- **The leaf size is a shift.** `Pia.Target.rope_leaf` becomes `Pia.Target.rope_shift`, between 12 and 30 (4 KiB to 1 GiB). It defaults to the base page, 14 on arm64 macOS (16 KiB) and 12 on x86_64 Linux (4 KiB), and the pattern suite measures it with huge pages on and off, as before. `empty_with m g s` names it, as `empty_with a leaf` did. It is still a tuning: every contract holds for any shift.
- **No oversized leaves.** A piece longer than a leaf fills as many leaves as it needs, so a rope of n bytes has exactly `(n + 2^shift - 1) >> shift` leaves.
- **`append` rolls back.** When a new leaf cannot be had part way through a piece, `append` cuts the rope back to its old size (`truncate`, which gives the new leaves back and cuts the last one). So `Err` still means nothing changed.
- **`truncate t n`** keeps the first `n` bytes. It is public, because a reader that drops a consumed prefix of a message needs it.
- **`leaves t`, the walk of the leaves as slices, moves to step 3**, beside `piece` and `pieces`, which use the same arithmetic. Step 2 ships `rope`, `empty`, `empty_with`, `append`, `at`, `truncate`, `size`, `byte` and `free`.

The importers' view is unchanged: `size`, `byte` and the opaque invariant `fine`. The module proves the leaf arithmetic once, behind opaque `leaf_of` and `off_of`, so no goal bit-blasts a variable shift.

## Amendment: search as built (2026-12-18)

Step 3 builds search on the same leaf arithmetic, with three changes of shape from section 2's table:

- **`edge t i` replaces `leaves t` and `pieces t s`.** It is the end of the leaf byte `i` is in (or of the rope), with `whole t i (edge t i)`. A walk of the leaves, or of the pieces of a span, is a loop of `piece t i (min (edge t i) hi)`, so the module needs no cursor protocol for it, and `copy` is that loop.
- **`piece t lo hi` requires `whole t lo hi`** rather than returning `None`. A caller that does not know asks `edge`, which gives it, so no path has to handle a missing slice.
- **`copy t lo hi dst` replaces `flatten` and `flatten_span`.** It copies into a buffer the caller owns, which is what words over a rope need for the one word in about 500 that straddles a leaf; a caller that wants a `string` of the bytes passes that buffer to `Pia.Text.String.make`.

`find` is as section 3 says, a `span` and no earlier match, stated in the opaque `found t i p` (opened by `found_is`), so the minimality of the match is not a quantifier inside a quantifier in the caller's goals.
It skims each leaf's bytes, lent by `piece` from the leaf's start, for the pattern's first byte and compares only there (`skim`, `reach`). The skim is `Pia.Text.String.seek`, a proved memchr in plain Pia: it ors the byte compares of 128 bytes, then 32, with no early exit inside a block, so LLVM compares them a vector at a time. Step 4's benchmark (`bench/micro/rope`) puts it level with `absl::Cord`'s `memchr` ([#1563](https://github.com/pia-language/pia-lang/issues/1563)).

## Amendment: count-words keeps streaming (2026-12-18)

Step 5's loop is `words` in `tests/std/text_rope.pia`: a leaf's words are lent by `piece`, and a word that runs past its leaf's `edge` is copied into a 64 KiB scratch buffer with `copy`. Count-words does not read its file into a rope. Ben Hoyt's C, C++ and Rust programs stream 64 KiB chunks, so holding the 43 MB input would take Pia from 12.4 MiB to about 55 MiB peak, four times theirs, for the same work. It keeps its chunks and carries a split word to the next one, and its program is now the literate page `docs/countwords.pia.md`. Step 4's benchmark went to its own package, `bench/micro/rope`, rather than `bench/micro/text`.

## Checklist (docs/adr/README.md)

- **Strongest guarantee by default.** Every operation is proved against `size` and `byte`; `append` and `flatten` fail only with `OutOfMemory` and leave the rope unchanged when they do; `free` gives everything back. No operation is trusted.
- **No version numbers in plans.** The rope is part of count-words, inside the release being cut now (`release: 0.2.0`). The balanced tree is unscheduled (`release: later` once an issue exists).
- **Deferred steps.** The balanced tree (section 4), which Dean chose to defer. What ships without it joins two ropes in one step per leaf of the right one. UTF-8 validity waits for `string`'s (ADR 0114); until then a rope, like a string, holds bytes, and nothing named `rope` claims more. Searching in linear time (Two-Way or similar) is a later step; until then `find`'s bound is `size t * len p`, stated in its contract.
- **No workarounds in public APIs.** The rope takes its byte heap once, at construction. `span` is the real result of a search over text that need not be contiguous, not a stand-in.
- **Benchmarks do like-for-like work.** The pattern suite in `bench/micro/text` (appends, network assembly, search, random access, iteration) runs each case beside C++'s `absl::Cord`, the nearest like-for-like type, and a Rust rope. Every side starts empty, does not presize and frees what it allocates, and the suite reports build times.

## Steps

Each step is its own PR, proved in CI, with its docs, skills and a `tests/std` file.

1. The prerequisites: `append` into a string's spare room (ADR 0114), and a `Pia.Mem.Vec` that moves owned elements, with `push` taking a leaf that holds a buffer and `free` giving each back through `Release`.
2. `Pia.Text.Rope`: `rope`, `empty`, `append`, `size`, `byte`, `at`, `leaves` and `free`, with `tests/std/text_rope.pia`, a row in `docs/library.md` and the `pia-language` skill.
3. Search: `span`, `find`, `piece`, `pieces`, `flatten` and `flatten_span`.
4. The rope cases of the pattern suite in `bench/micro/text`, against `absl::Cord` and a Rust rope, with build times.
5. Words over a rope, as a loop now and through `Pia.Text.words` once range pipelines (#1266) land; count-words reads its file into a rope.

## Consequences

- Text that arrives in pieces has a proved home that never copies to grow, and `string` stays fixed-size.
- Clients prove facts about a rope in `size` and `byte` alone, so the cost of the leaf arithmetic is paid once, in the module.
- A crossing search match is a span, not a slice; callers that need contiguous bytes copy them explicitly.
- Joining two large ropes is linear in the right rope's leaves until a workload brings the balanced tree.
