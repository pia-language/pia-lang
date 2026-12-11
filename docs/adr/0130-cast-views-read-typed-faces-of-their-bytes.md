# 130. Cast views read typed faces of their bytes

Date: 2026-12-11

Status: Accepted (Dean, 2026-12-11, on a decision card after the [design doc](https://claude.ai/artifact/Tsf6WW9CzeYapEQmSaKJLK))

## Context

`cast b` views a slice of a plain type as another plain type ([ADR 0100](0100-freeing-allocators.md), amended, section 8). The verifier models the view as a new array that nothing ties to `b`. IRGen keeps that sound by forgetting the bytes whenever the view is written, and the view whenever the bytes are written. Since #1252 this also covers a call that writes through the view. What it can't do is connect two casts of the same bytes. Cast unchanged bytes twice and you get two arrays the verifier can't relate (#1167):

```
let a : [u64] = cast m.[0 .. 64] in
g a;                                  \ ensures a.[0] = 7
let b : [u64] = cast m.[0 .. 64] in
assert (b.[0] = 7)                    \ fails today
```

This is incomplete, not unsound. It blocks #1161. A heap tier is a single piece of one mapping holding its memory and six arrays of books at offsets fixed by `n`, so the tier record could keep one base view plus `n` and carve the books when it needs them. That would take `Pia.Mem.Heap.heap` from about 600 bytes to about 220, and every `take` and `give` passes it `inout`. But a re-carved book comes back fresh, so `Pia.Mem.Slab.ok` can't be proved of it.

The design doc weighed three options:

- **Exact bytes.** A view is a little-endian formula over its bytes. This is complete, but every typed access becomes eight selects and a concatenation, which heavily bit-blasts the heap's proofs.
- **Typed faces.** This is the decision below.
- **Fewer books.** Three slices per tier, carved as plain sub-slices. It needs no verifier change, but #1167 stays open.

## Decision

1. **A root buffer of plain bytes has a typed face for each element type it is cast to.** The face of type `t` is a spec array `F_t`, indexed by byte position. It exists from the first time it is needed. Its elements are unknown until code writes through it or a contract states them.
2. **A cast reads its type's face.** If `v = cast m.[o .. o + k·n]` with `k = size_of t`, then `v.[i]` is `F_t(m)[o + k·i]`, and a write `v.[i] <- x` sets that face element. Casting unchanged bytes again reads the same face, so it gives the same elements.
3. **A write forgets what it overlaps and nothing else.** A write of `t` at byte `p` makes `m`'s bytes `[p, p + k)` unknown. It also makes unknown every other face's elements that overlap those bytes, and `F_t`'s own elements at the other byte positions within `k` of `p`. Everything else stays exactly as it was. A write through the bytes forgets the face elements over that byte in the same way. Each forget is a range frame, the same shape `writtenThrough` already asserts after a call writes part of a buffer.
4. **A face is ghost state of its buffer.** It is passed with the buffer at a call. A callee that writes the buffer makes its faces unknown over the span it wrote, unless its postconditions say otherwise. A `cast` in a spec function reads the face, so a contract such as `Pia.Mem.Slab.ok (carve h.base h.n)` means the same thing in the caller and the callee. Codegen erases faces.
5. **No new syntax, and the runtime checks stay.** `cast` keeps its alignment check, which gives an empty view for misaligned bytes. Its whole-number goal stays, and so does the default fill of `bool` and ranged-integer views. IRGen keeps forgetting lenders as before.

## Checklist

- **Strongest guarantee by default.** Faces add facts the verifier can prove and remove none. Every write still forgets what it overlaps, so no assertion that holds only by chance becomes provable. Faces apply to every `cast`, with nothing to opt into.
- **No version numbers in plans.** This is next-release work, like #1161.
- **Deferred steps.** A byte read after a typed write, and a typed read after a byte write, stay unknown. That is what exact bytes would add, and it can come later as an opt-in theory for code that needs it, such as codecs. `cast` remains exactly what its name says: a view of the same bytes, with every write seen by both sides.
- **No workarounds in public APIs.** None. The heap's record change (#1161) is internal to `Pia.Mem.Heap`.
- **Benchmarks do like-for-like work.** The proof-cost benchmark is measured before and after on Heap, Slab, HashMap, SparseHash, Nodes and the B+ tree modules. #1161's run-time change is measured on the micro benchmarks as they are.

## Consequences

- The verifier's `pia.view` encoding for a view marked `pia.within` becomes "face of the root plus a byte offset". `rootBuffer`, element indexing, the call write-back and `HavocOthersOp` learn about faces. A view that is not a cast, such as `unsafe view addr n`, stays a fresh array.
- Every write through a view costs two range frames, and each byte write costs one per face that exists. Reads stay one select. If the frames show up in the heap's proofs, then by the theory rule Slab is proved against its views once, and Heap reasons only through `books`.
- #1161 follows in `lib/Pia/Mem/Heap.pia`, once the Heap take/give thread (#1153) has finished with that file.

## Steps

1. Faces in the verifier, with `tests/verify/cast.pia` and a new `tests/verify/cast_faces.pia`: the #1167 example proves, `stale`, `stale_bytes` and `stale_call` still fail, and overlapping phases and mixed types are covered.
2. Proof-cost check on the library. Any `perf-accept` line gets its own issue.
3. #1161: each heap tier keeps `base`, `n`, `used`, `idle` and `id`, and carves its books with proved carve functions.
