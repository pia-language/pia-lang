# 147. The address of a buffer keeps its buffer, so an `unsafe view` of it is a view of that memory

Date: 2026-12-30

Status: Proposed. Dean accepted the order of work on 2026-12-30: memory terms in piac first, then the free list's invariant as a theory, then a small kernel for ranges and tags in `pia-check`. This ADR is the first step. It follows "A memory kernel for the prover" in the [design doc](https://claude.ai/artifact/PJZ76bXRWUnQ1CUwjzne36) of the heap's free lists (#1300).

## Context

`unsafe view addr n` is the slice of the `n` elements at an address. The caller vouches that the memory is there and overlaps no other buffer ([stdlib.md](../stdlib.md#8-posix-trusted-declarations-and-typed-wrappers)), so the verifier models it as a new buffer. That is right for the pages that `mmap` returned. It is wrong for the address of a buffer that the program has:

```text
let stale (b : inout mutable [u8]) : u8
  requires len b = 8
  ensures result = 5                    \ proved today, and false
= b.[0] <- 5;
  let w : mutable [u64] = unsafe view (address b) 1 in
  w.[0] <- 0;
  b.[0]
```

Three things are lost there:

- **Overlap.** A write through `w` leaves what is known of `b` as it was.
- **Contents.** Two views of one word are two buffers, so what one wrote the other cannot read back.
- **Bounds.** A view longer than `b` raises no goal.

The heap's inbox and the cells of tasks, locks and channels are written this way: 22 views in 18 library functions take the address of a buffer and view it in the same body ([#2388](https://github.com/pia-language/pia-lang/issues/2388)). No false claim has been found to follow from them, but only their authors vouch for that.

A `cast` has none of these problems. piac builds it as a view of its source's own address and marks it as lying within the source, and the verifier reads it as a typed face of those bytes ([ADR 0130](0130-cast-views-read-typed-faces-of-their-bytes.md)). `stale` written with `cast` is refused. What is missing is only that a number in the program can say which buffer it is an address of.

## Decision

### 1. A number that borrows a buffer is an address in it

`borrowed(b)` on a result says what the result borrows from. On an integer it means that the number is an address of memory of `b`. One library function makes one, in place of the six private copies that modules have now:

```text
(** The address of the first byte of b. *)
let address (t : type) (b : borrowed [t]) : borrowed(b) u64
  ensures result = start b
```

`start b` is a spec function: a number that the verifier does not know, except that a part of a buffer starts where its first element is. `start b.[lo .. hi]` is `start b + lo * size_of t`.

The buffer that a number belongs to is its **provenance**. It is worked out in the function's body and costs nothing at run time:

| The number | Its provenance |
| --- | --- |
| `address b` | the buffer that `b` is part of |
| `a + k`, `a - k`, `a +\| k`, `a -\| k`, for an `a` that has one and a `k` that has none | that of `a` |
| a `let` name, or an `if` or `match` whose arms agree | the same |
| anything else, such as a number that was read from memory or came from C | none |

It belongs to the buffer and not to a lease of it. A buffer that is cut into blocks keeps one provenance, and which block an address is in follows from arithmetic on `start`.

### 2. A view of an address with a provenance is of that buffer

For `unsafe view a n : [t]`, where `a` has the provenance `b`:

- **Two goals** are raised at the view: `start b <= a && a + n * size_of t <= start b + len b * size_of e`, where `e` is the element type of `b`, and `a % align_of t = 0`.
- **It reads the face of `b` for `t`** from byte `a - start b`, as a `cast` does, where `b` is bytes and `t` is a type that has faces.
- **Otherwise it is opaque, and a write forgets.** A view of records or of a type that has no face is a buffer of its own, and a write on either side makes the overlapping part of the other unknown.
- **Atomic cells stay as they are.** Each load gives a value that nobody knows ([ADR 0052](0052-atomics.md)). A store makes the bytes under the cell unknown.
- **It borrows `b`**, so it may not outlive it. Both may be written while the view is in use, as with a `cast`: a write on either side forgets what it overlaps on the other.

piac builds such a view as it builds a `cast` of `b.[k .. k + n * size_of t]`, where `k` is how far `a` is from the start of `b`. The goal for the bounds is that slice's own. A first version for views of plain numbers does this. It refuses `stale`, proves that two views of one word agree and that a write to the next word leaves the first, and fails a goal for a view past the end and for a misaligned one.

A contract can already say that a buffer is aligned, by a `cast` in it that has all its elements, and the goal of a view in the body follows:

```text
requires (let w : [u64] = cast b in len w = 1)
```

The same `cast` inside a spec function does not help, since a spec function is given what a buffer holds and not where it is. `start b` says it plainly, `start b % 8 = 0`. It has the same limit at first: it is written in the contract itself.

### 3. A view of an address without one is as today

It is a new buffer whose place the caller vouches for, and the trust report lists it. The report says which kind each view is, so the number of views that rest on trust can be seen going down.

### 4. The core file says it in the terms it has

A view within a buffer is already written to the core file as `pia.address` and `pia.view`. The new goals are ordinary arithmetic over `start`. The kernel that comes third reads ranges and provenance from those rows.

## What this step leaves

Each of these stays as trusted as it is today, and the trust report lists it:

- **An address kept in memory or handed to another function without its buffer**, as a task's handle keeps its cell's. It has no provenance, so its view is of section 3. The next step, the list's invariant as a theory, says what the words of listed blocks hold.
- **What other threads write.** The theorems in `tests/lean/Threads.lean` back it.
- **Hazards other than bounds and alignment**, such as a use after a block was given back. They need the states of ranges, which the third step brings.

## Checklist

- **Strongest guarantee by default.** A view of a known buffer is checked with nothing to opt into. To be trusted, an address must have lost its provenance, and the report says so.
- **No version numbers in plans.** This belongs to the "memory and containers" theme.
- **Deferred steps.** They are listed above. No name promises more than it does: `unsafe` still marks what the caller vouches for, and less is left to vouch for.
- **No workarounds in public APIs.** One public `address` replaces six private ones. It takes the buffer alone.
- **Benchmarks do like-for-like work.** None is promised. The proof cost of `Heap`, `Task` and `Sync` is measured before and after.

## Consequences

- `stale` is refused, two views of one word agree, and a view past the end is a goal that fails.
- A trusted module that views its own buffer may now be refused, for a goal it cannot prove, a fact that a write now forgets, or a view that outlives its buffer. User code that does so is affected too, so it is a breaking change. `unsafe view` of an address that has been through a plain `u64` parameter keeps its old meaning.
- Alignment has to be stated where it was silently relied on. The heap's blocks are aligned by how they are cut, so its contracts say it of `start`.
- A write through a view costs what one through a `cast` does: a frame for the bytes and one for each other face.

## Steps

1. `Pia.Mem.Address` with `address` and `start`, provenance in a function's body, the two goals, and the faces. Tests: the three programs above in `tests/verify/address_views.pia`, each beside its `cast`.
2. The library's six copies of `address` give way to it, and each use in #2388 is checked or says at the access what it takes on trust.
3. The trust report tells the two kinds of view apart.

## Open questions

- **Is alignment a goal, or a check at run time as in a `cast`?** I recommend a goal: a cell at a misaligned address is an error to find, and an `unsafe view` has no empty case to fall back on.
- **Does a provenance belong to an allocation or to a lease?** I recommend an allocation, as the design doc does. With leases, each cut of a block would make a new one, and each walk back past writes would cross more of them.
