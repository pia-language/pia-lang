# 147. The address of a buffer keeps its buffer, so an `unsafe view` of it is a view of that memory

Date: 2026-12-30

Status: Accepted (Dean, 2027-01-02, on the decision dashboard): an address belongs to the whole allocation it came from, and a misaligned view fails the proof. Dean accepted the order of work on 2026-12-30: memory terms in piac first, then the free list's invariant as a theory, then a small kernel for ranges and tags in `pia-check`. This ADR is the first step. It follows "A memory kernel for the prover" in the [design doc](https://claude.ai/artifact/PJZ76bXRWUnQ1CUwjzne36) of the heap's free lists (#1300).

## Context

`unsafe view addr n` is the slice of the `n` elements at an address. The caller vouches that the memory is there and overlaps no other buffer ([stdlib.md](../stdlib.md#8-posix-trusted-declarations-and-typed-wrappers)), so the verifier models it as a new buffer. That is right for the pages that `mmap` returned. It is wrong for the address of a buffer that the program has:

```text
let stale (b : inout mutable [u8]) : u8
  requires len b = 8
  ensures result = 5                    \ was proved, and is false
= b.[0] <- 5;
  let w : mutable [u64] = unsafe view (unsafe pointer b) 1 in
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

### 1. `unsafe pointer b` is an address in `b`

`unsafe pointer b` is the address of the first element of `b`, as a `usize`. It takes the place of the six private `address` functions that modules had, each with MLIR of its own. It stands beside `unsafe view` and `unsafe loan`, for the same modules.

The verifier does not know the number, only that all of `b` lies in the address space and that a part of a buffer starts where its first element is: `unsafe pointer b.[lo .. hi]` is `unsafe pointer b + lo * size_of t`. Two buffers that hold the same are at different places, so a function that takes an address is not a function of what its arguments hold.

The buffer that a number belongs to is its **provenance**. It is worked out in the function's body and costs nothing at run time:

| The number | Its provenance |
| --- | --- |
| `unsafe pointer b` | `b` |
| `a + k`, `a - k`, `a +\| k`, `a -\| k`, for an `a` that has one and a `k` that has none | that of `a` |
| a `let` name | that of its value |
| anything else, such as a number that a loop or an `if` chose, was read from memory, came from a call or from C | none |

The number itself borrows nothing, so it may be stored, returned or sent to another task. Only a view does.

### 2. A view of an address with a provenance is of that buffer

For `unsafe view a n : [t]`, where `a` has the provenance `b`:

- **Two goals** are raised at the view: all of it lies in `b`, and `a % align_of t = 0`. Where the elements of `b` are numbers of more than a byte, its two ends must be at whole elements of `b` too.
- **Records are bytes as a cast lays them.** A buffer of records is one buffer per field, side by side only where a cast of bytes made it. A view of its address is taken from those bytes, the widest field first, and any write through it forgets the records. That the fields lie so is vouched for, and the trust report says it. The size of a type that holds a type parameter is unknown but for its other fields, so such a goal holds at every size.
- **It reads the face of `b` for `t`** from the byte that `a` is at, as a `cast` does, where `b` is bytes and `t` is a type that has faces.
- **Otherwise it is opaque, and a write forgets.** A view of records or of a type that has no face is a buffer of its own, and a write on either side makes the overlapping part of the other unknown.
- **Atomic cells stay as they are.** Each load gives a value that nobody knows ([ADR 0052](0052-atomics.md)). A store makes the bytes under the cell unknown.
- **It borrows `b`**, so it may not outlive it, and is written only where `b` may be. Both may be written while the view is in use, as with a `cast`: a write on either side forgets what it overlaps on the other.

piac builds such a view as it builds a `cast` of `b.[k .. k + n * size_of t]`, where `k` is how far `a` is from the start of `b`. The goal for the bounds is that slice's own.

A contract says that a buffer is aligned with the same form:

```text
requires len b = 8 && unsafe pointer b % 8 = 0
```

A caller proves it of the part that it cuts: `b.[8 .. 16]` meets it where `b` itself is aligned. A record's invariant may say it of a field, and then every value of the type has it. A spec function may not: it is given what a buffer holds and not where it is, so two buffers that hold the same would be at one place. An atomic store through a view needs no writable `b`, since cells may be stored to through any borrow. The trust report lists each view of cells for that reason.

### 3. A view of an address without one is as today

It is a new buffer whose place the caller vouches for, and the trust report lists it as foreign memory. A view with a provenance is listed only for what is not proved of it: that the bytes hold the records it says, or that nobody but the atomic operations of the program writes its cells. So the number of views that rest on trust can be seen going down. A `cast` of plain elements, which the report listed as foreign memory too, is no longer in it.

### 4. The core file says it in the terms it has

A view within a buffer is already written to the core file as `pia.address` and `pia.view`. The new goals are ordinary arithmetic. The kernel that comes third reads ranges and provenance from those rows.

## What this step leaves

Each of these stays as trusted as it is today, and the trust report lists it:

- **An address kept in memory or handed to another function without its buffer**, as a task's handle keeps its cell's. It has no provenance, so its view is of section 3. What the words of listed blocks hold is said by the next step, the list's invariant as a theory (`Listed` in `Pia.Mem.Blocks`, [ADR 0132](0132-types-share-spans-through-one-span-pool.md), section 7).
- **What other threads write.** The theorems in `tests/lean/Threads.lean` back it.
- **Hazards other than bounds and alignment**, such as a use after a block was given back. They need the states of ranges, which the third step brings.

## Checklist

- **Strongest guarantee by default.** A view of a known buffer is checked with nothing to opt into. To be trusted, an address must have lost its provenance, and the report says so.
- **No version numbers in plans.** This belongs to the "memory and containers" theme.
- **Deferred steps.** They are listed above. No name promises more than it does: `unsafe` still marks what the caller vouches for, and less is left to vouch for.
- **No workarounds in public APIs.** One form replaces six private functions, and it takes the buffer alone.
- **Benchmarks do like-for-like work.** None is promised. The proof cost of `Heap`, `Task` and `Sync` is measured before and after.

## Consequences

- `stale` is refused, two views of one word agree, and a view past the end is a goal that fails.
- A trusted module that views its own buffer may now be refused, for a goal it cannot prove, a fact that a write now forgets, or a view that outlives its buffer. User code that does so is affected too, so it is a breaking change. `unsafe view` of an address that has been through a plain `u64` parameter keeps its old meaning.
- Alignment has to be stated where it was silently relied on. The heap's blocks are aligned by how they are cut, so its contracts say it of `unsafe pointer`.
- A write through a view costs what one through a `cast` does: a frame for the bytes and one for each other face.

## Steps

1. `unsafe pointer b`, provenance in a function's body, the two goals, the faces, and the trust report (`tests/verify/address_views.pia`, `address_views_unproved.pia`). Built.
2. The library's six copies of `address` give way to it, and each use in #2388 is checked or says at the access what it takes on trust. Built. The words that link a heap's returned blocks are views of the tier's memory, whose alignment the heap still assumes, since a tier does not say that its memory is whole pages.

An earlier draft had a library function `address b : borrowed(b) u64` and a spec function `start b`. One form says both, needs no import, and lets a number that a record keeps go where it must.

## Decided on review

Dean answered both questions as this ADR recommended (2027-01-02).

- **Alignment is a goal**, and not a check at run time as in a `cast`: a cell at a misaligned address is an error to find, and an `unsafe view` has no empty case to fall back on.
- **A provenance belongs to an allocation**, and not to a lease, so an address may reach anything in the block it came from. A use after a block was given back is caught by the rules of leases. With a provenance for each lease, each cut of a block would make a new one, and each walk back past writes would cross more of them.
