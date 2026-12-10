# 126. Slices cross Pia calls as two words

Date: 2026-12-10

Status: Accepted (Dean, 2026-12-09, on three decision cards)

## Context

A Pia slice `[t]` lowers to MLIR's memref descriptor: five words, the allocated pointer, the aligned pointer, the offset of the first element, the length and the stride ([docs/codegen.md](../codegen.md#types)). For a Pia slice the stride is always 1, nothing reads the allocated pointer, and the offset can be folded into the pointer. Inside a function LLVM removes what nothing reads. At a call it cannot see across, it keeps all five words: in the arguments and results of another module's export, in a record stored to memory and in a by-reference block (#1021).

Records of slices are what the library's allocators and containers are made of. `Pia.Mem.Heap.heap` is four slabs of seven slices: 1,232 bytes, of which 672 are stride, duplicate pointers and offsets. Every Heap `take` and `give` passes it `inout`, and under callgrind a take+give pair cost 2,640 instructions, about 2,300 of them copies (#1153). A B+ tree map holds five such heaps and its pools.

Dean (2026-12-10) asked to fix the fundamental issues before changing how exports are called ([ADR 0125](0125-by-reference-entries-for-exports.md), held until this was measured), and chose on the design doc's cards: slices first, at every Pia boundary, as two words.

```mermaid
flowchart LR
  A["Pia IR: slice = memref&lt;?xT, strided&lt;[1]&gt;&gt;"] --> B["memref and func to LLVM: five values"]
  B --> C["C entry points built (keep pointer and length)"]
  C --> D["slimSlices: each Pia call takes (aligned + offset, length)"]
  D --> E["LLVM: callee's rebuilt {p, p, 0, n, 1} folds away"]
```

## Decision

1. **Every slice a Pia function takes or returns crosses the call as two words**: the address of its first element (aligned pointer advanced by the offset, `getelementptr inbounds nuw`) and its length. The callee rebuilds the descriptor `{p, p, 0, n, 1}`.
2. **The rule is by type alone**: a one-dimensional memref of unit stride in the default memory space. A module and its importers agree on each link symbol's convention from the interface types, so no interface or certificate field records it beyond the ABI version.
3. **It applies at every Pia boundary**: private functions, link symbols (`__pia$...`) and their declarations in importers, and blocks that hold threaded values by reference, which store a slice in 16 bytes.
4. **C entry points keep the C ABI** (pointer and length, offset 0), and a function used as a value keeps the descriptor, as it keeps the by-value convention.
5. **The Pia ABI version becomes 2** (docs/abi.md): objects built before this cannot be linked with objects built after it, and `pia-cert check` refuses the mix.

## Checklist

- **Strongest guarantee by default.** Unchanged: a calling convention below the proofs. The proof of each function is the same.
- **No version numbers in plans.** None.
- **Deferred steps.** Records stored in memory outside by-reference blocks (a record field in a buffer of records) keep the descriptor where one occurs; today a slice field is only ever held in a scalarised record or a by-reference block. Shrinking the heap's tiers to one view each (#1161) is parked on verifier issue #1167 by Dean's choice. Neither leaves an abstraction weaker than its name.
- **No workarounds in public APIs.** No API changes.
- **Benchmarks do like-for-like work.** Measured on the micro benchmarks as they are, before and after, at the same commit.

## Consequences

- Instructions per operation, `bench/micro` at 1,000 keys: B+ tree insert -21%, out-of-line B+ tree insert -20%, hash map insert -10%, sparse hash insert -19% (-13% at 64K). Lookups and erases move 0 to +8% (register allocation around unchanged loops).
- A Heap record is 560 bytes rather than 1,232. Measured after this landed, Heap `take` and `give` cost 328 and 259 instructions per call (from 671 and 591), and Dean accepted [ADR 0125](0125-by-reference-entries-for-exports.md) for the rest.
- Tests: `tests/codegen/slim_slices.pia` checks the signatures, the folded offset and the calls; the IR checks of `noalias.pia`, `noalias_records.pia`, `assumes.pia` and `c_entry_inline.pia` follow the new signatures, and `c_entry_inline.pia`'s product takes four matrices, since three now fit in registers.
