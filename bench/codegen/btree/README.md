# btree

Ordered maps (#666, [ADR 0092](../../../docs/adr/0092-maps-and-sets.md) step 7): `Pia.Mem.BtreeMap` against C++'s `std::map` and Rust's `BTreeMap`, on one workload written for this benchmark. With `n` keys, key `i` is `i * 2654435761 mod 2^32`, which is a bijection, so the keys are distinct and spread out:

1. `n` inserts of key `i` with value `i`,
2. `n` hits, adding up the values found,
3. `n` misses, the keys of `n .. 2n`, counting any found (0),
4. a walk in key order, counting the keys and adding them up,
5. erases of every even `i`, counting them, then the size left.

Each program prints those six numbers. The benchmark input is n = 1,000,000, the instruction count runs n = 10,000, and the test runs n = 2.

| Program | Source |
| --- | --- |
| `btree_pia` | [btree.pia](btree.pia), linked with its library modules as one unit (`pia_link`) and called from [main.c](main.c) |
| `btree_cpp` | [btree.cpp](btree.cpp), `std::map<uint32_t, uint64_t>` |
| `btree_rust` | [btree.rs](btree.rs), `std::collections::BTreeMap<u32, u64>` |

## How the programs differ

- **Allocation.** `std::map` and `BTreeMap` call `malloc` for each node and free it on erase. The Pia map takes one allocator per element type when it is made, here `Pia.Mem.Heap.typed` over mapped pages, the default heap (ADR 0100). It starts with room for one entry, as the others do, and its pools double as it grows: each doubling takes new arrays from the heap and gives the old ones back, so the heap's spans are reused by the next size class. `free` gives every array back and closes the heaps. Erase gives a leaf back to a free list in the pool, and insert reuses it.
- **Node layout.** `std::map` is a red-black tree with one entry per node. `BTreeMap` has up to 11 entries per node, and the Pia B+ tree up to 8 per leaf. Pia stores its pools as struct of arrays, one array per field.
- **The walk.** All three walk with an iterator: Pia with `for e in m` (ADR 0105), whose cursor is a slot; each step looks in its leaf first and goes down from the root only to reach the next leaf, since leaves have no sibling links.
- **Overflow.** The sums saturate (`+|`) in Pia, because the verifier has no bound on them. At these sizes they never reach 2^64.

## Memory

Peak resident memory on a 4-core Linux container, with the same output from all three:

| n | C++ | Rust | Pia |
| --- | --- | --- | --- |
| 1,000,000 | 64 MB | 24 MB | 61 MB |
| 2,000,000 | 125 MB | 44 MB | 119 MB |
| 4,000,000 | 247 MB | 91 MB | 234 MB |

## Run and build times

Median of 5 runs of each `-c opt` program, in milliseconds, on a 4-core x86-64 Linux cloud container (2026-12-05, after #925, #926 and #927: erase goes down once, the walk steps within a leaf, and a node is searched by counting rather than bisecting):

| n | C++ | Rust | Pia |
| --- | ---: | ---: | ---: |
| 1,000,000 | 421 | 735 | 411 |
| 2,000,000 | 1,246 | 1,443 | 830 |
| 4,000,000 | 2,403 | 4,206 | 1,978 |

Building them takes 0.28 s for C++ (`clang++ -O3 -std=c++20`) and 0.55 s for Rust (`rustc -Copt-level=3`). Pia takes 729 s clean, 600 s of it Z3 proving the program and the 21 library modules it links, and 129 s with proofs cached. [docs/build-times.md](../../../docs/build-times.md#codegen-benchmarks-against-c-c-rust-and-zig) has the split, the flags and the machine, measured by `tools/bench/build_times.py`.
