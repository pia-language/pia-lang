# btree, one operation at a time

`Pia.Mem.BtreeMap` against C++'s `std::map` and Rust's `BTreeMap`, with each operation a separate case ([ADR 0117](../../../docs/adr/0117-micro-benchmarks-with-google-benchmark-and-pia-bench.md), section 6). It uses the keys of [bench/codegen/btree](../../codegen/btree/README.md), where key `i` is `i * 2654435761 mod 2^32`:

| Case | Built with the clock paused | Timed, n operations an iteration |
| --- | --- | --- |
| `insert` | the map's five heaps, once | insert `n` keys into an empty map, then free it, handing its heaps to the next iteration's map (`reclaim`) |
| `lookup_hit` | a map of `n` keys | look up each of them, adding up the values |
| `lookup_miss` | a map of `n` keys | look up `n` keys it lacks, counting any found (0) |
| `walk` | a map of `n` keys | visit every entry in key order, adding up the keys |
| `erase` | a map of `n` keys, refilled each iteration | erase every key, in insertion order |

Each language's cases ([btree.pia](btree.pia), [btree.cpp](btree.cpp), [btree.rs](btree.rs)) are linked with the same Google Benchmark driver, [driver.cc](../driver.cc), which owns the clock. `btree_test` checks that every case returns the same value in all three languages. Every map is made on its language's default allocator, starts empty, is not presized, and is freed. Pia's is `Pia.Mem.Heap` over mapped pages (ADR 0100); the others use malloc.

## Results

Measured on main at b60d6a1 (#930's erase, walk and node search), on a 4-core Intel Xeon at 2.30 GHz cloud container, shared with other work. Programs are built with `bazel build -c opt`, using the flags in [bench/codegen/flags.bzl](../../codegen/flags.bzl).

Time per operation is in nanoseconds: the median of 3 repetitions, each at least 0.2 s of timed work. Each size ran in its own process (see #945 below). C++'s times at 65,536 and 1,048,576 keys varied between repetitions by 50% to 85% on this machine. The others varied by less than 10%, apart from Pia's insert at 1,048,576 keys (19%) and Rust's walk at 65,536 keys (29%).

| Case | n | Pia | C++ | Rust |
| --- | ---: | ---: | ---: | ---: |
| insert | 1,000 | 352 | 30 | 32 |
| insert | 65,536 | 101 | 167 | 82 |
| insert | 1,048,576 | 147 | 246 | 155 |
| lookup_hit | 1,000 | 14 | 10 | 11 |
| lookup_hit | 65,536 | 34 | 89 | 72 |
| lookup_hit | 1,048,576 | 60 | 383 | 162 |
| lookup_miss | 1,000 | 15 | 11 | 12 |
| lookup_miss | 65,536 | 33 | 91 | 72 |
| lookup_miss | 1,048,576 | 59 | 415 | 134 |
| walk | 1,000 | 17 | 5 | 1.1 |
| walk | 65,536 | 20 | 50 | 1.8 |
| walk | 1,048,576 | 31 | 142 | 6.9 |
| erase | 1,000 | 32 | 35 | 44 |
| erase | 65,536 | 69 | 77 | 83 |
| erase | 1,048,576 | 89 | 107 | 142 |

Instructions per operation were counted under cachegrind (`MICRO_COUNT=1`, `--instr-at-start=no`), with only the timed operations counted. Each count used a fixed number of iterations: 20 at 1,000 keys and 2 at 65,536 keys, except Pia's insert and erase at 1,000 keys, which used 4 (#945). The counts are deterministic.

| Case | n | Pia | C++ | Rust |
| --- | ---: | ---: | ---: | ---: |
| insert | 1,000 | 1,278 | 421 | 358 |
| insert | 65,536 | 813 | 531 | 463 |
| lookup_hit | 1,000 | 206 | 127 | 172 |
| lookup_hit | 65,536 | 309 | 196 | 280 |
| lookup_miss | 1,000 | 207 | 132 | 186 |
| lookup_miss | 65,536 | 311 | 199 | 292 |
| walk | 1,000 | 146 | 22 | 22 |
| walk | 65,536 | 165 | 22 | 22 |
| erase | 1,000 | 356 | 346 | 340 |
| erase | 65,536 | 473 | 402 | 443 |

What the numbers say:

- **Lookups and erase are on par or ahead once the map leaves L1.** Pia runs more instructions per lookup, but its nodes are arrays searched by counting, so fewer of the loads miss the cache. Against `std::map`'s one entry per node, the gap grows with `n`.
- **A small map's insert was ten times slower, and all of that was the allocator.** Making and freeing a `BtreeMap` on the default heap cost 140 `mmap` and 21 `madvise` calls (#946), and fresh pages fault on first touch, which no instruction count shows. Now the heaps are made once, as malloc's arena is, and each iteration's map gives every block back and hands its heaps to the next one (`reclaim`), so an iteration makes no system call. Making the five heaps takes 20 `mmap` calls rather than 140, since each tier of a heap is now one mapping (#1018). Measured on a 4-core Xeon at 2.10 GHz, in nanoseconds per insert, before and after: 610 to 159 at 1,000 keys, 156 to 122 at 65,536, and 197 to 182 at 1,048,576. C++ took 42, 205 and 883 on that machine, and Rust 43, 104 and 190. The rest of the gap at 1,000 keys is growing the map from one entry and the faults on pages given back, and #1021 (an out-of-line `insert` costs about 7 times an inlined one).
- **The walk runs 7 times the instructions per step.** At 1,000 keys it takes 146 instructions a step against 22, though at 1,048,576 keys it is faster than `std::map`, whose nodes are scattered. Rust's `BTreeMap` walks contiguous leaves in a few instructions.
- **#945, fixed: the default heap never unmapped.** `Pia.Mem.Heap.close` released pages but kept the address space, about 12.7 GiB per map, so a process ran out after about 10,300 maps. `close` now unmaps every tier that lends no block. The table above was measured before the fix, so each size ran in its own process.

## Build times

Each language's cases, built alone, with the flags above. The driver and Google Benchmark are the same for every language, so they are left out. Measured with `tools/bench/build_times.py --runs 1` and a `piac` from main, on the same machine:

| Language | Clean build | Rebuild | Flags |
| --- | ---: | ---: | --- |
| Pia, with the 21 library modules it imports | 667 s: 556 s proving, 74 s encoding, 24 s code generation, 14 s front end | 112 s, proofs cached | `piac -O3 --target=x86_64-unknown-linux-gnu --cpu=x86-64-v3` |
| Pia, `btree.pia` alone | 20 s | 16 s | the same |
| C++ | 0.82 s | | `clang++ 18.1.3 -O3 -ffp-contract=off -march=x86-64-v3 -std=c++20 -c` |
| Rust | 0.71 s | | `rustc 1.97 --edition=2021 --crate-type=staticlib -Copt-level=3 -Ctarget-cpu=x86-64-v3` |

## Running it

```sh
bazel build -c opt //bench/micro/btree:btree_pia //bench/micro/btree:btree_cpp //bench/micro/btree:btree_rust
bazel-bin/bench/micro/btree/btree_pia --benchmark_filter='lookup_hit/.*/65536' --benchmark_repetitions=3
MICRO_COUNT=1 valgrind --tool=cachegrind --cache-sim=no --instr-at-start=no \
  bazel-bin/bench/micro/btree/btree_cpp --benchmark_filter='^walk/cpp/1000$' --benchmark_min_time=20x
```
