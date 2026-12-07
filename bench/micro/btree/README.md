# btree, one operation at a time

`Pia.Mem.BtreeMap` against C++'s `std::map`, Abseil's `absl::btree_map`, Boost's `boost::container::flat_map` (a sorted vector) and Rust's `BTreeMap`, with each operation a separate case ([ADR 0117](../../../docs/adr/0117-micro-benchmarks-with-google-benchmark-and-pia-bench.md), section 6). It uses the keys of [bench/codegen/btree](../../codegen/btree/README.md), where key `i` is `i * 2654435761 mod 2^32`:

| Case | Built with the clock paused | Timed, n operations an iteration |
| --- | --- | --- |
| `insert` | the map's five heaps, once | insert `n` keys into an empty map, then free it, handing its heaps to the next iteration's map (`reclaim`) |
| `lookup_hit` | a map of `n` keys | look up each of them, adding up the values |
| `lookup_miss` | a map of `n` keys | look up `n` keys it lacks, counting any found (0) |
| `walk` | a map of `n` keys | visit every entry in key order, adding up the keys |
| `erase` | a map of `n` keys, refilled each iteration | erase every key, in insertion order |

Each language's cases ([btree.pia](btree.pia), [btree.cpp](btree.cpp), [btree.rs](btree.rs)) are linked with the same Google Benchmark driver, [driver.cc](../driver.cc), which owns the clock. [btree.cpp](btree.cpp) is compiled once for each C++ program: with no define it uses `std::map`, with `MICRO_ABSL` Abseil's `btree_map` and with `MICRO_BOOST_FLAT` Boost's `flat_map`. `btree_test` checks that every case returns the same value in all five programs. Every map is made on its language's default allocator, starts empty, is not presized, and is freed. Pia's is `Pia.Mem.Heap` over mapped pages (ADR 0100); the others use malloc.

Boost's `flat_map` keeps its entries in one sorted vector, so each insert or erase shifts half of it: n of them cost about n²/4 moves. It runs `insert` and `erase` at 1,000 and 65,536 keys, one call per key like every other map. At 1,048,576 keys they would take about 400 s an iteration, so those two cases report a failure there instead of running. For the other cases its map is built sorted in one step (`ordered_unique_range`), untimed: the same map, sooner. The libraries: Abseil 20260526.0 and Boost.Container 1.92.0 (Boost Software License), both from the Bazel Central Registry.

## Results

Measured on main at d69eb2a, on a 4-core Intel Xeon at 2.30 GHz cloud container, shared with other work. Programs are built with `bazel build --config=cloud -c opt` (clang 19.1.7, rustc 1.89.0), using the flags in [bench/codegen/flags.bzl](../../codegen/flags.bzl). Pia's `erase` at 1,000 keys was measured with the heap fix of PR 1071 ([#1069](https://github.com/pia-language/pia-lang/issues/1069)): without it, making a heap on every iteration runs the process out of mappings.

Time per operation is in nanoseconds: the median of 3 repetitions, each at least 0.2 s of timed work. `std::map`'s times varied between repetitions by up to 95% at 65,536 and 1,048,576 keys on this machine, as they did before. The other maps varied by under 20%, except Pia's insert at 1,000 keys (26%) and Rust's walk (29% to 36%).

| Case | n | Pia | std::map | absl::btree_map | boost flat_map | Rust |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| insert | 1,000 | 207 | 34.8 | 50.8 | 48.6 | 34.5 |
| insert | 65,536 | 108 | 371 | 102 | 4,766 | 96.1 |
| insert | 1,048,576 | 205 | 270 | 195 | not run | 227 |
| lookup_hit | 1,000 | 17.1 | 21.7 | 13.6 | 20.9 | 13.9 |
| lookup_hit | 65,536 | 44.7 | 88.0 | 77.5 | 102 | 75.1 |
| lookup_hit | 1,048,576 | 69.4 | 726 | 203 | 547 | 241 |
| lookup_miss | 1,000 | 15.2 | 15.0 | 13.2 | 10.1 | 16.7 |
| lookup_miss | 65,536 | 35.9 | 205 | 83.3 | 109 | 79.8 |
| lookup_miss | 1,048,576 | 68.5 | 577 | 261 | 404 | 161 |
| walk | 1,000 | 17.6 | 5.7 | 1.0 | 0.1 | 1.2 |
| walk | 65,536 | 22.9 | 83.7 | 2.4 | 0.2 | 3.2 |
| walk | 1,048,576 | 40.3 | 223 | 9.7 | 0.9 | 11.9 |
| erase | 1,000 | 44.9 | 35.8 | 45.6 | 65.9 | 49.8 |
| erase | 65,536 | 77.6 | 81.0 | 90.0 | 4,966 | 89.2 |
| erase | 1,048,576 | 98.4 | 156 | 203 | not run | 162 |

Instructions per operation were counted under cachegrind (`MICRO_COUNT=1`, `--instr-at-start=no`), with only the timed operations counted, over a fixed number of iterations. The counts are deterministic.

| Case | n | Pia | std::map | absl::btree_map | boost flat_map | Rust |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| insert | 1,000 | 1,349 | 443 | 330 | 542 | 358 |
| insert | 65,536 | 783 | 531 | 433 | 24,835 | 463 |
| lookup_hit | 1,000 | 208 | 127 | 151 | 116 | 172 |
| lookup_hit | 65,536 | 311 | 196 | 241 | 180 | 280 |
| lookup_miss | 1,000 | 205 | 132 | 160 | 122 | 186 |
| lookup_miss | 65,536 | 309 | 199 | 250 | 185 | 292 |
| walk | 1,000 | 143 | 21 | 18 | 2 | 22 |
| walk | 65,536 | 162 | 22 | 18 | 2 | 22 |
| erase | 1,000 | 355 | 346 | 323 | 1,920 | 340 |
| erase | 65,536 | 475 | 402 | 410 | 262,191 | 443 |

What the numbers say, and the issue filed for each gap:

- **Lookups lead every map once the map leaves L1.** At 1,048,576 keys a hit takes 69 ns, against 203 for Abseil's B-tree, 241 for Rust's, 547 for Boost's sorted vector and 726 for `std::map`. Pia runs more instructions per lookup (311 at 65,536 keys, against Abseil's 241 and Rust's 280), but its nodes are arrays searched by counting, so fewer of the loads miss the cache. A binary search over Boost's vector runs the fewest instructions and misses the cache on almost every step at that size.
- **Erase is on par or ahead from 65,536 keys up**: 98 ns at 1,048,576 keys against 156 to 203 for the others, at about the same instructions (475 at 65,536 keys, against 402 to 443).
- **Inserts are on par from 65,536 keys up and slow for small maps.** At 65,536 keys an insert takes 108 ns, beside Abseil's 102 and Rust's 96, and at 1,048,576 keys 205 ns, beside 195 and 227. At 1,000 keys it takes 207 ns and 1,349 instructions, against 330 to 542 for the others: a cost per map, spread over few keys. Since the heaps are made once and handed on with `reclaim`, it is no longer system calls ([#1082](https://github.com/pia-language/pia-lang/issues/1082)).
- **The walk runs 143 to 162 instructions per entry, against 18 for Abseil and 22 for Rust and `std::map`.** It beats `std::map` from 65,536 keys up, whose nodes are scattered, but takes 4 times Abseil's and Rust's time at 1,048,576 keys (40 ns against 9.7 and 11.9) ([#1081](https://github.com/pia-language/pia-lang/issues/1081)).
- **Boost's `flat_map` is the fastest walk and the slowest everything else past L1.** It walks a vector in 2 instructions per entry. Its insert and erase grow with the map's size: 4,766 ns and 4,966 ns at 65,536 keys, about 50 times every other map.
- **#945, fixed: the default heap never unmapped.** `Pia.Mem.Heap.close` released pages but kept the address space, about 12.7 GiB per map, so a process ran out after about 10,300 maps. `close` now unmaps every tier that lends no block. [#1069](https://github.com/pia-language/pia-lang/issues/1069), fixed by PR 1071, was the rest of it: on Linux `close` left part of each tier's books mapped, so `erase` at 1,000 keys, which makes the map's heaps on every iteration, ran out of mappings after a few thousand.

## Build times

Each program's cases, built alone, with the flags above. The driver and Google Benchmark are the same for every program, so they are left out. Measured with `tools/bench/build_times.py --runs 1 --jobs 3` and a `piac` built from main at e610c89, on the same machine, with clang 18.1.3 and rustc 1.97.0:

| Program | Clean build | Rebuild | Flags |
| --- | ---: | ---: | --- |
| Pia, with the 21 library modules it imports | 1,025 s: 728 s proving, 200 s encoding, 73 s code generation, 25 s front end | 297 s, proofs cached | `piac -O3 --target=x86_64-unknown-linux-gnu --cpu=x86-64-v3` |
| Pia, `btree.pia` alone | 54 s | 45 s | the same |
| C++, `std::map` | 0.45 s | | `clang++ -O3 -ffp-contract=off -fno-stack-protector -fomit-frame-pointer -march=x86-64-v3 -std=c++20 -c` |
| C++, `absl::btree_map` | 3.39 s | | the same, with `-DMICRO_ABSL` |
| C++, `boost::container::flat_map` | 1.34 s | | the same, with `-DMICRO_BOOST_FLAT` |
| Rust | 0.68 s | | `rustc --edition=2021 --crate-type=staticlib -Copt-level=3 -Cdebuginfo=0 -Ctarget-cpu=x86-64-v3` |

The slowest modules are `Pia.Mem.BtreeMap` (187 s clean, 135 s with its proofs cached), `BtreeInner` (156 s) and `BtreeSplit` (154 s). The clean build was 667 s and the rebuild 112 s when this table was first measured. Proving `BtreeMap` is mostly building queries, not solving them (131 s against 8.5 s in Z3), because each map-level goal carries the node layer's invariant; [#1087](https://github.com/pia-language/pia-lang/issues/1087) layers the map over a B+ tree theory to cut that, and [#1086](https://github.com/pia-language/pia-lang/issues/1086) is the rebuild re-encoding cached goals ([#1077](https://github.com/pia-language/pia-lang/issues/1077) has the before and after).

## Running it

```sh
bazel build -c opt //bench/micro/btree/...
bazel-bin/bench/micro/btree/btree_pia --benchmark_filter='lookup_hit/.*/65536' --benchmark_repetitions=3
MICRO_COUNT=1 valgrind --tool=cachegrind --cache-sim=no --instr-at-start=no \
  bazel-bin/bench/micro/btree/btree_cpp --benchmark_filter='^walk/cpp/1000$' --benchmark_min_time=20x
```
