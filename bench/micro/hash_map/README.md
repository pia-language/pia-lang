# hash_map, one operation at a time

`Pia.Mem.HashMap`'s `flat_hash_map` against four unordered maps: C++'s `std::unordered_map`, Abseil's `absl::flat_hash_map`, `ankerl::unordered_dense::map` and Rust's `HashMap`. Each operation is a separate case ([ADR 0117](../../../docs/adr/0117-micro-benchmarks-with-google-benchmark-and-pia-bench.md), section 6; [#666](https://github.com/pia-language/pia-lang/issues/666)). The keys are those of [bench/micro/btree](../btree/README.md): key `i` is `i * 2654435761 mod 2^32`, so keys `0 .. n` are distinct and keys `n .. 2n` are none of them.

| Case | Built with the clock paused | Timed, n operations an iteration |
| --- | --- | --- |
| `insert` | nothing | insert `n` keys into an empty map, then free it |
| `lookup_hit` | a map of `n` keys | look up each of them, adding up the values |
| `lookup_miss` | a map of `n` keys | look up `n` keys it lacks, counting any found (0) |
| `walk` | a map of `n` keys | visit every entry in the map's own order, adding up the keys |
| `erase` | a map of `n` keys, refilled each iteration | erase every key, in insertion order |

The Pia cases are in [hash_map.pia](hash_map.pia) and the Rust cases in [hash_map.rs](hash_map.rs). [hash_map.cpp](hash_map.cpp) holds the C++ cases and is compiled once for each C++ program: with no define it uses `std::unordered_map`, with `MICRO_MIX` the same map with Pia's hash, with `MICRO_ABSL` Abseil's map and with `MICRO_ANKERL` ankerl's. Every program links the same Google Benchmark driver, [driver.cc](../driver.cc), and `hash_map_test` checks that every case returns the same value in all six.

Like for like:

- Every map uses its library's default allocator: Pia's is `Pia.Mem.Heap` over mapped pages (ADR 0100), and the others use malloc. Pia hashes a `u32` with SplitMix64's finaliser.
- **The headline C++ row hashes as Pia does** (Dean, 2026-12-07). libstdc++'s `std::hash<uint32_t>` is the identity, and these keys are already a multiplicative hash of `i`, so with its default hash `std::unordered_map` gets well-spread keys for nothing. With a mixing hash the same map's lookups, erases and walk at 4,194,304 keys are 3 to 8 times slower, as its linked nodes are visited in a scattered order. The identity flatters it, so the comparison row, "std, Pia's hash", gives `std::unordered_map` Pia's hash (`Pia.Core.Hash.mix`, SplitMix64's finaliser, `-DMICRO_MIX`). "std" with the identity is kept as a reported row. Abseil and ankerl mix every key with their own hashes, and Rust uses SipHash 1-3: none is an identity, so they keep their defaults.
- Every map starts empty, with no `reserve` and no presizing: Pia's is made with `with_capacity 1`. Every map is freed, and `insert` times the free.

The libraries: Abseil 20260526.0 (Apache 2.0), from the Bazel Central Registry. ankerl::unordered_dense 5.4.0 (MIT), whose two headers are in [third_party/unordered_dense](../../../third_party/unordered_dense). libstdc++ 14. Rust's standard library.

## Results

Measured on main at 626d23a, on a 4-core Intel Xeon at 2.30 GHz cloud container that was shared with other work. The programs were built with `bazel build --config=cloud -c opt`, which uses Bazel's toolchains (clang 19.1.7, rustc 1.89.0) and the flags in [bench/codegen/flags.bzl](../../codegen/flags.bzl).

Time per operation is in nanoseconds: the median of 3 repetitions, each with at least 0.2 s of timed work. Each size ran in its own process. Coefficients of variation were under 10%, except ankerl's erase at 4,194,304 keys (14%) and the Pia-hash `std::unordered_map`'s insert at 1,048,576 and 4,194,304 keys (21% and 17%). The Pia-hash row was measured later the same day, on the same machine and build.

| Case | n | Pia | std, Pia's hash | std | absl | ankerl | Rust |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| insert | 1,000 | 442 | 36 | 30 | 13 | 11 | 23 |
| insert | 65,536 | 282 | 89 | 38 | 25 | 17 | 39 |
| insert | 1,048,576 | 349 | 460 | 117 | 50 | 47 | 66 |
| insert | 4,194,304 | 425 | 613 | 192 | 58 | 62 | 81 |
| lookup_hit | 1,000 | 3.3 | 3.9 | 1.9 | 1.7 | 2.0 | 5.5 |
| lookup_hit | 65,536 | 10.6 | 17.9 | 3.2 | 4.4 | 2.8 | 15.7 |
| lookup_hit | 1,048,576 | 21.9 | 31.7 | 10.1 | 11.4 | 12.8 | 55.4 |
| lookup_hit | 4,194,304 | 57.4 | 57.5 | 19.5 | 24.5 | 18.9 | 79.0 |
| lookup_miss | 1,000 | 2.8 | 4.9 | 2.5 | 2.0 | 1.9 | 6.0 |
| lookup_miss | 65,536 | 14.5 | 27.6 | 3.7 | 2.7 | 2.8 | 7.0 |
| lookup_miss | 1,048,576 | 18.4 | 75.2 | 18.4 | 7.3 | 7.0 | 20.6 |
| lookup_miss | 4,194,304 | 24.8 | 98.1 | 27.9 | 16.6 | 17.9 | 31.0 |
| walk | 1,000 | 1.4 | 1.6 | 1.3 | 1.1 | 0.1 | 0.5 |
| walk | 65,536 | 8.8 | 17.9 | 4.5 | 6.0 | 0.1 | 1.5 |
| walk | 1,048,576 | 9.0 | 104 | 9.3 | 7.5 | 0.6 | 2.0 |
| walk | 4,194,304 | 9.1 | 116 | 14.4 | 6.6 | 0.9 | 4.1 |
| erase | 1,000 | 6.7 | 12.7 | 10.1 | 5.6 | 6.6 | 7.8 |
| erase | 65,536 | 18.4 | 44.0 | 12.6 | 11.9 | 4.3 | 16.0 |
| erase | 1,048,576 | 45.0 | 168 | 38.8 | 38.6 | 27.4 | 56.4 |
| erase | 4,194,304 | 72.8 | 206 | 76.6 | 51.0 | 30.7 | 80.7 |

Instructions per operation were counted under cachegrind (`MICRO_COUNT=1`, `--instr-at-start=no`), over the timed operations only, with a fixed number of iterations. The counts are deterministic.

| Case | n | Pia | std, Pia's hash | std | absl | ankerl | Rust |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| insert | 1,000 | 4,545 | 543 | 496 | 143 | 158 | 299 |
| insert | 65,536 | 4,733 | 563 | 547 | 134 | 150 | 292 |
| lookup_hit | 1,000 | 47 | 35 | 22 | 32 | 37 | 87 |
| lookup_hit | 65,536 | 48 | 34 | 18 | 32 | 37 | 87 |
| lookup_miss | 1,000 | 42 | 41 | 28 | 31 | 35 | 80 |
| lookup_miss | 65,536 | 43 | 39 | 30 | 31 | 35 | 80 |
| walk | 1,000 | 24 | 5 | 5 | 16 | 2 | 12 |
| walk | 65,536 | 24 | 5 | 5 | 16 | 2 | 12 |
| erase | 1,000 | 71 | 184 | 167 | 97 | 73 | 105 |
| erase | 65,536 | 73 | 183 | 162 | 97 | 73 | 105 |

What the numbers say, and the issue filed for each gap:

- **Against `std::unordered_map` with the same hash, Pia is ahead on everything but inserts.** At 4,194,304 keys a hit costs the same (57 ns), and a miss takes a quarter of the time (25 ns against 98), erase a third (73 against 206), and a walk step a thirteenth (9 against 116). With its identity hash the same map looks two to three times faster than this, which is the hash and node order, not the table.
- **Inserts were 5 to 17 times slower, and the cause was one loop.** `room` ran its `probe` 48 times on every insert: once its loop found a free slot it did nothing, but it kept going until the bound ran out. That loop is 93% of the 4,733 instructions per insert above ([#1028](https://github.com/pia-language/pia-lang/issues/1028)). [PR 1041](https://github.com/pia-language/pia-lang/pull/1041) fixes it, bringing an insert to 335 instructions at 1,000 keys and 80 ns at 4,194,304 keys. Its numbers come from this benchmark, and they reach this table with the nightly run once it merges.
- **Abseil and ankerl lead on lookups, by up to 3 times once the table leaves the cache.** Pia runs 1.3 to 1.5 times their instructions. Two leads: a `divq` for `hash % buckets` on every probe, and keys, values and tags kept in three arrays, so a hit touches three cache lines. Rust's SipHash makes its lookups the slowest of all. [#1032](https://github.com/pia-language/pia-lang/issues/1032).
- **The walk runs 24 instructions per entry against ankerl's 2 and absl's 16.** It tests tags one byte at a time, where ankerl walks a dense vector and absl skips empty slots 16 at a time. [#1032](https://github.com/pia-language/pia-lang/issues/1032).
- **Erase is on par.** It runs as few instructions as ankerl's, the fewest of any, because Pia's erase shifts the run back and leaves no tombstones.
- **A Pia map of `u64` values stops growing at about 6.3 million entries.** The default heap's largest block is 128 MiB, and the next table's value array would be 160 MiB, so the insert returns `OutOfMemory` while the machine has memory to spare. The sizes stop at 4,194,304 keys for that reason, rather than 10^7. The C++ and Rust maps reach 10^7 without trouble. [#1030](https://github.com/pia-language/pia-lang/issues/1030).
- At 1,000 keys an insert costs about 160 ns more than at 65,536 keys, though it runs fewer instructions. The likely cause, not yet measured, is making and freeing the heap's tiers, which costs system calls and page faults ([#946](https://github.com/pia-language/pia-lang/issues/946)).

## Build times

Each language's cases, built alone, with the flags above. The driver and Google Benchmark are the same for every language, so they are left out. Measured with `tools/bench/build_times.py --runs 1 --jobs 3` and a `piac` from main (0.1.0+1034), on the same machine, with clang 18.1.3 and rustc 1.97.0:

| Program | Clean build | Rebuild | Flags |
| --- | ---: | ---: | --- |
| Pia, with the 13 library modules it imports | 169 s: 135 s proving, 20 s encoding, 9 s code generation, 4 s front end | 34 s, proofs cached | `piac -O3 --target=x86_64-unknown-linux-gnu --cpu=x86-64-v3` |
| Pia, `hash_map.pia` alone | 8.0 s | 4.3 s | the same |
| C++, `std::unordered_map` with Pia's hash | 0.53 s | | the same, with `-DMICRO_MIX` |
| C++, `std::unordered_map` | 0.41 s | | `clang++ -O3 -ffp-contract=off -fno-stack-protector -fomit-frame-pointer -march=x86-64-v3 -std=c++20 -c` |
| C++, `absl::flat_hash_map` | 2.84 s | | the same, with `-DMICRO_ABSL` |
| C++, `ankerl::unordered_dense` | 0.74 s | | the same, with `-DMICRO_ANKERL` |
| Rust | 1.02 s | | `rustc --edition=2021 --crate-type=staticlib -Copt-level=3 -Cdebuginfo=0 -Ctarget-cpu=x86-64-v3` |

Proving `Pia.Mem.HashMap` is 81 s of Pia's clean build, `Pia.Mem.Heap` 37 s and `Pia.Mem.Slab` 28 s. Abseil's time is for compiling the cases alone: its hash and its other compiled sources are built once by Bazel and are not counted.

## Running it

```sh
bazel build -c opt //bench/micro/hash_map/...
bazel-bin/bench/micro/hash_map/hash_map_absl --benchmark_filter='lookup_hit/.*/65536' --benchmark_repetitions=3
python3 tools/bench/micro_bench.py --only hash_map
MICRO_COUNT=1 valgrind --tool=cachegrind --cache-sim=no --instr-at-start=no \
  bazel-bin/bench/micro/hash_map/hash_map_pia --benchmark_filter='^insert/pia/65536$' --benchmark_min_time=2x
```
