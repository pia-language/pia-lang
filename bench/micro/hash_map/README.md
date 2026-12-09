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
- **The headline C++ row hashes as Pia does** (Dean, 2026-12-07). libstdc++'s `std::hash<uint32_t>` is the identity, and these keys are already a multiplicative hash of `i`, so with its default hash `std::unordered_map` gets well-spread keys for nothing. With a mixing hash the same map's lookups, erases and walk at 4,194,304 keys are 2.5 to 9 times slower, as its linked nodes are visited in a scattered order. The identity flatters it, so the comparison row, "std, Pia's hash", gives `std::unordered_map` Pia's hash (`Pia.Core.Hash.mix`, SplitMix64's finaliser, `-DMICRO_MIX`). "std" with the identity is kept as a reported row. Abseil and ankerl mix every key with their own hashes, and Rust uses SipHash 1-3: none is an identity, so they keep their defaults.
- Every map starts empty, with no `reserve` and no presizing: Pia's is made with `with_capacity 1`. Every map is freed, and `insert` times the free.

The libraries: Abseil 20260526.0 (Apache 2.0), from the Bazel Central Registry. ankerl::unordered_dense 5.4.0 (MIT), whose two headers are in [third_party/unordered_dense](../../../third_party/unordered_dense). libstdc++ 14. Rust's standard library.

## Results

Measured on main at e610c89, with the heap fix of PR 1071 ([#1069](https://github.com/pia-language/pia-lang/issues/1069)), on a 4-core Intel Xeon at 2.30 GHz cloud container shared with other work. The programs were built with `bazel build --config=cloud -c opt`, which uses Bazel's toolchains (clang 19.1.7, rustc 1.89.0) and the flags in [bench/codegen/flags.bzl](../../codegen/flags.bzl).

Time per operation is in nanoseconds: the median of 3 repetitions, each with at least 0.2 s of timed work. Each size ran in its own process. The container was noisy: coefficients of variation were up to 30% for some cases at 1,048,576 keys and above, most of all for the Pia-hash `std::unordered_map`, so read differences under about 1.3 times at those sizes as ties.

| Case | n | Pia | std, Pia's hash | std | absl | ankerl | Rust |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| insert | 1,000 | 342 | 44.0 | 31.7 | 14.3 | 11.6 | 24.7 |
| insert | 65,536 | 70.0 | 163 | 35.2 | 29.5 | 15.4 | 42.6 |
| insert | 1,048,576 | 123 | 450 | 141 | 53.8 | 47.0 | 81.5 |
| insert | 4,194,304 | 117 | 900 | 194 | 68.4 | 71.0 | 90.2 |
| insert | 10,000,000 | 118 | 968 | 251 | 70.1 | 109 | 112 |
| lookup_hit | 1,000 | 3.5 | 4.3 | 2.1 | 3.3 | 2.5 | 6.6 |
| lookup_hit | 65,536 | 10.7 | 21.1 | 4.0 | 4.5 | 2.9 | 18.3 |
| lookup_hit | 1,048,576 | 58.8 | 66.3 | 18.5 | 17.4 | 11.6 | 79.8 |
| lookup_hit | 4,194,304 | 63.3 | 67.3 | 26.0 | 25.6 | 27.9 | 92.0 |
| lookup_hit | 10,000,000 | 83.8 | 79.3 | 25.9 | 29.2 | 35.6 | 115 |
| lookup_miss | 1,000 | 2.7 | 5.3 | 2.6 | 2.1 | 1.8 | 6.2 |
| lookup_miss | 65,536 | 13.5 | 43.8 | 5.6 | 2.8 | 3.0 | 7.3 |
| lookup_miss | 1,048,576 | 18.7 | 95.8 | 22.0 | 5.9 | 8.7 | 18.6 |
| lookup_miss | 4,194,304 | 30.7 | 106 | 32.0 | 16.2 | 30.6 | 23.8 |
| lookup_miss | 10,000,000 | 40.3 | 142 | 36.0 | 26.5 | 40.4 | 29.1 |
| walk | 1,000 | 4.8 | 3.2 | 1.6 | 1.4 | 0.1 | 0.5 |
| walk | 65,536 | 4.6 | 44.5 | 3.9 | 6.5 | 0.2 | 1.3 |
| walk | 1,048,576 | 5.3 | 132 | 10.4 | 7.3 | 0.7 | 1.9 |
| walk | 4,194,304 | 6.4 | 188 | 19.9 | 7.5 | 1.6 | 4.8 |
| walk | 10,000,000 | 6.4 | 127 | 22.8 | 5.6 | 1.7 | 4.9 |
| erase | 1,000 | 7.8 | 14.9 | 11.0 | 6.8 | 6.6 | 9.7 |
| erase | 65,536 | 21.6 | 55.8 | 12.7 | 10.6 | 5.6 | 31.8 |
| erase | 1,048,576 | 51.9 | 195 | 54.8 | 46.4 | 28.9 | 94.3 |
| erase | 4,194,304 | 88.1 | 340 | 93.1 | 57.4 | 61.2 | 139 |
| erase | 10,000,000 | 109 | 292 | 75.6 | 79.7 | 64.9 | 78.8 |

Instructions per operation were counted under cachegrind (`MICRO_COUNT=1`, `--instr-at-start=no`), over the timed operations only, with a fixed number of iterations. The counts are deterministic.

| Case | n | Pia | std, Pia's hash | std | absl | ankerl | Rust |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| insert | 1,000 | 365 | 543 | 496 | 143 | 158 | 299 |
| insert | 65,536 | 281 | 563 | 547 | 134 | 150 | 292 |
| lookup_hit | 1,000 | 50 | 35 | 22 | 32 | 37 | 87 |
| lookup_hit | 65,536 | 50 | 34 | 18 | 32 | 37 | 87 |
| lookup_miss | 1,000 | 46 | 41 | 28 | 31 | 35 | 80 |
| lookup_miss | 65,536 | 46 | 39 | 30 | 31 | 35 | 80 |
| walk | 1,000 | 34 | 5 | 5 | 16 | 2 | 12 |
| walk | 65,536 | 34 | 5 | 5 | 16 | 2 | 12 |
| erase | 1,000 | 87 | 184 | 167 | 97 | 73 | 105 |
| erase | 65,536 | 86 | 183 | 162 | 97 | 73 | 105 |

What the numbers say, and the issue filed for each gap:

- **Against `std::unordered_map` with the same hash, Pia is ahead on everything but hits, from 65,536 keys up.** At 10,000,000 keys an insert takes 118 ns against 968, a miss 40 against 142, an erase 109 against 292 and a walk step 6.4 against 127, and a hit costs about the same (84 against 79). With its identity hash the same map looks two to six times faster than this, which is the hash and node order, not the table.
- **Inserts are now in the others' range.** `room` used to run its `probe` 48 times on every insert ([#1028](https://github.com/pia-language/pia-lang/issues/1028)); with [PR 1041](https://github.com/pia-language/pia-lang/pull/1041) an insert runs 281 instructions at 65,536 keys, fewer than `std::unordered_map` or Rust, and at 10,000,000 keys it takes 118 ns, beside Rust's 112 and ankerl's 109, behind Abseil's 70.
- **Small maps cost too much to make.** At 1,000 keys an insert, which includes making and freeing the map, takes 342 ns against 70 ns at 65,536 keys, with about the same instructions. A map makes three heaps of four tiers each, so making and freeing one costs about 96 `mmap` and `munmap` calls, where the C++ maps call malloc ([#1072](https://github.com/pia-language/pia-lang/issues/1072)).
- **Abseil and ankerl lead on hits, by 2.5 to 3 times from 4,194,304 keys up in the table above.** Most of that was not the layout. `probe` stopped its loop with a flag, which compiled to an exit index computed from the last key compare, so the value's load waited for the key's cache miss: two misses in a row per hit. With the stop in the loop's test (#1032), on a 4-core Xeon at 2.10 GHz, hits at 10,000,000 keys take 60 ns instead of 83, erases 92 instead of 124, and inserts 100 instead of 123; Abseil and ankerl take 36 and 37 ns a hit there, so the gap is now 1.7 times. A C model of keys and values in one array (two cache lines a hit instead of three) gained about a tenth on hits and lost a quarter on misses. The compiler side of the flag shape is [#1164](https://github.com/pia-language/pia-lang/issues/1164). Rust's SipHash makes its lookups the slowest of all. [#1032](https://github.com/pia-language/pia-lang/issues/1032).
- **The walk is on par with Abseil's.** Since [PR 1058](https://github.com/pia-language/pia-lang/pull/1058) it tests eight tags at a time: 6.4 ns an entry at 10,000,000 keys against Abseil's 5.6, though ankerl, which walks a dense vector, takes 1.7 ([#1032](https://github.com/pia-language/pia-lang/issues/1032)).
- **Erase runs the fewest instructions but one** (87, against ankerl's 73), because Pia's erase shifts the run back and leaves no tombstones; at 10,000,000 keys its time is within the noise of std's, Abseil's and Rust's.
- **Every map reaches 10^7 keys.** Pia's used to stop at about 6.3 million entries, at the default heap's 128 MiB largest block ([#1030](https://github.com/pia-language/pia-lang/issues/1030), fixed by [PR 1052](https://github.com/pia-language/pia-lang/pull/1052)). Running this benchmark at 10^7 found that closing a heap on Linux left part of each tier mapped, so after a few thousand maps the process ran out of mappings and `erase` at 1,000 keys failed ([#1069](https://github.com/pia-language/pia-lang/issues/1069), fixed by [PR 1071](https://github.com/pia-language/pia-lang/pull/1071); these numbers were taken with that fix).

## Build times

Each language's cases, built alone, with the flags above. The driver and Google Benchmark are the same for every language, so they are left out. Measured with `tools/bench/build_times.py --runs 1 --jobs 3` and a `piac` built from main at e610c89, on the same machine, with clang 18.1.3 and rustc 1.97.0:

| Program | Clean build | Rebuild | Flags |
| --- | ---: | ---: | --- |
| Pia, with the 13 library modules it imports | 234 s: 175 s proving, 29 s encoding, 27 s code generation, 4 s front end | 59 s, proofs cached | `piac -O3 --target=x86_64-unknown-linux-gnu --cpu=x86-64-v3` |
| Pia, `hash_map.pia` alone | 14.6 s | 5.8 s | the same |
| C++, `std::unordered_map` with Pia's hash | 0.34 s | | the same, with `-DMICRO_MIX` |
| C++, `std::unordered_map` | 0.85 s | | `clang++ -O3 -ffp-contract=off -fno-stack-protector -fomit-frame-pointer -march=x86-64-v3 -std=c++20 -c` |
| C++, `absl::flat_hash_map` | 2.24 s | | the same, with `-DMICRO_ABSL` |
| C++, `ankerl::unordered_dense` | 1.10 s | | the same, with `-DMICRO_ANKERL` |
| Rust | 0.91 s | | `rustc --edition=2021 --crate-type=staticlib -Copt-level=3 -Cdebuginfo=0 -Ctarget-cpu=x86-64-v3` |

Proving `Pia.Mem.HashMap` is 92 s of Pia's clean build, `Pia.Mem.Heap` 60 s and `Pia.Mem.Slab` 52 s, up from 81, 37 and 28 s at 626d23a ([#1077](https://github.com/pia-language/pia-lang/issues/1077)). The C++ times are single runs of builds under a second, so their order is noise. Abseil's time is for compiling the cases alone: its hash and its other compiled sources are built once by Bazel and are not counted.

## Running it

```sh
bazel build -c opt //bench/micro/hash_map/...
bazel-bin/bench/micro/hash_map/hash_map_absl --benchmark_filter='lookup_hit/.*/65536' --benchmark_repetitions=3
python3 tools/bench/micro_bench.py --only hash_map
MICRO_COUNT=1 valgrind --tool=cachegrind --cache-sim=no --instr-at-start=no \
  bazel-bin/bench/micro/hash_map/hash_map_pia --benchmark_filter='^insert/pia/65536$' --benchmark_min_time=2x
```
