# sparse_hash, one operation at a time

`Pia.Mem.SparseHash`'s `flat_sparse_hash_map` against Google's `sparse_hash_map` (sparsehash 2.0.4, BSD 3-clause), the map whose layout it follows: groups of 64 slots, each with a bitmap and a block that holds only its full slots ([ADR 0117](../../../docs/adr/0117-micro-benchmarks-with-google-benchmark-and-pia-bench.md), section 6; [#666](https://github.com/pia-language/pia-lang/issues/666)). The cases and keys are those of [bench/micro/hash_map](../hash_map/README.md): `insert`, `lookup_hit`, `lookup_miss` and `erase`. There is no walk case, because `flat_sparse_hash_map` has no walk yet ([#1034](https://github.com/pia-language/pia-lang/issues/1034)).

The Pia cases are in [sparse_hash.pia](sparse_hash.pia) and the C++ cases in [sparse_hash.cpp](sparse_hash.cpp), compiled once with Pia's hash (`MICRO_MIX`) and once with `std::hash`. All three programs link the same Google Benchmark driver, and `sparse_hash_test` checks that they return the same values. Each map uses its library's default allocator, starts empty, is not presized, and is freed. Pia's map is on `Pia.Mem.Heap`, and sparsehash's on its realloc-based allocator. `sparse_hash_map` needs a deleted key before it can erase, so every case sets one: `2^32 - 1`, a key that none of the cases use. **The comparison row hashes as Pia does** (Dean, 2026-12-07). sparsehash's default, `std::hash<uint32_t>`, is the identity, and its table size is a power of two. The keys are `i * 2654435761 mod 2^32`, and for an odd multiplier `key mod 2^k` is a bijection on `i mod 2^k`, so keys `0 .. 2n` all land in different buckets: every hit probes once, and every miss stops at an empty bucket's bit without hashing anything. Pia mixes each key with SplitMix64 and sees ordinary collisions. So the comparison row gives sparsehash Pia's hash (`-DMICRO_MIX`), and sparsehash with its identity hash is kept as a reported row. sparsehash is fetched from Debian's copy of its release tarball. Its configure script would write `sparseconfig.h`; this benchmark uses the one in [third_party/sparsehash](../../../third_party/sparsehash).

## Results

Measured on main at e610c89, with the heap fix in the same PR ([#1069](https://github.com/pia-language/pia-lang/issues/1069)), on the same 4-core Intel Xeon at 2.30 GHz as `hash_map`, built with `bazel build --config=cloud -c opt` (clang 19.1.7, the flags in [bench/codegen/flags.bzl](../../codegen/flags.bzl)). Times are in ns per operation, the median of 3 repetitions of at least 0.2 s each. Instructions are counted under cachegrind over the timed operations only. The container was noisy: coefficients of variation were up to 44% (sparsehash's hits at 1,048,576 keys) and above 10% for about a third of the cases, so read differences under about 1.3 times as ties.

| Case | n | Pia ns | sparsehash, Pia's hash, ns | sparsehash ns | Pia instructions | sparsehash, Pia's hash, instructions | sparsehash instructions |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| insert | 1,000 | 543 | 140 | 120 | 1,480 | 1,756 | 1,731 |
| insert | 65,536 | 166 | 196 | 137 | 1,016 | 1,850 | 1,895 |
| insert | 1,048,576 | 252 | 247 | 322 |  |  |  |
| insert | 4,194,304 | 334 | 436 | 608 |  |  |  |
| insert | 10,000,000 | 354 | 557 | 559 |  |  |  |
| lookup_hit | 1,000 | 7.5 | 18.4 | 8.4 | 84 | 276 | 182 |
| lookup_hit | 65,536 | 13.1 | 29.2 | 9.6 | 86 | 278 | 182 |
| lookup_hit | 1,048,576 | 55.5 | 75.7 | 55.5 |  |  |  |
| lookup_hit | 4,194,304 | 103 | 159 | 96.2 |  |  |  |
| lookup_hit | 10,000,000 | 129 | 145 | 87.1 |  |  |  |
| lookup_miss | 1,000 | 6.6 | 7.5 | 2.3 | 76 | 113 | 51 |
| lookup_miss | 65,536 | 20.7 | 22.8 | 3.4 | 80 | 120 | 51 |
| lookup_miss | 1,048,576 | 46.4 | 49.3 | 2.7 |  |  |  |
| lookup_miss | 4,194,304 | 80.7 | 87.4 | 7.3 |  |  |  |
| lookup_miss | 10,000,000 | 195 | 102 | 30.9 |  |  |  |
| erase | 1,000 | 32.3 | 27.2 | 13.3 | 191 | 344 | 279 |
| erase | 65,536 | 43.8 | 34.7 | 32.6 | 194 | 347 | 279 |
| erase | 1,048,576 | 108 | 121 | 46.0 |  |  |  |
| erase | 4,194,304 | 198 | 145 | 106 |  |  |  |
| erase | 10,000,000 | 283 | 187 | 153 |  |  |  |

What the numbers say, and the issue filed for each gap:

- **With the same hash, Pia's lookups match or beat sparsehash's up to 4,194,304 keys.** A hit takes 103 ns against 159 at 4,194,304 keys, and 13.1 against 29.2 at 65,536 keys with less than a third of the instructions; a miss takes 81 against 87. With its identity hash, sparsehash's misses look 10 times faster. That gap came from the hash, not the table, and [#1033](https://github.com/pia-language/pia-lang/issues/1033), filed for it, was closed as an artifact of the benchmark.
- **At 10,000,000 keys Pia's misses take twice sparsehash's time** (195 ns against 102), and its erases 1.5 times (283 against 187), though at 65,536 keys a miss runs 80 instructions to sparsehash's 120. The gap is memory, not instructions ([#1073](https://github.com/pia-language/pia-lang/issues/1073)).
- **Inserts match or beat sparsehash's from 65,536 keys up**, at 1,016 instructions against 1,850, and at 10,000,000 keys take 354 ns against 557. They used to cost 6 to 21 times sparsehash's time, at about 19,100 instructions: `room` probed 48 times on every insert ([#1028](https://github.com/pia-language/pia-lang/issues/1028), fixed by [PR 1041](https://github.com/pia-language/pia-lang/pull/1041)), and the map's 6.7 KB record was copied into and out of every out-of-line call ([#1021](https://github.com/pia-language/pia-lang/issues/1021), fixed by [PR 1024](https://github.com/pia-language/pia-lang/pull/1024)).
- **A small map costs too much to make**: at 1,000 keys an insert, which includes making and freeing the map, takes 543 ns against 166 at 65,536 keys. Making and freeing the map's heaps costs about a hundred `mmap` and `munmap` calls ([#1072](https://github.com/pia-language/pia-lang/issues/1072)).
- **The map reaches 10^7 keys** now that the default heap maps blocks over 128 MiB on their own ([#1030](https://github.com/pia-language/pia-lang/issues/1030), [PR 1052](https://github.com/pia-language/pia-lang/pull/1052)).

## Build times

Each language's cases, built alone, with the flags above. The driver and Google Benchmark are the same for every language, so they are left out. Measured with `tools/bench/build_times.py --runs 1 --jobs 3` and a `piac` built from main at e610c89, on the same machine, with clang 18.1.3 and rustc 1.97.0:

| Program | Clean build | Rebuild | Flags |
| --- | ---: | ---: | --- |
| Pia, with the 12 library modules it imports | 411 s: 317 s proving, 56 s encoding, 35 s code generation, 4 s front end | 94 s, proofs cached | `piac -O3 --target=x86_64-unknown-linux-gnu --cpu=x86-64-v3` |
| Pia, `sparse_hash.pia` alone | 21.5 s | 12.2 s | the same |
| C++, `sparse_hash_map` with Pia's hash | 1.19 s | | the same, with `-DMICRO_MIX` |
| C++, `sparse_hash_map` | 1.09 s | | `clang++ -O3 -ffp-contract=off -fno-stack-protector -fomit-frame-pointer -march=x86-64-v3 -std=c++20 -c` |

Proving `Pia.Mem.SparseHash` is 259 s of Pia's clean build, up from 203 s at 626d23a ([#1077](https://github.com/pia-language/pia-lang/issues/1077)).

## Running it

```sh
bazel build -c opt //bench/micro/sparse_hash/...
python3 tools/bench/micro_bench.py --only sparse_hash
```
