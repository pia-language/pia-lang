# sparse_hash, one operation at a time

`Pia.Mem.SparseHash`'s `flat_sparse_hash_map` against Google's `sparse_hash_map` (sparsehash 2.0.4, BSD 3-clause), the map whose layout it follows: groups of 64 slots, each with a bitmap and a block that holds only its full slots ([ADR 0117](../../../docs/adr/0117-micro-benchmarks-with-google-benchmark-and-pia-bench.md), section 6; [#666](https://github.com/pia-language/pia-lang/issues/666)). The cases and keys are those of [bench/micro/hash_map](../hash_map/README.md): `insert`, `lookup_hit`, `lookup_miss` and `erase`. There is no walk case, because `flat_sparse_hash_map` has no walk yet ([#1034](https://github.com/pia-language/pia-lang/issues/1034)).

The Pia cases are in [sparse_hash.pia](sparse_hash.pia) and the C++ cases in [sparse_hash.cpp](sparse_hash.cpp). Both link the same Google Benchmark driver, and `sparse_hash_test` checks that they return the same values. Each map uses its library's default hash and allocator, starts empty, is not presized, and is freed. Pia's map is on `Pia.Mem.Heap`, and sparsehash's on its realloc-based allocator. `sparse_hash_map` needs a deleted key before it can erase, so every case sets one: `2^32 - 1`, a key that none of the cases use. **The default hashes are not alike.** sparsehash hashes with `std::hash<uint32_t>`, which is the identity, and its table size is a power of two. The keys are `i * 2654435761 mod 2^32`, and for an odd multiplier `key mod 2^k` is a bijection on `i mod 2^k`, so keys `0 .. 2n` all land in different buckets. Every sparsehash hit then probes once, and every miss stops at an empty bucket's bit without hashing anything. Pia mixes each key with SplitMix64 and sees ordinary collisions. Another thread measured sparsehash with Pia's mix as its hasher: misses at 65,536 keys took 25.1 ns rather than 2.7 (Pia: 21.9), and hits 32.0 ns rather than 12.2 (Pia: 13.3). With the same hash on both sides, Pia's sparse map matches or beats sparsehash on lookups and erase. Whether the benchmark should hash alike on both sides is waiting on a decision. sparsehash is fetched from Debian's copy of its release tarball. Its configure script would write `sparseconfig.h`; this benchmark uses the one in [third_party/sparsehash](../../../third_party/sparsehash).

## Results

Measured on main at 626d23a, on the same 4-core Intel Xeon at 2.30 GHz as `hash_map`, built with `bazel build --config=cloud -c opt` (clang 19.1.7, the flags in [bench/codegen/flags.bzl](../../codegen/flags.bzl)). Times are in ns per operation, the median of 3 repetitions of at least 0.2 s each. Instructions are counted under cachegrind over the timed operations only. Coefficients of variation were under 10%, except Pia's lookup_hit at 1,048,576 keys (21%) and both lookups at 4,194,304 keys (11%).

| Case | n | Pia ns | sparsehash ns | Pia instructions | sparsehash instructions |
| --- | ---: | ---: | ---: | ---: | ---: |
| insert | 1,000 | 2,878 | 87 | 19,088 | 1,726 |
| insert | 65,536 | 2,615 | 131 | 19,148 | 1,891 |
| insert | 1,048,576 | 2,881 | 213 | | |
| insert | 4,194,304 | 3,005 | 530 | | |
| lookup_hit | 1,000 | 7.2 | 8.7 | 84 | 182 |
| lookup_hit | 65,536 | 12.6 | 9.7 | 86 | 182 |
| lookup_hit | 1,048,576 | 29.0 | 38.4 | | |
| lookup_hit | 4,194,304 | 86.6 | 70.3 | | |
| lookup_miss | 1,000 | 6.1 | 2.2 | 75 | 51 |
| lookup_miss | 65,536 | 20.2 | 2.3 | 79 | 51 |
| lookup_miss | 1,048,576 | 37.4 | 2.4 | | |
| lookup_miss | 4,194,304 | 74.8 | 5.5 | | |
| erase | 1,000 | 29.0 | 12.9 | 191 | 279 |
| erase | 65,536 | 40.8 | 14.6 | 195 | 279 |
| erase | 1,048,576 | 85.0 | 34.9 | | |
| erase | 4,194,304 | 166.1 | 117.6 | | |

What the numbers say, and the issue filed for each gap:

- **An insert costs 6 to 33 times sparsehash's time, at about 19,100 instructions.** 30% of that is `room` probing 48 times on every insert, the same loop as the dense map's ([#1028](https://github.com/pia-language/pia-lang/issues/1028)). About 61% is copying the map's record, roughly 6.7 KB, into and out of the out-of-line `insert` and `room` on every call ([#1021](https://github.com/pia-language/pia-lang/issues/1021)).
- **Hits are on par.** They run half of sparsehash's instructions, and their times are within 30% of sparsehash's either way.
- **A miss costs 9 to 14 times sparsehash's time, with only 1.5 times its instructions, and erase 1.4 to 2.8 times.** Most of this comes from the identity hash above: with Pia's mix as its hasher, sparsehash's misses and erases take as long as Pia's or longer ([#1033](https://github.com/pia-language/pia-lang/issues/1033)).
- **The map fails at 10,000,000 keys** on the default heap, as the dense map does past about 6.3 million ([#1030](https://github.com/pia-language/pia-lang/issues/1030)). The sizes stop at 4,194,304 keys.

## Build times

Each language's cases, built alone, with the flags above. The driver and Google Benchmark are the same for every language, so they are left out. Measured with `tools/bench/build_times.py --runs 1 --jobs 3` and a `piac` from main (0.1.0+1034), on the same machine, with clang 18.1.3 and rustc 1.97.0:

| Program | Clean build | Rebuild | Flags |
| --- | ---: | ---: | --- |
| Pia, with the 12 library modules it imports | 301 s: 229 s proving, 37 s encoding, 32 s code generation, 3 s front end | 72 s, proofs cached | `piac -O3 --target=x86_64-unknown-linux-gnu --cpu=x86-64-v3` |
| Pia, `sparse_hash.pia` alone | 19.7 s | 13.1 s | the same |
| C++, `sparse_hash_map` | 1.09 s | | `clang++ -O3 -ffp-contract=off -fno-stack-protector -fomit-frame-pointer -march=x86-64-v3 -std=c++20 -c` |

Proving `Pia.Mem.SparseHash` is 203 s of Pia's clean build.

## Running it

```sh
bazel build -c opt //bench/micro/sparse_hash/...
python3 tools/bench/micro_bench.py --only sparse_hash
```
