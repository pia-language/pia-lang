# heap, the default heap's take and give

`Pia.Mem.Heap`'s `take` and `give`, the allocator every container uses by default, against glibc's `malloc` and `free` from C++ and from Rust's global allocator ([#1153](https://github.com/pia-language/pia-lang/issues/1153)). Each case does `n` = 1,000 operations an iteration at one block size, one in each of the heap's tiers: 64 B, 4 KiB, 64 KiB and 1 MiB, the last past glibc's first mmap threshold.

| Case | Timed, n operations an iteration |
| --- | --- |
| `pair_<size>` | take a block, write its first byte, give it back |
| `swap_<size>` | take two blocks, write both, give the first back before the second (one operation is the pair) |
| `default_64` | `pair_64` on `u8`'s default heap, `Pia.Mem.Heap.global u8`, which a container that names no allocator uses |
| `box` | make a box of a `u64`, read it back and free it: `Pia.Mem.Box.make` and `unbox` against `new` and `delete`, and Rust's `Box` |

The Pia side makes one heap with the clock paused and closes it after; `heap_test` checks that every case returns the same value in all three languages.

## Results

Measured on a 4-core Intel Xeon at 2.10 GHz cloud container, shared with other work, with programs built by `bazel build -c opt` (flags in [bench/codegen/flags.bzl](../../codegen/flags.bzl)). Time per operation is in nanoseconds, the median of 3 repetitions of at least 0.2 s; instructions per operation are cachegrind's.

"Before" is main at 3246f12, where `give` released a freed block of whole 16 KiB pages to the system every time, so a take and give of 64 KiB or more paid for an `madvise` and a page fault. "After" keeps up to 4 MiB of freed pages per heap and releases past that ([ADR 0100](../../../docs/adr/0100-freeing-allocators.md), section 8a, Dean 2026-12-11).

| Case | Pia before | Pia after | C++ | Rust | Pia instructions after | C++ instructions |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| pair_64 | 38 | 38 | 8.8 | 11.2 | 359 | 144 |
| pair_4k | 39 | 39 | 31.3 | 34.2 | 382 | 601 |
| pair_64k | 1,634 | 44 | 18.4 | 20.2 | 422 | 393 |
| pair_1m | 1,655 | 42 | 16.8 | 19.8 | 428 | 369 |
| swap_64 | 68 | 80 | 16.4 | 21.7 | 833 | 287 |
| swap_4k | 68 | 80 | 64.1 | 70.2 | 877 | 1,213 |
| swap_64k | 3,186 | 88 | 38.5 | 42.4 | 956 | 803 |
| swap_1m | 3,458 | 89 | 5,205 | 5,457 | 985 | 1,257 |

"Before" was measured with an earlier shape of the cases (one block size an iteration's `n`), so its swap rows are per pair from that run. glibc maps 1 MiB blocks on their own until a free raises its threshold, which the swap case never lets happen, so malloc pays an `mmap` and `munmap` per block there.

About 140 instructions of every Pia operation are the caller copying the heap's record back out of the block it passes by reference after each call, not the heap's own work (`take` is about 126 instructions, `give` about 89); that copy is the next thing to cut.

### Giving idle memory back

Since [#1258](https://github.com/pia-language/pia-lang/issues/1258) the heap also releases idle pages of blocks under 16 KiB, keeping 1 MiB of them warm for each of its two small tiers. These cases never leave that budget, so they show what the bookkeeping costs when nothing is released. Both sides were built the same way and run in turn on a shared 4-core cloud container, the best of 3 runs in nanoseconds:

| Case | Before | After |
| --- | ---: | ---: |
| pair_64 | 25.5 | 27.6 |
| pair_4k | 26.3 | 27.3 |
| pair_64k | 28.2 | 28.6 |
| pair_1m | 26.9 | 29.5 |
| swap_64 | 33.7 | 35.8 |
| swap_4k | 33.8 | 39.2 |
| swap_64k | 40.4 | 43.1 |
| swap_1m | 41.3 | 44.9 |

`pair_64` went from about 229 to 295 instructions, most likely the ten words the queues add to the record that is copied around each call. A program past the budget pays for the system calls too: [ADR 0120](../../../docs/adr/0120-one-default-heap-per-type-in-module-state.md), section 4a, has that curve.

### Heaps held in statics

A type's default heap and its object cache are each one static record of about sixty words. Until [#1862](https://github.com/pia-language/pia-lang/issues/1862) a call that took one was given a copy, and the copy was stored back after it, whenever the caller branched on the call's result, as every caller of `take` does. The compiler now follows those branches and lets the call work on the static itself ([Codegen](../../../docs/codegen.md)). Both sides were built the same way and run one after the other on a 4-core Intel Xeon at 2.10 GHz cloud container, the median of 3 repetitions:

| Case | Before, ns | After, ns | C++, ns | Rust, ns | Before, instructions | After, instructions | C++ | Rust |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| box | 105.9 | 50.7 | 17.7 | 15.9 | 589 | 278 | 176 | 159 |
| default_64 | 72.1 | 29.3 | 7.0 | 9.5 | 806 | 280 | 144 | 162 |

The two rows were measured in different sessions, `default_64` as the median of 5 repetitions when its own change was made, so compare each with its own row only. The times vary by about a quarter between runs on this shared machine; the instructions do not vary, and the other cases' did not change. `default_64`'s calls reach the module that owns the heap, whose interface says that `take` and `give` touch no static ([#1840](https://github.com/pia-language/pia-lang/issues/1840)).

### A word of free blocks

Since [#1300](https://github.com/pia-language/pia-lang/issues/1300) a heap made with `Pia.Mem.Heap.make` keeps a word of free blocks of its smallest tier, as each thread's default heaps already did ([ADR 0132](../../../docs/adr/0132-types-share-spans-through-one-span-pool.md), section 7). When the word is empty, `take` asks the tier for every free block of one span at once. After that it hands out the word's blocks with a count of trailing zeros, and `give` puts a block of that span back with one `or`, so neither walks the tier's books. `trim` and `close` give the word back. Both sides were built the same way and run one after the other on a 4-core Intel Xeon at 2.10 GHz cloud container, the median of 3 repetitions:

| Case | Before, ns | After, ns | C++, ns | Rust, ns | Before, instructions | After, instructions | C++ | Rust |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| pair_64 | 31.0 | 6.1 | 8.8 | 11.3 | 293 | 120 | 144 | 162 |
| swap_64 | 41.0 | 13.3 | 16.3 | 22.7 | 498 | 250 | 287 | 326 |
| pair_4k | 32.3 | 24.9 | 30.8 | 35.1 | 284 | 288 | 601 | 619 |
| pair_1m | 31.6 | 32.1 | 17.7 | 20.8 | 317 | 321 | 369 | 387 |

Splitting `take` into a helper for each tier (#2497) moved the checks: pair_64 now does 123 instructions and swap_64 256, and the larger tiers do no more than before the word. With the same `piac`, the proof cost of `Pia.Mem.Heap` rose from 151M to 169M, and it takes about 98 s to prove with three jobs.

## Build times

On the same kind of machine, with `tools/bench/build_times.py --runs 1` and a `piac` from the branch that added the `default_64` and `box` cases, in seconds. Pia's clean build proves the nine library modules the cases import, `Pia.Mem.Heap` in 194 s of it; the full table is on [Build times](../../../docs/build-times.md).

| Program | Clean build | Front end | Encoding | Proving | Code generation | Rebuild |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Pia | 242.72 | 37.01 | 35.35 | 158.16 | 12.20 | 31.15 |
| C++ | 0.27 | | | | | 0.27 |
| Rust | 1.56 | | | | | 1.56 |
