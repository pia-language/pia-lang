# rope, one operation at a time

Text that arrives in pieces, as network buffers do, kept in a rope ([ADR 0133](../../../docs/adr/0133-ropes-of-page-sized-leaves.md) step 4, [#1141](https://github.com/pia-language/pia-lang/issues/1141)): `Pia.Text.Rope` beside `absl::Cord` and a rope written the same way in Rust ([ADR 0117](../../../docs/adr/0117-micro-benchmarks-with-google-benchmark-and-pia-bench.md), section 6).

The text is n bytes appended in 64-byte pieces. Piece `k` is 64 lowercase letters spelled from `k`, except that the last piece ends in a 16-byte needle of digits, `0123456789012345`, which nothing else holds. Every program spells the same text, and `rope_test` checks that all three return the same values.

| Case | Built with the clock paused | Timed, per item |
| --- | --- | --- |
| `build` | nothing | n bytes appended to an empty rope in 64-byte pieces, then the rope is freed; per byte |
| `read` | the rope | n reads of one byte, at offset `i * 2654435761 mod n`; per read |
| `find` | the rope | the needle searched for from the start, found at the very end; per byte searched |
| `copy` | the rope | the whole rope copied out into a 64 KiB window, a window at a time; per byte copied |

The Pia cases are in [rope.pia](rope.pia). Its rope keeps 4 KiB leaves (`empty_with ... 12`), each a `Pia.Text.String.string` in a `Pia.Mem.OwnedVec` spine, with the spine and the leaves' bytes on two `Pia.Mem.Heap`s. `read` is `Pia.Text.Rope.at`, `find` is `Pia.Text.Rope.find`, and `copy` is `Pia.Text.Rope.copy`. [rope.cpp](rope.cpp) is the same cases on `absl::Cord`: `Append`, `operator[]`, `Find`, and its `Chunks` copied into the window. [rope.rs](rope.rs) is a `Vec<Vec<u8>>` of 4 KiB leaves, the same design as Pia's, with no crates: append fills the last leaf and then starts a new one, a read is a shift and a mask, find compares the needle at each offset, and copy copies a leaf's run at a time.

Like for like:

- **Every rope starts empty, is not presized, and is freed.** `build` frees each rope inside the timed loop that made it; the other cases free theirs after the clock stops.
- **Pia's rope uses its own heaps over mapped pages; the others use malloc.** `absl::Cord` also chooses its own chunk sizes (flats of up to 4 KiB by default) and keeps a balanced tree of them, where the Pia and Rust ropes keep a flat spine of same-size leaves.
- **Search skims a leaf at a time in Pia and compares at each offset in Rust.** `Pia.Text.Rope.find` looks for the needle's first byte in each leaf's bytes, lent as a slice from the leaf's start, with `Pia.Text.String.seek`, a proved memchr in plain Pia that compares 128 bytes a vector at a time, and compares the needle only there. `absl::Cord::Find` searches each chunk with `string_view::find`, which skips to candidates with glibc's `memchr` ([#1563](https://github.com/pia-language/pia-lang/issues/1563)).

## Results

Measured at the commit that added this package, on a 4-core Intel Xeon at 2.30 GHz cloud container shared with other work. The programs were built with `bazel build --config=cloud -c opt`, with the flags in [bench/codegen/flags.bzl](../../codegen/flags.bzl). Each figure is nanoseconds per item, the median of 3 repetitions.

| Case | n | Pia | absl::Cord | Rust |
| --- | ---: | ---: | ---: | ---: |
| build | 65,536 | 1.331 | 0.904 | 0.822 |
| build | 1,048,576 | 0.925 | 1.040 | 0.924 |
| build | 16,777,216 | 1.582 | 1.079 | 1.137 |
| read | 65,536 | 3.144 | 8.299 | 2.948 |
| read | 1,048,576 | 2.756 | 11.300 | 2.701 |
| read | 16,777,216 | 10.415 | 125.003 | 8.360 |
| find | 65,536 | 0.013 | 0.019 | 0.997 |
| find | 1,048,576 | 0.013 | 0.017 | 0.962 |
| find | 16,777,216 | 0.045 | 0.045 | 1.140 |
| copy | 65,536 | 0.024 | 0.029 | 0.026 |
| copy | 1,048,576 | 0.024 | 0.023 | 0.025 |
| copy | 16,777,216 | 0.042 | 0.057 | 0.039 |

Same-size leaves make a read a shift and a mask: Pia reads within 25% of Rust, and up to 12 times faster than `absl::Cord`, whose `operator[]` walks its tree. Building and copying are level with the others at every size, except for building the smallest and largest ropes, where Pia's heap takes more time than malloc to make room. Search is level with `absl::Cord`, and faster in ropes that fit in cache, since both skim with vector compares; it is 25 to 75 times faster than Rust's compare at each offset. The find rows were measured again when `seek` landed ([#1563](https://github.com/pia-language/pia-lang/issues/1563)), on a 4-core Intel Xeon at 2.10 GHz; on that machine the byte-at-a-time skim before it took 0.332, 0.333 and 0.806 ns per byte.

## Build times

The cases alone, compiled once on the same machine with `tools/bench/build_times.py --runs 1`: Pia with a `piac` built from this commit, proving each library module it imports with `--jobs=3`; clang 18.1.3 and rustc 1.97.0 with the flags in [docs/build-times.md](../../../docs/build-times.md#micro-benchmarks). Abseil and the Rust standard library are prebuilt, as Bazel builds them once.

| Program | Clean build (s) | Split | Rebuild (s) |
| --- | ---: | --- | ---: |
| Pia | 248.2 | front end 17.3, encoding 19.6, proving 203.2, code generation 8.6 | 45.1 |
| C++, `absl::Cord` | 3.0 | | 3.0 |
| Rust | 0.7 | | 0.7 |

Proving the 15 library modules the cases import is most of the clean build: `Pia.Mem.Heap` takes 166 s, `Pia.Text.Rope` 35 s and `Pia.Mem.Slab` 24 s. `rope.pia` itself builds in 7.4 s, or 5.4 s with its proofs cached.
