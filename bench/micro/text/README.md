# text, one pattern at a time

The patterns that owned strings are sized by ([#1141](https://github.com/pia-language/pia-lang/issues/1141), [ADR 0114](../../../docs/adr/0114-owned-strings-and-maps-that-give-back-what-they-hold.md)), one case each, Pia beside C++ and Rust ([ADR 0117](../../../docs/adr/0117-micro-benchmarks-with-google-benchmark-and-pia-bench.md), section 6). The first pattern is **keys**: words counted in a map keyed by owned strings, as count-words keeps them.

| Case | Built with the clock paused | Timed, n sightings an iteration |
| --- | --- | --- |
| `count` | nothing | n sightings of n / 8 words into an empty map, then the map is freed |
| `recount` | a map with every word | n sightings, each a hit that bumps its count |

Word `j` is 3 to 12 lowercase letters spelled from SplitMix64's finaliser of `j`, and sighting `i` sees word `i * 2654435761 mod (n / 8)`. Every program spells the same words, and `text_test` checks that all five return the same values.

The Pia cases are in [text.pia](text.pia). A word is spelled into a 16-byte buffer on the stack. `Pia.Mem.HashKeyed.insert_by` looks it up by those bytes and copies it into a `Pia.Text.String.string` (32 bytes, inline up to 30) only on its first sighting. A later sighting bumps the count through the spot `insert_by` gives, with no second search. [text.cpp](text.cpp) holds the C++ cases, compiled once per map: `std::unordered_map` with no define, `absl::flat_hash_map` with `MICRO_ABSL`, and `ankerl::unordered_dense::map` with `MICRO_ANKERL`. Each is keyed by `std::string` and looked up by `std::string_view`. [text.rs](text.rs) holds the Rust cases, on `HashMap<String, u64>`, looked up by `&str`.

Like for like:

- **Every map hashes with FNV-1a**, as `Pia.Text.String` does. The C++ maps take it as their hasher, with ankerl told not to mix it again. Rust's `Hasher` skips the `0xff` that `str` appends, so it hashes the same bytes.
- **A word is copied into an owned string only on a miss.** C++ does `find` on the view, then `emplace(std::string(view), 1)`. Rust does `get_mut(&str)`, then `insert(to_owned(), 1)`.
- **Every map uses its library's default allocator, starts empty, is not presized, and is freed inside the timed loop that made it.** Pia's is `Pia.Mem.Heap` over mapped pages, one heap per element type. The others use malloc.

## Results

Measured at the commit that added this package, on a 4-core Intel Xeon at 2.1 GHz cloud container (48 KiB L1d and 2 MiB L2 per core) shared with other work. The programs were built with `bazel build --config=cloud -c opt`: clang 19.1.7, rustc 1.89.0, and the flags in [bench/codegen/flags.bzl](../../codegen/flags.bzl). Each figure is nanoseconds per sighting, the median of 3 repetitions, each with at least 0.2 s of timed work.

| Case | n | Pia | std | absl | ankerl | Rust |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| count | 8,192 | 68.1 | 46.6 | 43.0 | 29.9 | 43.0 |
| count | 1,048,576 | 151.7 | 107.4 | 111.9 | 72.0 | 83.7 |
| count | 8,388,608 | 191.8 | 270.1 | 148.2 | 87.2 | 173.1 |
| recount | 8,192 | 26.4 | 29.2 | 26.4 | 24.4 | 25.1 |
| recount | 1,048,576 | 94.5 | 87.5 | 49.1 | 49.1 | 49.0 |
| recount | 8,388,608 | 155.8 | 235.9 | 139.9 | 93.1 | 153.1 |

When every word fits in L2 and every sighting hits, Pia is level with the others. Past L2, and wherever inserts and growth dominate, it is up to 2.3 times behind ankerl. [#1460](https://github.com/pia-language/pia-lang/issues/1460) tracks that gap.

## Build times

The cases alone, compiled once on the same machine with the toolchain in the container: Pia with a `piac` built from this commit, against interfaces built beforehand; clang 18.1.3 with `-std=c++20 -O2`; rustc 1.97.0 with `-C opt-level=3`. Abseil and the Rust standard library are prebuilt, as Bazel builds them once.

| Program | Build (s) | Split |
| --- | ---: | --- |
| Pia (`piac --emit=obj`) | 33.4 | proving 24.9, front end 2.9, code generation and emit 3.6 |
| C++, `std::unordered_map` | 1.0 | |
| C++, ankerl | 1.3 | |
| Rust | 1.1 | |

Proving covers `text.pia`'s own 466 goals and checks that each library function it calls at `string` is an instance of that function's generic proof. With proofs cached, the Pia build is its front end and code generation, about 6.5 s.
