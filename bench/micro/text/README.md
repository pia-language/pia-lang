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
- **Every map uses its library's default allocator, starts empty, is not presized, and is freed inside the timed loop that made it.** Pia's is `Pia.Mem.HashMap.empty`, on the default heap of each element type ([ADR 0120](../../../docs/adr/0120-one-default-heap-per-type-in-module-state.md)), which keeps the pages a freed map gave back for the next map, as malloc does. The others use malloc.

## Results

Measured on a 4-core Intel Xeon at 2.1 GHz cloud container (48 KiB L1d and 2 MiB L2 per core) shared with other work. The programs were built with `bazel build --config=cloud -c opt`: clang 19.1.7, rustc 1.89.0, and the flags in [bench/codegen/flags.bzl](../../codegen/flags.bzl). Each figure is nanoseconds per sighting, the median of 3 repetitions, each with at least 0.2 s of timed work.

| Case | n | Pia | std | absl | ankerl | Rust |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| count | 8,192 | 22.8 | 33.9 | 31.7 | 29.5 | 30.1 |
| count | 1,048,576 | 89.7 | 126.0 | 83.9 | 70.3 | 86.2 |
| count | 8,388,608 | 168.8 | 338.3 | 183.7 | 115.4 | 201.6 |
| recount | 8,192 | 18.5 | 21.3 | 24.4 | 21.1 | 20.3 |
| recount | 1,048,576 | 54.7 | 89.4 | 71.1 | 51.1 | 56.9 |
| recount | 8,388,608 | 169.4 | 291.6 | 143.3 | 73.5 | 156.6 |

Pia is level with Rust and absl at every size, and ahead of `std::unordered_map`, but up to 2.3 times behind ankerl when the words outgrow L2 ([#1460](https://github.com/pia-language/pia-lang/issues/1460)). The shared machine moves these figures by about 10 to 20% from run to run; compare within a row.

Two fixes brought Pia here. Until the cases moved to `Pia.Mem.HashMap.empty`, each map made three fresh heaps and gave their pages back to the system when it was freed, so every map faulted its pages in again: 125 page faults a map at 8,192 sightings, and `count` took 68.1 ns there. And until the dense map took a key's bucket from every bit of its hash, it scaled FNV-1a's low 32 bits, whose top bits short words barely stir: a search probed about 10 slots and compared about 4 keys, where it now probes 1.5 and compares 1, and `recount` at 1,048,576 sightings took 106 ns.

## Build times

The cases alone, compiled once on the same machine with the toolchain in the container: Pia with a `piac` built from this commit, against interfaces built beforehand; clang 18.1.3 with `-std=c++20 -O2`; rustc 1.97.0 with `-C opt-level=3`. Abseil and the Rust standard library are prebuilt, as Bazel builds them once.

| Program | Build (s) | Split |
| --- | ---: | --- |
| Pia (`piac --emit=obj`) | 33.4 | proving 24.9, front end 2.9, code generation and emit 3.6 |
| C++, `std::unordered_map` | 1.0 | |
| C++, ankerl | 1.3 | |
| Rust | 1.1 | |

Proving covers `text.pia`'s own 466 goals and checks that each library function it calls at `string` is an instance of that function's generic proof. With proofs cached, the Pia build is its front end and code generation, about 6.5 s.
