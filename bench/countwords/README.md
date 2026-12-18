# count-words

Ben Hoyt's [count-words](https://benhoyt.com/writings/count-words/) problem in Pia, beside his C, C++ and Rust programs ([#1141](https://github.com/pia-language/pia-lang/issues/1141), [ADR 0114](../../docs/adr/0114-owned-strings-and-maps-that-give-back-what-they-hold.md)): read text on standard input, lowercase it, split it into words at spaces and newlines, count each word, and print every word with its count, most frequent first.

[docs/countwords.pia.md](../../docs/countwords.pia.md) is the whole Pia program, proved (543 goals): a literate page whose `pia` blocks are the module this package builds. It reads standard input in 64 KiB chunks with `Pia.Sys.Posix.read`, lowercases each chunk in place, and counts its words in a `Pia.Mem.HashMap.flat_hash_map` keyed by owned `Pia.Text.String.string`s. A word split across two chunks is carried to the next. `Pia.Mem.HashKeyed.insert_by` looks each word up by its bytes and copies it into a string only on its first sighting, and a later sighting bumps the count through the spot it returns, with no second search. The counts are then sorted with `Pia.Core.Algo.Heap.sort` and printed through a 64 KiB buffer. [main.c](main.c) is the C `main` that calls it.

The C, C++ and Rust programs are Ben Hoyt's, unchanged, in [third_party/benchmarks/benhoyt](../../third_party/benchmarks/benhoyt): `optimized` and `simple` for each. The one change is that `optimized.rs` gets the `fxhash` crate's hasher inline ([optimized.rs.patch](../../third_party/benchmarks/benhoyt/optimized.rs.patch)), since the build has no crates. `countwords_test` checks that all seven programs print the same counts.

## Results

KJV Bible ×10 (43 MB, 32,187 distinct words), on a 4-core Intel Xeon at 2.3 GHz cloud container. The programs were built with `bazel build -c opt`: clang 19.1.7, rustc 1.89.0, and the flags in [bench/codegen/flags.bzl](../codegen/flags.bzl). Seconds, median and fastest of 7 runs after a warm-up; peak resident memory from `wait4`. [tools/bench/countwords.py](../../tools/bench/countwords.py) fetches the input, checks the outputs agree and times them.

| Program | Median (s) | Fastest (s) | Peak (MiB) |
| --- | ---: | ---: | ---: |
| Pia | 0.291 | 0.283 | 12.4 |
| C, optimized | 0.172 | 0.161 | 6.2 |
| C++, optimized | 0.182 | 0.175 | 4.4 |
| Rust, optimized | 0.247 | 0.238 | 6.0 |
| C, simple | 0.649 | 0.596 | 7.6 |
| C++, simple | 1.331 | 1.116 | 6.7 |
| Rust, simple | 0.545 | 0.462 | 6.0 |

Pia is 1.7 times slower than optimized C, 1.2 times slower than optimized Rust, and about twice as fast as the simple programs.

### Build times

Built with `tools/bench/build_times.py` on the same machine (clang 18.1.3, rustc 1.97.0), seconds, one run. The Pia clean build proves every module the program imports, one module at a time with 3 solver threads; [docs/build-times.md](../../docs/build-times.md) explains each column.

| Program | Clean build | Front end | Encoding | Proving | Code generation | Link | Rebuild |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Pia | 458.11 | 34.31 | 41.60 | 367.63 | 14.04 | 0.58 | 90.53 |
| C, optimized | 0.16 | | | | | | 0.16 |
| C++, optimized | 0.94 | | | | | | 0.94 |
| Rust, optimized | 1.32 | | | | | | 1.32 |

Nearly all of Pia's clean build is the library: `Pia.Mem.HashMap` takes 198 s and `Pia.Mem.Heap` 136 s, and they are proved once per change to the library, not per program. The program itself takes 15.5 s clean and 10.0 s with its proofs cached.

## Like for like

The Pia program does more than the optimized C and C++ programs, never less:

- **It frees everything.** The map, its keys, the sorted counts and every heap are given back before `cw_main` returns. Optimized C and C++ never free.
- **Its table starts with one entry and grows.** Optimized C and C++ use a fixed table of 65,536 slots and never grow it (C++ also a fixed 512 KiB word buffer); a text with more distinct words would break them. Rust's starts empty and grows.
- **Every allocation can fail and is handled.** A failed allocation or read frees what was made and exits with 1.
- **It splits at spaces and newlines only**, as the C, C++ and optimized Rust programs do. (Optimized Rust also reads one byte past the end when the input lacks a final newline.)

## Where the time goes

The gap to C is the map, tracked in [#1460](https://github.com/pia-language/pia-lang/issues/1460). Per word, Pia's dense map does 3.2 tag compares and 1.76 key compares, and each key compare copies the 32-byte string to the stack and then compares a byte at a time: 267 million instructions to C's 179 million. Optimized C hashes while it lowercases and compares with `memcmp`. Probing by group and comparing whole words are the next steps.

## Running it

```sh
bazel test -c opt //bench/countwords:countwords_test
bazel build -c opt //bench/countwords:all
python3 tools/bench/countwords.py --bin bazel-bin/bench/countwords
```
