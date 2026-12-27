# Build times

Every Pia program is proved before it compiles, so a build does more than a C compiler's. This page says how long that takes for each demo and each codegen benchmark, and how long the other languages' compilers take to build the same benchmarks. Every comparison of Pia's speed with another language gives these numbers beside the run times ([ADR 0032](adr/0032-parallel-sliced-cached-proving.md#amendment-2026-12-01-build-times-are-published-beside-every-benchmark)).

## How we measured

`tools/bench/build_times.py` builds each program outside Bazel, one command at a time, so that each number is one command on one stated machine. `tools/bench/build_times.json` lists what it builds. For a demo, it finds every module the demo's files import and builds each of them, in import order:

```sh
B=$(tools/cloud/fetch-piac.sh)
python3 tools/bench/build_times.py --piac $B/piac --lean-receipts <dir> \
    --run-times 5 --out build-times.json --summary build-times.md
```

For each module it times four commands, and the tables split them into these columns:

| Column | What it is |
| --- | --- |
| **Clean build** | `piac --emit=obj --bitcode` with an empty proof cache: every goal proved, then the object compiled. Summed over the modules, plus the link. |
| **Front end** | Parsing, expanding the metaprograms, type checking and generating the IR, and writing the interface. |
| **Encoding** | Encoding every goal as an SMT query. `piac` does this on `--jobs` threads, one goal per thread at a time (ADR 0032), and on a rebuild only for the goals whose function, or anything it reaches, has changed ([#1086](https://github.com/pia-language/pia-lang/issues/1086)). `piac --verify-stats` reports it as `encode_ms`. |
| **Proving** | Z3 solving the queries, on `--jobs` threads: the clean build less the rebuild. |
| **Code generation** | Lowering through MLIR and LLVM at `-O3` to an object: the rebuild less a `piac --verify` that reads every proof from the cache. |
| **Link** | `piac --link -O3`, which optimises a program's modules as one unit where the program is built that way, then the C compiler on the C harness. |
| **Rebuild** | The same build again with every proof in the cache. This is what changing one module costs its importers, whose goals did not change. |

Modules are built one at a time, each with one solver thread per core, so a clean build here is the time on one machine with nothing else to do. Bazel starts a module as soon as the interfaces it imports exist, so with enough cores a clean build takes about as long as its costliest module, which the tables name.

Lemmas proved in Lean (`= by lean`), such as those of `Pia.Float.Exp` and `Pia.Float.Trig`, are checked against the receipts Bazel's `pia_lean_proof` writes, passed with `--lean-receipts`. Building those receipts runs Lean once per change to the lemma; it is not counted here.

## Codegen benchmarks against C, C++, Rust and Zig

These are the [codegen benchmarks](adr/0075-codegen-benchmarks-against-c-cpp-rust-zig.md): the same problem in Pia and in each other language, from public suites (plb2, hanabi1224's benchmarks and kostya's benchmarks), each built for the same CPU at its compiler's highest optimisation level. The run time is the median of 5 runs on the benchmark's input after one warm-up, on the same machine as the build. The C control is the Pia program transcribed into C, where the proof made the port differ from the reference.

**Machine:** a 4-core Intel Xeon at 2.10 GHz (a cloud container, x86-64-v3), Ubuntu 24.04. **Compilers:** `piac 0.1.0+862.c19c258e1de2` with z3 5.4.1; Ubuntu clang 18.1.3 for C, C++ and Pia's C drivers; rustc 1.89.0; Zig 0.15.2, the versions `MODULE.bazel` pins. Medians of 3 builds, in seconds.

| Problem | Program | Clean build | Front end | Encoding | Proving | Code generation | Link | Rebuild | Run |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| nqueen | Pia | 0.46 | 0.09 | 0.05 | 0.00 | 0.25 | 0.10 | 0.50 | 4.12 |
| nqueen | C control | 0.10 | | | | | | 0.10 | 4.24 |
| nqueen | C | 0.09 | | | | | | 0.09 | 3.77 |
| nqueen | Rust | 0.23 | | | | | | 0.23 | 3.74 |
| nqueen | Zig | 5.06 | | | | | | 0.58 | 3.88 |
| nsieve | Pia | 0.60 | 0.09 | 0.04 | 0.11 | 0.28 | 0.09 | 0.49 | 0.78 |
| nsieve | C | 0.11 | | | | | | 0.11 | 0.73 |
| nsieve | C++ | 0.74 | | | | | | 0.74 | 0.59 |
| nsieve | Rust | 0.24 | | | | | | 0.24 | 0.74 |
| nsieve | Zig | 4.61 | | | | | | 0.77 | 0.74 |
| matmul | Pia | 0.80 | 0.10 | 0.07 | 0.14 | 0.39 | 0.10 | 0.66 | 1.35 |
| matmul | C | 0.14 | | | | | | 0.14 | 1.55 |
| matmul | Rust | 0.28 | | | | | | 0.28 | 1.29 |
| matmul | Zig | 5.03 | | | | | | 0.98 | 1.18 |
| base64 | Pia | 66.12 | 2.69 | 39.72 | 15.45 | 8.17 | 0.09 | 50.67 | 1.45 |
| base64 | C control | 0.18 | | | | | | 0.18 | 1.45 |
| base64 | C | 0.23 | | | | | | 0.23 | 0.77 |
| btree | Pia | 728.87 | 16.44 | 87.33 | 600.09 | 24.88 | 0.14 | 128.79 | 0.72 |
| btree | C++ | 0.28 | | | | | | 0.28 | 0.46 |
| btree | Rust | 0.55 | | | | | | 0.55 | 0.62 |

The flags, from `bench/codegen/flags.bzl`:

| Program | Build command |
| --- | --- |
| Pia | `piac --emit=obj -O3 --target=x86_64-unknown-linux-gnu --cpu=x86-64-v3 --jobs=4`, then `clang -O3 -ffp-contract=off -fno-stack-protector -fomit-frame-pointer -march=x86-64-v3` on the C driver and the link |
| C, C control | `clang -O3 -ffp-contract=off -fno-stack-protector -fomit-frame-pointer -march=x86-64-v3` |
| C++ | the same, with `clang++ -std=c++20` |
| Rust | `rustc --edition=2021 -Copt-level=3 -Cdebuginfo=0 -Ctarget-cpu=x86-64-v3` |
| Zig | `zig build-exe -OReleaseFast -mcpu=x86_64_v3` (`-lc` for nsieve) |

A Zig clean build starts from empty caches, so it also builds Zig's runtime library, compiler_rt, which takes about 4 of its 5 seconds; its rebuild keeps that in the global cache. C, C++ and Rust keep nothing between builds.

The three small problems build in under a second in Pia, a few tenths of a second more than in C. base64 takes a minute. Its 207 goals include the loop invariants that put every write of the encoder and decoder in bounds, and 40 of its 66 seconds were spent encoding those goals on one thread, which a rebuild paid again. The table predates encoding on `--jobs` threads: on the same machine base64 now verifies in 22 seconds rather than 50, 7.6 of them encoding (ADR 0032, amendment of 2026-12-02).

### count-words

[count-words](https://github.com/pia-language/pia-lang/tree/main/bench/countwords) counts the words of a text in a map keyed by owned strings, against Ben Hoyt's optimized C, C++ and Rust programs. Measured later than the table above, on a 4-core Intel Xeon at 2.30 GHz with `tools/bench/build_times.py --runs 1`, a `piac` from main (0.1.0+1544), clang 18.1.3 and rustc 1.97. The run is the median of 7 runs on the KJV Bible ×10 (43 MB) of programs built with `bazel build -c opt` (clang 19.1.7, rustc 1.89.0), in seconds:

| Problem | Program | Clean build | Front end | Encoding | Proving | Code generation | Link | Rebuild | Run |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| countwords | Pia | 458.11 | 34.31 | 41.60 | 367.63 | 14.04 | 0.58 | 90.53 | 0.291 |
| countwords | C | 0.16 | | | | | | 0.16 | 0.172 |
| countwords | C++ | 0.94 | | | | | | 0.94 | 0.182 |
| countwords | Rust | 1.32 | | | | | | 1.32 | 0.247 |

The Pia clean build proves every library module the program imports: `Pia.Mem.HashMap` (198 s) and `Pia.Mem.Heap` (136 s) are most of it. The program alone ([its literate page](countwords.pia.md)) takes 15.5 s clean and 10.0 s with its proofs cached. The Pia program frees all it allocates and grows its table from one entry; the C and C++ programs use a fixed table and never free.

## Micro benchmarks

A micro benchmark ([performance](performance.md#one-operation-at-a-time), [ADR 0117](adr/0117-micro-benchmarks-with-google-benchmark-and-pia-bench.md)) times one operation, such as an insert into a map, in each language. Every language links the same Google Benchmark driver, so this table gives the build times of each language's cases alone. For Pia, that includes proving the library modules they import. Measured on a 4-core Intel Xeon at 2.30 GHz with `tools/bench/build_times.py --runs 1`, a `piac` from main (0.1.0+996), clang 18.1.3 and rustc 1.97, in seconds:

| Benchmark | Cases | Clean build | Front end | Encoding | Proving | Code generation | Rebuild | Flags |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| btree | Pia | 1025.30 | 24.76 | 200.31 | 728.13 | 73.32 | 297.18 | `piac -O3 --target=x86_64-unknown-linux-gnu --cpu=x86-64-v3` |
| btree | C++, std::map | 0.45 | | | | | 0.45 | `clang++ -O3 -ffp-contract=off -fno-stack-protector -fomit-frame-pointer -march=x86-64-v3 -std=c++20 -c` |
| btree | C++, absl::btree_map | 3.39 | | | | | 3.39 | `clang++ -O3 -ffp-contract=off -fno-stack-protector -fomit-frame-pointer -march=x86-64-v3 -std=c++20 -c -DMICRO_ABSL` |
| btree | C++, boost::container::flat_map | 1.34 | | | | | 1.34 | `clang++ -O3 -ffp-contract=off -fno-stack-protector -fomit-frame-pointer -march=x86-64-v3 -std=c++20 -c -DMICRO_BOOST_FLAT` |
| btree | Rust | 0.68 | | | | | 0.68 | `rustc --edition=2021 --crate-type=staticlib -Copt-level=3 -Cdebuginfo=0 -Ctarget-cpu=x86-64-v3` |
| btree_calls | Pia | 620.60 | 15.86 | 73.40 | 508.21 | 23.15 | 112.40 | `piac -O3 --target=x86_64-unknown-linux-gnu --cpu=x86-64-v3` |
| btree_calls | C++ | 0.58 | | | | | 0.58 | `clang++ -O3 -ffp-contract=off -fno-stack-protector -fomit-frame-pointer -march=x86-64-v3 -std=c++20 -c` |
| btree_calls | Rust | 0.52 | | | | | 0.52 | `rustc --edition=2021 --crate-type=staticlib -Copt-level=3 -Cdebuginfo=0 -Ctarget-cpu=x86-64-v3` |
| heap | Pia | 242.72 | 37.01 | 35.35 | 158.16 | 12.20 | 31.15 | `piac -O3 --target=x86_64-unknown-linux-gnu --cpu=x86-64-v3` |
| heap | C++ | 0.27 | | | | | 0.27 | `clang++ -O3 -ffp-contract=off -fno-stack-protector -fomit-frame-pointer -march=x86-64-v3 -std=c++20 -c` |
| heap | Rust | 1.56 | | | | | 1.56 | `rustc --edition=2021 --crate-type=staticlib -Copt-level=3 -Cdebuginfo=0 -Ctarget-cpu=x86-64-v3` |
| heaps | Pia | 458.61 | 34.83 | 40.91 | 307.31 | 75.56 | 118.12 | `piac -O3 --target=x86_64-unknown-linux-gnu --cpu=x86-64-v3` |
| heaps | C++ | 1.09 | | | | | 1.09 | `clang++ -O3 -ffp-contract=off -fno-stack-protector -fomit-frame-pointer -march=x86-64-v3 -std=c++20 -c` |
| coro | Pia | 202.29 | 34.29 | 31.46 | 128.66 | 7.88 | 29.06 | `piac -O3 --target=x86_64-unknown-linux-gnu --cpu=x86-64-v3` |
| coro | C++20 | 0.44 | | | | | 0.44 | `clang++ -O3 -ffp-contract=off -fno-stack-protector -fomit-frame-pointer -march=x86-64-v3 -std=c++20 -c` |
| coro | C++, Boost.Context | 0.80 | | | | | 0.80 | `clang++ -O3 -ffp-contract=off -fno-stack-protector -fomit-frame-pointer -march=x86-64-v3 -std=c++20 -c` |
| coro | Rust | 0.51 | | | | | 0.51 | `rustc --edition=2021 --crate-type=staticlib -Copt-level=3 -Cdebuginfo=0 -Ctarget-cpu=x86-64-v3` |
| pingpong | Pia | 328.07 | 49.42 | 29.71 | 227.27 | 21.70 | 78.68 | `piac -O3 --target=x86_64-unknown-linux-gnu --cpu=x86-64-v3` |
| pingpong | Tokio | 13.25 | | | | | 5.53 | `cargo build --release` |
| pingpong | Go | 6.17 | | | | | 0.25 | `go build` |
| pingpong | Go, `net/http` | 11.08 | | | | | 0.43 | `go build` |
| hash_map | Pia | 234.31 | 3.51 | 29.22 | 175.03 | 26.67 | 59.28 | `piac -O3 --target=x86_64-unknown-linux-gnu --cpu=x86-64-v3` |
| hash_map | C++, std::unordered_map | 0.85 | | | | | 0.85 | `clang++ -O3 -ffp-contract=off -fno-stack-protector -fomit-frame-pointer -march=x86-64-v3 -std=c++20 -c` |
| hash_map | C++, std::unordered_map with Pia's hash | 0.34 | | | | | 0.34 | `clang++ -O3 -ffp-contract=off -fno-stack-protector -fomit-frame-pointer -march=x86-64-v3 -std=c++20 -c -DMICRO_MIX` |
| hash_map | C++, absl::flat_hash_map | 2.24 | | | | | 2.24 | `clang++ -O3 -ffp-contract=off -fno-stack-protector -fomit-frame-pointer -march=x86-64-v3 -std=c++20 -c -DMICRO_ABSL` |
| hash_map | C++, ankerl::unordered_dense | 1.10 | | | | | 1.10 | `clang++ -O3 -ffp-contract=off -fno-stack-protector -fomit-frame-pointer -march=x86-64-v3 -std=c++20 -c -DMICRO_ANKERL` |
| hash_map | Rust | 0.91 | | | | | 0.91 | `rustc --edition=2021 --crate-type=staticlib -Copt-level=3 -Cdebuginfo=0 -Ctarget-cpu=x86-64-v3` |
| sparse_hash | Pia | 411.02 | 3.66 | 55.84 | 316.91 | 34.62 | 94.11 | `piac -O3 --target=x86_64-unknown-linux-gnu --cpu=x86-64-v3` |
| sparse_hash | C++, sparse_hash_map with Pia's hash | 1.19 | | | | | 1.19 | `clang++ -O3 -ffp-contract=off -fno-stack-protector -fomit-frame-pointer -march=x86-64-v3 -std=c++20 -c -DMICRO_MIX` |
| sparse_hash | C++, sparse_hash_map | 1.09 | | | | | 1.09 | `clang++ -O3 -ffp-contract=off -fno-stack-protector -fomit-frame-pointer -march=x86-64-v3 -std=c++20 -c` |
| rope | Pia | 248.16 | 17.35 | 19.58 | 203.17 | 8.60 | 45.15 | `piac -O3 --target=x86_64-unknown-linux-gnu --cpu=x86-64-v3` |
| rope | C++, absl::Cord | 3.03 | | | | | 3.03 | `clang++ -O3 -ffp-contract=off -fno-stack-protector -fomit-frame-pointer -march=x86-64-v3 -std=c++20 -c` |
| rope | Rust | 0.74 | | | | | 0.74 | `rustc --edition=2021 --crate-type=staticlib -Copt-level=3 -Cdebuginfo=0 -Ctarget-cpu=x86-64-v3` |

`btree`'s Pia cases import the same 21 library modules as the codegen benchmark of the same name, and proving those modules is most of the clean build. Its rows were measured again with a `piac` built from main at e610c89, when Abseil's `btree_map` and Boost's `flat_map` joined (#666); the clean build had grown from 667 s to 1,025 s and the rebuild from 112 s to 297 s. Most of `BtreeMap`'s proof time is building queries that carry the node layer's invariant, which a B+ tree theory is to cut ([#1087](https://github.com/pia-language/pia-lang/issues/1087)), and the rebuild re-encodes cached goals ([#1086](https://github.com/pia-language/pia-lang/issues/1086)). `btree.pia` itself builds in 54 s, or 45 s with its proofs cached. [bench/micro/btree/README.md](https://github.com/pia-language/pia-lang/blob/main/bench/micro/btree/README.md) has each case's time and instructions per operation at 1,000, 65,536 and 1,048,576 keys. `btree_calls` (#1021) imports the same modules and calls `insert` from two functions, so LLVM does not inline it; it was measured on the same machine with a `piac` from the branch that added it, and `btree_calls.pia` itself builds in 13 s with its proofs cached ([bench/micro/btree_calls/README.md](https://github.com/pia-language/pia-lang/blob/main/bench/micro/btree_calls/README.md)).

`heap` ([#1153](https://github.com/pia-language/pia-lang/issues/1153)) times `Pia.Mem.Heap`'s `take` and `give` against malloc and free; it imports nine library modules, and proving them, `Pia.Mem.Heap` most of all, is most of its clean build. It was measured again on the same kind of machine when its default heap and box cases joined ([#1862](https://github.com/pia-language/pia-lang/issues/1862)), with a `piac` from that branch, clang 18.1.3 and one run each: the clean build had grown from 129 s to 243 s, 194 s of it `Pia.Mem.Heap`, which has since learned to give idle pages back (#1258), and `heap.pia` itself builds in 9 s, or 4 s with its proofs cached ([bench/micro/heap/README.md](https://github.com/pia-language/pia-lang/blob/main/bench/micro/heap/README.md)).

`heaps` ([#2026](https://github.com/pia-language/pia-lang/issues/2026)) times boxes of one type and of 64, on one thread and on several, against TCMalloc and glibc, which both take the C++ row's program. The library's modules are 372 s of its clean build, `Pia.Mem.Heap` 190 s and `Pia.Mem.Tiers` 86 s of them. Each of the 64 types has functions of its own to compile, which is most of the rebuild. It was measured on the same machine with a `piac` built from the branch that added it, from one build.

`coro` ([#989](https://github.com/pia-language/pia-lang/issues/989)) times `Pia.Coro`'s coroutines against Boost.Context's, C++20's and Rust's; it imports 11 library modules, and `Pia.Mem.Heap`, which every stack comes from, is 171 s of its clean build. It was measured on a 4-core Intel Xeon at 2.10 GHz with a `piac` from the branch that added it, clang 18.1.3, rustc 1.97 and one run each ([bench/micro/coro/README.md](https://github.com/pia-language/pia-lang/blob/main/bench/micro/coro/README.md)).

`pingpong` ([#989](https://github.com/pia-language/pia-lang/issues/989)) is a server on Pia's workers, against the same one on Tokio and Go ([a server under load](performance.md#a-server-under-load)). These are whole programs, built by each language's own tool. Their clean builds start with no cache, so Go's compiles what it uses of its standard library and Tokio's compiles the crate, as Pia's proves the library's modules. `Pia.Mem.Heap` takes 125 s of that, `Pia.Mem.Tiers` 77 s and `Pia.Mem.Slab` 63 s, and `pingpong.pia` itself 5.5 s. A rebuild follows a change of the server's own file. For Pia it runs through every module again with its proofs cached, and the server's file alone takes 4.4 s. It was measured on a 4-core Intel Xeon at 2.10 GHz from one build, with a `piac` from the branch that added it, Go 1.27.5 and rustc 1.97.0.

`hash_map` and `sparse_hash` ([#666](https://github.com/pia-language/pia-lang/issues/666)) were measured later on the same machine, with a `piac` built from main at e610c89, clang 18.1.3 and rustc 1.97. Their Pia cases import 13 and 12 library modules. Proving `Pia.Mem.HashMap` takes 92 s of the dense map's clean build and `Pia.Mem.SparseHash` 259 s of the sparse map's, a third more than when they were first measured ([#1077](https://github.com/pia-language/pia-lang/issues/1077)). `hash_map.pia` builds in 15 s and `sparse_hash.pia` in 22 s. The C++ times are for compiling the cases alone: Abseil's hash and its other compiled sources are built once by Bazel and are not counted. The READMEs ([hash_map](https://github.com/pia-language/pia-lang/blob/main/bench/micro/hash_map/README.md), [sparse_hash](https://github.com/pia-language/pia-lang/blob/main/bench/micro/sparse_hash/README.md)) have each case's time and instructions per operation.

`rope` ([#1141](https://github.com/pia-language/pia-lang/issues/1141), ADR 0133 step 4) times `Pia.Text.Rope`'s build, read, find and copy against `absl::Cord` and a Rust rope of the same 4 KiB leaves. It was measured on the same machine with a `piac` from the branch that added it, clang 18.1.3 and rustc 1.97. Its Pia cases import 15 library modules; proving `Pia.Mem.Heap` takes 166 s of the clean build and `Pia.Text.Rope` 35 s, and `rope.pia` builds in 7.4 s. The C++ time is for compiling the cases alone: Abseil's `Cord` sources are built once by Bazel and are not counted ([bench/micro/rope/README.md](https://github.com/pia-language/pia-lang/blob/main/bench/micro/rope/README.md)).

## Demos

**Machine and compilers:** as above, with `-O2 -DNDEBUG` for the demos' C harnesses, as `bazel build -c opt` compiles them. One build of each, in seconds.

| Demo | Modules | Clean build | Front end | Encoding | Proving | Code generation | Link | Rebuild | Costliest module |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| [Edge detection](demo.md) | 1 | 9.2 | 0.2 | 0.5 | 6.0 | 2.4 | 0.2 | 3.2 | `edges.pia`, 9.1 |
| [The proved language model](llm.md) (`stories`) | 17 | 636 | 12 | 168 | 390 | 30 | 36 | 246 | `Pia.Format.Safetensors`, 171 |
| [Stream delineation, sediment and the pull step](streams.pia.md) | 15 | 909 | 19 | 474 | 396 | 21 | 0.2 | 514 | `Pia.Image.Gif.Lzw`, 218 |
| Codecs: zlib, GIF decode and encode ([library](library.md)) | 13 | 848 | 17 | 427 | 391 | 19 | | 457 | `Pia.Compress.Huffman`, 238 |
| [JSON](json.md): read, write and the document | 6 | 255 | 5 | 107 | 133 | 10 | | 122 | `Pia.Text.Json.Write`, 110 |

`stories` is linked as one unit by `piac --link -O3`, which takes 36 of its seconds; llama2.c's `run.c`, which it is [compared with](llm-speed.md#build-times), builds with `clang -O3 -ffast-math` in 0.39 s on the same machine. The codecs and JSON are libraries with no program of their own, so they have no link step. The streams demo's C is compiled but not linked here, because its programs also link the runtime of `spread`, which only Bazel builds.

`btree` ([#666](https://github.com/pia-language/pia-lang/issues/666)) was measured later, on a 4-core Intel Xeon at 2.30 GHz, with a `piac` built from the branch that added it with `--config=lto`, from one build. It inserts, finds, walks and erases a million keys in `Pia.Mem.BtreeMap` on the default page heap, against `std::map` and Rust's `BTreeMap`. Its clean build proves 21 library modules as well as the program, so it takes 12 minutes: `Pia.Mem.BtreeMap` (166 s), `Pia.Mem.Heap` (103 s), the program itself (88 s) and `Pia.Mem.BtreeInner` (83 s) are half of it. With proofs cached it rebuilds in about 2 minutes, most of it encoding goals to look them up. [bench/codegen/btree/README.md](https://github.com/pia-language/pia-lang/blob/main/bench/codegen/btree/README.md) has the run times and peak memory of each program at 1, 2 and 4 million keys.

On Dean's Apple M3, `stories` builds clean in 437 s and rebuilds in 180 s; [llm-speed.md](llm-speed.md#build-times) has that build step by step.

## What the numbers say

- **Small programs build about as fast as C.** The three small codegen benchmarks prove and compile in under a second, and Zig, from clean, takes longer.
- **A clean build of a large program is mostly Z3.** In `stories`, 390 of 636 seconds are Z3 solving, and two modules, `Pia.Format.Safetensors` and `Pia.Text.Json.Read`, take 240 of them. On a machine with enough cores, Bazel proves the modules in parallel, and the clean build takes about as long as Safetensors.
- **A rebuild no longer encodes what has not changed.** The rebuild times above were measured when `piac` encoded every goal to look it up in the proof cache, which was most of a rebuild: 474 of 514 seconds in the streams demo, on one thread. It now finds an unchanged goal before encoding it ([#1086](https://github.com/pia-language/pia-lang/issues/1086)). `Pia.Mem.BtreeMap`, 3,699 goals on a 4-core cloud container, rebuilds in 52 seconds instead of 234 to 265, 13 of them listing goals and the rest mostly the front end.

## Keeping this page current

When a demo, a codegen benchmark or a micro benchmark is added, it gets a line in `tools/bench/build_times.json` and a row here. Any page or post that compares Pia's run time with another language's gives the build times too, for Pia and for each other compiler, with the compiler's version and flags and the machine.
