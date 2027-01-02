# How the compiler is measured

Pia's compiler is held to the same standard as the programs it proves: it should be fast, frugal with memory, and correct, and every change should show what it did to each of those. This page says what is measured on every pull request today, what is measured nightly, and what is designed but not built yet. The design is [ADR 0099](adr/0099-continuous-performance-and-quality-gates.md).

## Counters gate, clocks trend

A shared CI machine's wall clock varies by several percent from one run to the next, which is more than most regressions worth catching. So a pull request is gated only on numbers that do not depend on the machine:

- **Z3's resource count** for every proved file. It counts the solver's work, not its time, so the same proof costs the same on any machine ([ADR 0032](adr/0032-parallel-sliced-cached-proving.md)).
- **Instructions retired**, counted by cachegrind on Linux, for the [codegen benchmarks](codegen.md) against C, C++, Rust and Zig ([ADR 0075](adr/0075-codegen-benchmarks-against-c-cpp-rust-zig.md)).

Wall times are still recorded, and compared only between runs on the same kind of machine. The speed of the [llama2.c model](llm-speed.md) against `run.c` is measured on an Apple M3 by hand, because that is the number published.

## What runs on every pull request today

| Check | What it measures | Fails the pull request when |
| --- | --- | --- |
| `bazel test` on Linux x86_64 and macOS arm64 | builds the compiler, the library and every test, and proves every library module and example | anything fails |
| `proof benchmark (Linux)` | Z3's resource count, the clauses it made ([ADR 0113](adr/0113-count-the-clauses-z3-makes.md)) and the wall times for every file in the proof corpus, in six shards, when the change can move them | a file's cost or clauses grow by more than 10%, the corpus's total by more than 2%, or one thread and many disagree. The shards report and one quality gate decides, so a pull request can accept a regression it means, with a `perf-accept:` line in its description that names the metric and says why |
| codegen benchmark | instructions and wall time for each benchmark program in Pia, C, C++, Rust and Zig, and for two demos: the [Llama engine](llm.md) generating 256 tokens on a model of stories260K's shape, beside `run.c`'s forward pass, and [stream delineation](streams.pia.md) on the SRTM crop in `examples/streams/testdata` | a program prints the wrong answer (the instruction counts are reported, not gated, until the first set of problems is ported) |
| compiler benchmark | instructions per compiler phase under callgrind, IR counts and peak memory, on stress inputs | a phase's instructions grow by more than 5%, an IR count by more than 10%, or peak memory by more than 20%, unless a `perf-accept:` line accepts it |
| micro benchmarks | instructions per operation for each case of `bench/micro` in Pia, C++ and Rust, counted under cachegrind around the timed operations alone ([below](#one-operation-at-a-time)); nightly, time per operation too | a Pia case's instructions per operation grow by more than 5%, unless a `perf-accept:` line accepts it. C++ and Rust are reported, not gated |
| `git clang-format` | the format of the C++ lines the change touched | a changed line is not formatted |
| docs, skills, codemap, migrations | that every keyword, flag and feature is taught, every example proves, and every breaking change ships a migration | any of them is missing |

The proof benchmark also runs nightly on main, on Linux and macOS, with one solver thread as well as many.

## The compiler's own cost

`piac --stats=<file>` writes what one run of piac cost, as JSON, when it exits: each phase's wall time (parse, expand, irgen, verify, lower, llvm, emit), the MLIR ops IRGen made and lowering left, the goals and Z3's resource count, the LLVM instructions, the object's size, and peak memory.

The compiler benchmark, `tools/bench/compiler_bench.py`, runs it on stress inputs that `bench/compiler/gen.py` writes (many functions, one long function, deep nesting, many loops) and on a few real files, compiled for the target's baseline CPU (`x86-64-v3` on Linux) so the numbers do not depend on which machine the job lands on, and counts the instructions each phase retires under callgrind, with the proof cache warm so Z3's search is the proof benchmark's to count. It also counts the instructions of `piac --version`, which is startup, and piac's size. CI runs it on every pull request after the Linux tests, and the quality gate holds each phase's instructions to within 5% of `bench/compiler/baseline.json`, the IR counts to within 10%, and peak memory, which moves by up to 12% between CI's machines, to within 20%. Instruction counts moved less than 0.4% between two CI runs on different processors. The wall times are recorded for the trend.

## Gains are locked in

The baselines ratchet. Each night, CI's `baseline ratchet` job compares main's numbers with the checked-in baselines and opens a pull request, from the branch `bench/ratchet`, that moves them:

- a metric whose cost fell by more than its ratchet (half its threshold, or 1% for the compiler's counters, which do not jitter) drops to main's value, so a later pull request that gives the gain back fails;
- peak RSS, which moves between runs of the same piac, drops only when the previous nightly run measured the drop too, and then to the higher of the two readings, so one low reading does not become a baseline that every later run fails;
- a metric whose cost rose past its threshold rises only if a merged pull request accepted it with a `perf-accept:` line; otherwise it stays, and is listed as a regression to win back;
- in a proof run whose total barely moved while files moved both ways, a reshuffle of Z3's search order, the drops are held rather than locked in.

When no budget rises, the job turns on auto-merge and the pull request lands through the merge queue by itself. When any does, it waits for a person to turn auto-merge on, and the job files a P1 issue for the raised budgets that no open `performance` issue names.

`tools/bench/ratchet.py` does the comparing, and prints what it would change when run by hand on a run's records.

## Hill-climbing one benchmark

A benchmark can also be a target. `tools/bench/goal.py` measures one metric, such as a codegen benchmark's instructions or a proved file's solver cost, against a target, and checks that nothing was cheated to reach it: no proof got weaker, every program prints the same answer, no other benchmark got worse, and the compiler change does not name the benchmark, because a speed-up has to help every program of that shape. An agent session given that check as its goal climbs toward the target one measured change at a time, and logs every try, kept or not, in `bench/goals/`.

## One operation at a time

A whole-program benchmark gives one number for everything it does. A micro benchmark times one operation, such as an insert into a map, a lookup that hits, or one step of a walk, at a few sizes, so a change to a container or a kernel shows what it did to that operation ([ADR 0117](adr/0117-micro-benchmarks-with-google-benchmark-and-pia-bench.md)).

Each case is a C function, `mb_<case>(n, iters)`, written in Pia, C++ or Rust. It builds what it needs, such as a map of `n` keys, then does its operations `iters` times between `micro_resume` and `micro_pause`, and returns a value made from all of them. [Google Benchmark](https://github.com/google/benchmark) drives every language's cases with the same program, `bench/micro/driver.cc`: it owns the clock, picks the iteration count, repeats runs and writes Google Benchmark's JSON, so the only difference between the languages is the work being timed. Every benchmark has a test that each case returns the same value in every language, at a small size, so every language does the same work.

`bench/micro/btree` measures `Pia.Mem.BtreeMap` against `std::map`, `absl::btree_map`, Boost's `flat_map` (a sorted vector) and Rust's `BTreeMap` at 1,000, 65,536 and 1,048,576 keys, with insert, lookup hits and misses, the walk and erase as separate cases. [Its README](https://github.com/pia-language/pia-lang/blob/main/bench/micro/btree/README.md) has the numbers, and [build times](build-times.md#micro-benchmarks) has how long each language's cases take to build.

`bench/micro/coro` measures [`Pia.Coro`](concurrency.md)'s coroutines, each on a stack of its own that the compiler proved big enough, against Boost.Context's `fiber`, C++20's coroutines and Rust's `async`: a resume there and back takes 9 ns against Boost's 43, and making one takes 82 ns against 57 ([#1862](https://github.com/pia-language/pia-lang/issues/1862)). Its [README](https://github.com/pia-language/pia-lang/blob/main/bench/micro/coro/README.md) has the cases, the numbers and the build times.

With `MICRO_PERF=1`, or `micro_bench.py --counters`, the driver also reads the CPU's hardware counters over the same timed operations: cycles, instructions, branch misses, L1 data cache, last-level cache and data TLB misses per operation, through `perf_event_open` on Linux and the kperf framework on macOS, which needs `sudo`. They explain a time (a lookup that misses the cache, or a probe that mispredicts) but depend on the machine, so they are reported and never gate. Most cloud machines expose no counters to a guest; the driver then says so and reports time alone.

The macOS path builds in CI but has not been measured automatically yet ([#1102](https://github.com/pia-language/pia-lang/issues/1102)): nothing runs it under `sudo`, so its Apple silicon event names are unconfirmed. To run it by hand on a Mac:

```sh
bazel build -c opt //bench/micro/hash_map:hash_map_pia
sudo MICRO_PERF=1 bazel-bin/bench/micro/hash_map/hash_map_pia \
    --benchmark_filter='lookup_hit/pia/65536$'
```

Each benchmark line should then carry `hw_cycles_per_item`, `hw_instructions_per_item` and the miss counters. The driver prints `micro: <event> is not counted here` for any event this CPU's database does not name, and says so when it is not run as root. For a whole report, run `sudo python3 tools/bench/micro_bench.py --counters --no-count --only hash_map`.

`bench/micro/hash_map` measures `Pia.Mem.HashMap`'s `flat_hash_map` against `std::unordered_map`, Abseil's `flat_hash_map`, `ankerl::unordered_dense::map` and Rust's `HashMap`, and `bench/micro/sparse_hash` measures `Pia.Mem.SparseHash`'s `flat_sparse_hash_map` against Google's `sparse_hash_map`, at 1,000 to 10,000,000 keys, with the same cases (the sparse map has no walk yet). Every map uses its library's default allocator, starts empty and is not presized, and Pia's frees what it took. `std::unordered_map` and `sparse_hash_map` are compared with Pia's hash, since their default, `std::hash`, is the identity, which these keys flatter, and each is also reported with `std::hash`. Their READMEs ([hash_map](https://github.com/pia-language/pia-lang/blob/main/bench/micro/hash_map/README.md), [sparse_hash](https://github.com/pia-language/pia-lang/blob/main/bench/micro/sparse_hash/README.md)) have the numbers and the gaps they found.

## A server under load { #a-server-under-load }

`bench/pingpong` puts load on a server that answers every HTTP request with `pong` ([#989](https://github.com/pia-language/pia-lang/issues/989)). The answer costs next to nothing, so what is measured is the runtime: waiting for a socket, waking the task whose socket is ready, and starting and ending a task for each connection. Pia's server runs on [`Pia.Task.Crew`](library.md), with a proved stack for each connection. It is compared with the same program on Tokio's tasks and on Go's goroutines, and with Go's `net/http`, which also reads headers and sets a date. Every server starts with nothing allocated, frees what it took and exits.

On 4 cores of an Intel Xeon at 2.1 GHz, two for the server and two for the load, medians of 7 runs that took turns:

| Case | Server | Requests/s | p50 | p99 | p99.9 | CPU for each request | Most memory |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 64 connections kept open | Pia | 254,280 | 159 µs | 563 µs | 821 µs | 7.6 µs | 4.3 MiB |
| 64 connections kept open | Tokio | 265,245 | 213 µs | 487 µs | 1,094 µs | 7.0 µs | 2.9 MiB |
| 64 connections kept open | Go | 188,658 | 253 µs | 1,219 µs | 5,227 µs | 9.4 µs | 4.7 MiB |
| 64 connections kept open | Go, `net/http` | 82,877 | 620 µs | 2,801 µs | 5,559 µs | 23.3 µs | 13.8 MiB |
| 1,000 connections kept open | Pia | 276,271 | 3,215 µs | 7,610 µs | 17,591 µs | 7.0 µs | 13.1 MiB |
| 1,000 connections kept open | Tokio | 253,370 | 1,659 µs | 18,928 µs | 24,408 µs | 7.3 µs | 4.5 MiB |
| 1,000 connections kept open | Go | 135,806 | 6,490 µs | 16,199 µs | 19,393 µs | 11.8 µs | 8.7 MiB |
| 1,000 connections kept open | Go, `net/http` | 53,493 | 18,244 µs | 35,544 µs | 41,816 µs | 32.7 µs | 39.9 MiB |
| a connection for each request, 64 at a time | Pia | 66,324 | 868 µs | 1,816 µs | 9,586 µs | 25.5 µs | 7.5 MiB |
| a connection for each request, 64 at a time | Tokio | 65,665 | 824 µs | 1,886 µs | 13,753 µs | 25.7 µs | 37.4 MiB |
| a connection for each request, 64 at a time | Go | 58,383 | 931 µs | 3,111 µs | 14,140 µs | 29.5 µs | 9.9 MiB |
| a connection for each request, 64 at a time | Go, `net/http` | 40,686 | 1,413 µs | 4,080 µs | 14,668 µs | 45.4 µs | 13.6 MiB |

- **Pia and Tokio are level, and both are ahead of Go.** Their medians change places from run to run. With 1,000 connections, a second run had Tokio 18% ahead ([#2149](https://github.com/pia-language/pia-lang/issues/2149)).
- **Pia's slowest answers come sooner** with 1,000 connections: its 99th percentile is under half of Tokio's, since a worker runs its tasks in the order they came and asks for news of its sockets every 61 turns. Tokio's median is about half of Pia's.
- **A stack takes more memory than a future** while 1,000 connections are open, 13 MiB against 4.5. With short connections it is the other way round, 7.5 against 37.

The machine is a shared one, and rates move by a third between runs, so nothing here gates. [Its README](https://github.com/pia-language/pia-lang/blob/main/bench/pingpong/README.md) says how to run it, and [build times](build-times.md#micro-benchmarks) has what each server takes to build.

## Designed, not built yet

ADR 0099 adds, in steps:

- **Heavier compiler inputs.** Metaprogram-heavy stress inputs, and inputs of thousands of statements once encoding each goal costs less than it does today.
- **Micro and end-to-end benchmarks.** Library kernels (matrix-vector products, softmax, RMSNorm, `exp`, sort, inflate) as micro benchmark cases, and the small llama2.c model counted end to end on Linux. `Pia.Bench`, the micro benchmark harness written in Pia, comes in a later release (ADR 0117, step 4).
- **Correctness signals.** clang-tidy and the clang static analyzer on changed lines; the compiler's tests under AddressSanitizer, UndefinedBehaviorSanitizer and ThreadSanitizer; fuzzing of everything piac reads from outside (source, module interfaces, proof certificates, the language server's messages); generated programs compiled by Pia and C and compared; and verifier mutation testing, which breaks proved code on purpose and expects a goal to fail.
- **History and trends.** Every run on main is recorded, and a sustained change in a wall time opens an issue.
- **Build times in every comparison.** Every table comparing Pia with another language shows how long each program takes to prove, compile and link, beside how fast it runs.
- **Charts on this page**, drawn from the recorded history when the site is built.
