# 117. Micro benchmarks time one operation: Google Benchmark drives every language through the C ABI, `Pia.Bench` is the same harness in Pia, and instructions per operation gate

Date: 2026-12-06

Status: Accepted

Builds on [ADR 0099](0099-continuous-performance-and-quality-gates.md) (counters gate, clocks trend, comparisons report; its section 3 asks for kernel micro benchmarks), [ADR 0075](0075-codegen-benchmarks-against-c-cpp-rust-zig.md) (codegen benchmarks against C, C++, Rust and Zig), [ADR 0065](0065-lowerings-written-in-pia.md) (lowerings), [ADR 0098](0098-optimising-from-proved-facts.md) (optimising from proved facts) and [ADR 0105](0105-ranges-walks-and-set-operators.md) (the walk protocol). Asked for by Dean on 2026-12-06, after the B+ tree investigation (#925, #926, #927, PR #930): "it would be useful for us to use something like Google Benchmark and maybe even have an implementation that's pure Pia."

## Context

Every codegen benchmark today (`bench/codegen`, ADR 0075) is a whole program. It prints its answers, and `tools/bench/codegen_bench.py` measures the process: wall time over several runs, and cachegrind's instruction count for the whole run on a smaller input. That is the right shape for a public comparison, and the wrong one for finding out why a program is slow:

- **One number per program.** `bench/codegen/btree` does inserts, hits, misses, a walk and erases in one run, and reports one time. Finding that erase cost 1,580 instructions an operation against `std::map`'s 316, lookup 375 against 240, and a walk step 443 against 21 took a hand-built variant of `bt_run` with a mask of phases, proved separately, linked by hand and run under cachegrind once per mask (project notes, 2026-12-05). The next container, the red-black tree on segmented storage, needs the same numbers, and so does every library kernel ADR 0099 section 3 lists.
- **No harness.** Each comparison writes its own timing loop, or none. There is no shared way to pick an iteration count, repeat, report a spread, or keep a compiler from deleting the work.
- **Clocks only on the whole run.** ADR 0099 gates deterministic counters. A per-operation instruction count is deterministic and is exactly what a container change moves, but nothing measures it.

[Google Benchmark](https://github.com/google/benchmark) (Apache 2.0, version 1.10.0 in the Bazel Central Registry as `google_benchmark`) is the usual answer in C++. Its pieces are the ones this needs:

- **Calibration.** A benchmark runs with a growing iteration count until one run lasts at least `min_time` (0.5 s by default): each next count is the last one times `1.4 * min_time / seconds`, or times 10 when the last run took under a tenth of `min_time`, at least one more than before, and at most 10^12. `--benchmark_min_time=<n>x` fixes the count instead. An optional warm-up runs first for `min_warmup_time`.
- **Repetitions and statistics.** `--benchmark_repetitions=<r>` runs the calibrated count `r` times and adds aggregates: mean, median, standard deviation and coefficient of variation.
- **Two clocks.** Each run reports `real_time` (a monotonic clock) and `cpu_time` (the process's CPU clock), per iteration, in a chosen unit.
- **Rates and counters.** `SetItemsProcessed` and `SetBytesProcessed` give `items_per_second` and `bytes_per_second`; user counters are added by name.
- **Keeping the work.** `DoNotOptimize(x)` is `asm volatile("" : : "r,m"(x) : "memory")` (with `"+r,m"` for a non-const value): the compiler must have `x` in a register or memory, and must assume the assembly reads and writes all memory. `ClobberMemory()` is `asm volatile("" : : : "memory")`.
- **Output.** `--benchmark_format=json` (or `--benchmark_out=<file>`) writes `{"context": {...}, "benchmarks": [...]}`: the context has `date`, `host_name`, `executable`, `num_cpus`, `mhz_per_cpu`, `cpu_scaling_enabled`, `caches`, `load_avg`, `library_version`, `library_build_type` and `json_schema_version` (1); each entry has `name`, `family_index`, `per_family_instance_index`, `run_name`, `run_type` (`iteration` or `aggregate`), `repetitions`, `repetition_index`, `threads`, `iterations`, `real_time`, `cpu_time`, `time_unit`, then `aggregate_name` and `aggregate_unit` for aggregates, and any rates and counters. A tool that reads Google Benchmark's JSON reads every language's results the same way.

Rust's `std::hint::black_box` (stable since 1.66) plays `DoNotOptimize`'s part on the Rust side.

What Pia adds to the problem is that its optimiser knows more. A Pia function marked `pia-ends` is `mustprogress` and, when its calls all return, `willreturn` (`src/codegen/Codegen.cpp`), so LLVM may delete a call whose result is unused. ADR 0098 lets codegen use proved facts as `llvm.assume`s, `nsw` and ranges, so a value a contract pins down can be folded to a constant. A timing loop around a pure function written naively in Pia measures nothing. Keeping the work has to be stated in a way the verifier accepts and the optimiser cannot see through, without weakening any proof.

## Decision

### 1. A case is one C-ABI function, in any language, and the driver owns the clock

A micro benchmark case is a name, the number of operations one iteration does at size `n` (`items(n)`), and one function exported with the C ABI from the language under test, `uint64_t mb_<case>(int32_t n, int32_t iters)`. It builds what it needs, such as a map of `n` keys for a lookup or nothing for an insert, then does its `items(n)` operations `iters` times, and frees what it built. The driver exports two functions, `micro_resume` and `micro_pause`, and the case calls them around exactly the work to time; it starts paused. A case whose every iteration needs fresh state (erase needs a full map each time) pauses around the refill. A case that cannot do its work, because memory ran out, calls `micro_fail`, and the driver reports the run as an error instead of timing work that was not done. The case returns a value made from every operation it timed (a sum, a count), and the driver keeps it.

*Amended in step 2 (2026-12-06).* This section first gave a case three functions, `setup`, `body` and `teardown`, over a context pointer. A Pia map cannot cross the C ABI as an opaque context and come back, so the case keeps its state in one call instead, and the clock's edges are calls into the driver. The clock, calibration, repetitions, statistics and output are still the driver's alone.

Because every language's case is called by the same driver through the same ABI, the timing code is identical for Pia, C++ and Rust, and each side differs only in the work under test. The driver calls a case once for each batch Google Benchmark asks for, so the call costs nothing per operation; a case reports `items(n)` with `SetItemsProcessed` and is compared per item.

Like-for-like work (CLAUDE.md, Design gaps) is checked per case, not per program: each language's case builds the same state, does the same operations in the same order, and frees what it allocates within the same timed region. An insert case builds from empty and drops the map while the clock runs, as `std::map`'s and `BTreeMap`'s destructors run inside theirs. Every benchmark has a test, like ADR 0075's `same_output_test`: each program's `--check <n>` runs every case once at a small `n` and prints what it returns, and the lines must match.

### 2. Two drivers with one output: Google Benchmark, and `Pia.Bench`

- **`bench/micro/driver.cc`** is a Google Benchmark program, linked with `google_benchmark` 1.10.0 from the Bazel Central Registry. A Bazel macro, `micro_benchmark` in `bench/micro/defs.bzl`, takes the case table and the Pia, C++ and Rust sources (as `codegen_benchmark` does), and registers one Google Benchmark family per case and language, named `<case>/<lang>/<n>`. Each family runs `while (state.KeepRunningBatch(k))` with `k = state.max_iterations`, pauses the timer, and calls the case once with `iters = k`, so the driver's loop adds no work between operations, and `DoNotOptimize`s each result. This is how C++ and Rust are measured, and how Pia is measured for a comparison.
- **`Pia.Bench`** is the same driver written in Pia, in `lib/Pia/Bench.pia`, for Pia programs and library authors who want micro benchmarks without a C++ toolchain. It implements Google Benchmark's calibration rule, minimum time, warm-up, repetitions and aggregates exactly as the Context section gives them, reads the same flags (`--benchmark_filter`, `--benchmark_min_time`, `--benchmark_min_warmup_time`, `--benchmark_repetitions`, `--benchmark_format`, `--benchmark_out`), and writes the same JSON, `library_version` set to `pia-bench <pia version>`. Its cases are Pia functions, so it calls them directly, with no ABI between the loop and the work.

A case written in Pia runs under either driver. Both are run on Pia cases in CI (section 6), and a test compares their instruction counts per item, which must agree within 1%: `Pia.Bench` is checked against the reference harness rather than trusted.

### 3. Keeping the work in Pia: `keep`, `launder` and `clobber`, as proved functions with trusted one-line lowerings

`Pia.Bench` exports three functions. Each has a Pia body the verifier proves and the REPL runs, and an `@lower` (ADR 0065) that codegen splices in its place. Each lowering is one `llvm.inline_asm` op with side effects and an empty template, so it emits no instruction on either target; the trust report lists each as a lowering, with its text's SHA-256, as it lists every other. Lowerings are parsed against the dialects `docs/codegen.md` lists, which do not name `llvm`; step 4 admits the one op `llvm.inline_asm`, and only with an empty template, so a lowering still cannot hide code in assembly.

- **`keep (x : t) : unit`**, Google Benchmark's `DoNotOptimize` on a value. The body is `()`. The lowering takes `x` with the constraint `r,m` and clobbers memory, so the value must be computed and the asm counts as a use. For a scalar `t` it is generic over every integer, float and `bool` type; for a buffer or record it takes the address, so the stores that built it must happen.
- **`launder (x : t) : t`**, `DoNotOptimize` on a value that later code reads. It has `ensures result = x`, so a benchmark's later goals prove as if it were not there. The lowering ties `x` to the result with `+r,m`, so LLVM sees an unknown value. A value that does not change is the actual behaviour of the empty asm, so the `ensures` is true of the lowering: its trust is the same as any lowering not yet proved (ADR 0065 section 3), and is listed.
- **`clobber () : unit`**, `ClobberMemory`. The body is `()` and the lowering clobbers memory, so stores before it happen and loads after it reload. The verifier does not havoc memory at it, since the asm writes nothing; it is a barrier for the optimiser, not for the logic.

Three rules make these hold against Pia's optimiser:

- **No `willreturn` through them.** Inline assembly already keeps a function from being marked `willreturn` (`Codegen.cpp`), so a function that calls `keep` is not deleted when its result is unused. `endsByShape` already treats inline assembly as not ending by shape, so the lowering itself is not marked either. No change is needed; a codegen test pins both.
- **No proved fact flows through `launder`.** ADR 0098's facts become `llvm.assume`s, ranges and `nsw` flags. A fact about `launder`'s result whose proof uses its `ensures` would let LLVM fold the laundered value back to `x`, which is the thing `launder` exists to prevent. So the proved-facts pass (ADR 0098 section 2) gets one rule: a fact whose premises name the `ensures` of a function lowered to inline assembly with side effects is classed `trusted`, which codegen does not use by default. The verifier still uses the `ensures`, so no goal gets harder. The rule needs no attribute or new syntax: it follows from what the lowering is, and it applies to any library's lowering of that kind, not only `Pia.Bench`'s.
- **Benchmarks are compiled as programs are.** A micro benchmark is built with the same `-O3`, LTO and proved-facts settings as the program it stands for, so the numbers describe the code users get. `keep` sits on the case's result, not inside the measured loop, unless the case is about one operation's latency; a `keep` inside a hot loop changes register allocation, as it does in C++.

### 4. Clocks and counters: wall and CPU time trend, instructions per item gate

- **Clocks.** `Pia.Bench` reads `clock_gettime` through `Pia.Sys.Posix`: `CLOCK_MONOTONIC` for real time, as Google Benchmark's `steady_clock` does on both platforms, and `CLOCK_PROCESS_CPUTIME_ID` for CPU time. A new `Pia.Sys.Clock` module wraps the two with contracts (the monotonic clock never goes back; a reading is in range), so a duration is a `u64` of nanoseconds proved not to underflow. Both are trend-tier metrics (ADR 0099 section 1). Cycle counters (`rdtsc`, `cntvct_el0`) are left out as clocks: they need per-machine calibration. The PMU's counters are read for analysis instead (below).
- **Instructions per item.** CI runs each case under cachegrind with a fixed iteration count (`--benchmark_min_time=<k>x`, `k` from the case table) and `--instr-at-start=no`. The driver's `micro_resume` and `micro_pause` turn instrumentation on and off, with Valgrind's client requests `CACHEGRIND_START_INSTRUMENTATION` and `CACHEGRIND_STOP_INSTRUMENTATION` (Valgrind 3.22 and later). What a case builds and frees with the clock paused, calibration and the driver are not counted, so the count over `k * items(n)` is the instructions one operation retires. It is deterministic, as ADR 0099 requires of a gate. The client requests are a few instructions that do nothing outside Valgrind, so the same binary is timed and counted. `driver.cc` gets them from `valgrind/cachegrind.h`, which, like `valgrind.h`, is under a BSD-style licence that its header states applies to that file alone; the rest of Valgrind is GPL and is only run as a tool, never linked, as CI already does for `compiler_bench.py`. `Pia.Bench` issues the same client request as a lowering of the documented magic instruction sequence for each target (`rol`/`xchg` on x86_64, `ror`/`orr` on arm64), written from Valgrind's documentation of the protocol, not copied from a GPL file.
- **Hardware counters** (amendment, Dean 2026-12-07, on a decision card for the hash map workload study, whose analysis needs counters, not only nanoseconds). With `MICRO_PERF=1`, `driver.cc` also reads the CPU's counters over exactly the timed region: `micro_resume` starts them and `micro_pause` stops them, beside the clock and the cachegrind requests. `bench/micro/counters.cc` reads cycles, instructions, branch misses, L1 data cache load misses, last-level cache load misses and data TLB load misses: on Linux as one `perf_event_open` group, user space only, so an unprivileged process can count at `perf_event_paranoid` 2 or below; on macOS through the kperf and kperfdata frameworks that Instruments' CPU Counters use, loaded at run time and naming each event as this CPU's event database does (Apple silicon has no last-level cache event, so the L2 miss event stands in), which needs root. A group the PMU had to multiplex is not reported, since its totals would be estimates. Each benchmark then reports `hw_<event>_per_item`, and `micro_bench.py --counters` puts the medians in its report. They depend on the machine, so they are report-tier and never gate; cachegrind's count stays the gate. Google Benchmark's own `--benchmark_perf_counters` (built with libpfm, `--define pfm=1`) was not used: it reads Linux only, and a `--define` changes the configuration of every target in the build, so CI's cache for LLVM and Z3 would start cold. `Pia.Bench` (step 4) reads the same counters through the same file when it lands.
- **Records.** `tools/bench/records.py` gains a `micro` suite that reads Google Benchmark JSON, from either driver, into ADR 0099 records: `micro/<case>/<lang>/<n>/instructions_per_item` (gate), `real_ns_per_item` and `cpu_ns_per_item` (trend, from the median aggregate), and the coefficient of variation (report). `tools/bench/micro_bench.py` runs the drivers, both modes, and writes the records; `gates.toml` gates instructions per item at +5%, as ADR 0099 gates kernels, for Pia only. C++ and Rust numbers are the reference line and are report-tier, as in ADR 0075.

### 5. Reports keep build times beside run times

A micro benchmark comparison on pia-lang.dev is a table per case with ns per item and instructions per item for each language and size, and, beside it, the build times `tools/bench/build_times.py` measures for the same programs (CLAUDE.md, ADR 0032 amendment): Pia's proving, front end, code generation and link, clean and with proofs cached, and each other compiler's flags, version and machine. Each `micro_benchmark` target gets a line in `tools/bench/build_times.json` and a row in `docs/build-times.md`.

### 6. The first users: the B+ tree, then the red-black tree and the kernels

`bench/micro/btree` measures `Pia.Mem.BtreeMap`, `std::map` and Rust's `BTreeMap` at `n` = 1,000, 65,536 and 1,048,576 keys, so the working set is in L1, in L2 and in memory, with ADR 0075's keys (`i * 2654435761 mod 2^32`):

| Case | Built with the clock paused | Timed, `items(n) = n` | Paused between iterations |
| --- | --- | --- | --- |
| `insert` | nothing | insert `n` keys into an empty map, then drop it | |
| `lookup_hit` | a map of `n` keys | look up each of them, summing values | |
| `lookup_miss` | a map of `n` keys | look up `n` absent keys, counting hits (0) | |
| `walk` | a map of `n` keys | walk in key order, summing keys | |
| `erase` | a map of `n` keys | erase every key, in insertion order | refill the map |

Each map is made on its language's default allocator, as `bench/codegen/btree` does, and starts empty with no presizing. The whole-program `bench/codegen/btree` stays: it is the public comparison ADR 0075 describes, and the micro cases explain it. The red-black tree map (ADR 0116, PR #943) is the second user, with the same cases. ADR 0099's kernel list (matvec, RMSNorm, softmax, RoPE, exp, sin and cos, `Pia.Simd` dot, sort, inflate block, UTF-8 validate) moves to `bench/micro`, replacing the planned `bench/kernels/` C drivers.

### 7. Steps

1. This ADR.
2. `google_benchmark` 1.10.0 in `MODULE.bazel`; `bench/micro/driver.cc` and `defs.bzl`; `bench/micro/btree` with its Pia, C++ and Rust cases, its same-output test, and a README with the first numbers and build times; `tools/bench/micro_bench.py`, the `micro` suite in `records.py`, and `gates.toml` entries at the report and trend tiers. Bench tooling, not a release feature: it lands on main when it is green.
3. A CI job beside the codegen benchmark that runs the instruction counts on every PR and the timings nightly, a checked-in baseline (`bench/micro/baseline.json`, taken from CI's own run), and Pia's instructions per item moved to the gate tier at +5%. `gates.toml` gains `names`, a glob that limits a rule's tier to the names it matches (`*/pia/*`), so C++ and Rust stay report-only; the gate and the ratchet read `--micro`.
4. `Pia.Sys.Clock`, and `Pia.Bench`: `keep`, `launder`, `clobber`, the clock reads, calibration, repetitions, aggregates, flags, JSON output, and the cachegrind client request; the proved-facts rule of section 3. Tests in `tests/std` and `tests/codegen` (the asm survives `-O3`; a pure call kept by `keep` is not deleted; `launder` blocks folding of a contract-pinned value), and the cross-check against `driver.cc` from section 2. Docs: `docs/library.md` row, a section of `docs/performance.md`, `docs/features.md` line, and the `pia-language` and `piac-build` skills.
5. The red-black tree cases, then the kernels of ADR 0099 section 3.

**What waits, and what ships without it.** Until step 4, Pia cases run only under `driver.cc` through the C ABI: the numbers are the same, but a Pia user needs a C++ toolchain to write a micro benchmark. Threaded cases (Google Benchmark's `->Threads(k)`, which `spread` would drive) and asymptotic fits (`->Complexity()`) are left for later ADRs; no case here needs them, and nothing named in this ADR is weaker for their absence. `Pia.Bench` (step 4) ships in the next minor release after 0.2.0 (Dean, 2026-12-06, on a decision card after [ADR 0118](0118-versioning-and-a-roadmap-without-version-numbers.md) renumbered the releases). Steps 2 and 3 are bench tooling, tied to no release, and land on main when green.

## Consequences

- Every container and kernel change can say what it did to one operation, in instructions that gate and nanoseconds that trend, without a hand-built variant of the program.
- Pia, C++ and Rust are timed by one harness, so a gap between them is in the work, not in the loop around it.
- `Pia.Bench` makes micro benchmarks a Pia program like any other, and its numbers are checked against Google Benchmark's on the same cases.
- `keep`, `launder` and `clobber` add three trusted lowerings to the trust report of any program that uses them. They are empty assembly; the trust is that the empty assembly changes nothing, which is what it does.
- The proved-facts rule of section 3 only removes facts from codegen, never from proofs, so it cannot make a program wrong; it can make one slower, which for `launder` is its purpose. Today no other lowering has side-effecting inline assembly with an `ensures` about its result, so no existing program loses a fact.
- One more Bazel dependency, `google_benchmark`, used only by `bench/micro`; piac, pia and pia-lsp do not depend on it.

## Checklist (docs/adr/README.md)

- **Strongest guarantee by default.** Nothing here relaxes a proof. `launder`'s `ensures` is still used by the verifier; section 3's rule only withholds facts from the optimiser.
- **Deferred steps.** Listed in section 7 with what ships without each. None leaves an abstraction weaker than its name.
- **No workarounds in public APIs.** `keep`, `launder` and `clobber` are the concept itself, not stand-ins; the case functions take what their work needs and nothing else.
- **Benchmarks do like-for-like work.** Section 1: same state, same operations, same frees inside the timed region, default allocators, no presizing, same-output tests per case. Section 5: build times beside run times.
