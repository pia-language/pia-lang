# coro, coroutines on stacks of their own

`Pia.Coro`'s coroutines ([#989](https://github.com/pia-language/pia-lang/issues/989), [ADR 0119](../../../docs/adr/0119-coroutines-on-stacks-proved-big-enough.md)) against the same kind in C++, Boost.Context's `fiber`, and against the coroutines C++20 and Rust have built in, which have no stack: the compiler turns each into a state machine.

| Case | Built with the clock paused | Timed, n operations an iteration |
| --- | --- | --- |
| `resume` | one coroutine that adds a counter to what it is sent | resume it with a value and read what it yields, n times |
| `spawn` | nothing | make a coroutine, run it to its end, take what it ends with and free it, n times |
| `walk` | a balanced binary tree of n keys | walk it in order with a recursive generator, which is made and freed inside the clock |

What each side does:

- **Pia**: `make`, `make_deep`, `resume` and `cancel` as a program calls them. A stack is as big as the compiler proved the body needs, from the default heap; the walk's is for a tree 13 high.
- **Boost**: `boost::context::fiber` with its default stack allocator, `fixedsize_stack` (`malloc`) at its default size, and values crossing through a variable both sides see. Both switches save the floating-point control words.
- **C++20**: a generator written as `std::generator` (C++23) is, whose recursive walk is a coroutine for each node, resumed straight at the innermost one.
- **Rust**: `async` functions polled by hand. The recursive walk boxes a future for each node, and every poll goes down from the root, which is how nested futures work.

`coro_test` checks that every case returns the same value in all four programs.

## Results

Measured on a shared 4-core Intel Xeon at 2.60 GHz cloud container with programs built by `bazel build -c opt` (flags in [bench/codegen/flags.bzl](../../codegen/flags.bzl)). Time per operation in nanoseconds: each round takes the median of 5 repetitions of at least 0.3 s, and the table has the lowest of 5 rounds, since other work shares the machine. Instructions per operation are cachegrind's.

| Case | Pia | Boost.Context | C++20 | Rust | Pia instructions | Boost | C++20 | Rust |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| resume | 9.3 | 43.4 | 2.4 | 3.2 | 90 | 245 | 25 | 46 |
| spawn | 81.9 | 57.3 | 13.1 | 13.8 | 521 | 623 | 181 | 197 |
| walk | 21.3 | 49.2 | 27.7 | 75.2 | 229 | 261 | 287 | 532 |

- **A resume is there and back in 9 ns**, against Boost's 43. Boost's switch saves every register a call must keep and goes through a `fiber` object each way; Pia's names what it overwrites, so the compiler saves only what is in use.
- **A stackless resume is still about 3 times quicker**, because it is a call. A program that suspends in one place wants that kind; one that suspends at any depth wants this one, as the walk shows: Pia's recursion keeps its place on its stack, where C++20 makes a frame for each node and Rust polls down from the root for each key.
- **A resume also notes where the thread's own stack is**, 17 of its 90 instructions, so that a C function the coroutine calls runs there (ADR 0119, section 6).
- **Making a coroutine takes fewer instructions than Boost's and 1.4 times as long.** Each makes one block, which for Pia holds the stack and the three slots that values cross in. Most of Pia's work is its default heap's, where Boost calls `malloc`: [#1862](https://github.com/pia-language/pia-lang/issues/1862).

## Build times

On the same machine, with `tools/bench/build_times.py --runs 1` and a `piac` from the branch that added this benchmark, in seconds. Pia's clean build proves the 11 library modules the cases import, and `Pia.Mem.Heap` is 172 s of it; `coro.pia` itself takes 7.5 s, and 3.6 s with its proofs cached. The C++ times are for compiling the cases alone: Boost.Context's own sources are built once by Bazel and are not counted. The full table is on [Build times](../../../docs/build-times.md).

| Cases | Clean build | Front end | Encoding | Proving | Code generation | Rebuild, proofs cached | Flags |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| Pia | 202.29 | 34.29 | 31.46 | 128.66 | 7.88 | 29.06 | `piac -O3 --target=x86_64-unknown-linux-gnu --cpu=x86-64-v3` |
| Boost.Context (clang 18.1.3) | 0.80 | | | | | 0.80 | `clang++ -O3 -ffp-contract=off -fno-stack-protector -fomit-frame-pointer -march=x86-64-v3 -std=c++20 -c` |
| C++20 (clang 18.1.3) | 0.44 | | | | | 0.44 | the same |
| Rust (rustc 1.97) | 0.51 | | | | | 0.51 | `rustc --edition=2021 --crate-type=staticlib -Copt-level=3 -Cdebuginfo=0 -Ctarget-cpu=x86-64-v3` |
