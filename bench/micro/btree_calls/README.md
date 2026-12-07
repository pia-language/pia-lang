# btree_calls, the B+ tree's insert called from two places

`Pia.Mem.BtreeMap.insert` against C++'s `std::map::insert` and Rust's `BTreeMap` (through `entry`, so that a present key keeps its value, as in C++), with `insert` called from two functions of the module ([#1021](https://github.com/pia-language/pia-lang/issues/1021)). [bench/micro/btree](../btree/README.md) calls it from one, so LLVM inlines it there; real programs call a map's insert from many places, so this benchmark measures the call that is not inlined. It uses the same keys, `i * 2654435761 mod 2^32`, and the same default allocators.

| Case | Built with the clock paused | Timed, n operations an iteration |
| --- | --- | --- |
| `insert` | nothing | insert `n` keys into an empty map, then free it |
| `insert_present` | a map of `n` keys | insert each of them again, which leaves the map as it is, counting the keys added (0) |

`btree_calls_test` checks that every case returns the same value in all three languages.

## Results

Measured on a 4-core Intel Xeon at 2.30 GHz cloud container, shared with other work, with programs built by `bazel build -c opt` (flags in [bench/codegen/flags.bzl](../../codegen/flags.bzl)). "Before" is main at 764d4ab, where a call passed and returned the map's record by value, one argument and one result per field; "after" passes it by reference ([codegen.md](../../../docs/codegen.md#values-a-call-hands-back)). Time per operation is in nanoseconds, the median of 3 repetitions, each at least 0.2 s of timed work; instructions per operation are cachegrind's, over 4 iterations at 1,000 keys and 2 at 65,536.

| Case | n | Pia before | Pia after | C++ | Rust | Pia instructions before | after |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| insert | 1,000 | 1,477 | 476 | 25 | 37 | 7,516 | 1,382 |
| insert | 65,536 | 912 | 112 | 188 | 89 | 7,042 | 818 |
| insert | 1,048,576 | 1,024 | 147 | 747 | 135 | | |
| insert_present | 1,000 | 763 | 25 | 13 | 12 | 6,734 | 516 |
| insert_present | 65,536 | 776 | 51 | 99 | 73 | 6,835 | 600 |
| insert_present | 1,048,576 | 865 | 75 | 527 | 133 | | |

Pia's insert into an empty map at 1,000 keys is mostly making the map's five page heaps (#946), as in bench/micro/btree. C++'s times at 65,536 keys and more varied by tens of percent between runs on this machine.

## Build times

On the same machine, with `tools/bench/build_times.py --runs 1` and a `piac` from the branch that added this benchmark, in seconds. Pia's clean build proves the 21 library modules the cases import; `btree_calls.pia` itself builds in 13 s with its proofs cached (14 s before the change). The full table is on [Build times](../../../docs/build-times.md).

| Cases | Clean build | Rebuild, proofs cached | Flags |
| --- | ---: | ---: | --- |
| Pia | 620.60 | 112.40 | `piac -O3 --target=x86_64-unknown-linux-gnu --cpu=x86-64-v3` |
| C++ (clang 18.1.3) | 0.58 | 0.58 | `clang++ -O3 -ffp-contract=off -fno-stack-protector -fomit-frame-pointer -march=x86-64-v3 -std=c++20 -c` |
| Rust (rustc 1.97) | 0.52 | 0.52 | `rustc --edition=2021 --crate-type=staticlib -Copt-level=3 -Cdebuginfo=0 -Ctarget-cpu=x86-64-v3` |
