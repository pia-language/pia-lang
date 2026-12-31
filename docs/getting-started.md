# Getting started

This page builds `piac`, proves a first program, compiles it, and sets up VS Code.

## Requirements

- **Bazelisk.** Pia builds with Bazel, at the version in `.bazelversion`. [Bazelisk](https://github.com/bazelbuild/bazelisk) reads that file and fetches the right Bazel. On macOS, `brew install bazelisk`.
- **A C++23 compiler with `std::format`.** On macOS, Xcode 15 or its command line tools. On Linux, GCC 13, or Clang with the C++ library of GCC 13. LLVM, MLIR and Z3 build as C++17.
- **Network access** to the Bazel Central Registry and GitHub for the first build, which fetches LLVM, MLIR and Z3.

Pia is developed on Apple silicon Macs, and builds, proves, compiles and runs on Linux x86_64 too ([ADR 0049](adr/0049-targets-are-theories.md)).

## Build

```sh
git clone https://github.com/pia-language/pia-lang.git
cd pia-lang
bazel build //tools/piac //tools/pia-lsp
```

The first build compiles the parts of LLVM and MLIR that Pia uses, which takes 15 minutes or more. Later builds reuse the disk cache in `~/.cache/pia-bazel-disk`, including after `bazel clean`.

The compiler is now at `bazel-bin/tools/piac/piac`. The examples below call it `piac`, so put it on your `PATH` or make an alias:

```sh
alias piac="$PWD/bazel-bin/tools/piac/piac"
```

Run the tests with:

```sh
bazel test //...
```

### In a Claude Code cloud session

A cloud session's container has 4 cores, too few to build LLVM in a session, so it builds the way CI's Linux job does: every action runs on [BuildBuddy](https://www.buildbuddy.io)'s executors, and its cache holds what CI already built. The environment's setup script runs

```sh
sh pia-lang/tools/cloud/setup.sh
```

which installs Bazelisk as `bazel`, adds `--config=cloud` (in `.bazelrc`) to the ignored `user.bazelrc`, and installs the prebuilt `pia`, `piac` and `pia-lsp` from the latest green `main` with `tools/release/pia-update`, which the agent plugin's servers need ([Cloud sessions](agents.md#cloud-sessions)). The BuildBuddy API key is the environment's `BUILDBUDDY_API_KEY` variable, which `tools/cloud/buildbuddy-credential-helper` hands to Bazel at build time, so it is never written to a file. The session's network proxy refuses GitHub source archives of repositories outside the session, so BuildBuddy also downloads external archives for these builds. After that, `bazel build` and `bazel test` work as above.

## Prove a program

Save this as `clamp.pia`:

<!-- example: clamp.pia -->
```ocaml
let clamp (lo : i32) (hi : i32) (x : i32) : i32
  requires lo <= hi
  ensures lo <= result && result <= hi
  ensures lo <= x && x <= hi ==> result = x
= if x < lo then lo else if x > hi then hi else x
```

`requires` is a precondition: callers must prove it, and the body may assume it. `ensures` is a postcondition, where `result` is the value returned. Ask `piac` to prove it:

```console
$ piac --verify clamp.pia
clamp.pia:3:3: proved: the postcondition holds [presburger]
clamp.pia:4:3: proved: the postcondition holds [presburger]
2 proved, 0 failed, 0 skipped
```

Each line is one *goal*, a fact the compiler had to establish, with its source location and how it was proved: `intervals` for the cheap range analysis, `smt` for Z3. The exit status is 0 when nothing failed.

Now break it. Change the postcondition to the wrong claim `ensures lo < result`, and `piac` shows inputs where it is false:

<!-- example: clamp_bad.pia -->
<!-- expect: fail -->
```ocaml
let clamp (lo : i32) (hi : i32) (x : i32) : i32
  requires lo <= hi
  ensures lo < result
= if x < lo then lo else if x > hi then hi else x
```

```console
$ piac --verify clamp_bad.pia
clamp_bad.pia:3:3: failed: the postcondition holds
  counterexample: lo = 0, hi = 0, x = 0
0 proved, 1 failed, 0 skipped
```

The counterexample is an input that breaks the claim. Here all three are 0, so `clamp` returns `x`, and `0 < 0` is false. The values are a model the solver found, nearest 0 where it can, so they can look arbitrary at times, but they always break the goal.

## Compile a program

`piac --emit=obj` proves the program, then compiles it to an object file for the machine it runs on. Code is generated only when no goal fails.

A file is a module, and everything in it is private unless an interface the module claims lists it ([ADR 0039](adr/0039-module-and-interface-syntax.md)). A file with no `module` header exports nothing. To call `clamp` from C, give the file a header and list `clamp` in an interface marked `@abi(c)`, which keeps C names:

<!-- example: clamp_c.pia -->
```ocaml
module Clamp : Clamping

interface Clamping @abi(c) = sig
  let clamp : (lo : i32) -> (hi : i32) -> (x : i32) -> i32
    requires lo <= hi
    ensures lo <= result && result <= hi
end

let clamp (lo : i32) (hi : i32) (x : i32) : i32
  requires lo <= hi
  ensures lo <= result && result <= hi
  ensures lo <= x && x <= hi ==> result = x
= if x < lo then lo else if x > hi then hi else x
```

The interface can promise less than the function proves: here it leaves out the last postcondition, and the compiler proves that what the function ensures implies what the interface says.

```sh
piac --emit=obj -o clamp.o clamp_c.pia
```

Each exported function becomes a C function. A C declaration for `clamp` is:

```c
#include <stdint.h>
int32_t clamp(int32_t lo, int32_t hi, int32_t x);
```

```sh
cc main.c clamp.o -o main
```

The [C ABI](codegen.md#c-abi) section of the codegen notes says how slices, arrays and records are passed. Other outputs stop earlier in the pipeline: `--emit=mlir` prints the Pia dialects, `--emit=core` the core MLIR dialects, `--emit=llvm` the LLVM IR and `--emit=asm` the assembly.

## Contracts written once

When a definition's contract is the same as its interface's, leave it off the definition. A function, lemma or spec function an interface lists, generic or not, defined with no `requires`, `ensures`, `costs` or `reads`, takes the interface's contract, with the parameters renamed to the definition's ([ADR 0077](adr/0077-definitions-inherit-interface-contracts.md)). The body is proved against it, and callers in the module use it, so here `five` proves from what `count_to` inherited, even though `count_to`'s loop hides its result from the verifier:

```ocaml
module Counting : Counter

interface Counter = sig
  let count_to : (n : u32) -> u32
    requires n < 1000
    ensures result = n
end

let count_to (m : u32) : u32
=
  let i : mutable u32 = 0 in
  while i < m
    invariant i <= m
    decreases m - i
  do
    i <- i + 1
  done;
  i

let five (k : u32) : u32
  ensures result = 5
= count_to 5
```

It is all or nothing: a definition that states any of those clauses states its whole contract, which may be stronger than the interface's, as `clamp`'s is above. A `decreases` measure alone does not count. A goal an inherited clause raises points at the interface's line, where the clause is written. A spec function is exported with its definition, so its interface artifact states the clauses it took, and an importer that sees it `@opaque` still gets them; a spec function that states its own contract is proved to meet the interface's, as an ordinary function is (`tests/verify/spec_interface.pia`). The `repeated_contract` lint flags a definition that states exactly its interface's contract, with a fix that deletes it, and `pia-lsp` shows an inherited contract when you hover over the function. Similarly, a transparent type definition shown in a claimed interface (`let t = type ...`) is brought into the module automatically and need not be repeated in the module body; an abstract type (`let t : type`) still requires a concrete definition in the module.

## Use another module

Another file reaches `clamp` by importing the interface that lists it. The importer is built against the interface alone, as an *interface artifact*, which `piac --emit=interface` writes, one file per interface (here `Clamp.Clamping.piai`):

```console
$ piac --emit=interface -o . clamp_c.pia
```

`import Clamp.Clamping` finds that file on the interface path, which `--iface-path` gives, and the module's items are then `Clamp.clamp`:

<!-- example: fit.pia -->
<!-- flags: --iface-path=. -->
```ocaml
import Clamp.Clamping

let fit (lo : i32) (hi : i32) (x : i32) : i32
  requires lo <= hi
  ensures lo <= result
= Clamp.clamp lo hi x
```

```console
$ piac --verify --iface-path=. fit.pia
fit.pia:6:3: proved: the precondition of 'Clamp.clamp' holds [presburger]
fit.pia:5:3: proved: the postcondition holds [presburger]
2 proved, 0 failed, 0 skipped
```

The call is checked against the interface's contract, never against the body of `clamp`: `fit` proves the precondition `lo <= hi` from its own, and its postcondition follows from what the interface ensures. The artifact holds only the interface, without comments, private items or bodies, so changing any of those leaves it byte-for-byte the same, and nothing that imports it is rebuilt. To link, compile both files to objects and pass both to the linker. In Bazel, the `pia_library` rule in `//tools/piac:pia.bzl` does all of this, and each module sees only the interfaces of the modules it lists in `deps` ([ADR 0039](adr/0039-module-and-interface-syntax.md)).

## piac at a glance

| Command | What it does |
| --- | --- |
| `piac --verify f.pia` | prove every goal and print a report |
| `piac --emit=obj -o f.o f.pia` | prove, then compile to an object file |
| `piac --emit=asm f.pia` | prove, then print assembly (also `llvm`, `core`) |
| `piac --emit=obj --optimise-from=trusted -o f.o f.pia` | also optimise from facts whose proofs rest on a trusted item, such as an `extern`'s contract; by default (`proved`) only facts that rest on proofs alone reach LLVM ([codegen](codegen.md#arithmetic)); the certificate records the policy and each trusted fact used ([abi](abi.md#the-certificate-format)) |
| `piac --emit=obj --report=f.goals -o f.o f.pia` | the same, also writing the goal report `--verify` prints to `f.goals`; `pia_library` keeps it as `<name>.goals`, so a test can check what the build proved without proving it again |
| `piac --emit=obj --bitcode=f.bc -o f.o f.pia` | the same, also writing the module's unoptimised LLVM bitcode, for `--link` |
| `piac --link -o prog.o a.bc b.bc` | link a program's modules' bitcode and optimise it as one unit, so calls inline across modules ([codegen](codegen.md#stages)); bitcode whose goals were not checked is refused ([verifier](verifier.md)). `--keep-symbols` leaves the modules callable from a Pia object compiled apart, so that `--test-link=prog.o` can take it. What a `spread` runs on is added from the library beside `piac`, or from the modules that `--spread-runtime=m.bc` names |
| `piac --emit=bc -o f.bc f.pia` | ThinLTO bitcode with its summary, for a C or C++ link with `-flto=thin` that inlines Pia functions into their C callers ([codegen](codegen.md#stages)) |
| `piac --emit=interface -o dir f.pia` | write the module's interface artifacts to `dir` |
| `piac --emit=imports f.pia` | list the module's name, the interfaces it provides and the ones it imports, one a line (`module M`, `interface I`, `import N.J`), for a build tool to order modules by; it only parses, so none of the imports need be built yet |
| `piac --library-dir` | print the folder where a toolchain keeps the proved library that came with this piac, `lib/pia` beside it, whether or not it is there |
| `piac --verify --iface-path=dir f.pia` | prove a program that imports interfaces found in `dir` |
| `piac --verify --iface-path=dir --iface-dep-path=deep f.pia` | the same, where `deep` holds the interfaces the imported modules import: an imported generic's definition is checked with its own module's imports, which the program itself cannot name (`pia_library` passes them so) |
| `piac --emit=mlir f.pia` | print the program in Pia's MLIR dialects |
| `piac --verify --emit=mlir f.pia` | both, with each proved op marked `pia.proved` |
| `piac --verify --core-file=f.core f.pia` | also write the module's core file, which `pia-check f.core` reads to check that no goal the contract rules ask for is missing and none assumes what comes later, and to count the facts that calls promise, that definitions give, that other goals proved, that the function's contract asks for, that are axioms and that a loop keeps, and the goals that ask what the code says; `--require-facts` before the file refuses one with any other fact, but for what an `assume` says, `--require-kept` one where a call may keep memory that somebody else may hold where that matters, or where something may use the bytes that a call was lent and kept, `--require-copies` one with an instance of a generic that is not shown to run the code its proof proved, and `--solve` says how many goals its own solver proves again ([verifier](verifier.md#the-contract-checker)) |
| `piac --dump-smt f.pia` | print each SMT query sent to Z3 |
| `piac --dump-tokens f.pia` | print the token stream |
| `piac --dump-ast f.pia` | print the syntax tree |
| `piac --dump-expanded f.pia` | print the syntax tree after metaprograms run |
| `piac --test --test-link=f.c f.pia` | `--verify` with the file's `@test` items, then compile the file with a caller for each run case `Pia.Test.Gen` wrote (an `extern`'s rows, an imported function's rows, each example) and run them in a C harness built with `$CC`, the file's object and the `--test-link` files, checking each `ensures` at run time ([meta.md](meta.md#run-cases)); `--run-proved` also runs the rows of the file's proved functions, `--harness=h.c --test-object=t.o` only writes the harness and the object (the `pia_test` Bazel rule links and runs them), `--dump-cases` lists the cases and their inputs, and `--seed=N` (with `--verify` too) mixes `N` into the seed of every sampled case ([meta.md](meta.md#strength-and-sampling)). A property, `G.check f`, runs on 100 random rows, or on `--runs=N`; a row that breaks it is made smaller in up to `--shrink-budget=N` replays (500), and `--cases=DIR` keeps it in `DIR/<file>.cases.pia` and checks the rows kept there ([meta.md](meta.md#properties)) |
| `piac --test --test-link=m.bc f.pia` | the same, and run each `@anyorder` function in every order its threads could take, linked with the bitcode of the modules it uses, which without the flag is what lies beside their interfaces ([library](library.md#every-order)); `--max-orders=<n>` bounds the search, a million by default, and `--anyorder=f.bc` writes the file's bitcode for `piac --every-order f.bc m.bc` and runs nothing |
| `piac --every-order --calls=M.f,M.g f.bc m.bc` | run the `@anyorder` functions of that bitcode, and write what each different call of `M.f` and `M.g` read, wrote and returned, as a list in Lean ([library](library.md#every-order)). A function takes buffers of atomic words, or its first argument holds the address of a cell of 32 bytes of words with data after them |
| `piac --test --evidence=f.evidence f.pia` | the same, and when nothing fails write what the walks and the laws found: which functions over C they called, in how many walks, the seed, the target and the hash of each C file. Given without `--test`, to `--verify` or `--emit=obj`, the file is read, for the trust report and the certificate ([verifier.md](verifier.md#spec-functions-and-lemmas)) |
| `piac --check f.pia` | parse only |
| `piac --check --fragment=contracts f.pia` | parse a file of contract clauses alone |

`--target=<triple>` and `--cpu=<name>` choose the machine (`arm64-apple-macosx14.0.0` with `apple-m1`, or `x86_64-unknown-linux-gnu` with `x86-64-v3`; the default is the machine piac runs on, its CPU included; a `--target` alone gets that target's default CPU, and a `--cpu` the target does not know is an error), and `-O0` to `-O3` the optimisation level (default `-O3`, LLVM's full pipeline with its vectorisers). `--heap-bytes=<n>` sets how much address space a program's default heaps reserve between them, the target model's `Target.heap_bytes` (512 GiB on both targets, which is the most; 268435456, 256 MiB, is the least): only what they use is committed, and where the system refuses that much they ask for half, and half again, so lower it for a machine with little address space, and the build proves the changed model meets the theory's axioms ([#1375](https://github.com/pia-language/pia-lang/issues/1375)); Bazel sets it for every module with `--//tools/piac:heap_bytes=<n>`. `-g` writes DWARF debug info, so gdb and lldb stop at lines of the Pia file, step, watch and show its parameters and locals with their Pia types ([debugging.md](debugging.md) walks through both). `--meta-cycles=N` caps metaprogram expansion (default 32), `--meta-stats` prints each metaprogram's runs, steps and time to stderr ([meta.md](meta.md#what-metaprograms-cost)), and `--meta-memory=MiB` sizes the `arena` a compile-time call gets (default 256, [meta.md](meta.md#compile-time-calls)). `--stats=<file>` writes what the whole run cost as JSON: each phase's wall time, the MLIR ops IRGen made and lowering left, the goals and Z3's cost, the LLVM instructions, the object's size and peak memory ([performance.md](performance.md#the-compilers-own-cost)). `--goal-stats=<file>` writes one line of JSON per goal, with the stage that decided it and what its query holds ([verifier.md](verifier.md#parallel-sliced-and-cached-proving)).

The exit status is 0 on success, 1 when the program has an error or a goal fails, and 2 for a usage error.

## VS Code

The VS Code extension in [`editors/vscode`](https://github.com/pia-language/pia-lang/tree/main/editors/vscode) runs `pia-lsp`, Pia's language server. It shows failed goals with their counterexamples as errors in the editor, the proofs of each expression on hover, syntax errors as you type, go to definition, an outline and completion.

```sh
bazel build //tools/pia-lsp
cd editors/vscode
npm install
npx vsce package
code --install-extension pia-0.1.0.vsix
```

Then point the extension at the server in VS Code's settings:

```json
"pia.server.path": "/path/to/pia-lang/bazel-bin/tools/pia-lsp/pia-lsp"
```

By default it verifies when you save. Set `"pia.verify.on": "change"` to verify as you type.

An `import` is read from interface artifacts, as `piac` reads it. The server finds those of the library in `lib/pia` beside it, as a download has them. For others, give each directory in `"pia.server.args"`, such as `["--iface-path=build"]`. The [extension's README](https://github.com/pia-language/pia-lang/blob/main/editors/vscode/README.md) lists the settings and how to use `pia-lsp` from Neovim, Helix, Emacs, Zed or Sublime Text.

A function marked `@anyorder` runs in [every order](library.md#every-order) once the file's goals are proved. One that fails in some order is an error on its name. The message is the order, step by step, and the steps that lines of the file take are links to them. The `piac` beside the server does the search, or the one that `--piac=<file>` names.

## Next

- [The Pia book](book/index.md): the language taught in order, one program at a time
- [Language tour](tour.md): what you can write today
- [How verification works](verification.md): what the goals are and how they are proved
