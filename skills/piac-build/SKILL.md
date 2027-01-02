---
name: piac-build
description: Build Pia beyond a single proof - compile to objects and assembly, build modules against interfaces, call Pia from C and C from Pia, use the Bazel rules, read the trust report and check proof certificates with pia-cert, and pick targets. Use when compiling, linking or packaging Pia code, auditing what a build trusts, or choosing piac flags.
---

# Building Pia with `piac`

`piac` proves a file and then compiles it; it never generates code for a program with a failed goal. Proving and reading the report are in `piac-verify`, and making proofs fast is in `pia-fast-proofs`. This skill is everything after that.

```sh
bazel build //tools/piac //tools/pia //tools/pia-lsp //tools/pia-cert
piac=bazel-bin/tools/piac/piac
```

## A package of modules: coal

For more than one module, or a program to run, use `coal` rather than running `piac` step by step ([docs/coal.md](../../docs/coal.md)). It orders the modules by their imports, proves them side by side, keeps proofs and objects in `~/.coal`, and links only what has a signed proof of every goal.

```sh
coal new tally && cd tally        # coal.toml, src/Tally/Main.pia
coal check                        # prove and compile
coal run a b                      # link and run with arguments
coal test                         # check, then run every @test item and the modules under tests/
coal update                       # move git dependencies to where their tags are now
```

`coal` is in the toolchain download with the standard library proved (`lib/pia` beside `piac`), so `import Pia.*` needs no flag. `--library=<repo>/lib` proves the library from source instead, for a library you are changing. A package that imports `Pia.Repl` is linked with `lib/libpia` from the same place; a C program links it with `-I$PIA/include -L$PIA/lib -lpia -Wl,-rpath,$PIA/lib` ([docs/embedding.md](../../docs/embedding.md)).

Dependencies go under `[dependencies]` in `coal.toml`: `geometry = { path = "../geometry" }`, or `codec = { git = "<url>", tag = "v1.2.0" }` (or `commit = "<whole hash>"`). A module may import only its package's modules, those of the packages it names, and the library. Commit the `coal.lock` that coal writes; a build never moves a pin, only `coal update` does. Tests are `@test` items beside the code (`import Pia.Test.Gen.Gen as G`, `@test G.examples f [[1; 2]]`) or modules under `tests/`, laid out as `src/` is, which the package itself cannot import.

`coal.toml` has `name`, `version`, `modules` (one prefix: `Tally` covers `Tally` and `Tally.*`) and `main`; `src/Tally/Count.pia` holds `Tally.Count`, and a file it embeds with `@embed` goes beside it. To accept a goal that has no query (a loop with no `decreases`), add `[[allow-unproved]]` with `goal = "Tally.Main.half"` and a `reason`; never do that for a goal that failed, which it cannot accept anyway. When a build stops at a goal, run the `piac --verify --iface-path=build/iface <file>` it prints for the counterexample. C code for an `extern` goes under the package's `c/`, each file named by an entry: `[[c]]` with `source = "c/glue.c"` (or `library = "c/libz.a"`) and a `reason`. Nothing proves it, so test the `extern` with `@test G.cases f`; a dependency that has C code builds only if this `coal.toml` gives it `trust-c = "<reason>"`.

## The pipeline, and where each flag stops it

| Command | Stops after |
| --- | --- |
| `piac --check f.pia` | parsing and the lints |
| `piac --dump-tokens`, `--dump-ast`, `--dump-expanded f.pia` | lexing, parsing, metaprogram expansion (`--comments` keeps comment nodes, `--meta-cycles=N` caps expansion) |
| `piac --emit=mlir f.pia` | the Pia dialects; with `--verify`, proved ops are marked `pia.proved` |
| `piac --verify f.pia` | the proof, with a report |
| `piac --emit=msl f.pia` | the proof, then the Metal source of each `@place(gpu)` spread, with no Metal toolchain needed; a strict f32 `+` or `-` shows as `spvFAdd` or `spvFSub`, which the Metal compiler may not fuse with a product |
| `piac --emit=core\|llvm\|asm f.pia` | the proof, then the core MLIR dialects, LLVM IR or assembly |
| `piac --emit=obj -o f.o f.pia` | the proof, then an object file |
| `piac --emit=interface -o DIR m.pia` | a module's interface artifacts (`.piai`), from the source and any `--iface-path` interfaces, with no proof |
| `piac --emit=imports [-o FILE] m.pia` | parsing; one line each for the module, the interfaces it provides and those it imports (`import M.I`, with ` trusting` if so), to order a build by; the imports need not exist yet |

A `.pia.md` file is literate (only its ` ```pia ` blocks are code); `--literate` forces that for another name. `--fragment=contracts` parses a file of contract clauses alone.

## Code generation

- `--target=<triple>` and `--cpu=<name>`: arm64 macOS (`arm64-apple-macosx14.0.0`, `apple-m1`) and `x86_64-unknown-linux-gnu` (`x86-64-v3` at least) (ADR 0049). With neither, piac builds for the machine it runs on, its CPU included; name them to cross-compile or to build for older machines. A `--target` alone gets that target's default CPU (`apple-m1`, `generic` on other AArch64, `x86-64-v3`), never the host's, and a `--cpu` the target does not know is an error. Bazel always names both. The target is also a theory (`Pia.Target`), so code can prove facts that hold only on one target.
- `--heap-bytes=<n>`: the address space a program's default heaps reserve between them (`Target.heap_bytes`, 512 GiB on both targets, 256 MiB to 512 GiB). Only what they use is committed, so lower it for a machine with little address space; the build proves the changed model meets `Target`'s axioms. In Bazel, `--//tools/piac:heap_bytes=<n>` sets it for every module, the library's heap included.
- `-O0` to `-O3`; the default is `-O3`, LLVM's full pipeline with its vectorisers, after MLIR folds, hoists and unrolls short constant loops. From `-O1`, plain loops that are elementwise maps are raised to `linalg.generic`, loop nests with affine subscripts (`i * 16 + j`, not `i * n + j`) are fused where one feeds the next and vectorised by MLIR's affine super-vectoriser and unroll-and-jam, and a lowering's or a raised loop's integer and float `linalg` ops are vectorised in MLIR (float contractions fuse only under `@fp(contract)`) at the target's width before they become loops (docs/codegen.md); `-O0` keeps them scalar.
- `-g`: DWARF line tables (#658), so `gdb -ex 'break f.pia:N'` or lldb stops at a Pia line; build with `-O0` to step line by line, and run `dsymutil` on a macOS program. `bazel build -c dbg` passes `-g -O0` to `pia_library`, `pia_link` and `pia_object`, as it does for C. `-g` never changes the code: at `-O3` the instructions are the same with and without it. Parameters, lets and loop indices are variables, named with their Pia types (`info locals`, `frame variable`): a record prints field by field, a variant as its tag and payload, a slice as `{ptr, len}` (`print s.ptr[1]`), a distinct type by its own name, a `simd t k` local as `{lanes = {1, 2, 3, 4}}` (`print v.lanes[2]`), a `box C` as its descriptor (gdb names the boxed type, `<pia$t$rect$Shape>`) and a union of the types the module boxes (`print b.object.rect`), and a buffer of records as each field's data pointer and a slice's `len` (`print ps.x[1]`). 8-bit integers print with a character beside them, as C's do; `print/d` gives the number. The facts the optimiser was given or refused (ADR 0098) are in the debug info too, each with its goals and, for a dropped one, why: `pia-cert facts f.o` lists them by source place (on macOS pass the binary and its `.dSYM`'s DWARF file). A `spread`'s body is the function `f.spread` on each worker thread, with the index and the slices it reads as its variables (`break f.pia:N if i == 4`); a GPU kernel's line table is by `.pia` line, for Xcode's shader debugger, and `PIA_GPU_CAPTURE=run.gputrace ./prog` records its first GPU run as a trace. A suspended coroutine (`Pia.Coro`) is on no thread: load `pia_fibres.py`, from a release's `lib/` or `tools/debug/` (`source` in gdb, `command script import` in lldb), then `pia fibres` lists them with the line each waits at, `pia fibre 1` gives `bt` and the locals of one, and `pia fibre off` goes back; it works on core files. docs/debugging.md has whole gdb and lldb sessions. A stopped generator prints as its frame, `{state = line_10, item, params, locals}`; the one a `for y in g` loop walks is `y$gen`.
- `--bitcode=m.bc` with `--emit=obj` also writes the module's unoptimised LLVM bitcode. `piac --link -o prog.o a.bc b.bc ...` links a program's modules' bitcode and optimises it as one unit (ADR 0076, step 6): calls into other modules inline, as within one module. It proves nothing again; certificates and witness symbols come along. The unit's functions are then callable only from C, unless `--keep-symbols` leaves them for a Pia object compiled apart, such as a test's (`piac --test --test-link=prog.o`). If a module has a `spread`, what runs it joins the unit, from the library beside `piac` or from each `--spread-runtime=m.bc`. Use it, through `pia_link`, for any program that must be fast. For C or C++ callers, `piac --emit=bc -o m.bc m.pia` writes ThinLTO bitcode with its summary (what `clang -flto=thin -c` writes): link it with `-flto=thin`, with an LLVM at least as new as piac's, and C calls into Pia inline; the certificate comes along.
- **TSO on x86_64** (ADR 0052, section 6): inside a `@target(x86_64_linux)` item, relaxed atomics compile as acquire and release (the same `mov`, `xchg` and `lock` instructions), and after every optimiser piac checks that each is still there and still that strong, or fails at the access the proof relied on. `piac --link` checks the unit again; `--emit=bc` (ThinLTO for a C or C++ link) refuses such an item, since that linker optimises where piac cannot check, so link it with `piac --link`.
- `@lower("...")` on a function gives it an MLIR form, such as `linalg.matmul`, that codegen compiles in place of its Pia body (ADR 0065). The body is still proved. When every op has a meaning (integer `linalg` ops over whole buffers, generalised to `linalg.generic`, with integer `arith` in their bodies), piac also proves that the MLIR meets the function's `ensures`, reported at the attribute as `the lowering of 'f' meets its contract`, and `--trust-report` says `proved: the lowering of 'f' to MLIR meets its contract`; a reduction's fold is proved equal, by induction, to a spec function of the same parameter types that the contract names (tests/codegen/lower_proved.pia). Any other lowering is a trusted item that `--trust-report` lists, allowed only in a `@trusted` file: elsewhere it is a failed goal, as is a lowering of a function with no `ensures`. `--lower=off` compiles the Pia bodies instead, so a test can compare the two forms. `@lower(gen args)` takes the string a `let meta` computes, with the parameters passed as names; the MLIR is parsed, and checked to write only `out` and `inout` buffers, before anything is proved, so a bad lowering fails fast in `--verify` too. `@lower("memref<$s x $t>", data)` on a record type (ADR 0074) names its MLIR type, a view of the field holding its elements, and a lowering that splices a value of it, `$c` and `$c.type`, gets that view. A slice field is proved to hold the view's elements, and an `inout` value of the type is written through its loan, with the function returning unit. Static extents only so far; see tests/codegen/lower_type.pia. `@lower("tensor<$s x $t>", data)` makes it a tensor instead: a function returns one through its destination, a `moved mutable` parameter of the result's type (`(c : moved mutable tensor i32 [4; 4] r) : tensor i32 [4; 4] r`), its lowering gives `$result = linalg.matmul ins($a, $b : ...) outs($c : $c.type) -> $c.type`, and one-shot bufferisation writes it in place; a lowering that would need a buffer or copy of its own (writing an input, `tensor.empty`) is an error. See tests/codegen/lower_tensor.pia. A spliced `(go : (u64 -> u64))` is the address of the named function it is given, an `!llvm.ptr` (tests/codegen/lower_function.pia). In `--emit=core`, a call of a lowered function shows as `pia_lib.call @f(...)` (ADR 0078), whose rule is substituted at the call before LLVM (a call of the Pia body with `--lower=off`). A lowering of a function that returns a value can define `$result` (`$result = arith.subi $x, %one : i8`) instead of writing its own `return`; it may then write no buffer. Floats splice too, and `math` ops lower to LLVM intrinsics: `Pia.Math.sqrt` (lib/Pia/Math.pia) is `@lower("$result = math.sqrt $x : f32")` over a body proved correctly rounded. `@trusted` may come before a `module` header.
- Each Pia function becomes a C function of the same name, and an `@abi(c)` interface keeps C names for a module's exports. Records and slices pass as documented in [docs/codegen.md](../../docs/codegen.md#c-abi): a slice is a pointer and a length. An `option` of a function reference, such as `option (u8 -> u8)`, is one function pointer, `NULL` for `None`, in an export and an `extern` alike (`let find_c (k : u8) : option step ensures true = extern "find_c"`). To hand a Pia function to C as a callback, or take one back, name its arrow as a distinct type (`let step = type (x : i32) -> i32`) and use it in the `extern` or `@abi(c)` signature; C sees a plain function pointer, integers narrower than 32 bits and `bool` travel widened to 32 bits, a fixed array parameter (`[i32; 1]`) is a pointer to its element, so `qsort` takes a Pia comparator, a slice parameter (`[u8]`) is a pointer and a `size_t` length, an `extern` marked `@length(n)` returns a bare pointer that Pia sees as a slice of `n` elements (empty for `NULL` or `MAP_FAILED`), and the trust report lists each such boundary as `trusted:`, since piac cannot prove what C does with the pointer.

C calling Pia makes the promises a Pia caller proves: the function's `requires` holds, and a buffer it writes overlaps no other it is passed. piac optimises from both (`noalias`, and `llvm.assume` for a `requires` conjunct about a parameter or a length, #682), so a C call outside the contract is undefined.

To call C from Pia, give the C function a contract; its preconditions are proved at each call and its postconditions are trusted:

<!-- example: ffi.pia -->
```ocaml
let clamp (x : i32) : i32
  ensures result >= 0 && result <= 100
= extern "clamp_c"

let pct (x : i32) : i32
  ensures result <= 100
= clamp x
```

An `extern` with no contract can only be called as `unsafe f x`, and nothing is known about its result.

A buffer goes to C as a pointer to its first element. An `inout` or `out` scalar goes by address too, so `void c_bump(uint32_t *x)` is `let bump (x : inout mutable u32) : unit ensures x = old x + 1 = extern "c_bump"`, and what C wrote is the variable's value after the call.

Five attributes after the return type say more about the C function. `@variadic(n)` is a C variadic function with `n` named parameters, such as `open`. `@deref` is a C function that returns a pointer to the integer result, which the call reads, such as `__errno_location`. `@threadsafe` says that calls of it may overlap, which a `spread` needs to reach it. `@serial` is for a library that is not thread-safe: any thread may call it, and each call holds one lock that every `@serial` function of the program shares. `@blocking` says that a call may keep its thread waiting, so a function that `wait`s may not reach it unless it says `@allow(blocking)`. POSIX is already declared, per target, in `Pia.Sys.Posix` (`lib/Pia/Sys/Posix.pia`): import its interface rather than writing externs.

## Modules

One file is one module, with a `module M : I` header; only what an interface lists is visible outside. Build the dependency's interfaces first, then the importer against them:

```sh
piac --emit=interface -o ifaces dep.pia
piac --verify --iface-path=ifaces main.pia
```

Importers are checked against the interfaces' contracts, never the bodies, so a change to a body or a private item leaves the `.piai` files byte-identical and rebuilds nothing downstream. An export whose contract may rest on a trusted item (an `assume`, an extern, an unmodelled theory's axiom, or a `@trusted` import) is marked `@trusted` in its `.piai`, and importers then use its `ensures` as an optimisation fact only with `--optimise-from=trusted`. Give `--emit=interface` the same `--iface-path` as the compile of that module (as `pia_library` does), since the mark follows the imported interfaces' marks. Never write `@trusted` on an interface entry yourself; piac records it. An artifact also lists the interfaces its module imports (`@imports`), and an importer reads those for the exported definitions alone, so a generic is checked with the names its own module sees whatever the importer imports; its own code still names only what it imports. They are found on `--iface-path`, or on `--iface-dep-path=DIR`, which only those reads search: `pia_library` passes its deps' own imports that way, keeping strict dependencies.

## Bazel rules

`load("//tools/piac:pia.bzl", "pia_object", "pia_library", "pia_link", "pia_binary", "pia_test", "pia_anyorder_test")`:

| Rule | Builds | Notes |
| --- | --- | --- |
| `pia_object(name, src)` | `<name>.o` from one file with no imports | put it in a `cc_library`'s `srcs` to call it from C; `opt_level = 2` passes `-O2` (piac's default is `-O3`) |
| `pia_library(name, src, deps)` | a module: its objects and `<name>.piai/` | `deps` are other `pia_library` targets; each `import` must be provided by a direct dep. Also checks the certificates link, and writes the goal report of its proof as `<name>.goals` (output group `report`). `lean_receipts` takes `pia_lean_proof` targets for its `by lean` lemmas and models (skill `pia-lean`), and `evidence` the file `piac --test --evidence=FILE` wrote, for the certificate |
| `pia_link(name, deps)` | one object for the closure of `deps` (pia_library targets), optimised as one unit | put it in a `cc_library`'s or `cc_binary`'s `srcs` in place of the `pia_library` targets, never beside them; calls inline across modules |
| `pia_binary(name, src, deps, cc_deps)` | a program whose `main` is in `src`, `main ()` or `main (args : [[u8]])` for the command line, returning the exit status; `cc_deps` are C libraries it links. What a `spread` runs on is always linked; outside Bazel, add `-L$PIA/lib -lpia_spread -lpthread` | a `pia_library`, a `pia_link` of it and a `cc_binary` |
| `pia_test(name, src, deps, srcs, run_proved)` | a test that runs the generated run cases of `src` (ADR 0093): `piac --test --harness --test-object`, linked with the objects of `deps` and the C `srcs` that define its externs, as a `cc_test` | `run_proved = True` runs the cases of proved functions too; `pia_test_harness` alone gives the harness and objects, for cases meant to fail. See `tests/std:bit_cases` |
| `pia_anyorder_test(name, src, deps, fails, max_orders)` | a test that runs each function of `src` marked `@anyorder`, `let f () : bool @anyorder`, in every order that the memory model allows for its threads, which come from `Pia.Sys.Thread` or a `spread`, and in every turn that tasks given to `Pia.Task`'s `run` can take, and passes if it is true in all | for locks, queues and other code over atomics, with two or three threads and a few steps each; the report of a failure is the order, step by step. `fails = "words"` for a file that must go wrong. A pass is about this function and its number of threads only. Without Bazel: `piac --test --test-link=thread.bc f.pia`. Other builds leave these functions out. Examples in `tests/orders` |

`load("//tools/lean:lean.bzl", "pia_lean_proof")`: `pia_lean_proof(name, src, proofs)` checks the Lean proofs in `proofs` of the lemmas of `src` proved in Lean and writes `<name>.receipt`, for `piac --lean-receipt=` (ADR 0061, the `pia-lean` skill).

All three take `embeds = [...]` (binary assets available to `@embed(file = "...")`, ADR 0070), `allow_unproved = [...]` (each becomes `--allow-unproved=`), `solver_rlimit` and `solver_timeout_ms`, with the same deterministic defaults as `piac`, so a proof does not depend on how loaded the build machine is.

`piac --emit=obj --report=f.goals -o f.o f.pia` also writes the goal report, exactly as `--verify` prints it, to `f.goals` (it works with `--verify` and the other emit modes too). `pia_library` passes it, so a test of a library module's goals FileChecks `<name>.goals` from the build instead of proving the module again: put the `pia_library` targets in a `filegroup` with `output_group = "report"` and add it to the test's `data`, as `tests/std/BUILD.bazel` does.

## Raw binary embedding

A top-level fixed `let` binding embeds raw binary files directly as read-only `[u8]` slices with exact length and zero per-byte SMT overhead (ADR 0070): `let blob : [u8] @embed(file = "asset.bin", symbol = "my_blob", section = "...", align = 16)`. Relative paths only; resolve hermetically with `--embed-path=<dir>` or `--embed=<logical>=<path>` (repeatable on `piac` and `pia`).

```sh
piac --verify --embed-path=assets app.pia
piac --emit=obj --embed=add.metallib=bazel-bin/add.metallib -o app.o app.pia
```

## What a build trusts

`--trust-report` lists the trusted items the proofs rest on: axioms of theories with no model, `assume`s (only allowed in a `@trusted` file), contracts of `extern` functions, `unsafe` calls, `unsafe view`s of foreign memory (of a buffer's own address only those of records, on either side, and of atomic cells, since the rest is proved), and each obligation accepted with `--allow-unproved` (`trusted: the obligation 'the loop terminates' in 'spin', accepted by --allow-unproved`). `--why` adds, for each trusted item, the goals whose proofs used it, and the report ends with how many proved goals rest on one. Lemmas proved in Lean (`= by lean T`, the `pia-lean` skill) are not trusted, but have a section of their own after the count: each with its theorem, Lean toolchain, axioms and statement hash, and with `--why` the goals that use it, since they rest on Lean's kernel and on piac's translation of the statement. A Lean proof by `native_decide` trusts Lean's compiler, so it is allowed only in a `@trusted` file and listed as a trusted item. By default the optimiser uses only facts (`nsw`, `nuw`, `noalias`) whose goals were proved from proofs alone; `--optimise-from=trusted` also uses those whose proofs rest on a trusted item, and `--trust-report` lists each such fact, `trusted fact: 'nowrap' in 'f' rests on the contract of the extern 'g'`, saying whether this build uses it (ADR 0098). The object's certificate records the policy (`optimise-from proved` or `trusted`) and, with the opt-in, each trusted fact used; `pia-cert check` lists such an object as trusted and `--require-proved-facts` refuses it. `--check-vacuity` re-solves each goal proved from a trusted axiom or an `assume` without its negation, and fails it if its hypotheses contradict each other. It also fails an `extern` whose own `requires`, `ensures` and types contradict each other.

```sh
piac --verify --trust-report --why f.pia
piac --verify --check-vacuity f.pia
```

A function marked `@implements` that calls C, itself or through others, or whose proof uses an `assume`, is counted as trusted there, with what it rests on: `'c_push' implements 'Stack.push', resting on the foreign 'push_'`. Test it with `G.walk` (skill `piac-verify`), keep what the run found with `piac --test --evidence=f.evidence f.pia`, and give `--evidence=f.evidence` to `--verify` or `--emit=obj`: the report and the certificate then say how many walks each held in, with the seed, the target and the hash of the C, or `no walk tested it`. It stays trusted, and evidence of another version of the source is refused.

Read the trust report before shipping: everything in it is something a person has to believe.

## Proof certificates

Every object `piac` writes carries a certificate in the `__TEXT,__pia_cert` section: the module, the interfaces it provides and the interfaces it requires, each with the hash it was proved against, its trusted items (`trusted lowering ...`, `trusted native_decide ...`) and its lemmas proved in Lean (`proved lean <lemma> <statement hash> by <theorem> (<toolchain>; axioms ...)`), plus a witness symbol per interface, so a stale library fails to link instead of running against contracts it was never proved with ([docs/abi.md](../../docs/abi.md), ADR 0024). Format 3 also records who proved it (ADR 0073): the Pia ABI version and target (`abi 1 arm64-apple-macos`), piac's version (`prover piac 0.0.0+512.9f3c2e1a7b04`, or `dev` for a build that is not stamped) and Z3's (`solver z3 5.4.1`), and the proof engines that discharged a goal (`engines intervals,z3,theory:Lip`). A module with an init records which modules' inits must run first and its `@init`'s error type (`init after Zulu error no_base`, format 6; ADR 0033). An object built with `--allow-unproved` is flagged (`flags allowed_unproved`, then `trusted unproved 3:3 in spin: the loop terminates` for each obligation, format 5); `pia-cert check` lists it as trusted and `--require-proved` refuses it. `pia-cert check` refuses objects for different ABI versions or targets, and objects from a piac too old to record an ABI version: compile them again with one piac.

```sh
piac --version                             # piac's version, the Pia ABI version and Z3's, and which signed release it is
piac --require-released --verify f.pia     # with any command: fail unless a signed release names this piac (ADR 0111)
piac --solver-signature                    # SHA-256 of the pia-solve built with this piac; keys the proof cache (ADR 0115)
piac --signature                           # SHA-256 of this piac, measured now, as its manifests record it (ADR 0138)
piac --library-dir                         # where a toolchain keeps the proved library that came with this piac (ADR 0138)
piac --emit=goals -o goals/ f.pia          # write each SMT goal as goals/<sha256>.goal (zstd) instead of solving it
piac --solve --show goals/<sha256>.goal    # print a goal file, a .verdict or a .manifest as text
PIA_BUILDER_KEY=$(cat b.secret) pia-solve --signer=<key id> -o verdicts/ goals/   # signed verdicts
piac --verify --proofs=verdicts/ f.pia     # take builder-signed proofs instead of solving (same proof flags as --emit=goals)
PIA_BUILDER_KEY=$(cat b.secret) piac --emit=goals --signer=<key id> -o goals/ f.pia   # also a signed manifest
piac --verify --goals=goals/ --proofs=verdicts/ f.pia   # goals with signed proofs are not even encoded
piac --verify --core-file=f.core f.pia     # also list the module's operations, their goals and what each assumes; `pia-check f.core` then checks that no goal the contract rules ask for is missing and none assumes what comes later, and counts the facts that calls promise, that definitions give, that other goals proved, that the function's contract asks for, that are axioms and that a loop keeps, and the goals that ask what the code says (`pia-check --require-facts f.core` fails when any other is left but what an `assume` says, and names its function; `pia-check --require-copies f.core` fails when an instance of a generic is not shown to run the code its proof proved; `pia-check --require-kept f.core` fails when a call may keep memory that somebody else may hold where it is written or read, for all that its rules show, or when something may use the bytes that a call was lent and kept (`ensures unsafe lent at n = false`); `pia-check --solve f.core` says how many goals it proves again with no Z3)
piac --emit=goals --as-obj -o goals/ f.pia   # list goals as --emit=obj would, for: piac --emit=obj --goals=goals/ --proofs=verdicts/ ...
piac --emit=goals --as-obj --goals=m/ --obj=f.o -o goals/ f.pia   # also compile the object now, pending its proofs (pia-cert check refuses it)
piac --check-proofs f.o --goals=m/ --proofs=verdicts/ --report-from=pending.goals --report=f.goals -o checked.o   # seconds: every goal has a signed proof, so mark it checked; the report gets each goal's engine
# the proofs must be signed by the key f.o's certificate names (`signer`), a builder's; add --local-key=mine.pub to the check to accept a key of your own (pia-cert keygen), which pia-cert check then lists as trusted
# add --bitcode=f.bc to the compile, and --bitcode-from=f.bc --bitcode=checked.bc to the check, for piac --link, which refuses pending bitcode
pia-solve -o verdicts/ goals/              # decide them (or piac --solve); a .verdict per goal, none on a wall-clock timeout
pia-cert dump f.o                          # print the certificate
pia-cert facts f.o                         # the facts a -g build wrote, kept and dropped
pia-cert check a.o b.o main.o              # every required interface is provided, with the same hash
pia-cert check --stamp=ok.txt a.o b.o      # also write the result, for a build step to depend on
pia-cert statement --compiler=$(which piac) --builder=ci --source=f.pia --import=dep.o -o f.st f.o   # the module's statement (ADR 0111)
pia-cert sign --key=k.secret --role=builder --statement=f.st f.o   # add a signature: object section, or <file>.piasig for a .piai
pia-cert verify --key=k.pub f.o            # the statement names these bytes and a given key's signature verifies
pia-cert release check --files=pia/ pia/piac.release   # a Pia root vouches for this download, and it has the release's files and no others
pia-cert verify --key=k.pub --release=pia/piac.release f.o   # also: the piac that built f.o is that release's (statement takes --release too)
pia-cert library --signer=<id> --compiler=piac dir   # sign the list of a library folder's files, dir/library.signed; --show FILE prints one (ADR 0138)
```

An **advisory** (`security/advisories/PIA-YYYY-NNNN.toml`, compiled into `pia-cert`; [docs/advisories.md](../../docs/advisories.md)) names piac or solver versions that may have proved false goals. `pia-cert check` refuses an object whose `prover` or `solver` line is in an advisory's range, naming the advisory and the piac to rebuild with. Rebuild it; accept it only when you have checked the proofs another way, and then by name, which prints it as a trusted item. A `dev` prover (unstamped piac) is in no range.

```sh
pia-cert advisories                                       # the advisories this pia-cert applies
pia-cert check --advisories=new/ a.o b.o                  # add a newer set to the compiled-in ones
pia-cert check --accept-advisory=PIA-2026-0001:Image.Pixels a.o b.o   # let one module through, as a trusted item
pia-cert check --require-released a.o b.o                 # refuse objects from an unstamped piac, or with proofs a non-builder's key signed
pia-cert check --require-proved-facts a.o b.o             # refuse objects optimised from trusted facts
pia-cert check --require-proved a.o b.o                   # refuse objects with goals accepted by --allow-unproved
```

`pia_library` runs `pia-cert check` as a validation action. Exit status: 0 when the objects link, 1 when they do not, 2 for bad usage or an unreadable object.

## Migrating old source

When piac changes in a way that breaks source, the change ships a migration rule ([docs/migrations.md](../../docs/migrations.md), ADR 0073). Run it before fixing errors by hand:

```sh
piac migrate f.pia g.pia                      # apply every safe rewrite in place, then prove each changed file
piac migrate --from=0.0.0+600 f.pia           # only the rules after that piac version (piac --version, or a certificate's prover line)
piac migrate --check lib/*.pia                # write nothing; fail if a rewrite would apply
```

A line `f.pia:3:11: [rule] ...` is a suggestion that needs a person: read it, and take its quick fix only if the old meaning was meant. Suggestions never fail `--check`.

When you change piac itself so that old source breaks, add the rule in the same PR (`src/migrate/rules/`, a test in `tests/migrate`). A PR that touches the grammar, keyword table or prelude and breaks nothing says `no-migration: <why>` on a line of its description, or `tools/migrate/check.py` fails it.

## Other tools

| Tool | Use |
| --- | --- |
| `pia repl`, `pia repl --json`, `pia mcp` | cell-by-cell sessions with a JIT (`pia-repl`, `pia-mcp`) |
| `pia-lsp` | the language server, over stdio: diagnostics, lints with quick fixes, hover, definitions, rename and a deep proof check, then a run of `@anyorder` functions in every order (`--timeout-ms=N` per goal, default 10000) |
| `pia-opt` | `mlir-opt` with the Pia dialects registered, for compiler work |

## Diagnosing overloads and metaprograms

- `--explain-overloads=f.pia:L` prints, for each overloaded or generic call on line L, the candidates, why each was removed, and which one won.
- `--dump-expanded` shows the program after metaprograms run: the place to look when a `@derive` or an operator does something surprising.
- `--meta-stats` prints, to stderr, each metaprogram's runs, calls, steps (of the million-step budget per expansion) and time, most steps first: the place to look when expansion is slow or runs out of steps.
- `--meta-memory=MiB` (default 256) is the length of `arena`, the fresh memory a metaprogram passes for a mutable slice parameter of a compile-time call.
- With `--proof-cache=<dir>`, the code compiled for compile-time calls is cached in `<dir>/compiled` as well, so a warm run loads it instead of compiling it; `--meta-stats` reports `compiled_functions=` and `cached=`.
- `--stats=<file>` writes, as JSON when piac exits, each phase's wall time (parse, expand, irgen, verify, lower, llvm, emit), the IR counts after IRGen and after lowering, goals and solver cost, LLVM instructions, object bytes and peak RSS: the place to look when piac itself is slow or large. `tools/bench/compiler_bench.py` runs it, with callgrind per phase, on stress inputs, and CI gates the counts (ADR 0099).
