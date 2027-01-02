# Roadmap

Pia's roadmap is an ordered list of milestones, not of version numbers. Each milestone is defined by a demo: a working program, proved before it compiles, that shows something other languages cannot show at that cost, and each builds what the next one needs. The order is the plan, not a promise, and no milestone is tied to a release number. Releases are cut from main when a coherent set of features is ready, and the version they get follows [semantic versioning](#versioning) ([ADR 0118](adr/0118-versioning-and-a-roadmap-without-version-numbers.md)).

| Milestone | The demo that completes it | What it brings you |
| --- | --- | --- |
| [Proved numerics on Apple Silicon](#done-proved-numerics-on-apple-silicon) (done, 0.1.0) | Stream delineation, sediment transport and a small LLM, on an Apple Silicon Mac's CPU and GPU | Floats with proved error bounds, linear algebra, `spread`, GPU kernels written in Pia |
| [Memory and containers](#020-the-cut) (done, 0.2.0) | Maps and sets on an allocator that frees, measured against C++ and Rust | Tuples and destructuring, freeing allocators and a default heap, maps and sets, debug info |
| [Embedding and networking](#embedding-and-networking) | A service hosting a Pia REPL, reprogrammed from a control plane while it serves gRPC | Pia as a library inside other programs; proved HTTP/2; gRPC and Protocol Buffers from `.proto` files |
| [Data](#data) | A small SQL server written in Pia, using every core, the SIMD units and the GPU | Queries checked against their schema at compile time; a crash-safe embedded database; block I/O |
| [C++ interoperability](#c-interoperability) | Pia driving MLIR and LLVM through their C++ APIs | Bindings to C++ libraries, with templates, exceptions and ownership carried across |
| [A solver in Pia](#a-solver-in-pia) | A SAT, then SMT, solver written in Pia, running beside Z3 | A proved solver, parallel and vectorised, that certificates can name |
| [Pia in Pia](#pia-in-pia) | Pia's front end, written in Pia, compiling the standard library and every earlier demo | A self-hosted compiler over Pia IR, still lowering through MLIR and LLVM |

[1.0](#10-competitive-with-and-complementary-to-c-c-and-rust) is not a milestone on this list. It is a bar: Pia competitive with, and complementary to, C, C++ and Rust.

## Versioning

Pia follows [semantic versioning](https://semver.org) ([ADR 0118](adr/0118-versioning-and-a-roadmap-without-version-numbers.md)):

- **Before 1.0**, a minor release (0.2.0, 0.3.0, ...) brings new features, syntax, flags and library modules, and may break source that compiled before. Every breaking change ships a [migration rule](migrations.md), so `piac migrate` updates your code.
- **A patch release** (0.2.1, 0.2.2, ...) only fixes: wrong code, unsound or failing proofs, crashes, performance regressions, packaging and documentation. It adds nothing and breaks nothing, so you can take it without reading further.
- **From 1.0**, breaking changes wait for a major release, and minor releases add features without breaking anything.

Every release, minor and patch alike, is built by CI from a proved tree: the build, the tests and the proof benchmark pass on Linux and macOS, and every goal in the standard library is proved with nothing accepted outside named trusted items (`piac --trust-report` lists them). A release is not held back for a demo: its notes say which milestones are complete.

## Done: proved numerics on Apple Silicon

Released as [0.1.0](releases/0.1.0.md). Programs that use the whole of an M-series Mac, the GPU and the CPU's SIMD units, and are still proved.

- **Stream delineation** over a terrain heightmap ([done](streams.pia.md)) and **sediment transport** as a fixed-point model ([done](sediment.pia.md)), first on one core, then on every core with `spread`, then on the GPU.
- **A small LLM**: llama2.c's TinyStories model, ported from PyTorch, with shapes, bounds, finiteness and each kernel's float error proved, running on the CPU's SIMD units and with its matrix products on the GPU ([ADR 0067](adr/0067-release-0-1-0-a-proved-small-llm.md)).

It brought `f32` and `f64` with real-valued specifications and rounding error, `Pia.Math` without libm, linear algebra kernels, `@lower` for writing compiler lowerings in Pia, and GPU code through Metal. [ADR 0080](adr/0080-release-0-1-0-gates.md) gives the gates it passed.

## Done: memory and containers {#020-the-cut}

Released as [0.2.0](releases/0.2.0.md), the release after 0.1.0, first planned as 0.1.1. It brought memory that is given back and the containers built on it, so a Pia program can hold data the way a C++ or Rust program does, and still prove what it holds.

In the cut:

- **Tuples, several results and destructuring**, with binder modes and patterns in parameters, lambdas and `for` ([ADR 0112](adr/0112-core-tuples-and-multiple-results.md)).
- **Freeing allocators**: the `Freeing` concept, pools and slabs, and `Pia.Mem.Heap`, a page heap that is the default allocator for `vec`, `box` and every map and set ([ADR 0100](adr/0100-freeing-allocators.md)).
- **Maps and sets** ([ADR 0092](adr/0092-maps-and-sets.md)): flat sorted maps, B+ tree maps (the ordered default), flat and sparse hash maps, each with `insert` returning the entry and whether it was new, `entry`, indexing, walks and set operators, and erasing or freeing a map gives back the keys and values it owns ([ADR 0114](adr/0114-owned-strings-and-maps-that-give-back-what-they-hold.md)). Their benchmarks against `std::map`, `std::unordered_map` and Rust's maps do like-for-like work.
- **Compile-time calls**: a metaprogram calls proved library code ([ADR 0097](adr/0097-metaprograms-call-proved-library-code.md)).
- **`piac -g`**: DWARF line tables, variables and Pia types, for gdb and lldb ([debugging](debugging.md)).
- **Optimising from proved facts** ([ADR 0098](adr/0098-optimising-from-proved-facts.md)): independence facts for loops outside the affine fragment and per-access alias scopes from proved disjoint index ranges, so more proved loops vectorise.
- **Cost bounds on containers** ([ADR 0062](adr/0062-cost-bounds-in-contracts.md)): bounds on `vec` and the maps and sets, and a cache for compiled code.
- **A theory's laws run against a trusted or foreign model** ([ADR 0093](adr/0093-theory-case-spaces-covering-arrays-and-sampling.md)).
- The fixes the heap and the B+ tree need to match C++ and Rust, releases that ship the `spread` runtime, and the build and CI work open against this release (proof caching across compiler changes, proof benchmark shards, `clang-tidy`, piac's flag table).

Everything else waits for the next minor release. Issues in the cut carry the `release: 0.2.0` label; the speed-only issues still open when it was cut moved to `release: next`.

## Embedding and networking

Pia runs inside other systems, and talks to the network through libraries proved against models of the protocols.

The demo is a service that hosts a Pia REPL. A control plane sends it new definitions, which it proves and installs while it runs, and a data plane serves gRPC requests through whatever was installed last. A definition that fails to prove is refused, and the service keeps serving the old one.

It brings the REPL as a library with a C ABI and a Pia interface, with many isolated sessions in one program; theories of TCP streams and HTTP/2; a fast HTTP/2 server and client proved against them; TLS through BoringSSL, with contracts checked where Pia calls it; and a gRPC plugin that turns `.proto` files into Pia types, proved encoders and decoders, and service interfaces. QUIC and HTTP/3 follow if the same TLS binding covers them. [ADR 0081](adr/0081-release-0-2-0-gates.md) gives the definition of done.

Two pieces of the toolchain arrive with it, because these libraries sit on C and on models of protocols. Property-based tests ([ADR 0101](adr/0101-property-based-tests.md)) prove a property first and run it, on generated values of any type, only where the proof rests on something unproved, such as BoringSSL or a C host. And theories and their models are checked, not trusted ([ADR 0102](adr/0102-theories-and-models-are-checked-not-trusted.md)): every model is shown to have values and every axiom to apply, a theory proved in Lean records which Mathlib functions it means, and code that implements a theory is proved, or for foreign code tested, to refine it.

**Built so far**: [embedded sessions](embedding.md) with a C ABI and `Pia.Repl`, [property tests](meta.md#properties), the checks of theories and models, [tasks, green threads and sockets](library.md#streams) for the servers to run on, [TLS 1.3](library.md#pia-tls) through BoringSSL, and [`coal`](coal.md), the build tool. **In the cut for [0.3.0](releases/0.3.0.md)**, which waits for it: the theories of HTTP/2, the HTTP/2 server, gRPC calls of one request and one reply with messages written as Pia types, and the demo service. **After that**: the HTTP/2 and gRPC clients, streaming calls, and Pia types from `.proto` files.

The same REPL also comes to the browser: a tutorial app at `learn.pia-lang.dev` whose examples prove and run in the page, over a WebAssembly target ([ADR 0094](adr/0094-a-tutorial-site-that-proves-and-runs-in-the-browser.md), accepted; [design](tutorial-site.md)).

## Data

Data processing at the scale of a whole machine, with the storage engine proved.

The demo is a small SQL server written in Pia. It takes SQL (or the same queries written in Pia), compiles each query in its own embedded REPL session, and runs it on every core, the SIMD units and the GPU, over a database whose crash safety is proved. It covers SQL:2023 with property-graph queries: selects, filters, joins and grouping, then window functions, common table expressions and `ROLLUP` and `CUBE`, and SQL/PGQ graph queries run by vertex programs on every core, the SIMD units and the GPU ([ADR 0134](adr/0134-pregel-vertex-programs-over-semiring-kernels.md)).

A second demo follows: a small operating system written in Pia whose only job is to serve a Pia REPL over HTTP/2, which needs the raw block devices this milestone builds. [ADR 0082](adr/0082-release-0-3-0-gates.md) gives the definition of done.

The SQL server's shell is written in Pia with `Pia.Tui`, a terminal UI library whose layout rules are proved for every terminal size, over the `Pia.Ui` theory ([ADR 0096](adr/0096-a-tui-in-0-3-and-a-gpu-gui-in-0-5.md), accepted).

Beside it, the compiler learns to relax a callee to what one caller's contract needs, through a proved clone, so strict library code gets fast inside queries and other callers that state only their intent ([ADR 0107](adr/0107-relaxing-a-callee-to-its-callers-contract.md), accepted; [design](relaxation.md)). `pia-relax`, a tool written in Pia, proposes such relaxations from a model or a search and keeps only those `piac` proves and that measure faster ([ADR 0108](adr/0108-relaxation-hints-from-a-tool-written-in-pia.md), accepted). Neither is part of the demo.

## C++ interoperability

Pia binds to C++ interfaces, and shows that Pia can express everything a C++ interface can.

The demo is Pia code that builds an MLIR module, runs a pass pipeline and emits an object through MLIR's and LLVM's C++ APIs, with contracts on the calls it makes. Bindings are generated from headers; templates become Pia metaprograms checked against Clang's instantiations; C++ exceptions arrive as boxed error values; RAII objects become Pia values with `drop`. [ADR 0083](adr/0083-release-0-4-0-gates.md) gives the definition of done. This milestone is part of the [1.0 bar](#10-competitive-with-and-complementary-to-c-c-and-rust).

## A solver in Pia

The prover Pia trusts can itself be written in Pia, proved, and fast enough to run beside Z3 on the goals `piac` emits.

The demo is a CDCL SAT solver whose `unsat` answers carry checkable proofs, using threads, SIMD and the GPU, then an SMT layer for the theories Pia's own code uses most. Certificates name the engines that proved them, and Z3 stays alongside. [ADR 0084](adr/0084-release-0-5-0-gates.md) gives the definition of done. [ADR 0122](adr/0122-a-prover-in-pia-is-a-ladder-of-engines-behind-one-proved-checker.md) gives the design and its order: a ladder of small engines over one goal graph, trusted through one proved checker, built in the order a survey of Pia's own goals ranks them, which puts quantifiers over arrays ahead of the SAT core.

Three more demos build on the solver, none of them part of its definition of done:

- **UI in the browser**: the solver, compiled to WebAssembly, lays out UI components whose layout rules are contracts in a Pia theory, proved for every screen size at compile time, solved and checked in the page, and drawn as DOM ([ADR 0095](adr/0095-ui-components-laid-out-by-the-pia-solver-in-wasm.md), accepted). It shapes the solver: an incremental interface, checked models and weighted preferences. The tutorial site's proofs move from Z3 to this solver as it covers their goals.
- **UI on the desktop**: `Pia.Gui`, a GUI library that opens its windows through Wayland, X11 and AppKit, draws with Pia compute kernels on Metal (macOS) and OpenGL (Linux), and lays out from contracts with the same solver. Its demo is a proof explorer for `piac`'s output ([ADR 0096](adr/0096-a-tui-in-0-3-and-a-gpu-gui-in-0-5.md), accepted).
- **Porting without a frontier model**: an open coding model fine-tuned on Pia ports C, C++ and Rust, working in the REPL, with each port proved by `piac` and checked against the original by a differential test ([ADR 0110](adr/0110-fine-tuning-an-open-coding-model-to-port-to-pia.md), accepted). It uses the embeddable REPL and the C++ interoperability milestones. Beside it, a smaller model, trained the same way, proposes relaxations for `pia-relax`, and runs inside Pia through `Pia.Llm` ([ADR 0109](adr/0109-a-relaxation-model-trained-on-pia-and-run-by-pia.md), accepted).

## Pia in Pia

Pia's front end is written in Pia, works over [Pia IR](adr/0079-pia-module-format.md), and lowers to MLIR and LLVM, so Pia keeps up with the open-source compiler state of the art.

The demo is the Pia front end compiling the standard library and every earlier demo, with output that matches the C++ compiler's. It also brings Pia bindings for MLIR and LLVM. The C++ compiler stays as the bootstrap for some time after. [ADR 0085](adr/0085-release-1-0-gates.md) gives the definition of done. It is not part of the 1.0 bar.

Dependent types come in this milestone too ([ADR 0128](adr/0128-dependent-types-checked-by-z3.md)): costs that ride on function arrows, types indexed by run-time values such as shapes and lengths, dependent record fields and indexed variants, with type equality proved by Z3.

## 1.0: competitive with and complementary to C, C++ and Rust

1.0 is the first release that makes Pia a language you can choose instead of C, C++ or Rust for a part of a system, and use beside them for the rest, from any language that can call a C ABI. It comes when all of this holds, whichever milestones are done by then ([ADR 0118](adr/0118-versioning-and-a-roadmap-without-version-numbers.md), section 5):

- **Competitive**: `piac`'s code runs as fast as the fastest C, C++ and Rust on the [codegen benchmarks](adr/0075-codegen-benchmarks-against-c-cpp-rust-zig.md) and the demos, doing the same work, with [build times](build-times.md) published beside run times.
- **Calling out**: Pia calls C and C++ libraries through bindings generated from their headers, with contracts at the boundary.
- **Calling in**: any Pia module exports a stable C ABI with a generated header, so C, C++, Rust, Go, Zig, Swift, Python and anything else with a C FFI can call it, and its proofs travel with it as [certificates](abi.md).
- **Stable**: the language, the standard library's interfaces, the ABI and the module format hold across 1.x.

## Later

A growing catalogue of theories (numerics, geometry, network protocols, storage, concurrency, graphs and more), each shipped with the Pia code that refines it and starting from orders, graphs and automata ([ADR 0129](adr/0129-a-catalogue-of-reusable-theories.md)); domain languages built as separate projects on metaprograms and `@lower`; Windows and Linux on arm64 as targets; and a solver path that no longer needs Z3.

## How the work is tracked

Every issue carries labels:

- **Release**: `release: 0.3.0` for the cut of the release being made, `release: next` for the next minor release or milestone, and `release: later` for work that is wanted but not scheduled.
- **Theme**: `theme: memory and containers`, one per milestone (`theme: embedding and networking`, `theme: data`, `theme: c++ interop`, `theme: solver in pia`, `theme: pia in pia`), and `theme: 1.0 bar` for what the 1.0 bar needs. A theme says what the work is for, never when.
- **Priority**: `P0` blocks the tag of the release it is labelled for (every compiler bug is `P0`), `P1` blocks its milestone's demo, `P2` should land in it, `P3` could slip without harm, and `P4` is nice to have.
- **Area**: `area: verifier`, `irgen`, `frontend`, `codegen`, `library`, `repl`, `gpu` or `bench`, and `infra`, `performance`, `code health`, `documentation` or `demos`, where one fits.

See [Status](status.md) for what works today.
