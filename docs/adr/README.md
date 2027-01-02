# Architecture Decision Records

Each file records one decision: its context, the decision, and its consequences. See [ADR 0001](0001-record-architecture-decisions.md) for the process, and [`../design.md`](../design.md) for the readable overview.

## Before you propose an ADR

Check each of these, and say in the ADR how it holds:

- **Strongest guarantee by default.** The default is the strongest guarantee Pia can prove ([ADR 0004](0004-strongest-guarantee-by-default.md)). Every relaxation is named, explicit and opt-in.
- **No version numbers in plans.** Name the milestone ([roadmap](../roadmap.md)), "the next minor release" or "a later release", never a version, except the release being cut now ([ADR 0118](0118-versioning-and-a-roadmap-without-version-numbers.md)). A step that adds a feature, syntax, flag or library function never goes into a patch release.
- **Deferred steps.** List every step the ADR defers to a later release, and for each one, what ships without it. If that leaves a core abstraction weaker than its name (an allocator that never frees, a container that cannot erase, a check that is trusted), the deferral is Dean's decision, asked on its own decision card, never settled in the ADR.
- **No workarounds in public APIs.** No parameter, type or function exists only to stand in for a concept that is missing. Build the concept or ask. A container takes its allocator once, at construction.
- **Benchmarks do like-for-like work.** A benchmark the ADR promises frees what it allocates, does not presize, starts empty, matches the other language's work step for step, and reports build times ([build-times.md](../build-times.md)).

## Records

| ADR | Decision | Status |
| --- | --- | --- |
| [0001](0001-record-architecture-decisions.md) | Record architecture decisions | Accepted |
| [0002](0002-single-let-binding-form.md) | `let` is the only binding form | Accepted |
| [0003](0003-static-typing-with-tagged-dyn.md) | Strong static typing; dynamic typing only through tagged values | Accepted |
| [0004](0004-strongest-guarantee-by-default.md) | The strongest guarantee is always the default | Accepted |
| [0005](0005-parameter-modifiers.md) | Parameters carry ownership, access and modifiability modifiers | Accepted |
| [0006](0006-contracts-and-module-state.md) | Contracts, refinement types, and module state as exported symbols | Accepted |
| [0007](0007-metaprogramming-fixed-point-expansion.md) | Metaprogramming from day one, expanded to a fixed point | Accepted |
| [0008](0008-operators-via-metaprograms.md) | Operators are defined only through metaprograms | Accepted |
| [0009](0009-generics-concepts-adapters.md) | User-defined generics, checked concepts with laws, and adapters | Accepted |
| [0010](0010-modules-interfaces-and-proof-certificates.md) | Modules export interfaces; imports name them; proofs carry certificates | Accepted |
| [0011](0011-mlir-and-z3-implementation.md) | Compiler in C++ on MLIR, verifying with interval analysis then Z3 | Accepted |
| [0012](0012-floating-point-reassociation.md) | Three ways to license float reassociation and FMA | Accepted |
| [0013](0013-auto-vectorisation.md) | Auto-vectorise as much as possible; keep `vec<T, k>` for explicit control | Accepted |
| [0014](0014-concurrency-model.md) | Concurrent by default: collectives, task graphs, futures; collectives proved to match | Accepted |
| [0015](0015-device-placement.md) | Device placement: compiler cost model, explicit, or overridable | Accepted |
| [0016](0016-stream-delineation-flagship-demo.md) | Stream delineation on Apple Silicon is the flagship demo | Accepted |
| [0017](0017-bazel-build.md) | Build with Bazel; depend on LLVM/MLIR and Z3 as Bazel modules | Accepted |
| [0018](0018-dialect-layering.md) | Three Pia dialects over upstream MLIR, with `smt` for solving | Accepted |
| [0019](0019-grammar-disambiguation.md) | Grammar disambiguation rules: contracts before bodies, layout, adjacency | Accepted |
| [0020](0020-presburger-for-affine-goals.md) | Decide affine aliasing and dependence goals with MLIR's Presburger library | Accepted |
| [0021](0021-language-server.md) | A language server, `pia-lsp`, with a VS Code client first | Accepted |
| [0022](0022-metaprogram-hygiene.md) | Hygiene and name lookup: no shadowing, renamed quote binders, qualified names, ADL | Accepted |
| [0023](0023-minimal-core-self-hosted-stdlib.md) | A minimal core, with the standard library written and proved in Pia | Accepted |
| [0024](0024-published-proof-certificates.md) | Shared libraries publish interfaces and proof certificates; loaders check them | Accepted |
| [0025](0025-sanitizers.md) | Sanitizers check the edges of the proof | Accepted |
| [0026](0026-memory-manager.md) | A memory manager of explicit allocators, with no garbage collection | Accepted |
| [0027](0027-coroutines-and-race-freedom.md) | Stackless coroutines, structured tasks, and race freedom proved from permissions | Accepted; amended by 0119: stackful coroutines on proved stacks beside the stackless ones |
| [0028](0028-error-propagation-and-cleanup.md) | Errors propagate with `?` to a scope's handler; cleanup runs at scope end | Accepted |
| [0029](0029-comments-as-syntax-and-literate-pia.md) | Comments are syntax: `\` line comments, doc comments, and literate `.pia.md` files | Accepted |
| [0030](0030-published-object-layouts.md) | Optimised object layouts are published, and a changed layout fails to load until relinked | Accepted |
| [0031](0031-verified-repl-and-live-environment.md) | A verified REPL over a reusable session, with proved live redefinition | Accepted |
| [0032](0032-parallel-sliced-cached-proving.md) | Proofs run in parallel, one goal per solver, sliced, cached and selectable | Accepted |
| [0033](0033-module-initialisation-and-registries.md) | Module initialisation: registries, proved `@init` hooks, and opt-in dynamic registration | Accepted |
| [0034](0034-concepts-and-overload-resolution.md) | Concepts are checked signatures with laws; overloads are chosen by type, by constraint entailment and by proved preconditions | Accepted |
| [0035](0035-substitution-failure-and-total-constraints.md) | Substitution failure removes an overload candidate; constraint metaprograms are proved to terminate | Accepted (with type `match`) |
| [0036](0036-library-theories.md) | Libraries extend the solver with theories, proved consistent by a model or listed as trusted | Accepted |
| [0037](0037-idiomatic-pia-and-lints.md) | Idiomatic Pia: facts in types first, written as opinions and checked by lints | Accepted |
| [0038](0038-float-kernels-against-real-theories.md) | Float kernels are proved against real-valued specifications by rounding-error bounds | Accepted |
| [0039](0039-module-and-interface-syntax.md) | Modules are private by default: one module per file, interfaces list every export, imports name interfaces | Accepted |
| [0040](0040-cpp23-standard-library-in-pia.md) | The C++23 standard library is mapped onto Pia by capability, with every component proved | Accepted |
| [0041](0041-allocator-semantics-as-a-theory.md) | Allocator semantics are a theory, and allocators prove they refine it through spec-only state | Accepted |
| [0042](0042-lifetimes-liveness-and-escape-analysis.md) | Lifetimes are checked by liveness, marked where values cross boundaries, and escape analysis places memory | Accepted |
| [0043](0043-generic-definitions-proved-once.md) | Generic definitions are proved once, against their concepts, and instances are discharged by that proof | Accepted |
| [0044](0044-function-values-and-lambdas.md) | Function values: every lambda has its own type, arrow parameters are constrained by a Function concept, and proofs go through function arguments | Accepted |
| [0045](0045-json-derived-codecs-and-conforming-dom.md) | JSON: derived streaming codecs, typed construction by passing the type, and a recursive DOM over the input proved to conform to a type | Accepted |
| [0046](0046-box-over-a-type-or-a-concept.md) | A box holds a type or any type meeting a concept, and what it holds is proved to have the concept's shape | Accepted |
| [0047](0047-recursive-sum-types-and-shared-references.md) | Recursive sum types are explicit (`let rec`), recurse through an `Indirect` owning type, and share through `ref` and `weak`, mutated only under leases proved exclusive across threads | Accepted |
| [0048](0048-buffers-whose-elements-hold-slices.md) | Buffers may hold slices: owned slices are written through, shared ones only read | Accepted |
| [0049](0049-targets-are-theories.md) | Linux x86_64 is a second target, tested in Linux CI, and each target is a model of a built-in `Pia.Target` theory | Accepted |
| [0050](0050-senders-and-receivers.md) | Asynchronous work is senders and receivers whose completion rules are proved, over io_uring on Linux and a kqueue completion adapter on macOS | Accepted |
| [0051](0051-variadic-generics-and-foreign-varargs.md) | Variadic functions and types take a pack that is called and partially applied like any argument list, walked by metaprograms and proved once; sums over a pack are matched by type; foreign bindings are generated from headers | Accepted |
| [0052](0052-atomics.md) | Atomics are a core cell type with checked orders and stated overflow, modelled by RC11 with a litmus battery before tasks exist, and lowered per target by a table proved against each hardware model | Accepted |
| [0053](0053-protocols-checked-by-z3.md) | Protocols and deadlock are checked in Z3, as transition systems proved by constrained Horn clauses; explicit search stays for atomics, and TLA+ is an export format | Accepted |
| [0054](0054-proved-gif-and-inflate-codecs.md) | GIF and inflate are proved total on every input, decode to a written specification, and GIF round-trips exactly; JPEG is deferred | Accepted |
| [0055](0055-sediment-transport-in-fixed-point.md) | Sediment transport is integer mass moved downhill in height order, with conservation proved exactly | Accepted |
| [0056](0056-tests-generated-from-contracts-and-theories.md) | Tests are generated by metaprograms from contracts, types and theories; a case the verifier can decide is proved, and only the rest is run | Accepted |
| [0057](0057-posix-module-per-target-behind-one-interface.md) | `Pia.Sys.Posix` is one generated module per target behind one hand-written interface, and the generator joins the contract overlay | Accepted |
| [0058](0058-spec-buffers.md) | Spec buffers: spec-only arrays that code writes, contracts read and codegen erases | Accepted |
| [0059](0059-digit-separators-and-type-bounds.md) | Digits group with `'` or `_`; `min t` and `max t` are an integer type's bounds, folded to literals | Accepted |
| [0060](0060-spread-v0-ownership-and-runtime.md) | `spread` v0: iterations own the cells they write, proved one iteration at a time; MLIR's async runtime runs them | Accepted |
| [0061](0061-lean-proved-facts.md) | Lean proves the facts Z3 cannot: lemmas and theory models proved in Lean against generated statements, recorded by statement hash, checked outside the edit loop; cost bounds proved by Z3, their asymptotics in Lean | Accepted |
| [0062](0062-cost-bounds-in-contracts.md) | Cost bounds are contracts: `costs c <= e` bounds what a function spends on a named counter, tracked by a spec-only `spent c` and proved by Z3 | Accepted; amended 2026-12-26: a spec local may hold `spent c` |
| [0063](0063-opaque-spec-functions.md) | Opaque spec functions: a spec function marked `@opaque` keeps its definition out of every goal until a proof reveals it | Accepted |
| [0064](0064-distinct-types.md) | `type` always makes a new type: `let length = type u32` is distinct from `u32`, converts only by applying a type to a value, and inherits only what it derives | Accepted |
| [0065](0065-lowerings-written-in-pia.md) | Pia code extends the compiler's lowering: `@lower` gives a function an MLIR form and a type an MLIR type, the Pia definition stays the specification, and each lowering is proved to refine it or is listed as trusted | Accepted |
| [0066](0066-int-blasting-for-nonlinear-goals.md) | Nonlinear goals are tried first with Z3's int-blasting solver; cvc5 is deferred, and nothing GPL is used | Accepted |
| [0067](0067-release-0-1-0-a-proved-small-llm.md) | Release 0.1.0 is a small Llama-architecture LLM ported from PyTorch to Pia, proved where a proof means something, running inference on an M3 on CPU SIMD and on the GPU through linalg | Accepted |
| [0068](0068-gpu-compute-through-spirv-and-metal.md) | GPU compute: a proved `spread` placed on the GPU, lowered through SPIR-V and SPIRV-Cross to Metal, launched by a small trusted shim, with an Apple GPU float model; section 9 adds a placed sequence of spreads as one command buffer | Accepted |
| [0069](0069-pure-and-impure-functions.md) | Pure and impure functions: computed purity, `@pure` assertions, and `@impure` interface boundaries | Accepted |
| [0070](0070-raw-binary-embedding.md) | Raw binary embedding: `@embed` for compile-time fixed byte blobs, hermetic roots, opaque verification and direct LLVM emission | Accepted |
| [0071](0071-function-references.md) | Function references: a function is a value that travels by reference, checked against its arrow where the reference is made | Accepted |
| [0072](0072-drops-run-in-constant-stack.md) | A drop never grows the stack: every drop is one walk, proved against the recursive drop, with a fixed stack bound per type | Accepted |
| [0073](0073-prover-identity-abi-version-and-advisories.md) | Certificates record the piac, solvers and proof engines that proved a module and the Pia ABI version; advisories revoke trust in faulty provers; every breaking change ships a migration rule run by piac and `piac migrate` | Accepted |
| [0074](0074-library-types-tensors.md) | Library types: a type written in Pia gets an MLIR type, ops and proofs from its library, and `Pia.Tensor` over MLIR `tensor` is the proof point | Accepted |
| [0075](0075-codegen-benchmarks-against-c-cpp-rust-zig.md) | Codegen is benchmarked against C, C++, Rust and Zig on public problems, same algorithm first, counted in instructions on Linux and timed on Apple Silicon | Accepted |
| [0076](0076-transparent-exports.md) | Transparent exports: an exported function the verifier can unfold is exported with its body, so a module boundary never changes what proves; `@opaque` keeps one contract-only | Accepted |
| [0077](0077-definitions-inherit-interface-contracts.md) | A definition that states no contract takes the contract of the interface that lists it, so a module writes each contract once | Accepted |
| [0078](0078-pia-lib-ops-with-proved-substitutions.md) | Library functions lower to `pia_lib.call`, a Pia-owned op whose meaning is its Pia body; a late pass expands it or substitutes an upstream op through a rule proved against the body | Accepted |
| [0079](0079-pia-module-format.md) | Pia IR: a versioned op schema Pia controls, in lock-step with piac, encoding every op piac uses, with deprecations and migrations, not MLIR bytecode | Accepted |
| [0080](0080-release-0-1-0-gates.md) | Releases ship their libraries in .0 and finish their demo in patches; tracking labels; the gates for 0.1.0 (sections 1 and 2 superseded by 0118) | Accepted |
| [0081](0081-release-0-2-0-gates.md) | Milestone, embedding and networking (was release 0.2.0): an embeddable REPL and proved networking (HTTP/2, TLS through BoringSSL, gRPC) | Accepted |
| [0082](0082-release-0-3-0-gates.md) | Milestone, data (was release 0.3.0): a SQL DSL and a proved embedded database | Accepted; amended by 0134: SQL/PGQ graph queries join the milestone |
| [0083](0083-release-0-4-0-gates.md) | Milestone, C++ interoperability (was release 0.4.0): an FFI to C++ and a proof that Pia subsumes C++ interfaces | Accepted |
| [0084](0084-release-0-5-0-gates.md) | Milestone, a solver in Pia (was release 0.5.0): a SAT and SMT solver written in Pia, beside Z3 | Accepted; amended by 0122: the checker is the proved part, and the engines are ordered by the goal survey |
| [0085](0085-release-1-0-gates.md) | Milestone, Pia in Pia (was release 1.0, which 0118 redefines): a Pia front end in Pia over Pia IR | Accepted |
| [0086](0086-spread-collectives.md) | Collectives in a `spread`: `all_reduce` and `halo_exchange`, proved to match by uniform control flow, run as phases on the async runtime | Accepted |
| [0087](0087-simd-vectors-as-a-library-type.md) | SIMD vectors are a library type, `simd t k` in `Pia.Simd`, lowered to MLIR `vector` values | Accepted |
| [0088](0088-theories-cross-module-boundaries.md) | Theories cross module boundaries: exported declarations, modelled or trusted status, and generated instances built in the importer | Accepted |
| [0089](0089-shared-loop-invariants.md) | Loop invariants every iteration of a spread shares at a collective | Accepted |
| [0090](0090-shape-generic-linalg-through-theories-and-metaprograms.md) | Pia.Linalg is a theory of shape-generic ops, written by metaprograms and proved once for every shape | Accepted |
| [0091](0091-models-as-pipelines-of-layers-over-tile-theories.md) | Models are pipelines of layers, built on a family of theories from scalars to tiles | Accepted |
| [0092](0092-maps-and-sets.md) | Maps and sets are one family over shared concepts, chosen by words in brackets, with a B-tree as the default | Accepted; amended by 0125: the hash map's layout follows its key's and value's traits |
| [0093](0093-theory-case-spaces-covering-arrays-and-sampling.md) | Generated tests: run cases check their contracts at run time; theories give case spaces; rows are covered n-wise and sampled from a seed | Accepted |
| [0094](0094-a-tutorial-site-that-proves-and-runs-in-the-browser.md) | A tutorial site that proves and runs every example in the browser, over a wasm64 target | Accepted |
| [0095](0095-ui-components-laid-out-by-the-pia-solver-in-wasm.md) | UI components whose layout is solved from their contracts, by the Pia solver running in wasm | Accepted |
| [0096](0096-a-tui-in-0-3-and-a-gpu-gui-in-0-5.md) | A terminal UI library in 0.3.0 and a GPU-drawn GUI in 0.5.x, both on Pia.Ui | Accepted |
| [0097](0097-metaprograms-call-proved-library-code.md) | Metaprograms call proved, compiled library code, run through ORC in a per-expansion arena | Accepted |
| [0098](0098-optimising-from-proved-facts.md) | The optimiser uses only facts that Z3 or Lean proved, each tied to its goal; trusted facts are an opt-in (`--optimise-from=trusted`) listed in the trust report; facts are written into Pia IR and debug info | Accepted |
| [0099](0099-continuous-performance-and-quality-gates.md) | Every pull request measures the compiler: deterministic counters gate, wall clocks trend, and agents read one report | Accepted |
| [0100](0100-freeing-allocators.md) | Freeing allocators: a pool of fixed blocks and a slab of size classes, handing out linear leases | Accepted |
| [0101](0101-property-based-tests.md) | Property-based tests: a property is proved first and tested where its proof rests on something unproved; generators are proved Pia functions; failures shrink over their choices; stateful APIs are walked against a theory's model | Accepted |
| [0102](0102-theories-and-models-are-checked-not-trusted.md) | Theories and models are checked, not trusted: every carrier is inhabited, every axiom can apply, a theory's intended model is part of what is proved, and implementations are proved or tested to refine it | Accepted |
| [0103](0103-loans-end-at-writes-unless-kept.md) | A write to a lender ends its loans, unless the callee proves it keeps them with `@keeps` | Accepted |
| [0104](0104-hardware-attacks-are-theories.md) | Hardware attacks are theories: leakage, speculation and faults are modelled per target, programs are proved against them, mitigations are proved lowerings, and the final object is checked | Accepted |
| [0105](0105-ranges-walks-and-set-operators.md) | Ranges, walks, set operators and a range DSL over containers: views that lend, so operators never allocate | Accepted |
| [0106](0106-senders-and-receivers.md) | Senders and receivers: one protocol for sequential, parallel and async pipelines, with joins proved equal to the sequential fold | Accepted |
| [0107](0107-relaxing-a-callee-to-its-callers-contract.md) | A callee may be relaxed, at one caller, to what that caller's contract needs: a proved clone, never the callee itself | Accepted |
| [0108](0108-relaxation-hints-from-a-tool-written-in-pia.md) | Relaxation hints come from a separate tool written in Pia; piac only checks them | Accepted |
| [0109](0109-a-relaxation-model-trained-on-pia-and-run-by-pia.md) | A model trained to relax Pia contracts, from the verifier's own verdicts, and run by Pia | Accepted |
| [0110](0110-fine-tuning-an-open-coding-model-to-port-to-pia.md) | Fine-tune an open coding model to port C, C++ and Rust to Pia, checked by piac and by differential tests | Accepted |
| [0111](0111-signed-provenance-for-modules.md) | Modules carry signed provenance: who vouches for them, which measured compiler built them, and who rebuilt them | Accepted |
| [0112](0112-core-tuples-and-multiple-results.md) | Core tuples and destructuring: several results as a tuple, and one pattern language that copies, consumes or refers (`let e, inserted = insert m k v ?`) | Accepted |
| [0113](0113-count-the-clauses-z3-makes.md) | Proof cost also counts the clauses Z3 makes, so goals that bit-blast slowly are seen | Accepted |
| [0114](0114-owned-strings-and-maps-that-give-back-what-they-hold.md) | Owned strings, and maps that give back what they hold: erase releases a key and its value, and freeing a map releases every one | Accepted |
| [0115](0115-proofs-keyed-by-their-queries.md) | Bazel caches each module's proofs by their queries, not by the piac that encoded them | Accepted |
| [0116](0116-red-black-tree-map-on-segmented-storage.md) | A red-black tree map and set on segmented storage, beside the B+ tree: entries never move, erase frees, segments are added and never copied | Accepted |
| [0117](0117-micro-benchmarks-with-google-benchmark-and-pia-bench.md) | Micro benchmarks time one operation: Google Benchmark drives every language through the C ABI, `Pia.Bench` is the same harness in Pia, and instructions per operation gate | Accepted |
| [0118](0118-versioning-and-a-roadmap-without-version-numbers.md) | Semantic versioning (patches fix only), a roadmap of milestones without version numbers, and 1.0 as competitive with and complementary to C, C++ and Rust | Accepted |
| [0119](0119-coroutines-on-stacks-proved-big-enough.md) | Coroutines and green threads run on stacks of their own, lent by a stack allocator and proved big enough; the runtime holds the slots they pass values through | Accepted |
| [0120](0120-one-default-heap-per-type-in-module-state.md) | State that belongs to a type (statics, like C++ static members); `box t` takes slots from its static object cache `box.cache t` and gives them back, or carries a shared allocator through a lease cell; containers default to one heap per element type; free spans go back to the system, with proved fragmentation counters read through `Pia.Rt.Mem`; module state, `@init` and the launch are built in `piac` | Accepted |
| [0121](0121-operation-count-bounds.md) | Operation counts are bounds: a counter is a metaprogram matching the syntax it counts, piac writes the invariants and the Lean proofs of recurrences, and `@advisory` bounds warn instead of fail | Accepted |
| [0122](0122-a-prover-in-pia-is-a-ladder-of-engines-behind-one-proved-checker.md) | The prover in Pia is a ladder of small untrusted engines over one goal graph, trusted through one proved checker, with Z3 as the fallback; the goal survey and the goal graph come first as verifier speed work | Accepted; amendment 1: the contract and law stages are checked, contracts first; amendment 2: one proved core, with kernels that share facts in rounds over a graph of goals |
| [0123](0123-safety-summaries.md) | Every function has a safety summary: proved-by-default guarantees join its interface and hash, derived facts are used inside the module until the author accepts them, and lock order is the first unchecked guarantee to build | Accepted |
| [0124](0124-type-of-and-modes-of.md) | `type of e` names an expression's type, `modes of e` its binding's modifiers, `contract of f` a function's contract and `shape of f` its bare arrow; none runs its operand | Accepted |
| [0125](0125-hash-map-layout-from-key-value-and-target-traits.md) | A hash map lays out its table from its key's and value's traits and the target's cache line: entries inline up to a line, behind an index above it, a hash column for costly keys, one byte heap, every layout proved against one model | Accepted |
| [0127](0127-by-reference-entries-for-exports.md) | An export that takes more than 64 bytes of records `inout` gets a by-reference entry, `<link symbol>$ref`, which optimised importers call; C and function values keep the by-value one | Accepted |
| [0126](0126-slices-cross-pia-calls-as-two-words.md) | A slice crosses every Pia call, link symbols included, as two words, its first element's address and its length; C entry points keep the C ABI; Pia ABI version 2 | Accepted |
| [0128](0128-dependent-types-checked-by-z3.md) | Types may depend on values: costs ride on arrows (`cost of f`), indices may be run-time values when they do not decide layout, two types are equal when Z3 proves their indices equal, and proofs stay out of `type` | Accepted |
| [0129](0129-a-catalogue-of-reusable-theories.md) | A catalogue of reusable theories in `lib/Pia/Theory`, each shipped with the Pia code that refines it: theories take theories as parameters, theory-building metaprograms stay first-class, least relations are `let inductive` with invariant certificates, and published results carry their provenance | Accepted |
| [0130](0130-cast-views-read-typed-faces-of-their-bytes.md) | A `cast` view reads a typed face of its bytes, a ghost array per element type indexed by byte position, so re-casting unchanged bytes gives the same elements; a write forgets only what it overlaps | Accepted |
| [0131](0131-type-aliases-with-parameters.md) | A `let` of a function to a type names a family of types, written as a lambda or a function; `log_map r` is the type it stands for, unfolded by the type checker and seen through by deduction, and only `type` makes new types | Accepted |
| [0132](0132-types-share-spans-through-one-span-pool.md) | Types share spans through one span pool per process, proved once as the `Spans` theory: a heap per type keeps its own books and locality, idle spans move between types, tiers grow, and the pool releases memory to the system; each task has its own heap per type, and blocks freed on another task go home in batches | Accepted |
| [0133](0133-ropes-of-page-sized-leaves.md) | Text that arrives in pieces goes into a rope: page-sized `string` leaves on a spine, proved against `size` and `byte` alone; search returns a span; a balanced tree waits for a workload that joins large ropes | Accepted |
| [0134](0134-pregel-vertex-programs-over-semiring-kernels.md) | Graph computations are Pregel vertex programs lowered to proved semiring kernels over `Pia.Graph`'s `csr` with fixed-width rows; pull is the default, push and direction switching are opt-in; they run on threads, SIMD lanes and the GPU; SQL/PGQ graph queries join the data milestone on them | Accepted |
| [0135](0135-pia-graph-proved-graph-algorithms.md) | `Pia.Graph`: Boost.Graph's concepts as proved Pia concepts over `Theory.Graph`; opaque vertices with an `Indexed` proxy theory that a general MLIR pass lowers to dense indices; `csr` generic over its row layout; visitors as records of named events built by `visit`; BFS, DFS, topological sort, SCC, union-find, Lengauer-Tarjan dominators and dataflow first, after `let inductive` | Accepted |
| [0136](0136-cost-bounds-proved-path-by-path.md) | Cost bounds are proved path by path: a lemma per path whose left side is the counter in call order and whose right side is the bound, no `spent` read outside loop invariants, exported bounds may name a spec function; `sadd` as an opaque theory waits for the numbers | Accepted; amended 2026-12-26: opaque `sadd` measured and dropped, cost goals go through the Presburger stage |
| [0137](0137-sql-dsl-as-a-compiler-in-metaprograms.md) | The SQL DSL is a compiler written in metaprograms over a grown interpreter (records, variants, `let rec` trees, maps), with trees crossing to compiled code both ways and metaprograms expanding in expressions; each query's output is proved against its relational-algebra meaning; a query returns a `Pia.Exec` sender the engine schedules; the regex DSL goes first | Accepted |
| [0138](0138-coal-builds-proved-packages.md) | coal, Pia's build tool, written in Pia: a package is a folder with a `coal.toml`; dependencies are folders and pinned git commits, proved here; a proved gate links only modules whose every goal has a signed proof, signed locally by a key made for the machine; one content-addressed store; the toolchain ships the library proved; Bazel stays beside it | Accepted |
| [0139](0139-embedded-repl-sessions.md) | A C library and a Pia module embed many isolated REPL sessions: cells proved on the host's threads within four limits, solver memory counted in process, exported references that follow redefinitions, forks that share proofs | Accepted |
| [0140](0140-whose-keys-coal-trusts.md) | coal trusts only the keys a person put on the package's `pia-trust.toml`, after checking a signed declaration: a vouch informs and never adds a key, an organisation's list is a pinned git repository, keys and revocations run out by age, and an untrusted key means proving from source, never a stopped build | Accepted |
| [0141](0141-what-may-be-read-and-written.md) | One analysis follows what may be read and written through control flow; code asserts it with `writable`, `readable` and a `read` block; a risky program is followed, proved, taken by name with `unsafe loan`, or refused; what a call keeps is a derived mark in the interface, checked, audited and linted; the walk leaves room for other analyses, and Pia's own solver checks the states | Accepted |
| [0142](0142-profiles-say-what-a-build-has.md) | Operations say what they need and a model of the machine (a board, a GPU, an interrupt level) what it offers, compared by one check; a profile, a Pia value that the build names, says what a build has: the module behind each seam to the system, and limits on stack, loops and trust; a target with no operating system starts with nothing, and a function that reaches a missing seam is refused at its line, by the derived mark `@uses` | Accepted |
| [0143](0143-device-registers-and-board-maps.md) | Device registers are library types over volatile accesses, each read a new value and each write kept; a board map per board holds the trusted addresses, and drivers have no unsafe code | Accepted |
| [0144](0144-shared-state-contracts.md) | Functions share a named state with no bytes: an interface lists it, `@changes` promises which states a call moves, a step's guard is written once on the theory's step, a state may have a name for each queue or file, sides say which steps other threads may take and a clause must stand after them, and a state may own memory | Accepted |
| [0145](0145-string-literals-and-print.md) | A string literal is read-only bytes whose length and values the verifier knows; literals have a type of their own, which a function can require; `print` returns its error; `main` may return a `result`, and names its error on standard error; `match` compares strings | Accepted |
| [0146](0146-a-storage-engine-that-runs-pushed-code.md) | The storage engine runs a query's proved code inside its block scan; a pipeline built at run time starts on proved block stages and moves to a session's fused code; one engine in memory and on disk, a B+ tree first, with its own page pool and every write proved safe to crash after | Accepted |
| [0147](0147-an-address-keeps-its-buffer.md) | The address of a buffer keeps its buffer: a number may borrow one, and an `unsafe view` of it is a view of that memory, with goals for its bounds and alignment | Proposed |
| [0148](0148-every-unsafe-access-is-checked.md) | Every unsafe memory access is checked: a contract says that bytes are lent, each access is asked four questions, and what is not proved is a warning or a mark at the access | Accepted |
| [0149](0149-agree-on-each-key-separately.md) | Nodes agree on each write-once key separately, by Paxos, with no leader and no shared log; the list of voters is a key too, an order is a log made of such keys, and the proof is one theory in which a message is a fact that stays true | Accepted |
| [0150](0150-a-mesh-that-hosts-only-proved-code.md) | A mesh of nodes hosts only proved code, for a price known before it runs: budgets that code cannot pass, bookings that end, jobs rebuilt instead of copied, one owner first and strangers last, and a clearing house in ordinary money with insurers and futures | Accepted |
| [0151](0151-tls-through-boringssl.md) | TLS 1.3 comes from BoringSSL, which works on bytes in memory and never on a socket: 38 trusted calls with contracts, a proved session over them, and streams for green threads with a lock for the session and a turn for each direction | Proposed |
