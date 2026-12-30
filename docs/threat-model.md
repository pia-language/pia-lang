# What a proved build guarantees, and what it trusts

A Pia program that `piac` compiles has been proved, but a proof is only as good as what it rests on. This page says what a proved build guarantees, what it does not, every component it trusts, and how to see the trusted base of your own program. It is the page to read before relying on a Pia build for anything that matters.

## What a proved build guarantees

`piac` refuses to compile while any goal fails or is unproved, unless `--allow-unproved` names it ([ADR 0004](adr/0004-strongest-guarantee-by-default.md)). So for a build with no accepted goals and no trusted items of its own, every run of the program, on the machine the target theory describes, has these properties:

- **No arithmetic overflow** where the type does not ask for it. A `u8 + u8` is proved to fit, and wrapping, saturating and trapping arithmetic happen only where the code says `@overflow(wrap)`, `saturate` or `trap` ([the tour](tour.md)).
- **No division by zero, and no index out of bounds.** Each divisor is proved nonzero and each index proved inside its slice or array, which is why codegen erases the checks ([codegen](codegen.md)).
- **Every contract holds.** Each call meets its callee's `requires`, each function meets its `ensures`, and each `assert`, loop invariant, record invariant and `where` refinement holds where it is stated ([how verification works](verification.md)).
- **Termination, where a measure is given.** A loop or recursive call with `decreases` ends, mutual recursion included. One without a measure is an unproved goal, so it is refused unless accepted ([verifier](verifier.md#termination)).
- **Allocation failure is handled.** Every allocation can fail and its type says so; there is no garbage collector and no hidden `abort` on out-of-memory ([ADR 0026](adr/0026-memory-manager.md)).
- **Cost bounds hold**, where a contract states `costs c <= e` ([verifier](verifier.md#cost-bounds)).
- **`spread` iterations own what they write**, so a parallel loop has no data race ([ADR 0060](adr/0060-spread-v0-ownership-and-runtime.md)).
- **Threads and tasks share only what they may.** A value that moves to another thread is `Sendable`, and one that several use is `Shareable`, which piac works out from its fields. A `@trusted` module states it for its own types, and the library's schedulers and locks are such modules ([concurrency](concurrency.md#types-sendable-and-shareable)).
- **Stack bounds hold**, where a contract states `costs stack <= e`. The compiler checks a number of bytes against the frames it laid out ([the tour](tour.md#stack-bounds)).
- **Imported code is used as it was proved.** An object proved against an interface that no linked object provides, or provides differently, fails the certificate check, and its missing witness symbols stop it from loading ([shared libraries and certificates](abi.md)).

## What it does not guarantee

- **Timing and side channels.** A proof says what a program computes, not how long it takes or what it leaves in the cache. What is built is a type rule: code cannot branch on a `secret t` of [`Pia.Leak`](library.md), index by it or divide by it. piac also follows each secret through the machine code it makes, and refuses one that reaches a branch, an address, a division or any instruction that was not measured to take the same time for every operand. The measurements are of some CPUs, which the trust report names, and hold of others only if those behave alike. A function that holds a secret clears its registers and its stack before it returns, and freed secrets are overwritten; C code does neither. What a function lets out of a secret is proved to be no more than its `tells` clauses say, and whether those say too much is for a reader of the trust report to judge. None of this covers Spectre: what the CPU runs after a mispredicted branch can still leak a secret, from your code that uses `secret t` too. The protection is designed ([hardware attacks](hardware-attacks.md), [ADR 0104](adr/0104-hardware-attacks-are-theories.md)) and not built yet ([#2378](https://github.com/pia-language/pia-lang/issues/2378)).
- **Goals accepted with `--allow-unproved`.** Each one is a hole the build chose to leave. It is a trusted item in the certificate, and `pia-cert check --require-proved` refuses the object.
- **Code without a contract.** A function with no `ensures` is proved free of overflow and bounds errors, but nothing says it computes the right answer. The guarantee is only as strong as the contracts you write.
- **Termination without a measure, and liveness.** A `decreases` proves a loop ends; nothing proves a server keeps answering, or that a program finishes in wall-clock time.
- **Stack depth, without a bound.** Deep recursion in a function that states no `costs stack` can exhaust the native stack. Coroutines and green threads run on stacks sized from such a bound ([the library](library.md#pia-coro)).
- **What foreign code does.** C called through an `extern` is trusted to meet the contract written for it, and to be what its marks say: `@threadsafe`, `@blocking`, and the stack it uses, `@stack(n)`. Nothing checks it beyond tests.
- **A malicious builder.** Certificates make honest-but-buggy builds safe to combine. They do not stop someone who ships an object whose code does not match its certificate ([trust model](abi.md#trust-model)).

## What a proved build trusts

Each row is something a proof rests on without proving it. The ones marked *per program* show up in that program's `--trust-report`; the rest are trusted by every build.

| Component | What is trusted | Per program? |
| --- | --- | --- |
| Front end and IRGen | That the parser, name resolution, type checking and IRGen give the program the meaning the language defines. There is no formal semantics of Pia source to check them against | No |
| Goal encoding | That the verifier turns each goal into a query that is unsat only if the goal holds: the SMT encoding of integers, slices, records, quantifiers, cost counters and the call rule. The call rule itself is proved sound in Lean ([tests/lean/CallRule.lean](https://github.com/pia-language/pia-lang/blob/main/tests/lean/CallRule.lean)), as are the rules for which goals a body needs ([tests/lean/Contract.lean](https://github.com/pia-language/pia-lang/blob/main/tests/lean/Contract.lean), [ContractBuffers.lean](https://github.com/pia-language/pia-lang/blob/main/tests/lean/ContractBuffers.lean)), and the library's spec functions are [compared with their compiled code and with Lean](verifier.md#comparing-the-translations). That the verifier raised those goals can be checked with [`pia-check`](verifier.md#the-contract-checker), and that none assumes a fact from a later operation. It also counts the facts that are what a call promises, what a name or a function in a specification is, what another goal proved, what the function's own contract asks for, an axiom of a theory, or a loop's invariant, by rules proved in Lean ([CallFacts.lean](https://github.com/pia-language/pia-lang/blob/main/tests/lean/CallFacts.lean)), and the goals that ask what the code says ([Raised.lean](https://github.com/pia-language/pia-lang/blob/main/tests/lean/Raised.lean)); that the other facts hold, and that the other goals ask what they should, cannot be checked yet | No |
| Interval analysis and the Presburger stage | That a goal they close is true. Both run before Z3 ([how verification works](verification.md)) | No |
| Z3 | That `unsat` means unsat. Z3 is built from its release with Pia's patches; a revoked Z3 version is an [advisory](advisories.md). A proved checker for solver answers is planned for the solver-in-Pia milestone ([ADR 0122](adr/0122-a-prover-in-pia-is-a-ladder-of-engines-behind-one-proved-checker.md)) | No |
| MLIR, LLVM and the linker | That code generation preserves the meaning of the proved IR. Facts handed to LLVM (`nsw`, `nuw`, `noalias`) come only from proved goals ([codegen](codegen.md)) | No |
| Lowerings | A lowering to integer `linalg` ops over whole buffers is proved; any other `@lower` is trusted and allowed only in a `@trusted` file | Yes |
| Lean | Lean's kernel, the pinned toolchain and piac's translation of the statement, for a lemma proved `by lean`; `native_decide` also trusts Lean's compiler and is allowed only in a `@trusted` file ([verifier](verifier.md#spec-functions-and-lemmas)) | Yes |
| `extern` contracts | That C meets the contract written for it, including function references passed across the boundary. An `unsafe` call to an uncontracted function is listed by its call site | Yes |
| `assume` | Allowed only in a `@trusted` file; `--why` names every goal whose proof used it | Yes |
| Theories without a model | Axioms imported with `trusting`. A theory with a model is proved and sealed, so it is not trusted ([theories](theories.md)) | Yes |
| Accepted goals | Each goal accepted with `--allow-unproved` | Yes |
| Target theories | That the machine behaves as its target's theory says: integer widths, the memory model, the GPU's float model ([ADR 0049](adr/0049-targets-are-theories.md)). On every run CI compares these with what its machines report, and runs the memory model's litmus tests on them ([tests/target](https://github.com/pia-language/pia-lang/tree/main/tests/target), [tests/memory/hardware](https://github.com/pia-language/pia-lang/tree/main/tests/memory/hardware)) | No |
| The operating system | The POSIX contracts in `Pia.Sys.Posix`, tested against each target's headers and libc ([ADR 0057](adr/0057-posix-module-per-target-behind-one-interface.md)) | Yes |
| Build and caches | Bazel, the proof cache and remote caches, which return earlier verdicts by hash. Verdicts can be signed: `coal` accepts only proofs signed by a key you trust, and CI's builders sign theirs ([provenance](provenance.md#composite-signatures-as-built)) | No |
| Hardware | That the CPU and GPU execute instructions as documented, with no bit flips. Rowhammer and similar faults are designed as theories, not built ([hardware attacks](hardware-attacks.md)) | No |

## Known holes

A compiler bug is any case where `piac` accepts a program it should refuse or proves a goal that is false. Each one is filed as a GitHub issue labelled `bug` and `P0`, with a minimal reproduction, and the daily triage keeps them owned until they are fixed. The current list is [the open `bug` and `P0` issues](https://github.com/pia-language/pia-lang/issues?q=is%3Aissue+is%3Aopen+label%3Abug+label%3AP0). Read it before relying on a build, the way you would read a release's errata. [When the prover was wrong](prover-wrong.md) takes three that are fixed and shows how each was found.

## Seeing a program's own trusted base

- `piac --verify --trust-report` lists every trusted item the build relied on: `extern` contracts, `unsafe` call sites, `assume`s, trusted theories and lowerings, Lean lemmas and accepted goals, with a hash of each.
- `piac --verify --trust-report --why` adds, for each trusted item, the goals whose proofs used it, from their unsat cores ([how verification works](verification.md)).
- Each object's certificate records its own trusted items. `pia-cert check` refuses stale or mismatched interfaces and revoked provers, `--require-proved` refuses an object with accepted goals, and `--require-proved-facts` one whose optimiser used a trusted fact ([abi.md](abi.md#the-certificate-format)).
- `--check-vacuity` fails a goal that was proved only because its hypotheses, trusted axioms among them, contradict each other ([verifier](verifier.md#theories)).

How Pia's trusted base compares with other verified languages, Lean's small kernel and Rattle's proved backend among them, is on [Pia and other verified languages](comparison.md#where-the-others-are-ahead).
