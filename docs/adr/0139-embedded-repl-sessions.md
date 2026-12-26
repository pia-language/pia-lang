# 139. A program embeds many proved REPL sessions, on its own threads, within limits it sets

Date: 2026-12-25

Status: Accepted (Dean, 2026-12-27). Dean chose sections 2 and 4 and how solver memory is counted (decision cards, 2026-12-25)

Answers two of [ADR 0081](0081-release-0-2-0-gates.md)'s open questions: the C ABI of an embedded session, and the per-cell proof budget. Extends [ADR 0031](0031-verified-repl-and-live-environment.md).

## Context

The embedding and networking milestone needs the REPL as a library ([ADR 0081](0081-release-0-2-0-gates.md), library 1), and the data milestone compiles each SQL query in a session of its own ([ADR 0137](0137-sql-dsl-as-a-compiler-in-metaprograms.md)). Issue [#1607](https://github.com/pia-language/pia-lang/issues/1607) tracks it. The [design doc](https://claude.ai/artifact/Qwx4V9FDBoVBoMjh6Cs1Cg) has the diagrams and worked examples.

Where things stand:

- **Built.** `pia::repl::Session` proves a cell against its environment and installs all of it or none. A session keeps its proofs, so a cell solves only new goals ([#334](https://github.com/pia-language/pia-lang/issues/334)), under a deterministic limit per goal ([#332](https://github.com/pia-language/pia-lang/issues/332)). Calls between definitions go through slots, and a redefinition under a running task must refine the contract the task was proved against.
- **Measured.** On a four-core cloud machine, with 64 sessions in one process, a session took 1.1 ms to create and 11 ms to define and call one small function, and held about 1.5 MB. Four threads finished the same work 3.8 times sooner.
- **Missing.** Sessions shared process-wide compiler tables without locks; a stress test of 80 sessions on four threads crashed or answered wrongly in 3 of 12 runs. A cell cannot import a module. Limits are per goal only, nothing bounds memory, and nothing cancels a cell. There is no C interface.

## Decision

### 1. A C library with opaque sessions

The library's C interface has opaque handles, text in, and a status and a result out. It has a version number, and once released it changes only with a migration ([ADR 0073](0073-prover-identity-abi-version-and-advisories.md)). A program creates and drops any number of sessions. Each has its own definitions, proofs and compiled code, and shares none of them with another unless one was forked from the other (section 5). One thread at a time may be in a session, and a second gets a busy status.

Submitting a cell ends in one status: installed, refused, over a limit, cancelled or busy. Only the first changes the session's definitions. Goals proved on the way to a refusal or a limit stay proved, so a retry goes on from there.

### 2. Cells are proved on the host's threads

Submitting works on the thread that called it, with one solver thread unless the options ask for more (Dean, 2026-12-25). The library starts no threads by default, so a database keeps control of its cores. A scheduler such as `Pia.Exec`'s task pool is built on top of this and is not inside it.

### 3. Four limits on a cell

| Limit | Counts | Same on every machine |
| --- | --- | --- |
| Proof work | Z3's resource count, summed over the cell's goals | yes |
| Solver memory | bytes Z3 holds for the cell | nearly |
| Program size | syntax nodes after expansion | yes |
| Deadline | wall-clock time | no |

Solver memory is counted inside the process (Dean, 2026-12-25). Z3 already counts allocations per thread, and a patch in `third_party/z3` gives a thread a limit of its own. A goal that passes it is unproved, and the cell is refused. The alternative, solving in worker processes, would also contain a crash inside Z3, but a host would have to ship a second program and allow child processes.

LLVM and MLIR allocate from the process and cannot be counted per session, so the program size limit stands in for the memory of the compiler's own passes. The deadline is a safety net: it is checked between passes and interrupts the solver, as cancelling from another thread does.

No limit stops code that is already running. An embedded session therefore refuses a bare expression by default, and the host calls exported functions on its own threads. An option turns expressions on.

### 4. An exported reference calls the newest definition

A host exports a function by name, with the type and contract it relies on. The session proves that the definition meets them, and returns a function pointer whose address does not change. A call runs the newest installed definition (Dean, 2026-12-25), and one that has started finishes in the definition it started with. Each version is compiled whole, with everything it calls, so a call sees the definitions of one cell throughout.

While a reference is out, a redefinition must keep the type and meet the exported contract, or it is refused. So is one that replaces a type or a spec function the contract names, since the contract would then say something else. This is close to ADR 0031's rule for code under a running task. The host gives a reference back to lift it. The stub behind the address counts calls in progress, and code that was replaced is freed by the first cell after its last call returns, so a service that keeps installing definitions does not grow.

States, statics and imported modules belong to one thread at a time, and an interface does not say whether its module keeps state. So calls of exports that reach any of them take turns, and wait for a cell that changes them. The alternative, leaving that to the host, would be a promise that nothing checks.

C cannot check that the pointer's C type matches the exported type. That is the host's promise.

### 5. A session can be forked

A fork starts with its parent's definitions and may use its parent's proofs. A proof is stored under a hash of its whole query, so using another session's proof cannot make a false goal pass. The states keep their values, and compiled modules and statics start again, since the two sessions share nothing. A database keeps one prepared session with its engine's modules and schema, and forks it for each query.

### 6. A Pia interface where misuse does not compile

A Pia module wraps the C interface. A session is `@linear`, so it must be closed. An exported reference is lent from its session, so it cannot outlive it, and its type is an arrow type with its contract, which callers may rely on. The program's proofs trust the session for that contract, and the trust report lists it, as a function reference that C returns. The session proves it when it exports the function, in an environment of its own, so the contract may use only what means the same there: core operations, the parameters and `result`. Submitting is also a `Pia.Exec` sender (step 7), which a scheduler starts and which completes with a receipt, a refusal, or stopped.

## Steps

1. Sessions share no compiler state: `syntax::Compilation`, with many sessions on many threads tested, under the thread sanitizer in CI too.
2. Cells import modules, in `pia repl` as well.
3. The C library: submit, results, the four limits and cancel. The default limits are measured here.
4. Exports: the contract check, the stub, counted calls, and freeing replaced code.
5. Forks.
6. The Pia module, submitting in the caller's thread.
7. Submitting as a sender on the task pool, which needs the pool ([#1605](https://github.com/pia-language/pia-lang/issues/1605)). This is [#1730](https://github.com/pia-language/pia-lang/issues/1730), for a later release.
8. The library in the toolchain download ([#1883](https://github.com/pia-language/pia-lang/issues/1883)), as one shared library that exports only `pia_*`. *As built:* the same file holds the `pia` tool, which is then a program of a few kilobytes over it. On its own the library would add 49 MB to a download of 127 MB; shared, it adds 34 KB. coal links it for a package that imports `Pia.Repl`.

## Consequences

- The strongest guarantee is the default (ADR 0004): every cell is proved and limited, and code that no limit can stop does not run unless the host asks. Asking for more threads or for expressions is explicit.
- Step 7 is deferred ([#1730](https://github.com/pia-language/pia-lang/issues/1730)), and steps 1 to 6 close #1607. Without it a Pia program proves cells on the thread that submits them, and can run sessions side by side on threads of its own, with every proof and limit the same. What it lacks is a sender to hand to a scheduler.
- A crash inside Z3 or LLVM takes the host down with it. The documentation says so.
- An exported call pays for one atomic add and one subtract. Calls inside a session do not.
- We carry a fourth Z3 patch, to be offered upstream.
- The library contains LLVM, MLIR and Z3: today's `pia` binary is 128 MB without symbols. The cost of a session, in time and memory, is measured and published, with the build times beside it.
