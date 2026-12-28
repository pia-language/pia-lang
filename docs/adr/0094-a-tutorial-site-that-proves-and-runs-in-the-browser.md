# 94. A tutorial site that proves and runs every example in the browser

Date: 2026-11-30

Status: Accepted (Dean, 2026-12-02). The site has no lessons of its own: it shows the chapters of [the Pia book](../book/index.md) ([amendment 2026-12-28](#amendment-2026-12-28-the-lessons-are-the-books-chapters)).

Builds on:
- [ADR 0031](0031-verified-repl-and-live-environment.md) (the verified REPL, its session and its teaching guide);
- [ADR 0032](0032-parallel-sliced-cached-proving.md) (one goal per solver, the proof cache);
- [ADR 0049](0049-targets-are-theories.md) (targets are models of `Pia.Target`);
- [ADR 0039](0039-module-and-interface-syntax.md) and [ADR 0024](0024-published-proof-certificates.md) (interfaces and certificates, so a library is used without being proved again);
- [ADR 0065](0065-lowerings-written-in-pia.md) (`@lower`), [ADR 0091](0091-models-as-pipelines-of-layers-over-tile-theories.md) (the layer DSL) and issue #550 (the regex DSL), which the last units teach.

The curriculum and the page design are in [the tutorial site design](../tutorial-site.md).

## Context

Dean asked (2026-11-30):

> Help me design a tutorial site for Pia going from the basics all the way to defining your own DSL and extending the language with MLIR. Do it all in the browser embedding the REPL that runs and targets wasm, so that the whole site is a static web application.

Today a reader of [pia-lang.dev](https://pia-lang.dev) reads examples that CI proved, but cannot change one and see it prove or fail. To do that they install the prebuilt `pia` (a 300 MB binary on Linux) and run `pia repl`. Pia's whole pitch is the loop of writing a contract, seeing a counterexample and fixing it, and a static page cannot show that loop.

The site has to stay static: it is served by GitHub Pages from `.github/workflows/docs.yml`, with no server to run proofs on, and Pages cannot set response headers.

### What was measured (2026-11-30)

- **Z3 in wasm.** The official `z3-solver` npm package (MIT) at 5.4.1, the version piac pins, ships one `z3-built.wasm` of 39.2 MB, 8.9 MB gzipped. It is built with threads, so in a browser it needs `SharedArrayBuffer`, which needs cross-origin isolation headers. Z3 upstream has added a single-threaded wasm build that does not.
- **Same answers, about half the speed.** The 87 SMT queries `piac --dump-smt` writes for `examples/edges/edges.pia` were run through Z3 5.4.1 natively (the PyPI build) and through the npm wasm build in Node 22, each on one thread. All 87 verdicts agreed. The median goal over 20 ms took 2.2 times as long in wasm. The total was 24 s in both, because the few slowest goals happened to go faster in wasm; that is search order, not a property to rely on. Initialising the wasm module took 140 ms.
- **piac today.** The Linux `pia` in the `latest` release is 314 MB stripped (312 MB of text), 88 MB gzipped. It links all of LLVM's AArch64 and X86 backends, every MLIR dialect piac registers, SPIRV-Cross and SPIRV-Tools. A browser build needs a small part of that.
- **MLIR and LLVM in wasm.** This is done elsewhere: the MLIR Playground runs `mlir-opt`, clang and lld in the page through Emscripten, and MLIR's Python bindings run in Pyodide. Emscripten has Bazel rules on the Bazel Central Registry (`emsdk`).

### Licences

Nothing here is GPL. Z3 is MIT; LLVM, MLIR and lld are Apache 2.0 with the LLVM exception; Emscripten is MIT and its runtime is MIT or UIUC; CodeMirror 6 is MIT; the WASI shim this ADR proposes (`@bjorn3/browser_wasi_shim`) is MIT or Apache 2.0; `coi-serviceworker`, if it is ever needed, is MIT. The bundle's licence page lists each, as the release licence audit already does for the native binaries.

## Decision

### 1. A separate app at learn.pia-lang.dev, tested like the docs

The tutorial is its own static app at `learn.pia-lang.dev` (Dean, 2026-11-30), not a section of the MkDocs site. It is built for this job: a lesson beside its live cells, the goal list and the MLIR tabs, keyboard-first, with progress across lessons.

- **Source.** The app (`learn/app/`, TypeScript, CodeMirror 6 and a small static build with no framework runtime) and the lessons (`learn/lessons/*.md`) live in this repository, so a change to the compiler and the lessons it breaks land in the same PR.
- **One rule.** Every lesson's code is an `ocaml` block, and `tests/docs:doc_examples_test` proves it natively in CI, exactly like the tour. `tools/docs/check.py` counts lesson pages as public pages.
- **Hosting.** A GitHub repository serves one Pages site, and pia-lang.dev already uses this one's. So the app deploys from this repository's CI to the Pages site of a second, content-free repository, `deanberris/pia-learn`, whose custom domain is `learn.pia-lang.dev` (a DNS `CNAME` to `deanberris.github.io`). Dean creates that repository and the DNS record once; CI pushes with a deploy key.
- **Links both ways.** The docs link each tour section to its lesson, and each lesson to the reference page it teaches.

The page is readable, with its proved results already shown, before any wasm arrives.

### 2. The REPL, compiled to wasm

The browser runs the same `Session` (`src/repl/Session.cpp`) the terminal REPL does, built with Emscripten into `pia-web.wasm`. Its JavaScript API is the JSON-lines protocol of `pia repl --json`, so the page and the MCP server speak the same events (`Proof`, `Value`, `Type`, `Error`). Nothing about Pia's semantics differs between the two.

What goes in: the front end (`src/syntax`, `src/meta`, `src/sema`), IRGen, the verifier, codegen, the Pia dialects and the MLIR dialects the pipeline uses, and LLVM's WebAssembly backend. What stays out: the AArch64 and X86 backends, the GPU path (`src/gpu`, SPIRV-Cross, SPIRV-Tools), Lean, and the ORC JIT.

### 3. Proofs: Z3 in a pool of workers, no shared memory

Z3 is built from the same source and patch piac uses (`third_party/z3`), with Emscripten, single-threaded. That keeps solver costs identical to native, which the npm build would not (it lacks the `qfbv_memory_independent` patch).

The verifier already turns each goal into SMT-LIB text before Z3 parses it (`exportSMTLIB`, then `parse_string`). The browser build puts that boundary between workers: piac's goal scheduler hands each query to one of `min(4, navigator.hardwareConcurrency)` Web Workers, each holding its own Z3 instance, and reads back the verdict, the rlimit cost and the model as text. That is `--jobs` without threads, so the site needs no `SharedArrayBuffer`, no cross-origin isolation and no service-worker trick on GitHub Pages. A goal past its timeout is stopped by ending its worker and starting another.

A native build keeps calling Z3 in process. The change to native code is one interface in the verifier, `GoalSolver`, with the in-process solver and the message-passing one behind it.

### 4. Programs: a wasm64 target

Cells run as wasm, compiled by piac in the page. This adds a third target, `wasm64-wasi`, to the two of ADR 0049. It is wasm64 (the Memory64 proposal), not wasm32, so that `usize` stays 64 bits wide, as it is on both of today's targets (Dean, 2026-12-02). A 32-bit target needs `usize` to follow the target model, which the usize audit plans as background work, not as a step of this ADR. The REPL, the verifier and Z3 themselves are C++ built by Emscripten and stay wasm32; only the programs piac compiles in the page are wasm64.

Memory64 shipped in Chrome 133 and Firefox 134. Safari has it in Technology Preview, and the app checks for it: where it is missing, cells still prove in the page and show the output CI baked in.


- **A `Pia.Target` model** `wasm64`: 64-bit pointers, little-endian, 16-byte maximum alignment, 64 KiB pages, no vector width beyond SIMD128. It meets every axiom of `Pia.Target`, so target-generic proofs hold unchanged.
- **Codegen** through LLVM's WebAssembly backend, `--target=wasm64-wasi`, with SIMD128 for `simd t k`. A `spread` runs its iterations in order (a schedule the ownership proofs already allow); threads in wasm need shared memory, and wait for a later ADR. `@place(gpu)` reports `Gpu_unavailable`, as on a target without Metal today.
- **The runtime** is `Pia.Sys` over WASI preview 1. In the page, WASI is a shim: standard output goes to the cell's output pane, files are an in-memory file system holding the lesson's assets.
- **Linking and the REPL.** Each cell compiles to a wasm object and is linked in the page by `wasm-ld` (lld, built with the rest) as a side module that imports one shared memory and one function table. Calls between definitions go through that table, the same atomic slots the native REPL uses (`__pia_slot_<name>`), so `:redef` swaps a slot exactly as it does natively.
- **Tests.** CI builds the target natively and runs `tests/codegen` run tests under Node's WASI on Linux, as a differential test against x86_64.

### 5. The library arrives proved

The page does not prove `lib/Pia` again. The build ships each module's interface (`.piai`), its certificate and its wasm object. A lesson that imports `Pia.Core.Algo.Sort` reads the interface and links the object, which is the module system working as designed. The trust report a learner prints in the page says the same thing it says natively.

### 6. Fast first proofs: results and a warm cache in the page

At build time, CI runs each lesson block natively, and the page carries the result (the goal report and output) in the HTML, so an unedited example shows its proof instantly. The build also ships a proof cache (ADR 0032) for every lesson's goals, keyed as natively (Z3 version, rlimit, query), so running an unedited cell in the page proves from the cache in milliseconds. Edited code proves live. A learner's own proofs go into a cache in IndexedDB.

### 7. Loading and offline

The page loads in this order, and each step works without the next:

1. **HTML, CSS and the editor** (CodeMirror 6). The lesson reads and the baked results show.
2. **`pia-web.wasm`**, in the background once the page is idle. Lints and type errors appear as you type (the LSP's `Analysis`, which builds with no LLVM, can run first if the compiler is late).
3. **`z3.wasm`** into the worker pool, on the first edit.

Budget, to be confirmed by phase 0: the first two steps at most 25 MB compressed, Z3 9 MB compressed. Files are content-hashed and served with long cache lifetimes. A service worker keeps the whole bundle, so after one visit the site works offline: reading, editing, proving and running. Only things that never run in a browser need the network or a native install: Lean proofs (the page shows Lean receipts, it doesn't check them), the GPU, sockets, and anything that uses the host.

### 8. Exercises are graded by the prover

An exercise gives an interface: a signature and its contract. The learner writes the body. The page checks it by proving the body against that contract, plus any hidden lemmas the lesson states. Nothing runs on a server, and there is no test suite that a wrong answer could pass by luck. Progress is kept in `localStorage`, and a cell can be shared as a link whose fragment holds the code.

### 9. Tested twice

- Natively, every lesson block is proved by the doc test, as every other page is.
- In a browser, a Playwright job in CI opens each lesson in headless Chromium, runs every cell in `pia-web.wasm`, and compares the events with the native run. A difference fails the PR. The same job records the bundle's sizes and the time to the first proof, and reports them like the build-time numbers of ADR 0032.

## Steps

0. **Measure** (one PR, no product code): build the front end, then MLIR with the WebAssembly backend, then Z3 with the patch, with Emscripten through Bazel (`--config=cloud`). Record each wasm's size, gzipped and brotli, and the time to prove the tour's goals in Chromium against native. The result sets the budgets in section 7, or reopens this ADR.
1. **Browser verifier**: `pia-web` with `--no-run`, the `GoalSolver` boundary and the worker pool, the app shell for `learn/lessons/`, the deploy to `deanberris/pia-learn` (which Dean creates once, with Pages from Actions, the custom domain `learn.pia-lang.dev` and its DNS `CNAME`), baked results and the shipped proof cache, the service worker.
2. **The wasm64 target**: the `Pia.Target` model, codegen, `Pia.Sys` over WASI, run tests under Node in CI.
3. **Running in the page**: wasm-ld in the bundle, cells as side modules, the slot table, `:redef`.
4. **Units 0 to 7** of the curriculum, with the Playwright differential job.
5. **Units 8 to 13**: theories, metaprograms, the two DSLs and MLIR, with panes that show a cell's `--emit=mlir` at each stage.
6. **Polish**: exercises graded by proof, progress, share links, the LSP's hovers and lints in the editor.

Steps 1 and 2 are independent; 3 needs both.

## Decisions

1. **Programs run as wasm from a real wasm target in piac** (Dean, 2026-11-30). The alternatives were an interpreter of LLVM IR in the page, or proofs only with outputs baked in at build time. The target is wasm64, not wasm32 (Dean, 2026-12-02), so that `usize` stays 64 bits; a target-width `usize` is background quality-of-implementation work.
2. **It ships with 0.2.0, the REPL release** (Dean, 2026-11-30). Phase 0 starts after the 0.1.0 tag, and the site is a 0.2.0 gate ([ADR 0081](0081-release-0-2-0-gates.md)).

3. **A separate app at `learn.pia-lang.dev`** (Dean, 2026-11-30), deployed through a second repository's Pages site. The alternative was a `/learn/` section of the MkDocs site.

## Later: the Pia solver in the page

When the solver written in Pia arrives (0.5.0, [ADR 0084](0084-release-0-5-0-gates.md)), the page proves the goals it covers with it, compiled to `wasm64`, and keeps Z3 for the rest; the browser test runs both and fails on a disagreement. [ADR 0095](0095-ui-components-laid-out-by-the-pia-solver-in-wasm.md) uses the same solver in the browser to lay out UI components from their contracts.

## Consequences

- WebAssembly moves from the post-1.0 list in [the roadmap](../roadmap.md) to a supported target, with its own model, CI job and tests. Every ADR that adds codegen has a third target to think about.
- The verifier grows one interface (`GoalSolver`), and the REPL one more front end. Neither changes what is proved.
- Binary size becomes something CI watches for the browser bundle. A dialect or library added to piac is weighed against the 25 MB budget, or kept out of `pia-web`.
- The tutorial is tested like the rest of the docs, so it cannot drift from the compiler. When syntax changes, lessons fail and are fixed in the same PR, as the tour is today.
- Lean, the GPU and real I/O stay native-only. Lessons that teach them show baked results and say so.

## Amendment 2026-12-28: the lessons are the book's chapters

Dean asked for [a book](../book/index.md) that teaches Pia from hello world to embedded languages, and chose, on a decision card, one text for the book and this site. Two texts on nearly the same path would say the same thing twice, and every language change would have to update both.

- **Source.** The chapters are in `docs/book/`, and `learn/lessons/` is not made. `learn/app/` reads the chapters, and `//tests/docs:book_test` proves them.
- **Two ways to read them.** pia-lang.dev/book shows a chapter as a page. learn.pia-lang.dev shows the same chapter with its examples live. The book is published chapter by chapter and does not wait for the browser work.
- **What the app adds** is the editor, the goal list, the tabs that show what the compiler made, and exercises graded by proof (section 8). An exercise's contract is in the chapter's own source, so that a reader of the page sees it too.
- **Steps 4 and 5** no longer write lessons. They make the chapters run in the page, with the Playwright job that compares each one with its native run: step 4 for Parts 1 to 3 of the book, step 5 for Parts 4 and 5.

The rest of this ADR stands.
