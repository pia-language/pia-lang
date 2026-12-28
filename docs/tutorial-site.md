# The tutorial site (design)

This page designs **Learn Pia**, a tutorial app at `learn.pia-lang.dev` where every example proves and runs in your browser. Nothing here is built yet. The decisions, and what was measured to make them, are in [ADR 0094](adr/0094-a-tutorial-site-that-proves-and-runs-in-the-browser.md).

The site takes a reader from their first `let` to writing their own domain language and extending the compiler with MLIR. It is a static site: the REPL, the verifier and Z3 are compiled to WebAssembly and run in the page, and programs are compiled to WebAssembly by piac and run there too.

## What a lesson looks like

A lesson is a chapter of [the Pia book](book/index.md), a Markdown page in `docs/book/`. The book shows it as a page, and the app shows the same text with its examples live. Its prose explains one idea, and its code blocks are cells. Each cell has three parts on screen:

- **The editor**, holding the cell's code. Before you edit it, the cell shows the result CI got for it natively: the goal report and any output.
- **The goal list**, one line per obligation, as `piac --verify` prints it: proved (and by what: intervals, Presburger or Z3), failed with a counterexample, or skipped. Clicking a goal highlights the code it is about.
- **The output**, what running the cell printed.

The cells of a page share one REPL session, so a function defined in one cell can be called in the next, and `:redef` works as it does in a terminal. A **Reset** button starts the page's session again.

Three kinds of cell:

| Kind | What the reader does | How it is checked |
| --- | --- | --- |
| example | reads, runs, edits | proved natively in CI, and again in the page |
| broken | fixes a proof that fails on purpose | marked `<!-- expect: fail -->` for the doc test, as today |
| exercise | writes a body for a given contract | graded by proving the body against the contract and any hidden lemmas |

Some lessons also show what the compiler made from a cell: the expanded source (`--dump-expanded`), the MLIR at each stage (`--emit=mlir`, `--emit=core`, `--emit=llvm`) or the SMT query of one goal (`--dump-smt`). These are tabs beside the output, and the MLIR units use them most.

## How a page loads

1. The HTML, the styles and the editor arrive, and the baked results show. The lesson can be read in full.
2. When the page is idle, `pia-web.wasm` (the REPL) loads in the background. From then on, type and lint errors show as you type.
3. On your first edit, Z3 loads into a pool of workers, one Z3 each. Proofs run there, one goal per worker, so a long goal does not hold up the rest and can be stopped.

An unedited cell proves from the proof cache shipped with the site. Your own proofs go into a cache in your browser, so a proof you already did is not done again.

After one visit the whole site works offline.

## The lessons

The site has no text of its own. Its lessons are the book's chapters, in the book's order, and [the outline](book/outline.md) lists the ones that aren't written yet. A chapter can be read at pia-lang.dev/book as soon as it lands, and becomes live here when the browser can run it.

Some chapters gain more than others from running in the page:

- **Contracts and loops.** The reader edits a function until its counterexample goes away, which is the loop that a printed page can only describe.
- **Exercises.** Those at the end of a chapter are graded by proof, against the contract that the chapter gives.
- **Metaprograms and the control rules.** The expanded source tab shows what each metaprogram wrote.
- **How Pia compiles.** The MLIR tabs show a cell at each stage, from the `pia` dialect to LLVM.

## What stays native

Some parts of Pia need things a browser does not have. Lessons that touch them show the results CI baked in, and say that the cell is not live:

- Lean proofs (`= by lean`): the page shows the receipt, it does not run Lean.
- The GPU (`@place(gpu)`) reports `Gpu_unavailable`, as on any target without Metal.
- `spread` runs its iterations one after another, which its proofs already allow.
- Sockets and the host file system: the page has an in-memory file system with the lesson's assets.

## How it is tested

Every chapter is proved natively by `//tests/docs:book_test`. A browser job then opens each lesson in headless Chromium, runs every cell in `pia-web.wasm` and checks that the events match the native run. The same job tracks the bundle's size and the time to a lesson's first proof.
