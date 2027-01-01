# What is coming

These are the chapters of [the Pia book](index.md) that aren't written yet, with what each will teach. A change to Pia that opens up a new way to use it adds a line here, under the chapter it belongs to, until that chapter is written. After that it changes the chapter itself.

## Part 5: Making the language yours

**Writing theories and proofs with code.** State machines from a table, and tactics. Tests that walk over C code and compare it with a theory (`G.walk`), and the evidence they leave in the trust report.

**A language for control rules.** A table of rules that compiles only if no rule can overflow the tank. Then two larger languages to read: regular expressions, written as raw string literals, `R"(\d+)"`, and the layers and tiles of a neural network.

**How Pia compiles, and how to extend it.** MLIR, `@lower` and proved lowerings.

**Project: the whole controller.** Everything so far, in one package.

**Port and prove.** Take a short C function from one of the [case studies](../cases/index.md), port it, find the bug from its counterexample, and prove the fix.

## Appendices

Keywords and attributes, how to read a goal report, and short guides for readers coming from C++, Rust and OCaml.
