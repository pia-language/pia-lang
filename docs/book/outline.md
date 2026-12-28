# What is coming

These are the chapters of [the Pia book](index.md) that aren't written yet, with what each will teach. A change to Pia that opens up a new way to use it adds a line here, under the chapter it belongs to, until that chapter is written. After that it changes the chapter itself.

## Part 1: Getting started

**Hello, Pia.** Installing the tools, `coal new` and `coal run`, trying things in the REPL, and what "proved" means.

## Part 2: The language and its promises

**Values, integers and ranges.** `let`, bounded integers, ranges in types, and overflow that you ask for by name. The tank's level becomes a number from 0 to 1000 by its type.

**Contracts between functions.** Calls are proved from contracts and never from bodies, which also tells you whose fault a failure is.

**Loops and invariants.** Arrays and slices, loop invariants, `decreases` and `old`. The tank gets through a day of readings.

**States that cannot exist.** Records, variants, `match` and `where`. A valve that can't be open on a full tank.

**Who owns a value.** `borrowed`, `inout`, `moved`, `@linear` and drops. A valve that must be closed.

**When things go wrong.** `result`, `?`, handlers and `defer`. A sensor that can fail.

**Modules and packages.** Interfaces, `coal`, tests and certificates.

**Project: a day in the log.** A program that reads a file of readings and reports the highest.

## Part 3: Building bigger things

**Generic code, proved once.** Type parameters and distinct types, so that litres and seconds can't be mixed.

**Concepts and their laws.** Concepts, laws, adapters and boxes. One controller for any kind of sensor.

**Functions as values.** Lambdas and function references, and the contracts they carry.

**Memory and containers.** Allocators, `vec`, hash maps and ordered maps. Many tanks, found by name.

**State that lasts.** Module state and its invariant.

**Several things at once.** Tasks, channels and `spread`.

**Calling C, and what you trust.** `extern`, `@trusted` and the trust report.

## Part 4: Proving more

**Specifications and lemmas.** Spec functions, quantifiers and proofs by induction. No water is lost between readings.

**Keeping proofs fast.** Opaque functions, lints and the cost report.

**Theories.** Sorts, axioms and models. What a tank is, apart from any code.

**Code that meets a theory.** `@refines` and `@implements`.

**Real numbers and floats.** Rounding and tolerance, for flow in litres a second.

**Promises about cost.** `costs` and stack bounds, for a control step that ends in time.

## Part 5: Making the language yours

**Programs that write programs.** `let meta`, quotes, splices and hygiene.

**Operators and derives.** Operators of your own, and `@derive`.

**Writing theories and proofs with code.** State machines from a table, and tactics.

**A language for control rules.** A table of rules that compiles only if no rule can overflow the tank. Then two larger languages to read: regular expressions, and the layers and tiles of a neural network.

**How Pia compiles, and how to extend it.** MLIR, `@lower` and proved lowerings.

**Project: the whole controller.** Everything so far, in one package.

**Port and prove.** Take a short C function from one of the [case studies](../cases/index.md), port it, find the bug from its counterexample, and prove the fix.

## Appendices

Keywords and attributes, how to read a goal report, and short guides for readers coming from C++, Rust and OCaml.
