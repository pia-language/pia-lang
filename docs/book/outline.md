# What is coming

These are the chapters of [the Pia book](index.md) that aren't written yet, with what each will teach. A change to Pia that opens up a new way to use it adds a line here, under the chapter it belongs to, until that chapter is written. After that it changes the chapter itself.

## Part 1: Getting started

**Hello, Pia.** Installing the tools, `coal new` and `coal run`, trying things in the REPL, and what "proved" means. The first program is `import Pia.Io.Console.Console { print }` and `let main () = print "Hello, world!\n"`: a string literal is bytes that the verifier knows, and `print` returns its error, so a write that fails is never lost ([tour](../tour.md#string-literals)).

## Part 2: The language and its promises

**Contracts between functions.** What a caller may rely on, whose fault a failure is, and when a caller in the same module can see more than the contract says.

**Loops and invariants.** Arrays and slices, loop invariants, `decreases` and `old`. The tank gets through a day of readings.

**States that cannot exist.** Records, variants, `match` and `where`. A valve that can't be open on a full tank. `match` on bytes takes string literals, `| "open" -> ...`, for the commands that the tank is sent.

**Who owns a value.** `borrowed`, `inout`, `moved`, `@linear` and drops, and `read x do ... done` for a stretch of code that only reads. A valve that must be closed.

**When things go wrong.** `result`, `?`, handlers and `defer`. A sensor that can fail. `?` in a `main`, whose error ends the program with a line that names it.

**Modules and packages.** Interfaces, `coal`, tests and certificates.

**Project: a day in the log.** A program that reads a file of readings and reports the highest.

## Part 3: Building bigger things

**Generic code, proved once.** Type parameters and distinct types, so that litres and seconds can't be mixed. A `literal` parameter, made for each text it is given: an alarm whose words are all in the program, joined with `++` while compiling.

**Concepts and their laws.** Concepts, laws, adapters and boxes. One controller for any kind of sensor.

**Functions as values.** Lambdas and function references, and the contracts they carry.

**Memory and containers.** Allocators, `vec`, hash maps and ordered maps. Many tanks, found by name.

**State that lasts.** Module state and its invariant, an invariant that ties the tank's level to its log, an interface that lists the level so that other modules can promise things about it (`fixed`, `@changes`, on a function or on what a concept requires), a state for each tank of several, by its name (`let level (id : int) : mutable int`, `unused`), one that the pump's thread and the tap's share, each with a side of its own (`let side`, `@side`, `fresh`), and what a call may keep of what it was lent (`@stores`). `writable x`, proved when something lent has come back.

**Several things at once.** Tasks, channels and `spread`.

**Calling C, and what you trust.** `extern`, `@trusted` and the trust report.

## Part 4: Proving more

**Specifications and lemmas.** Spec functions, quantifiers and proofs by induction. No water is lost between readings.

**Keeping proofs fast.** Opaque functions, lints and the cost report.

**Theories.** Sorts, axioms and models. What a tank is, apart from any code. A step with a guard: water is drawn only from a tank that holds some, said once and proved wherever a step draws.

**Code that meets a theory.** `@refines` and `@implements`.

**Real numbers and floats.** Rounding and tolerance, for flow in litres a second.

**Promises about cost.** `costs` and stack bounds, for a control step that ends in time.

**Keeping a secret.** `secret t`, `select` and `reveal`, a `tells` clause that says what the program may show of the key and the proof that it shows no more, and the check that the compiled code's time tells nobody the controller's key.

## Part 5: Making the language yours

**Programs that write programs.** `let meta`, quotes, splices and hygiene.

**Operators and derives.** Operators of your own, and `@derive`.

**Writing theories and proofs with code.** State machines from a table, and tactics.

**A language for control rules.** A table of rules that compiles only if no rule can overflow the tank. Then two larger languages to read: regular expressions, written as raw string literals, `R"(\d+)"`, and the layers and tiles of a neural network.

**How Pia compiles, and how to extend it.** MLIR, `@lower` and proved lowerings.

**Project: the whole controller.** Everything so far, in one package.

**Port and prove.** Take a short C function from one of the [case studies](../cases/index.md), port it, find the bug from its counterexample, and prove the fix.

## Appendices

Keywords and attributes, how to read a goal report, and short guides for readers coming from C++, Rust and OCaml.
