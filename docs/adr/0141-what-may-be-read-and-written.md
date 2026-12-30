# 141. One analysis follows what may be read and written through control flow; code asserts it with `writable`, `readable` and a `read` block

Date: 2026-12-27

Status: Accepted (Dean, 2026-12-28). Dean asked for the analysis, the assertions and the ladder (2026-12-27), and decided on the [design doc](https://claude.ai/artifact/XnqcvP3GCp7eeSpyGB7wkd) that the two facts and the block come first, that the implementation leaves room for other analyses, that Pia's own solver checks this one, and that derived marks are a category of their own, checked, audited and linted. Step 1 is built for module states, on the walk in `src/irgen/Access.h` (#2111, #2114). For locals, `src/irgen/Views.cpp` follows values instead of paths, since a local has a new value wherever it changes, and tells the verifier what each write may have changed (#2124, #2128); the refusals of `Loans.cpp` stay as they were. Of step 2, piac works out what a call keeps from the body of a function in the same module (`src/irgen/Stores.cpp`); for other modules, `src/syntax/Stores.cpp` works it out from the source and writes it in the interface, and IRGen holds the body to it. The marks are apart from the interface hash, one by one: an object lists each that it was accepted by, with a witness symbol (certificate format 12), the trust report lists them, and the lint `derived_mark` warns. `@changes`, `@reads` and `@reenters` are still in the interface hash, which is stricter. Step 3 is built: IRGen names who may hold memory (`src/irgen/Kept.cpp`), and the verifier decides whether they do (`src/verify/Holders.cpp`). Step 4 is built (`src/irgen/Reading.cpp`). Step 6 is built: IRGen says which assertions nothing depends on (`needless_assert`), and piac makes and proves a function again without its unsafe loans (`needless_loan`, `tools/piac/Needless.cpp`). Memory that a function was given or read is left out, since whoever lent it may let another write it. Step 5 is built for what a call may keep (`tools/pia-check/Access.pia` and `Held.pia`), as the amendment to section 6 says. Builds on [ADR 0005](0005-parameter-modifiers.md) (modifiers), [ADR 0042](0042-lifetimes-liveness-and-escape-analysis.md) (lifetimes) and [ADR 0103](0103-loans-end-at-writes-unless-kept.md) (loans).

## Context

The compiler answers "who may write this memory?" in several places: loans (`src/irgen/Loans.cpp`), slices that a state hands out (`Handouts.cpp`), and slices that a call may keep (`Kept.cpp`). Each has its own rule, and none carries its answer across a call. That has cost both ways:

- **False proofs.** A state that held memory to read, while another held it to write, let piac prove a postcondition that running the program breaks ([#2085](https://github.com/pia-language/pia-lang/issues/2085)). Four more programs of that kind were found after the first seven were refused.
- **Safe programs refused.** The rule that closed the hole goes by signatures alone, so it refuses this one, where `peek` keeps nothing but its signature says that it could:

```ocaml
let peek (x : borrowed(program) mutable [u8]) : usize = len x

let g () : unit =
  let a : mutable = calloc 4 1 in
  let n = peek a in
  if len a > 0 && n > 0 then a.[0] <- 1 else ()
```

And there is nothing to write when the programmer knows more than the rule does, except `unsafe loan`, which proves nothing.

## Decision

### 1. Two facts for each piece of memory

One pass over each function's MLIR keeps, at every point:

- **What may be done**, for each name that reaches the memory: *write* (nobody else holds it), *read* (others may read it too), or *gone* (someone else may write it).
- **What was done** since the start of the function, or of an asserted block: nothing, read, written, or both.

The facts belong to the memory, not to a name. A slice, a copy of it, a record's field and a call's result all carry the memory they came from, so when one holder changes state, every name for that memory does.

| Where paths meet | What may be done after | What was done |
| --- | --- | --- |
| `if` and `match` | the least that any arm leaves | what any arm did |
| loops | the same, repeated until a round changes nothing | what any round did |
| an assignment | the name takes the state of its new memory | starts again |
| a call | what the callee's summary says of each argument | the callee's reads and writes are added |

Both facts have finitely many values that only move one way, so the repetition ends.

### 2. Code asserts what is valid from a point on

```text
assert writable x;                     \ checked here, known from here on

read x do                              \ inside, x is read, and not written or given away
  total <- sum x
done;

let scan (x : borrowed(program) mutable [u8]) : u32
  ensures writable x                   \ the caller gets x back
```

`writable x` says that nobody else holds the memory of `x`, and `readable x` that nobody can write it while `x` is in use. Both may stand in an `assert`, a contract or a loop's invariant. Where the pass knows the answer it settles the goal. Where the answer hangs on values, such as a flag that says whether a slice came back, it is an ordinary goal over those values.

A `read` block can only take rights away. When it ends, the rights from before it return, unless the body gave them up.

None of these words becomes reserved. `read` is special only where a statement starts and a `do` follows its operand, which no program has today, so a function named `read` keeps working, also in `while read x do`. `writable` and `readable` are special only in specifications, and a name that the program defines comes first.

### 3. A ladder from refused to valid

1. **Followed.** The pass shows that each use is allowed. Nothing is written.
2. **Asserted and proved.** The pass cannot tell, the code says `writable x` or `readable x`, and piac proves it.
3. **Taken by name.** `unsafe loan`, which the trust report lists.
4. **Refused**, with an error that names the holder that stands in the way.

Each step down is weaker and leaves a clearer trace. Moving back up needs no change to the language: a lint points at an assertion that the pass no longer needs, and at an `unsafe loan` where a proof would now do.

### 4. A call's summary is a derived mark: `@stores`

For each function, the pass works out which arguments a call may keep. It writes `@derived(stores("x"))` after the function's type in the interface, and `@derived(stores())` where the call keeps nothing. An author's promise is written `@stores("x")`, so the two are told apart. Only a parameter that borrows from `program` can be kept, so only a function with one has a mark, and where such a function has none, a call may keep what it is given: a missing mark never lets a caller through. A foreign function has no body to follow, so it states its own.

`@stores` is a **derived mark**: a fact that piac works out from a body and writes in the interface, apart from what the author promised (Dean, 2026-12-27). `@changes`, `@reads` and `@reenters`, which piac already writes, join the category.

| | A promise | A derived mark |
| --- | --- | --- |
| Who writes it | the author, in the contract | piac, from the body |
| Checked | against the body | against the body, and by Pia's own solver (section 6) |
| Audited | through the interface and its hash | by a list of each mark and the callers that depend on it |
| When it changes | a breaking change | each caller that depends on it is proved again, or refused |

- **Its own hash.** Derived marks are not in the interface hash of [abi.md](../abi.md). They have a hash of their own, as layouts do, and an object records the marks that its proofs used. A link or a load that finds one of them changed is refused until the caller is proved again, so a mark can change without a false proof and without breaking those who never relied on it.
- **An audit.** The trust report lists each exported function's derived marks, and each use of another module's mark by a proof of this one.
- **A lint, `derived_mark`.** It warns where code depends on a mark that is not a promise: a caller that is accepted only because an imported function keeps nothing, or a module whose own exported contract holds only because of one. It names the mark and how to make it a promise. Inside one module it stays quiet, since both sides change together.
- **Making it a promise.** An author who writes the mark by hand accepts it, as [ADR 0123](0123-safety-summaries.md) has it for derived facts: `@stores()` promises that the call keeps nothing. It is then in the interface hash, and losing it is a breaking change.

This amends ADR 0123, under which a derived fact stays inside its module until its author accepts it. A derived mark crosses the boundary, because a caller's safety rests on it, but it crosses as what it is, and nobody depends on it unseen.

### 5. Room for other analyses

Secret data and unchecked input flow through the same names, branches, loops and calls. So the pass has two parts:

- **The walk** follows memory through values, joins paths, repeats loops and applies call summaries. It does not know what a state means.
- **An analysis** gives the states, how two of them join, what each operation does to them, and what a call's summary holds.

Reading and writing is the first analysis and the only one this ADR builds. A second one adds its states and its rules, not another walk.

### 6. Pia's own solver checks the answer

`piac` finds the states, and Pia's own solver ([#1632](https://github.com/pia-language/pia-lang/issues/1632)) checks them, so a mistake in the pass is a refused file and not a false proof. That solver is being designed as a small core with a catalogue of kernels ([design doc](https://claude.ai/artifact/EnqLYkgtNtzNoySEEKjJia)), where a kernel is a kind of question, its answer, and one proved law that a yes is true. This analysis is one kernel in that catalogue. Its question is "may this piece of memory be written at this operation?", and its law is that where it says yes, nobody else may read or write that memory.

The core file gains the state of each piece of memory before and after each operation, and each call's `@stores` marks. The kernel needs no search: it has one rule for each operation's step. That a loop's state holds on entry and that a round keeps it is the core's own induction. A `writable x` that the states do not settle is a question for the other kernels, like any other goal.

**Amendment (step 5, 2026-12-28).** The core file does not list the states. It says of each call which operands it may keep, and which of those to write (format 16), and `pia-check` finds the states itself: a search that is not trusted guesses which values may hold the memory and who else may hold it at each operation, and the proved rules check the guess. So piac cannot leave out a state, and the file stays small.

What the rules do not show is a line in the report and not a refused file, as is so for the facts and the goals that no rule of `pia-check` answers for yet; `--require-kept` refuses it. They show 25 of the 71 operands that calls may keep in 115 modules of the library and the tests. They see no difference between the buffers that a loop makes, count memory from a module state as shared, and do not read `writable` or `unsafe loan`. `Loans.cpp` and `Views.cpp`, which look at locals, are not checked again.

## Steps

| Step | What | Size |
| --- | --- | --- |
| 1 | The walk and the read and write analysis, with today's separate checks moved onto it one at a time; each check's tests stay as they are | L |
| 2 | Derived marks: `@stores` worked out and put in interfaces, the marks' own hash, the audit list and the `derived_mark` lint; programs refused by mistake become valid | L |
| 3 | `writable` and `readable` in assertions, contracts and invariants | M |
| 4 | The `read` block | S |
| 5 | The states in the core file, and the kernel with its proved law; it waits for the solver's core | L |
| 6 | The two lints of section 3 | S |

Sizes compare the steps with each other; they are not durations.

## Before you propose an ADR

- **Strongest guarantee by default.** A use that the pass cannot show safe is refused. Each way to accept it is written in the code: an assertion that is proved, or `unsafe loan`, which the trust report lists.
- **No version numbers.** Steps 2 to 4 add syntax or marks, so they go to a minor release.
- **Deferred steps.** Until step 2, safe programs such as `g` above stay refused. Until step 5, the pass is trusted, as the checks it replaces are today. Other analyses have no date, and nothing claims them. None leaves an abstraction weaker than its name.
- **No workarounds in public APIs.** No parameter or type is added. `@stores` states a fact about the function.
- **Benchmarks.** None promised. The pass runs on every function, so its compile time is measured by the gates of [ADR 0099](0099-continuous-performance-and-quality-gates.md).

## Consequences

- One place answers who may write what, so a hole is closed once.
- An interface shows which arguments a function keeps. A function that starts to keep one breaks only the callers that relied on its not doing so, unless it had promised.
- `@changes`, `@reads` and `@reenters`, which piac wrote before, stay in the interface hash for now: a change in one refuses every importer, also those that did not rely on it. They leave it once an object can say which of them its proofs used, and then the hashes of the interfaces that have one change once.
- Errors can name the other holder, since the pass follows it.
- Step 1 must refuse every program that today's checks refuse, or show why it is safe. The programs in `tests/verify/kept_unproved.pia` and `tests/irgen/kept_errors.pia` are its first tests.
