# The words of Pia

Every word that means something in Pia, in a line, with the chapter that explains it. The exact rules are in [the grammar](../grammar.md).

## Saying what things are

| Word | What it's for | Chapter |
| --- | --- | --- |
| `let` | gives a name to a value, a function, a type, and everything else | [A tank that never overflows](tank.md) |
| `in` | says where the name can be used | [A tank that never overflows](tank.md) |
| `rec` | lets a function or a type mention itself | [Who broke the promise](promises.md) |
| `type` | makes a type, of fields or of cases | [States that cannot exist](states.md) |
| `where` | what must be true of a type's fields, or of a type you take | [States that cannot exist](states.md) |
| `as` | gives something matched a name, or an import a shorter one | [Modules and packages](modules.md) |
| `mutable` | may change | [A day of readings](loops.md) |
| `fixed` | may be looked at from outside, and not changed | [State that lasts](state.md) |
| `meta` | a program that runs while yours is compiled | [Programs that write programs](metas.md) |
| `operator` | a sign of your own | [Code that reads your types](derives.md) |

## Doing things

| Word | What it's for | Chapter |
| --- | --- | --- |
| `if`, `then`, `else` | a choice | [A tank that never overflows](tank.md) |
| `match`, `with` | a choice by the cases of a type | [States that cannot exist](states.md) |
| `for`, `while`, `do`, `done`, `step` | loops | [A day of readings](loops.md) |
| `handle`, `?` | what to do about an error, and passing it on | [When things go wrong](errors.md) |
| `defer` | does something on the way out, whichever way that is | [When things go wrong](errors.md) |
| `spread` | a loop on all the processors at once | [Several things at once](together.md) |
| `wait` | waits for a task, and lets others go on | [Several things at once](together.md) |
| `yield` | gives the next value of a sequence | [the tour](../tour.md#generators) |
| `mod` | what's left after a division, like `%` | [the tour](../tour.md) |
| `true`, `false` | the two values of `bool` | |

## Promising

| Word | What it's for | Chapter |
| --- | --- | --- |
| `requires` | what the caller must make sure of | [Who broke the promise](promises.md) |
| `ensures` | what the function promises | [Who broke the promise](promises.md) |
| `result`, `old` | what is returned, and what something was before | [Who broke the promise](promises.md) |
| `invariant` | what's true each time round a loop, or of a state that lasts | [A day of readings](loops.md) |
| `decreases` | what gets smaller, so that it ends | [A day of readings](loops.md) |
| `assert` | proves something here | [What a tank is](theory.md) |
| `assume` | takes something as given | [Calling C](foreign.md) |
| `forall`, `exists` | for every one, for at least one | [A day of readings](loops.md) |
| `costs`, `spent` | how often something may happen, and how often it has | [In time](cost.md) |
| `tells` | what a secret function gives away | [Keeping a secret](secrets.md) |

## Only for the proof

None of these is there when the program runs.

| Word | What it's for | Chapter |
| --- | --- | --- |
| `spec` | a function or a field that only proofs may use | [Saying what you mean](lemmas.md) |
| `lemma` | something proved for its own sake | [Saying what you mean](lemmas.md) |
| `theory`, `sort`, `axiom` | what is true of a thing, without saying what it is | [What a tank is](theory.md) |
| `model` | an example that keeps the axioms honest | [What a tank is](theory.md) |
| `reads` | which state a spec function looks at | [State that lasts](state.md) |

## Who may use what

| Word | What it's for | Chapter |
| --- | --- | --- |
| `borrowed` | lent, and given back | [Who owns a value](owners.md) |
| `moved` | given away | [Who owns a value](owners.md) |
| `inout` | lent, to be changed | [Who owns a value](owners.md) |
| `out` | room for an answer | [Calling C](foreign.md) |
| `module`, `import`, `end` | files, and what they use from others | [Modules and packages](modules.md) |
| `interface`, `sig`, `struct` | what a module shows, and what is behind it | [Modules and packages](modules.md) |
| `extern`, `unsafe` | a C function, and calling one that promises nothing | [Calling C](foreign.md) |

## With an @

These are written behind a type or a function, and change how Pia treats it.

| | What it does | Chapter |
| --- | --- | --- |
| `@allow(name)` | silences one warning | [Reading a goal report](report.md) |
| `@by(tactic)` | lets a program write the steps of a lemma | [Proofs that write themselves](tactics.md) |
| `@changes(water t)` | says which state a function changes | [More than one tank](many.md) |
| `@derive(eq)` | writes functions from the fields of a type | [Code that reads your types](derives.md) |
| `@fuel(3)` | opens a spec function that calls itself so many times | [Saying what you mean](lemmas.md) |
| `@implements`, `@refines` | ties code to a theory | [Code that meets a theory](meets.md) |
| `@linear` | has to be used up, and can't be forgotten | [When things go wrong](errors.md) |
| `@lower("…")` | says what a function turns into, further down | [From Pia to the machine](machine.md) |
| `@opaque` | keeps the inside of a spec function out of other proofs | [When proofs get slow](fast.md) |
| `@overflow(wrap)` | lets numbers wrap around on purpose | [A number with its limits](integers.md) |
| `@suspends` | may wait in the middle | [Several things at once](together.md) |
| `@test` | is for `coal test` only | [Calling C](foreign.md#test-what-you-cant-prove) |
| `@trusted` | this file may take things on trust | [Calling C](foreign.md) |

There are more, for rarer jobs. [The list of features](../features.md) has all of them.
