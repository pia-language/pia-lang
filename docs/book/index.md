# The Pia book

This book teaches Pia from the first program to the point where you can design a small language of your own and have the compiler prove what is written in it. You need to have programmed before, in any language. You don't need to know anything about proofs.

Nearly every chapter works on the same program, a controller for a water tank that must never overflow. That is a small promise and it is easy to state, but keeping it gets harder as the program grows. First it is one function's promise. Later there are readings to loop over, sensors that fail, several tanks at once, and in the end a table of rules written by someone who has never seen a proof. Each part of the language comes in when the tank needs it.

Every program here has been through `piac`, and every report you see is what `piac` printed. When a change to Pia would make a page wrong, that change can't be merged until the page is fixed.

## Chapters

The book grows with Pia. [What is coming](outline.md) lists what will be added next.

**Part 1: Getting started**

- [Hello, Pia](hello.md): installing the tools, a first program, and what "proved" means
- [A tank that never overflows](tank.md): your first contract, and how to read a counterexample

**Part 2: The language and its promises**

- [A number with its limits](integers.md): integers, ranges in types, and overflow that you ask for by name
- [Who broke the promise](promises.md): contracts between functions, and which one to fix when a proof fails
- [A day of readings](loops.md): slices, loops, and what stays true while a loop runs
- [States that cannot exist](states.md): records, variants, `match`, and rules between a record's fields
- [Who owns a value](owners.md): lending, giving away, and a valve that must be closed
- [When things go wrong](errors.md): results, passing an error on, and cleaning up on every way out
- [Modules and packages](modules.md): interfaces, building with `coal`, tests, and using other people's code
- [Project: a day in the log](daylog.md): a whole program that reads a file, and what its proofs do and don't say

**Part 3: Building bigger things**

- [Once for every type](generics.md): types that can't be mixed up, and generic code that is proved once
- [What a type has to promise](concepts.md): concepts, the laws that come with them, and a controller for any kind of sensor
- [Functions as values](functions.md): lambdas, what they capture, and a filling policy that can't flood the street
- [Memory that grows](memory.md): a log that gets longer, tanks found by number, and giving memory back
- [Sensors of different kinds](mixed.md): a list whose kinds are known only when the program runs, and when a variant will do
- [State that lasts](state.md): a level that the module keeps, an invariant for it, and what other modules may say about it
- [Several things at once](together.md): loops on every processor, tasks that wait, channels, and a tank behind a lock
- [Calling C, and what you trust](foreign.md): a driver written in C, how little to believe of it, and how to ask what a proof rests on
- [What a call may keep](keeps.md): lending to something that isn't finished when it returns

**Part 4: Proving more**

- [Saying what you mean](lemmas.md): specifications with names, lemmas, proof by induction, and a day on which no water is lost
- [When proofs get slow](fast.md): finding the goal that takes the time, and asking a smaller question
- [What a tank is](theory.md): theories, the axioms you may use, and the model that keeps them honest
- [Code that meets a theory](meets.md): tying a type and its functions to what the theory says
- [More than one tank](many.md): a state for each name, and promises that hold while others are at work
- [Nearly equal](floats.md): floats, how far off they are, and sums that stay close
- [In time](cost.md): a promise about how often the slow thing happens, and how much stack it takes
- [Keeping a secret](secrets.md): what a program gives away, by its answers and by its timing

**Part 5: Making the language yours**

- [Programs that write programs](metas.md): quotes, tables of functions, and numbers worked out beforehand
- [Code that reads your types](derives.md): derives and operators of your own
- [Proofs that write themselves](tactics.md): a table of states, proofs by a program, and C that goes for a walk
- [A language for rules](rules.md): rules that fit on a card, and no way to overflow the tank with them
- [From Pia to the machine](machine.md): what becomes of a program, what the contracts cost, and your own way down
- [Project: the whole controller](controller.md): everything so far in one package, and one statement about all of it
- [Port and prove](port.md): a C function that has run for years, what's wrong with it, and putting it back

**To look things up**

- [Reading a goal report](report.md): what each line means, and what to do about it
- [The words of Pia](words.md): every word and the chapter that explains it
- [Coming from another language](coming.md): what will surprise you if you know C++, Rust or OCaml

If you already know Pia and want to look something up, [the tour](../tour.md) is quicker. [Getting started](../getting-started.md) explains how to build the tools from source.
