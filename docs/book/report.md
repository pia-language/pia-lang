# Reading a goal report

This page is for looking things up. When `piac --verify` says something that you don't understand, start here.

## One line of it

A *goal* is one thing that Pia has to prove, and each gets a line:

```text
messy.pia:14:25: failed: the index is within bounds
  counterexample: len loads = 17978932662416441344, index = 17978932662416441344, length = 17978932662416441344
```

First comes the place: the file, the line, and the column. Then comes the verdict, and after it what was to be proved. The verdict is one of three:

- `proved`. It holds for all values, always. At the end of the line it says how, in square brackets. `[intervals]` means that the types were enough, `[presburger]` is adding and comparing, and `[smt]` is the solver, Z3, which does the rest. You only need this when [proofs get slow](fast.md).
- `failed`. Pia couldn't prove it. If there's a counterexample, these are values for which it goes wrong.
- `skipped`. Pia didn't try, and the brackets say why. It counts as not proved.

Code is only made when everything is `proved`.

Here's a file with something wrong in almost every line:

<!-- example: messy.pia -->
<!-- expect: fail -->
```ocaml
let litres = int{0..1000}

let pour (level : litres) (inflow : litres) : litres
  requires level + inflow <= 1000
  ensures result = level + inflow
= level + inflow

let fill (loads : [litres]) : litres
  ensures result >= 0
= let level : mutable litres = 0 in
  for i in 0..len loads
    invariant level <= 900
  do
    level <- pour level loads.[i + 1]
  done;
  level

let halve (level : litres) : litres
= let n : mutable litres = level in
  while n > 10 do n <- n / 2 done;
  n
```

```console
$ piac --verify messy.pia
messy.pia:6:9: proved: '+' does not overflow int{0..1000} [presburger]
messy.pia:5:3: proved: the postcondition holds [presburger]
messy.pia:12:5: proved: the loop invariant holds on entry [presburger]
messy.pia:14:34: proved: '+' does not overflow usize [presburger]
messy.pia:14:25: failed: the index is within bounds
  counterexample: len loads = 17978932662416441344, index = 17978932662416441344, length = 17978932662416441344
messy.pia:14:14: failed: the precondition of 'pour' holds
  counterexample: len loads = 4294967297
messy.pia:12:5: failed: the loop invariant holds after each iteration
  counterexample: len loads = 3
messy.pia:9:3: proved: the postcondition holds [presburger]
messy.pia:20:26: proved: the divisor is not zero [intervals]
messy.pia:20:26: proved: '/' does not overflow int{0..1000} [intervals]
messy.pia:20:3: skipped: the loop terminates [it has no 'decreases' measure]
7 proved, 3 failed, 1 skipped
```

Read it from the top, and mend the first thing that failed before you look at the next. Often the others go away with it.

## What failed, and what to do

| The report says | It means | What to try |
| --- | --- | --- |
| the index is within bounds | `xs.[i]` might be outside | Look at `len` in the counterexample. Is it 0? Then the case of an empty array is missing. Otherwise, look at [the range of the loop](loops.md). |
| '+' does not overflow, '-' does not overflow | the result may not fit the type | [Say more about the inputs](promises.md), or compare before you calculate. For `a - b`, check `b <= a` first. |
| the value fits in `int{0..1000}` | you put a number into a smaller type | Check it with an `if`, or find out why you believe that it's small enough, and say so. |
| the divisor is not zero | there's a division by something that may be 0 | Ask for more in `requires`, or give the divisor a type without 0. |
| the precondition of 'pour' holds | this call doesn't keep what `pour` asks for | Look at the `requires` of `pour`. Either check it before the call, or pass it on to your own callers. |
| the postcondition holds | the body doesn't do what `ensures` says | One of the two is wrong. After a loop it's usually the invariant that [says too little](loops.md). |
| the loop invariant holds on entry | it's false before the first round | Put in the values from before the loop, and read it aloud. |
| the loop invariant holds after each iteration | it may be true, but it doesn't keep itself going | Add what you know about the other variables. An invariant may only count on invariants. |
| the loop terminates, skipped | a `while` has no `decreases` | [Name something](loops.md) that gets smaller each time. |
| the measure of 'f' decreases | a call to itself isn't about something smaller | The call has to come after a check like `n > 0`. |

## Is the counterexample real?

Take the values and walk through the code with them. There are three ways that it can end.

**It goes wrong.** You have found a mistake, and the values are your test case.

**It can't happen, because nobody calls it like that.** You know something that isn't written down. Write it down, as a type or as a `requires`.

**It goes well.** Then Pia doesn't know something that you can see. Nearly always the values come from a place that Pia doesn't look into: the middle of a loop, of which it knows only the invariants, or a call, of which it knows only [the contract](promises.md). That's where the missing words belong.

In the report above, the loop's invariant is an example. With three loads, no single round is strange. But nothing says that `level` stays under 900, since nothing that we do makes it so.

## It gave up

Sometimes there's no counterexample but a remark:

```text
failed: the postcondition holds [the solver gave up: timeout]
```

Now you know less. It may be true or false, and Pia ran out of time before it knew. What helps, in this order:

1. If you can, make a small version that you know is false, with fixed numbers. If that fails with a counterexample, your big one is probably false as well.
2. Put an `assert` half way. Either it fails, and you're closer to the mistake, or it proves, and the rest gets easier.
3. If there's a `hint` about `@fuel` under the line, a function that calls itself was opened only once. That wants [a lemma](lemmas.md).
4. Read [When proofs get slow](fast.md).

## Errors and warnings

An `error` comes before any proof: Pia couldn't make sense of the program. A `warning` is advice, with a name in brackets at the end, such as `[range_requires]`. The program proves all the same. If you have a reason, put `@allow` and that name on the function, and the warning goes away.

## Asking for more

| | |
| --- | --- |
| `--verify-only=pour` | proves one function, or one line with `--verify-only=messy.pia:14` |
| `--verify-stats` | says how much work it was |
| `--trust-report` | says [what you're trusting](foreign.md#ask-what-you-are-trusting) |
| `--check-vacuity` | looks for promises that can never be kept, and so prove anything |
| `--allow-unproved=halve` | accepts what was skipped in one function |

The [verifier's page](../verifier.md) has all the details.
