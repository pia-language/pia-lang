# When proofs get slow

Everything in this book so far has proved in less time than it takes to read the report. That won't last. One day you'll write a promise that you're sure of, start `piac`, and it will sit there.

A slow proof is a nuisance, and it's also a message. It usually means that Pia has been handed more than it needs to settle one question. This chapter is about finding out which question, and handing it less.

## Ask where the time goes

Our tank has a heater now, for the winter. Warming a litre of water by one degree takes 4186 joules, so the work to be done is a product of three numbers, and the time is that divided by the heater's power. We want whole seconds, rounded down. Rounded down means two things: that much time doesn't overdo it, and one more second would be enough.

<!-- untested: it takes two minutes to fail, which is the point -->
```ocaml
let litres = int{0..1000}

(** Whole seconds to heat the water by `degrees`, rounded down. *)
let warm_up (level : litres) (degrees : int{0..100}) (power : int{1..3000}) : u32
  ensures result * power <= level * degrees * 4186
  ensures level * degrees * 4186 < (result + 1) * power
= level * degrees * 4186 / power
```

It's one line of code, and both promises are true. With `--goal-times`, the report says how long each goal took on your machine:

```text
$ piac --verify --goal-times warm_up.pia
...
warm_up.pia:7:26: proved: '/' does not overflow u32 [intervals] (0 ms)
warm_up.pia:5:3: proved: the postcondition holds [smt] (105 ms)
warm_up.pia:6:3: failed: the postcondition holds [the solver gave up: canceled]
5 proved, 1 failed, 0 skipped
```

That took two minutes, and all of it went into one goal. Look at how that goal failed. There is no counterexample. "The solver gave up" means something else from "this is wrong": Pia looked for a proof and for a counterexample, and ran out of patience before it found either.

The word in brackets says who did the work. `intervals` looks only at the ends of ranges, and `presburger` solves inequalities made of sums. Both are quick. `smt` is a general solver that will try anything. Most of the time it's quick as well, and when a proof is slow, this is where it's slow.

## What makes a question hard

Products do, when neither side is a number that you can see. There are methods that always get to the end for adding things up, for comparing them, and for multiplying by 4186. For multiplying two unknowns, nobody has a good one. The solver has to search, and sometimes it's lucky and sometimes it isn't. The goal on line 5 has just as many products as the one on line 6, and it took a tenth of a second.

So how many unknowns does this goal really need? The promise about rounding has nothing to do with water. It's true of any amount of work and any rate. `level` and `degrees` are in the question only because we wrote them there.

Give the part that matters a function of its own:

<!-- example: warm_up.pia -->
```ocaml
let litres = int{0..1000}

(** Shares `work` out at `rate` a second, in whole seconds. *)
let whole (work : u32) (rate : int{1..3000}) : u32
  ensures result * rate <= work
  ensures work < (result + 1) * rate
= work / rate

(** Whole seconds to heat the water by `degrees`, rounded down. *)
let warm_up (level : litres) (degrees : int{0..100}) (power : int{1..3000}) : u32
  ensures result * power <= level * degrees * 4186
  ensures level * degrees * 4186 < (result + 1) * power
= whole (level * degrees * 4186) power
```

Everything proves now, in about half a second. `whole` is a question with one product in it, `work` stands for whatever the work is, and the solver is done in no time. In `warm_up` there is nothing left to work out, since its promises are `whole`'s promises with the work filled in.

Nothing was given up to get there. The two contracts on `warm_up` are the same as before, word for word. And we've gained a function with a name, which the pump can use too.

This is the remedy to try first. Goals are proved one at a time, and each one comes with everything that's known at that point in the function. A function with its own contract is a wall: what's inside doesn't get out, and what's outside doesn't get in.

## Hide a definition

The other thing that makes a question big is a definition that says a lot. Say we want to keep the day's readings, and the promise is that if they were calm, the copy is calm too. "Calm" means that no two readings within ten steps of each other are more than a few litres apart:

<!-- example: keep_slow.pia -->
```ocaml
let litres = int{0..1000}

(** Readings at most ten steps apart differ by at most `by` litres. *)
let spec calm (readings : [litres]) (by : litres) : bool
= forall (j in 0 .. len readings) (k in 0 .. len readings).
    j < k && k - j <= 10 ==>
      readings.[k] <= readings.[j] + by && readings.[j] <= readings.[k] + by

(** Copies the readings, and counts the high ones. *)
let keep (readings : [litres]) (kept : out [litres]) (by : litres) : usize
  requires len kept = len readings && calm readings by
  ensures result <= len readings && calm kept by
= let high : mutable usize = 0 in
  for i in 0 .. len readings
    invariant high <= i
    invariant forall (k in 0 .. i). kept.[k] = readings.[k]
  do
    kept.[i] <- readings.[i];
    if readings.[i] >= 900 then high <- high + 1
  done;
  high
```

This proves, and on my machine it takes a second and a half. Nearly all of that is the last promise. The solver has every pair of readings on one side, every pair of copies on the other, and a loop in between.

But `keep` doesn't care what calm means. It makes an exact copy, and any property of the readings is a property of an exact copy. So keep the meaning out of it. `@opaque` says that the definition of a spec function stays closed until someone opens it:

<!-- example: keep.pia -->
```ocaml
let litres = int{0..1000}

(** Readings at most ten steps apart differ by at most `by` litres. *)
let spec calm (readings : [litres]) (by : litres) : bool @opaque
= forall (j in 0 .. len readings) (k in 0 .. len readings).
    j < k && k - j <= 10 ==>
      readings.[k] <= readings.[j] + by && readings.[j] <= readings.[k] + by

(** Equal readings are equally calm. *)
let lemma same_calm (a : [litres]) (b : [litres]) (by : litres) : unit
  requires len a = len b && calm a by
  requires forall (k in 0 .. len a). b.[k] = a.[k]
  ensures calm b by
  with calm
= ()

(** Copies the readings, and counts the high ones. *)
let keep (readings : [litres]) (kept : out [litres]) (by : litres) : usize
  requires len kept = len readings && calm readings by
  ensures result <= len readings && calm kept by
= let high : mutable usize = 0 in
  for i in 0 .. len readings
    invariant high <= i
    invariant forall (k in 0 .. i). kept.[k] = readings.[k]
  do
    kept.[i] <- readings.[i];
    if readings.[i] >= 900 then high <- high + 1
  done;
  same_calm readings kept by;
  high
```

The lemma is the only place that needs to know, and `with calm` opens the definition there. In `keep`, `calm` is now just a word. It was true of the readings, the lemma says that it carries over to an equal slice, and so it's true of the copy. The whole file takes about a third of a second.

What if you forget the `with`?

<!-- example: closed.pia -->
<!-- expect: fail -->
```ocaml
let litres = int{0..1000}

let spec calm (readings : [litres]) (by : litres) : bool @opaque
= forall (j in 0 .. len readings) (k in 0 .. len readings).
    j < k && k - j <= 10 ==>
      readings.[k] <= readings.[j] + by && readings.[j] <= readings.[k] + by

let lemma same_calm (a : [litres]) (b : [litres]) (by : litres) : unit
  requires len a = len b && calm a by
  requires forall (k in 0 .. len a). b.[k] = a.[k]
  ensures calm b by
= ()
```

```console
$ piac --verify closed.pia
...
  hint: 'calm' is opaque here; 'with calm' may prove it (ADR 0063)
...
```

Which of the two made it faster, the lemma or the closed definition? In a file this small it was the lemma, which asks the hard question with nothing else around it. Take `@opaque` away and the times hardly change. What `@opaque` adds is that it stays that way. A definition like this one comes along into every goal of every function that mentions `calm`, whether the goal needs it or not. When it's closed, only the lemmas that open it pay for it, however many functions you write.

## Put it in the type

You have known the cheapest remedy since the third chapter. A limit that is in a type is settled by `intervals`, and a limit that is in a `requires` has to be carried along into every goal of the function. That's why Pia's warnings keep asking you to move such limits into the type.

There's a version of this for spec functions, and you've seen it too. `delivered`, in the last chapter, promised that its result was between 0 and 1000 litres a load. Without that line, the loop that adds up the loads can keep the solver busy for minutes, because a sum that could be any size at all is much harder to compare with a number in a machine. State the size of things, wherever you know it.

## Prove only what you're working on

While you're trying things out, there's no need to prove the whole file each time. `--verify-only` takes the name of a function:

```console
$ piac --verify-only=whole warm_up.pia
warm_up.pia:7:8: proved: the divisor is not zero [intervals]
warm_up.pia:7:8: proved: '/' does not overflow u32 [intervals]
warm_up.pia:5:3: proved: the postcondition holds [smt]
warm_up.pia:6:3: proved: the postcondition holds [smt]
4 proved, 0 failed, 0 skipped
```

It also takes a file and a line, as in `--verify-only=warm_up.pia:6`, which is handy when one goal is the trouble. Prove everything again when you're done.

In a package you get much of this for nothing. `coal` keeps the proof of every goal, and solves a goal again only when the question has changed. Since callers see a function's contract and not its body, you can rewrite the body as often as you like and only its own goals are solved again. Change a contract, and its callers' goals come back too.

## Which one to use

- Start with `--goal-times`. It's nearly always one goal, or one kind of goal.
- If the goal has a product or a division of unknowns in it, move that step into a small function or a lemma, with a name for each thing it needs and nothing else.
- If the goal drags a big definition along, make the definition `@opaque` and open it with `with` in the lemma that needs it.
- If the goal is about the size of something, say the size in its type, or in the `ensures` of its spec function.
- Don't start by giving the solver more time. A proof that needs luck today may not have it tomorrow, after a change that has nothing to do with it.

## Try it

1. Give `whole` a third promise: with no work, the result is 0. Does it prove, and how quickly?
2. Write `warm_both`, which heats two tanks one after the other and returns the seconds for both together. What can it promise about the two amounts of work? Try it in one function first, then give the hard step a lemma.
3. In `keep.pia`, leave out the call of `same_calm`. What does Pia say, and why can't it find the lemma by itself? Then take `@opaque` and `with calm` off as well, and see where the time goes.
4. In `keep`, count the readings that are 900 or more with a spec function, as in the last chapter, and promise that `high` is that count. Does it slow down the goals that were there before?

You now have most of what it takes to prove a big program: names for ideas, lemmas about them, and walls between the parts. The next chapter takes the last one further. Instead of hiding one definition, we'll describe what a tank *is* without any definition at all.
