# Saying what you mean

So far our promises have been about single numbers. The level is at most 1000, the result is at least as high as every reading. But the thing we most want to know about a tank takes more words: *no water is lost*. Every litre that came in is either in the tank or on the floor.

To say that, we need to talk about "every litre that came in", and that is a sum over a whole day of deliveries. In this chapter you'll give such ideas a name, use them in contracts, and prove things about them.

## A day at the tank

Trucks bring water all day. Each load goes into the tank as far as there is room, and the rest spills:

<!-- example: day_short.pia -->
<!-- expect: fail -->
```ocaml
let litres = int{0..1000}
let day = type { level : litres; spilled : u64 }

let fill (start : litres) (loads : [litres]) : day =
  let level : mutable litres = start in
  let spilled : mutable u64 = 0 in
  for i in 0 .. len loads do
    let room : litres = 1000 - level in
    if loads.[i] <= room then level <- level + loads.[i]
    else (level <- 1000; spilled <- spilled + (loads.[i] - room))
  done;
  { level = level; spilled = spilled }
```

```console
$ piac --verify day_short.pia
...
day_short.pia:10:45: failed: '+' does not overflow usize
...
6 proved, 1 failed, 0 skipped
```

Nothing tells Pia how much can spill in a day. You could bound `spilled` by hand in an invariant, and we'll get the same thing from something better.

## Give the idea a name

What is "the water that came in"? You'd explain it like this: after no loads, it's nothing. After `n` loads, it's what came in the first `n - 1` of them, and then the last one. That is a definition, and you can write it as one:

<!-- example: delivered.pia -->
```ocaml
let litres = int{0..1000}

(** What came in the first n loads. *)
let spec delivered (loads : [litres]) (n : usize) : int
  requires n <= len loads
  ensures 0 <= result && result <= 1000 * n
  decreases n
= if n = 0 then 0 else delivered loads (n - 1) + loads.[n - 1]
```

`let spec` makes a *spec function*. Contracts and invariants can call it, and ordinary code can't. None of it ends up in your program, so it doesn't matter that adding up the list this way would be slow. It only has to be clear.

Three things about it are worth a look:

- It returns `int`, with no range. That's a whole number of any size. Code can't have one, since it has to fit somewhere, but a specification doesn't. Nothing overflows while you are only talking about it.
- It calls itself, so it needs `decreases`, like the recursive functions you've seen.
- It makes a promise of its own. No load is over 1000 litres, so `n` of them are at most `1000 * n`. Pia proves that once, and everyone who mentions `delivered` may use it. State the size of a spec function like this whenever you can. It's the first thing that the proofs around it will want to know.

Now the sentence we started with can be written down:

<!-- example: day.pia -->
```ocaml
let litres = int{0..1000}
let day = type { level : litres; spilled : u64 }

(** What came in the first n loads. *)
let spec delivered (loads : [litres]) (n : usize) : int
  requires n <= len loads
  ensures 0 <= result && result <= 1000 * n
  decreases n
= if n = 0 then 0 else delivered loads (n - 1) + loads.[n - 1]

let fill (start : litres) (loads : [litres]) : day
  requires len loads <= 100_000
  ensures result.level + result.spilled = start + delivered loads (len loads)
= let level : mutable litres = start in
  let spilled : mutable u64 = 0 in
  for i in 0 .. len loads
    invariant level + spilled = start + delivered loads i
  do
    let room : litres = 1000 - level in
    if loads.[i] <= room then level <- level + loads.[i]
    else (level <- 1000; spilled <- spilled + (loads.[i] - room))
  done;
  { level = level; spilled = spilled }
```

The `ensures` says it: what's in the tank and what's on the floor come to what we had in the morning and what was delivered. The invariant is the same sentence about the day so far, with `i` in place of the whole length, as it was in the chapter on loops.

And the overflow is gone. `spilled` can't be more than what was delivered plus what we started with, `delivered` is at most 1000 litres a load, and a hundred thousand loads is more than we will ever see in a day.

Does the promise catch anything? Here is a mistake that is easy to make. When a load doesn't fit, count all of it as spilled, and forget that some of it went in:

<!-- example: day_wrong.pia -->
<!-- expect: fail -->
```ocaml
let litres = int{0..1000}
let day = type { level : litres; spilled : u64 }

(** What came in the first n loads. *)
let spec delivered (loads : [litres]) (n : usize) : int
  requires n <= len loads
  ensures 0 <= result && result <= 1000 * n
  decreases n
= if n = 0 then 0 else delivered loads (n - 1) + loads.[n - 1]

let fill (start : litres) (loads : [litres]) : day
  requires len loads <= 100_000
  ensures result.level + result.spilled = start + delivered loads (len loads)
= let level : mutable litres = start in
  let spilled : mutable u64 = 0 in
  for i in 0 .. len loads
    invariant level + spilled = start + delivered loads i
  do
    let room : litres = 1000 - level in
    if loads.[i] <= room then level <- level + loads.[i]
    else (level <- 1000; spilled <- spilled + loads.[i])
  done;
  { level = level; spilled = spilled }
```

```console
$ piac --verify day_wrong.pia
...
day_wrong.pia:17:5: failed: the loop invariant holds after each iteration
...
```

No range and no overflow check would have found that. Every number in it is a perfectly good number.

## Something obvious that doesn't prove

Customers ask at noon whether the day's order will be met. If enough has been delivered by then, the answer is yes, whatever the afternoon brings. Deliveries only add water, so the total can't go down.

That's obvious. Let's tell Pia. A statement that you want proved for its own sake is a *lemma*:

<!-- example: grows_short.pia -->
<!-- expect: fail -->
```ocaml
let litres = int{0..1000}

(** What came in the first n loads. *)
let spec delivered (loads : [litres]) (n : usize) : int
  requires n <= len loads
  ensures 0 <= result && result <= 1000 * n
  decreases n
= if n = 0 then 0 else delivered loads (n - 1) + loads.[n - 1]

(** More loads never make less water. *)
let lemma grows (loads : [litres]) (m : usize) (n : usize) : unit
  requires m <= n && n <= len loads
  ensures delivered loads m <= delivered loads n
= ()
```

A lemma looks like a function that returns nothing. What it's for is its `ensures`, and its body is the proof. Ours is `()`, which means "Pia, you can see this for yourself". It can't:

```console
$ piac --verify grows_short.pia
...
grows_short.pia:13:3: failed: the postcondition holds
...
  hint: a recursive spec function was unfolded only as far as its @fuel allows, so this goal may hold; raise @fuel on the function or the lemma, or prove the fact by induction in a lemma
...
```

When Pia meets `delivered loads n`, it looks at the definition once. It learns that this is `delivered loads (n - 1)` and one more load, and there it stops, because a definition that mentions itself could be opened for ever. If `m` is a thousand loads back, one step doesn't get there. Pia prints a counterexample too, but it isn't a day on which the lemma is false. It only shows that what Pia knew didn't rule it out.

How would you convince a friend? "One more load never makes it less. So go back one load, and the same is true there, and so on, until you get to `m`." The words "the same is true there" are a call:

<!-- example: grows.pia -->
```ocaml
let litres = int{0..1000}

(** What came in the first n loads. *)
let spec delivered (loads : [litres]) (n : usize) : int
  requires n <= len loads
  ensures 0 <= result && result <= 1000 * n
  decreases n
= if n = 0 then 0 else delivered loads (n - 1) + loads.[n - 1]

(** More loads never make less water. *)
let lemma grows (loads : [litres]) (m : usize) (n : usize) : unit
  requires m <= n && n <= len loads
  ensures delivered loads m <= delivered loads n
  decreases n
= if m < n then grows loads m (n - 1)
```

Read the body as the argument. If `m` is less than `n`, then by this same lemma, `m` loads give no more than `n - 1` loads do. The definition says that `n` loads give that and a bit more. If `m` isn't less than `n`, they're equal and there is nothing to show.

Isn't it cheating to use a lemma inside its own proof? It would be, if it used itself about the same `n`. `decreases n` makes sure that it is always about a smaller one, and that can't go on for ever, so at the bottom there's a case that stands by itself. This is called *proof by induction*. You have been doing it since the chapter on loops: an invariant that holds at the start, and after each step if it held before it, is the same argument.

## Using a lemma

A proved lemma doesn't do anything until you call it. Pia won't go looking through your lemmas for one that might help. You say where it applies:

<!-- example: noon.pia -->
```ocaml
let litres = int{0..1000}

(** What came in the first n loads. *)
let spec delivered (loads : [litres]) (n : usize) : int
  requires n <= len loads
  ensures 0 <= result && result <= 1000 * n
  decreases n
= if n = 0 then 0 else delivered loads (n - 1) + loads.[n - 1]

(** More loads never make less water. *)
let lemma grows (loads : [litres]) (m : usize) (n : usize) : unit
  requires m <= n && n <= len loads
  ensures delivered loads m <= delivered loads n
  decreases n
= if m < n then grows loads m (n - 1)

(** Whether the first `noon` loads are enough for the whole day's order. *)
let met_by_noon (loads : [litres]) (noon : usize) (wanted : u32) : bool
  requires noon <= len loads && len loads <= 1000
  ensures result ==> delivered loads (len loads) >= wanted
= let total : mutable u32 = 0 in
  for i in 0 .. noon
    invariant total = delivered loads i && total <= 1000 * i
  do total <- total + loads.[i] done;
  grows loads noon (len loads);
  total >= wanted
```

Look at what this function promises and what it does. It adds up the loads until noon and never looks at the rest. Its contract is about the whole day. The line in between, `grows loads noon (len loads)`, is the reason why that's allowed, and without it the contract doesn't prove.

The call is checked like any other. `grows` has a `requires`, so `noon` must be at most `len loads`, and after the call its `ensures` is a fact that Pia can use. When the program is built the line is gone. It costs nothing when it runs, because there was never anything to run.

## What a specification can't do for you

Pia proves that `fill` agrees with `delivered`. It can't prove that `delivered` is what you had in mind. Had we written `loads.[0]` in place of `loads.[n - 1]`, then the first load would be counted every time, and Pia would have held the program to that.

So a spec function has to be so plain that you can see it's right by reading it. If it's as tricky as the code, it's no help: you've written the program twice. Ours is one line, and it says what a person would say.

## Which one to use

- For a fact about one number, use a range or a plain `requires` or `ensures`.
- For a fact about every element of a slice, use `forall`.
- For anything that builds up, such as a sum, a count or a longest run, write a `let spec` and compare your code with it.
- If something about a spec function is true and Pia can't see it, write a `let lemma` and call it where you need it. If it's about "any number of steps", the lemma calls itself.

## Try it

1. `fill` has a gap. A version that lets every load run onto the floor, and never puts a drop in the tank, keeps its promise. Write an `ensures` that rules it out: water only spills when the tank ends the day full. What does the loop need to know?
2. Write a spec function for the number of loads that came empty, and a function that counts them. Which range can you promise for the count?
3. In `grows`, leave out `if m < n then`, so that it always calls itself. Read what fails, and work out which part of the argument each failure is about.
4. Prove that the morning and the afternoon make up the day. Write `delivered_between loads m n` for the loads from `m` up to `n`, and a lemma which says that `delivered loads m` and `delivered_between loads m n` come to `delivered loads n`.

You have now proved something about every day there could ever be, in a dozen lines. When proofs get bigger than this they can also get slow, and the next chapter is about what to do then.
