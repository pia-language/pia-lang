# Functions as values

The town's controller adds 10 litres a minute while there is room. The next town wants it faster, and the one after that wants a slow fill at night. The loop around that decision is the same each time. In this chapter you write the loop once, and hand it the decision.

## Passing a question

Start with something smaller. You have a day of levels, and you want the first one where the tank was full. Tomorrow you will want the first one under 100. The search doesn't change, only the question, so make the question a parameter:

<!-- example: first.pia -->
```ocaml
let litres = int{0..1000}

let first (levels : [litres]) (wanted : litres -> bool) : usize
  ensures result <= len levels
  ensures result < len levels ==> wanted levels.[result]
  ensures forall (k in 0 .. result). wanted levels.[k] = false
= let at : mutable usize = 0 in
  while at < len levels && wanted levels.[at] = false
    invariant at <= len levels
    invariant forall (k in 0 .. at). wanted levels.[k] = false
    decreases len levels - at
  do at <- at + 1 done;
  at

let first_full (levels : [litres]) : usize
  ensures result < len levels ==> levels.[result] = 1000
= first levels (let (level) => level = 1000)
```

`litres -> bool` is the type of a function that takes litres and returns a `bool`. `first` can call `wanted`, and its contract can mention it too: the level it found is wanted, and none before it was. If nothing is wanted, the result is `len levels`.

`let (level) => level = 1000` is a function without a name, called a *lambda*. It looks like the other functions you have written, minus the name, and with `=>` before the body.

`first_full` promises something about 1000, and `first` has never heard of 1000. It still proves. Where you write the lambda, Pia knows what it computes, so `wanted levels.[result]` becomes `levels.[result] = 1000`.

```console
$ piac --verify first.pia
...
first.pia:16:3: proved: the postcondition holds [presburger]
first.pia:3:1: proved: 'first[lambda@first.pia:17:17]' is an instance of the generic proof of 'first#proof' [generic]
12 proved, 0 failed, 0 skipped
```

The last line says that the loop wasn't proved again for this lambda. It was proved once, for any question you could ask.

## Saying what a lambda may use

Now look for a level between two limits, which the caller chooses:

<!-- example: between.pia -->
<!-- expect: fail -->
```ocaml
let litres = int{0..1000}

let first (levels : [litres]) (wanted : litres -> bool) : usize
  ensures result <= len levels
  ensures result < len levels ==> wanted levels.[result]
= let at : mutable usize = 0 in
  while at < len levels && wanted levels.[at] = false
    invariant at <= len levels
    decreases len levels - at
  do at <- at + 1 done;
  at

let first_between (levels : [litres]) (low : litres) (high : litres) : usize
  ensures result < len levels ==> low <= levels.[result] && levels.[result] <= high
= first levels (let (level) => low <= level && level <= high)
```

```console
$ piac --verify between.pia
between.pia:15:32: error: 'low' is used but not captured: add it to the capture list as [low] (copied), [borrowed low] or [inout low]
...
```

`low` and `high` belong to `first_between`, and the lambda is a function of its own. It may be called later, or somewhere else. So a lambda lists what it takes with it, in brackets, and that is called *capturing*:

<!-- example: captures.pia -->
```ocaml
let litres = int{0..1000}

let first (levels : [litres]) (wanted : litres -> bool) : usize
  ensures result <= len levels
  ensures result < len levels ==> wanted levels.[result]
= let at : mutable usize = 0 in
  while at < len levels && wanted levels.[at] = false
    invariant at <= len levels
    decreases len levels - at
  do at <- at + 1 done;
  at

let first_between (levels : [litres]) (low : litres) (high : litres) : usize
  ensures result < len levels ==> low <= levels.[result] && levels.[result] <= high
= first levels (let [low, high] (level) => low <= level && level <= high)

let each (levels : [litres]) (f : inout litres -> unit) : unit =
  for i in 0 .. len levels do f levels.[i] done

let count_over (levels : [litres]) (limit : litres) : u32 =
  let count : mutable u32 = 0 in
  each levels (let [limit, inout count] (level : litres) : unit =>
    if level > limit then count <- count +| 1);
  count
```

The three forms in the error message are the ones you know from the chapter on [who owns a value](owners.md). A plain name is copied. `borrowed` looks at the original, and `inout` may change it.

`count_over` needs the last one, because its lambda adds to `count` each time it is called. The type of `f` says so as well: `inout litres -> unit` is a function that may change something when you call it. `first` takes a plain `litres -> bool`, so nobody can hand it a question that changes things while it searches.

## A decision with a contract

Back to the controller. It gets a *policy*, a function from the level to how much to let in. This time the loop can't take just any function, because a bad policy floods the street. So the parameter's type carries a contract:

<!-- example: policy.pia -->
<!-- expect: fail -->
```ocaml
let litres = int{0..1000}

let minute (level : litres)
  (inflow : (l : litres) -> int{0..50} ensures l + result <= 1000) : litres
  ensures result >= level
= level + inflow level

let steady (level : litres) : litres =
  minute level (let (l) => if l <= 950 then 50 else 0)

let eager (level : litres) : litres =
  minute level (let (l) => if l < 960 then 50 else 0)
```

Read the type of `inflow` like a function's first lines. It takes a level `l`, it returns at most 50, and the two together fit in the tank. That is all `minute` needs to know for its addition to be safe.

```console
$ piac --verify policy.pia
...
policy.pia:9:17: proved: the postcondition holds [presburger]
...
policy.pia:12:17: failed: the postcondition holds
  counterexample: l = {{[0-9]+}}
...
5 proved, 1 failed, 0 skipped
```

`steady` is fine. `eager` was written by somebody who wanted the tank a little fuller, and at the level in the counterexample there isn't room for 50 more. The report points at the lambda, not at the addition in `minute`. The contract sits between the two, so each side can be checked without the other, and the blame lands on the side that broke it.

## Choosing while the program runs

So far the compiler could see which function went where. Now let the operator make a plan: one policy for the first quarter of an hour, and another for the hour after that. The functions have to be kept somewhere, and looked up when their turn comes.

<!-- example: plan.pia -->
```ocaml
let litres = int{0..1000}

let policy = type (l : litres) -> int{0..50} ensures l + result <= 1000

let steady (l : litres) : int{0..50}
  ensures l + result <= 1000
= if l <= 950 then 50 else 0

let gentle (l : litres) : int{0..50}
  ensures l + result <= 1000
= (1000 - l) / 20

(** A policy, and for how many minutes to follow it. *)
let shift = type { rule : policy; minutes : u8 }

let run (level : litres) (plan : [shift]) : litres
  ensures result >= level
= let now : mutable litres = level in
  for i in 0 .. len plan
    invariant now >= level
  do
    for m in 0 .. plan.[i].minutes
      invariant now >= level
    do now <- now + plan.[i].rule now done
  done;
  now

let tonight (level : litres) : litres =
  let plan : mutable [shift; 2] =
    [{ rule = policy steady; minutes = 15 }; { rule = policy gentle; minutes = 60 }] in
  run level plan
```

`policy` is now a type with a name, and the contract is part of it. `policy steady` makes a value of that type. It is a *reference* to `steady`: it says which function to call, and it can be copied, stored in a record or put in an array like a number can.

`run` has no idea which policies it will meet. It knows they are policies, and that is enough to prove that no plan can overflow the tank, however long it is and whoever wrote it.

What keeps this honest is the moment when a `policy` is made. Try to make one from a function that doesn't keep the contract:

<!-- example: careless.pia -->
<!-- expect: fail -->
```ocaml
let litres = int{0..1000}

let policy = type (l : litres) -> int{0..50} ensures l + result <= 1000

let gentle (l : litres) : int{0..50}
  ensures l + result <= 1000
= (1000 - l) / 20

let careless (l : litres) : int{0..50} = 50

let choose (night : bool) : policy =
  if night then policy gentle else policy careless
```

```console
$ piac --verify careless.pia
...
careless.pia:12:24: proved: the postcondition holds [presburger]
careless.pia:12:43: failed: the postcondition holds
  counterexample: l = {{[0-9]+}}
5 proved, 1 failed, 0 skipped
```

In many languages a table of functions is where the checking stops, because nobody can tell what will be called. Here every function was checked on its way into the table, so nothing needs checking on the way out.

## Which one to use

Take a function as a parameter when the caller knows the function as it writes the call. Pia makes a copy of your loop for it, with the call built in, so it runs as if you had written the body there. You can also prove more, because the lambda's body is known, as `first_full` showed.

Use a reference when the choice is made while the program runs, or has to be stored. Each call goes through the reference, and all you know about it is its contract. `run` can promise that the level never goes down. It can't promise where the level ends up, since that depends on policies it hasn't seen.

If you find that you are passing three or four functions together, look at the last chapter again. A group of functions that belong to one type is a [concept](concepts.md).

## Try it

1. Use `first` to find the first level that is lower than the one the caller gives. What does its contract say about the levels before it?
2. Write a policy that fills to 900 litres and stops. Put it in `tonight`, and then change the contract of `policy` so that no policy lets water in when that would take the tank past 900. What should it say about a tank that is already over 900? Which policies does Pia refuse?
3. A policy can be given the hour as well as the level. Change the type, and write one that lets nothing in between 7 and 9 in the morning. What did you have to change in `run`?
