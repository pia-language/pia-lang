# Who broke the promise

A contract is an agreement between two functions, so when one is broken there is a question of who broke it. This chapter is about reading a failure so that you change the right function.

## The caller's side

The tank has a filling valve. `open_valve` lets in a given amount, and it leaves the job of checking that the water fits to whoever calls it:

<!-- example: refill.pia -->
<!-- expect: fail -->
```ocaml
let litres = int{0..1000}

let open_valve (level : litres) (amount : u16) : litres
  requires level + amount <= 1000
  ensures result = level + amount
= level + amount

let refill (level : litres) : litres = open_valve level 300
```

```console
$ piac --verify refill.pia
refill.pia:6:9: proved: '+' does not overflow int{0..66535} [intervals]
refill.pia:6:9: proved: the value fits in int{0..1000} [presburger]
refill.pia:5:3: proved: the postcondition holds [presburger]
refill.pia:8:40: failed: the precondition of 'open_valve' holds
  counterexample: level = {{[0-9]+}}
3 proved, 1 failed, 0 skipped
```

Every goal inside `open_valve` holds. The failure is on line 8, in `refill`, and it is about a precondition. A failed precondition is always the caller's mistake: `open_valve` said what it needs, and `refill` didn't make sure of it. So leave `open_valve` alone and fix `refill`:

<!-- example: refill_checked.pia -->
```ocaml
let litres = int{0..1000}

let open_valve (level : litres) (amount : u16) : litres
  requires level + amount <= 1000
  ensures result = level + amount
= level + amount

let refill (level : litres) : litres
  ensures result >= level
= if level <= 700 then open_valve level 300 else level
```

## The function's own side

Now suppose that `open_valve` has the bug. Someone was testing without water, returned the level unchanged, and forgot to put the line back:

<!-- example: valve_stuck.pia -->
<!-- expect: fail -->
```ocaml
let litres = int{0..1000}

let open_valve (level : litres) (amount : u16) : litres
  requires level + amount <= 1000
  ensures result = level + amount
= level

let refill (level : litres) : litres
  ensures result >= level
= if level <= 700 then open_valve level 300 else level
```

```console
$ piac --verify valve_stuck.pia
valve_stuck.pia:5:3: failed: the postcondition holds
  counterexample: level = {{[0-9]+}}, amount = {{[0-9]+}}
valve_stuck.pia:10:24: proved: the precondition of 'open_valve' holds [presburger]
valve_stuck.pia:9:3: proved: the postcondition holds [presburger]
2 proved, 1 failed, 0 skipped
```

A failed postcondition is the function's own mistake, and the report points at the promise it didn't keep. `refill` still proves, because it did its part and was entitled to believe what `open_valve` promised. In a large program this is what keeps one bug from filling the screen with errors: only the function that is wrong turns red. Nothing is compiled until it is fixed, so nobody runs a `refill` that rests on a broken promise.

The rule is short enough to remember. When a precondition fails, look at the caller. When a postcondition fails, look at the function it belongs to.

## When both sides are right

Sometimes neither function has a bug and the proof still fails. Here is a pump that adds one litre at a time, and a caller that tops up the tank by 100:

<!-- example: pour_weak.pia -->
<!-- expect: fail -->
```ocaml
let litres = int{0..1000}

let rec pour (level : litres) (inflow : u16) : litres
  ensures result >= level
  decreases inflow
= if inflow = 0 || level = 1000 then level
  else pour (level + 1) (inflow - 1)

let top_up (level : litres) : litres
  requires level <= 900
  ensures result = level + 100
= pour level 100
```

`let rec` defines a function that may call itself, and `decreases inflow` says why it stops: the inflow gets smaller with each call. The next chapter has more to say about that. `pour` does what it should, and `top_up` is right to expect 100 more litres.

```console
$ piac --verify pour_weak.pia
...
pour_weak.pia:11:3: failed: the postcondition holds
  counterexample: level = {{[0-9]+}}
4 proved, 1 failed, 0 skipped
```

Try the counterexample by hand and you will find that `top_up` gives the right answer for it. What Pia is telling you is that the answer doesn't follow from what `pour` promised. All `pour` says is that the level won't go down, and a `pour` that adds nothing would keep that promise too. The missing fact belongs in the contract:

<!-- example: pour.pia -->
```ocaml
let litres = int{0..1000}

let rec pour (level : litres) (inflow : u16) : litres
  ensures result >= level
  ensures level + inflow <= 1000 ==> result = level + inflow
  decreases inflow
= if inflow = 0 || level = 1000 then level
  else pour (level + 1) (inflow - 1)

let top_up (level : litres) : litres
  requires level <= 900
  ensures result = level + 100
= pour level 100
```

```console
$ piac --verify pour.pia
...
pour.pia:12:3: proved: the postcondition holds [presburger]
6 proved, 0 failed, 0 skipped
```

So there is a third case to add to the rule. When a counterexample turns out to be harmless, look for something that a function does and doesn't say.

## Short functions show more

You may meet the opposite surprise, where a caller proves something that the contract never said. Take the one-line `fill` from the last chapter, with a contract as weak as the first `pour`'s:

<!-- example: fill_seen.pia -->
```ocaml
let litres = int{0..1000}

let fill (level : litres) (inflow : u16) : litres
  ensures result >= level
= if inflow <= 1000 - level then level + inflow else 1000

let top_up (level : litres) : litres
  requires level <= 900
  ensures result = level + 100
= fill level 100
```

Every goal proves. `fill` works only on numbers and has no loop, and it doesn't call itself. For a function that simple, Pia lets the other functions in the same file use its body as well as its contract, which saves you from writing `ensures result = level + 1` on every little helper.

It is a convenience, and `top_up` now depends on it. Rewrite `fill` as a loop, or move it to a module of its own, and `top_up` stops proving though it hasn't changed. If a caller needs a fact, put it in the contract.

## How much to ask and how much to promise

`requires` is work for every caller, so ask for as little as the body needs. If `open_valve` also said `requires level < 500`, it would still prove, and every caller with a tank more than half full would have to find another way to add water.

It is possible to ask for so much that nobody can call the function at all:

<!-- example: impossible.pia -->
```ocaml
let litres = int{0..1000}

let refill_twice (level : litres) : litres
  requires level > 2000
  ensures result = level + 5000
= level
```

```console
$ piac --verify impossible.pia
impossible.pia:5:3: proved: the postcondition holds [{{[a-z]+}}]
1 proved, 0 failed, 0 skipped
```

No level is over 2000, so there is no case in which the promise is broken, and Pia is right to accept it. It is also useless, and the first caller will find out, because its precondition can never be proved. If a function you've written proves more easily than you expected, call it once with ordinary numbers.

`ensures` is work for the function, now and every time someone changes it. Promise what callers need, and leave out how the answer was reached. `pour` promises where the level ends up, and says nothing about adding one litre at a time, so the day someone replaces it with a single addition, no caller has to know.

## Try it

1. Write `transfer_ok`, which takes the levels of two tanks and an amount, and says whether that amount can be moved from the first to the second: the first must have it and the second must have room. Its result is a `bool`, and its contract starts `ensures result ==> ...`. Then find a silly version that this contract allows.
2. Change `==>` to `<==>` in your answer, which reads "exactly when". Which silly version did that rule out?
3. In `pour.pia`, delete the line `ensures result >= level`. Does anything fail? Decide whether you would keep the line, and for whom.
