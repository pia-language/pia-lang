# In time

Ten tanks, and a controller that looks at all of them once a second. Somebody opens a tap at the wrong moment, a tank runs over, and when you look at the program there's nothing wrong with it. Every level was right and so was every decision. They only came too late.

Nothing that we've proved so far says a word about time. In this chapter we do something about that.

## Right, and too late

A sensor at the far end of a cable takes a while to answer. Ours take 20 milliseconds, and there are ten. The controller wants to know how many tanks are close to the highest one:

<!-- example: near.pia -->
```ocaml
let litres = int{0..1000}

(** Ask the sensor of one tank. It takes 20 milliseconds to answer. *)
let ask (tank : int{0..9}) : litres
  ensures true
= extern "sensor_ask"

(** The highest level of the ten. *)
let highest () : litres
= let top : mutable litres = 0 in
  for i in 0 .. 10 do
    let level = ask i in
    if level > top then top <- level
  done;
  top

(** How many tanks are within 50 litres of the highest. *)
let near_the_top () : int{0..10}
= let count : mutable int{0..10} = 0 in
  for i in 0 .. 10
    invariant count <= i
  do
    if ask i + 50 >= highest () then count <- count + 1
  done;
  count
```

It proves, and it does what it says. How often does it ask a sensor?

The loop goes round ten times, and each time it asks one. That looks like ten, and ten more for finding the highest. But `highest ()` is inside the loop. It asks all ten again, every time round. That's 110 questions, and at 20 milliseconds each they take more than two seconds. The controller has one.

Nobody wrote a slow loop on purpose. Somebody called a function with a short name, and the loop was inside it. This is how it nearly always happens, and a test with a quick sensor won't show it.

## Say what you can spend

You can't ask Pia how many milliseconds something takes. That depends on the sensor, the cable and the machine. What you can do is count. Pick the thing that takes the time, and promise how often you do it at the most. For that there is `costs`:

<!-- example: budget.pia -->
<!-- expect: fail -->
```ocaml
let litres = int{0..1000}

(** Ask the sensor of one tank. It takes 20 milliseconds to answer. *)
let ask (tank : int{0..9}) : litres
  ensures true
= extern "sensor_ask"

(** The highest level of the ten. *)
let highest () : litres
  costs ask <= 10
= let top : mutable litres = 0 in
  for i in 0 .. 10
    invariant spent ask <= i
  do
    let level = ask i in
    if level > top then top <- level
  done;
  top

(** How many tanks are within 50 litres of the highest. *)
let near_the_top () : int{0..10}
  costs ask <= 20
= let count : mutable int{0..10} = 0 in
  for i in 0 .. 10
    invariant count <= i && spent ask <= 2 * i
  do
    if ask i + 50 >= highest () then count <- count + 1
  done;
  count
```

`costs ask <= 20` says that a call of this function leads to no more than 20 calls of `ask`, its own and those of everything that it calls. It's a promise like any other. The body has to keep it, and callers may rely on it.

In a loop you need to say how it's going, as always, and `spent ask` is the number of times so far. In `highest` that's once for each step. In `near_the_top` we believe that it's twice for each step. We're wrong:

```console
$ piac --verify budget.pia
...
budget.pia:25:5: failed: the loop invariant holds after each iteration
...
```

Each time round costs one question and then up to ten, because `highest` promises no less than that. Had we written 11 for each step and 110 for the whole, it would have proved. That's not wrong, but now it's written down where you can see it, and you can do the sum: 110 times 20 milliseconds.

The repair is one line that moves:

<!-- example: budget_kept.pia -->
```ocaml
let litres = int{0..1000}

(** Ask the sensor of one tank. It takes 20 milliseconds to answer. *)
let ask (tank : int{0..9}) : litres
  ensures true
= extern "sensor_ask"

(** The highest level of the ten. *)
let highest () : litres
  costs ask <= 10
= let top : mutable litres = 0 in
  for i in 0 .. 10
    invariant spent ask <= i
  do
    let level = ask i in
    if level > top then top <- level
  done;
  top

(** How many tanks are within 50 litres of the highest. *)
let near_the_top () : int{0..10}
  costs ask <= 20
= let top = highest () in
  let count : mutable int{0..10} = 0 in
  for i in 0 .. 10
    invariant count <= i && spent ask <= 10 + i
  do
    if ask i + 50 >= top then count <- count + 1
  done;
  count
```

Twenty questions take 400 milliseconds, and we have more than half a second left for everything else.

What if you leave the promise off `highest`? Then Pia can't know what a call of it costs, and says so:

```text
error: 'highest' has no bound on ask, so the cost of 'near_the_top' on ask cannot be proved; add 'costs ask <= ...' to 'highest', which has a loop
```

It doesn't guess. So once you've promised a cost at the top of the program, you get asked about everything below it that matters.

## Loops that wait for something

The loops that hurt most are the ones that wait. After the pump stops, the water sloshes about, and you want to ask the sensor until it gives the same answer twice. Usually that takes two or three goes. On a windy day it may never happen.

So give up after a while, and promise it:

<!-- example: settled.pia -->
```ocaml
let litres = int{0..1000}

(** Ask the sensor of one tank. It takes 20 milliseconds to answer. *)
let ask (tank : int{0..9}) : litres
  ensures true
= extern "sensor_ask"

(** Ask until two answers in a row agree, but no more than five times. *)
let settled (tank : int{0..9}) : litres
  costs ask <= 5
= let last : mutable litres = ask tank in
  let same : mutable bool = false in
  let tries : mutable int{1..5} = 1 in
  while same = false && tries < 5
    invariant spent ask <= tries
    decreases 5 - tries
  do
    let now = ask tank in
    same <- now = last;
    last <- now;
    tries <- tries + 1
  done;
  last
```

We've met `decreases`. It says that the loop ends. `costs` says how soon, and for a controller that's the one you need. A loop which ends after a million tries is no better than one that doesn't.

## Counting other things

You can count the calls of any function in your program, and choosing the right one is most of the work. Two counters are always there. `iterations` is the number of times round all the loops, and `calls` is the number of calls. They're good for code that does nothing slow but has a lot of it to do:

<!-- example: any_full.pia -->
```ocaml
let litres = int{0..1000}
(** Is any reading at the limit? *)
let any_full (readings : [litres]) : bool
  costs iterations <= len readings
= let i : mutable usize = 0 in
  while i < len readings && readings.[i] < 1000
    invariant i <= len readings && spent iterations <= i
    decreases len readings - i
  do i <- i + 1 done;
  i < len readings
```

Here the bound isn't a number. It depends on how many readings you pass in, so it also tells a caller how the cost grows. That's often the more useful thing to know.

The library makes promises like this too. A binary search says how many comparisons it makes, and a vector says what a `push` costs. Most pushes are cheap, and now and then one has to move everything. The promise covers both, by letting the cheap ones save up for the dear one. The [tour](../tour.md#cost-bounds) shows how to write such a bound.

## How much room it needs

There's one more thing that a small controller runs out of. Each call needs some memory for its variables, on the *stack*. On a big machine nobody thinks about it. On a small one the stack may be a few hundred bytes, and a program that goes past the end of it writes over something else.

You can put a limit on that as well:

<!-- example: recent.pia -->
```ocaml
module Recent.Levels : Levels

interface Levels = sig
  (** The highest of the last hundred readings. *)
  let highest : int{0..1000}
end

(** The driver puts a hundred readings in the buffer. *)
let read_many (into : inout mutable [int{0..1000}; 100]) : unit @stack(64)
  ensures true
= extern "sensor_read_many"

let highest () : int{0..1000}
  costs stack <= 256
= let recent : mutable [int{0..1000}; 100] = zeros in
  read_many recent;
  let top : mutable int{0..1000} = 0 in
  for i in 0 .. 100 do
    if recent.[i] > top then top <- recent.[i]
  done;
  top
```

`costs stack <= 256` is in bytes. It's for the deepest point below this function, with everything that it calls. Pia can't look into the C function, so `@stack(64)` tells it what that one uses. It's on your word, like the rest of an `extern`, and the trust report lists it.

This file verifies, but the report ends with a note:

```console
$ piac --verify recent.pia
...
piac: note: 1 stack bound in bytes not checked here; compiling the module checks each against its frames
```

How many bytes a function needs isn't settled until it has been compiled. So this promise is checked at that point, by adding up what's really in the code:

```text
$ piac --emit=obj -o recent.o recent.pia
piac: recent.pia:14:3: error: 'highest' uses 272 bytes of stack, more than its bound of 256: the frames are highest (208), then sensor_read_many (64)
```

A hundred readings of two bytes each are 200 already. No object file was written, so there's nothing that you could load onto the controller by mistake. Either it has more room than 256 bytes and you can say so, or you read fewer at a time. On another kind of processor the numbers will be a little different, which is why it's the compiler that checks them.

A function that calls itself needs more for each level, so for those the bound depends on how deep it goes. The [tour](../tour.md#stack-bounds) has that too.

## What this doesn't tell you

`costs ask <= 20` is proved. That a question takes 20 milliseconds is not. You measured it, or read it in the sensor's manual, and if the cable is bad it will be more. Pia gives you the part that depends on your code, and leaves you with one number to check in the world outside.

It also counts only what you named. If you bound the calls of `ask` and the time goes into writing the log, the promise holds and the program is late.

## Which one to use

- Find the one thing that takes the time, and bound that: `costs ask <= 20`.
- If there's no such thing, and it's all in going round loops, use `costs iterations`.
- Write the bound in terms of the input when the input can grow.
- Put a limit on every loop that waits for the outside world.
- On a small machine, put `costs stack` on the functions that everything else is called from.

## Try it

1. Change `budget.pia` so that it proves without moving the call of `highest`. What does it promise now?
2. In `budget_kept.pia`, don't count a tank that's above 900 litres. If you ask the sensor again for that, what happens to the proof? Do it without asking twice.
3. Write `all_settled`, which calls `settled` for each of the ten tanks and gives the highest level. How many questions can you promise? Does it fit in a second?
4. Get `near_the_top` down to ten questions. You'll need somewhere to keep the answers.

So the controller is right, and it's in time. One thing is left that it can do wrong, which is to tell somebody something that it shouldn't.
