# A day of readings

So far the tank has had one delivery, or two. A real one sends a reading every few minutes, and nobody writes a function with three hundred parameters. This chapter is about lists of numbers, and about what Pia needs from you when a program goes through one.

## Looking up a reading

The day's readings come as a *slice*, which is a row of values stored one after the other, together with how many there are. `[litres]` is the type of a slice of `litres`, `readings.[0]` is the first of them, and `len readings` is the number of them.

What was the highest level of the day? Start with the first reading, go through the rest, and keep the largest:

<!-- example: first_reading.pia -->
<!-- expect: fail -->
```ocaml
let litres = int{0..1000}

let highest (readings : [litres]) : litres =
  let top : mutable litres = readings.[0] in
  for i in 1 .. len readings do
    if readings.[i] > top then top <- readings.[i]
  done;
  top
```

`mutable` marks a name whose value can change, and `<-` changes it. The `for` loop runs its body with `i` at 1, then 2, and so on. It stops before `len readings`, because counting starts at 0 and the last reading is at one less than the length.

```console
$ piac --verify first_reading.pia
first_reading.pia:4:30: failed: the index is within bounds
  counterexample: len readings = 0, index = 0, length = 0
first_reading.pia:6:8: proved: the index is within bounds [presburger]
first_reading.pia:6:39: proved: the index is within bounds [presburger]
2 proved, 1 failed, 0 skipped
```

The sensor was off all day, there are no readings, and `readings.[0]` is not there to be read. In C this would fetch whatever happens to be in memory at that spot. The two reads inside the loop are fine, since `i` never reaches the length, and because that is proved, the compiled program doesn't check it each time round.

For now, call the highest level of a day without readings 0. Then the loop can start from there and cover every reading:

<!-- example: highest.pia -->
```ocaml
let litres = int{0..1000}

let highest (readings : [litres]) : litres =
  let top : mutable litres = 0 in
  for i in 0 .. len readings do
    if readings.[i] > top then top <- readings.[i]
  done;
  top
```

## What the loop knows

Nothing in that program says that the answer is the highest reading. Say it:

<!-- example: highest_promise.pia -->
<!-- expect: fail -->
```ocaml
let litres = int{0..1000}

let highest (readings : [litres]) : litres
  ensures forall (k in 0 .. len readings). readings.[k] <= result
= let top : mutable litres = 0 in
  for i in 0 .. len readings do
    if readings.[i] > top then top <- readings.[i]
  done;
  top
```

Read `forall (k in 0 .. len readings)` as "for every position `k` in the slice". The promise is that no reading, at any position, is above the result.

```console
$ piac --verify highest_promise.pia
...
highest_promise.pia:4:3: failed: the postcondition holds
  counterexample: k = {{[0-9]+}}, len readings = {{[0-9]+}}
2 proved, 1 failed, 0 skipped
```

The code is right, and the proof fails anyway. Pia can't run the loop to see what happens, because the slice might have three readings or three billion. It has to understand every possible run at once, and for that it needs to be told what stays true while the loop goes round.

Think about what you would tell a colleague who walked in halfway. You'd say that `top` is the highest of the readings *so far*. That sentence is true before the first reading, when there are none, and each step keeps it true. When the loop ends, "so far" means all of them. A sentence like that is called an *invariant*, and you write it between the loop's range and its body:

<!-- example: highest_proved.pia -->
```ocaml
let litres = int{0..1000}

let highest (readings : [litres]) : litres
  ensures forall (k in 0 .. len readings). readings.[k] <= result
= let top : mutable litres = 0 in
  for i in 0 .. len readings
    invariant forall (k in 0 .. i). readings.[k] <= top
  do
    if readings.[i] > top then top <- readings.[i]
  done;
  top
```

It is the promise again, with `i` in place of `len readings` and `top` in place of `result`. That is the "so far".

```console
$ piac --verify highest_proved.pia
highest_proved.pia:7:5: proved: the loop invariant holds on entry [{{[a-z]+}}]
highest_proved.pia:9:8: proved: the index is within bounds [presburger]
highest_proved.pia:9:39: proved: the index is within bounds [presburger]
highest_proved.pia:7:5: proved: the loop invariant holds after each iteration [{{[a-z]+}}]
highest_proved.pia:4:3: proved: the postcondition holds [{{[a-z]+}}]
5 proved, 0 failed, 0 skipped
```

There are two new goals, and they are the two halves of the argument you gave your colleague. The invariant holds on entry, and if it holds before a step then it holds after it. From those two, it holds however many steps there are. Pia then uses it, and nothing else about what the loop did to `top`, to prove the promise at the end.

That last point is the one to remember. After a loop, Pia knows only what the invariants say about the things that the loop changed. If a proof fails after a loop that you believe in, something you know about the loop is missing from them.

There is still a silly `highest` that this contract allows. Start `top` at 1000 and every goal proves, because no reading is above 1000. The second exercise closes that gap.

## Changing the readings

The sensor sits a little too high on the wall of the tank and reads a few litres over. We want to take the same amount off every reading, and write the corrected numbers where the old ones were:

<!-- example: correct_short.pia -->
<!-- expect: fail -->
```ocaml
let litres = int{0..1000}

let correct (readings : inout mutable [litres]) (offset : int{0..20}) : unit
  ensures forall (k in 0 .. len readings).
    old readings.[k] >= offset ==> readings.[k] = old readings.[k] - offset
= for i in 0 .. len readings
    invariant forall (k in 0 .. i).
      old readings.[k] >= offset ==> readings.[k] = old readings.[k] - offset
  do
    readings.[i] <- if readings.[i] >= offset then readings.[i] - offset else 0
  done
```

`inout` says that the function reads the slice and writes it, and the caller sees the change. There is nothing to return, so the result type is `unit`. In the contract, `readings.[k]` is the value at the end and `old readings.[k]` is the value when the function was called. That is how a contract talks about a change.

The invariant is made the way the last one was, and this time it isn't enough:

```console
$ piac --verify correct_short.pia
...
correct_short.pia:7:5: failed: the loop invariant holds after each iteration
  counterexample: k = {{[0-9]+}}, len readings = {{[0-9]+}}, offset = {{[0-9]+}}
...
6 proved, 1 failed, 0 skipped
```

Your colleague would ask what has happened to the readings that the loop hasn't reached. You know that they haven't been touched. Pia knows only what the invariant says, which is about the positions before `i`, so for all it can tell the reading at `i` changed before the loop got there. Say that the rest are as they were:

<!-- example: correct.pia -->
```ocaml
let litres = int{0..1000}

let correct (readings : inout mutable [litres]) (offset : int{0..20}) : unit
  ensures forall (k in 0 .. len readings).
    old readings.[k] >= offset ==> readings.[k] = old readings.[k] - offset
= for i in 0 .. len readings
    invariant forall (k in 0 .. i).
      old readings.[k] >= offset ==> readings.[k] = old readings.[k] - offset
    invariant forall (k in i .. len readings). readings.[k] = old readings.[k]
  do
    readings.[i] <- if readings.[i] >= offset then readings.[i] - offset else 0
  done
```

Now every goal proves. Loops that write to a slice nearly always want this pair: one invariant for the part that is done, and one for the part that is still to come.

## Loops that might not end

A `for` loop ends when its range does. A `while` loop goes on for as long as its condition is true, which could be for ever. Here the pump is draining the tank, and we count the hours until it is empty:

<!-- example: hours_forever.pia -->
<!-- expect: fail -->
```ocaml
let litres = int{0..1000}

let hours_to_empty (level : litres) (rate : u16) : litres =
  let left : mutable litres = level in
  let hours : mutable litres = 0 in
  while left > 0
    invariant left + hours <= level
    decreases left
  do
    left <- if left > rate then left - rate else 0;
    hours <- hours + 1
  done;
  hours
```

The invariant is there so that `hours` can't grow past its type: each hour takes at least one litre away, so the two together never come to more than the level we started with. `decreases left` is your reason for thinking that the loop ends. It names a number that gets smaller each time round and can't go below zero, and a number like that can't go on shrinking for ever.

```console
$ piac --verify hours_forever.pia
...
hours_forever.pia:7:5: failed: the loop invariant holds after each iteration
  counterexample: level = {{[0-9]+}}, rate = 0
hours_forever.pia:8:5: failed: the measure decreases
  counterexample: level = {{[0-9]+}}, rate = 0
3 proved, 2 failed, 0 skipped
```

Both counterexamples have a rate of 0. The pump is off, the level never changes, and the program would sit there counting hours. No test would show you that by failing. It would only never finish. The chapter on ranges had the same trouble with a division, and the same cure works here:

<!-- example: hours_to_empty.pia -->
```ocaml
let litres = int{0..1000}

let hours_to_empty (level : litres) (rate : u16{1..}) : litres =
  let left : mutable litres = level in
  let hours : mutable litres = 0 in
  while left > 0
    invariant left + hours <= level
    decreases left
  do
    left <- if left > rate then left - rate else 0;
    hours <- hours + 1
  done;
  hours
```

If you leave `decreases` out, Pia reports that the loop has no measure and doesn't compile the program. A function that calls itself needs one for the same reason, which is why `pour` had `decreases inflow` in the last chapter.

## Finding an invariant

Most people find invariants hard at first, and then quite suddenly don't. Three questions find nearly all of them:

- What would I tell someone who walked in halfway? Take the promise and put "so far" in it.
- What hasn't the loop touched yet? If the loop writes to a slice, say that the rest is unchanged.
- What keeps the numbers in range? If a `+` inside the loop fails, the reason it can't overflow is probably an invariant you haven't written down.

When a goal about an invariant fails, see which half it is. If it fails on entry, the sentence isn't true before the loop starts. If it fails after an iteration, either one step breaks it, or it is true and doesn't say enough to get through the next step. `correct` was the second kind.

## Try it

1. Write `lowest`. What should it do on a day without readings? Put your answer in the contract.
2. Make the silly `highest` impossible. Add `requires len readings > 0`, and promise that the result is one of the readings: `ensures exists (k in 0 .. len readings). readings.[k] = result`. You will have to change where `top` starts, and add an invariant.
3. Write `first_over`, which returns the position of the first reading above a limit, or `len readings` if there is none. Use a `while` loop. Its contract has two parts that matter, one about the readings before that position and one about the reading at it.
