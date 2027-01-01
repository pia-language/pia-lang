# Calling C, and what you trust

The level sensor came with a driver, and the driver is written in C. Most of the world's devices, databases and operating systems are reached through C, so sooner or later your program will call some.

Pia can't prove anything about C code. What it can do is show you exactly where the proof stops. This chapter is about putting that line in a good place.

## A function without a body

The driver has this function:

```c
/* The level in litres, or -1 when the sensor does not answer. */
int32_t sensor_read(void);
```

In Pia you declare it with a type and a contract, and where the body would be you write `extern` and the name that C knows it by. The tank holds 1000 litres, so this looks right:

<!-- example: hopeful.pia -->
```ocaml
let litres = int{0..1000}

let sensor_read () : litres
  ensures true
= extern "sensor_read"

let room () : litres
= 1000 - sensor_read ()
```

```console
$ piac --verify hopeful.pia
hopeful.pia:8:8: proved: '-' does not overflow int{0..1000} [intervals]
1 proved, 0 failed, 0 skipped
```

It proves, and it's wrong. Read the comment in the C again. When someone unplugs the sensor the function returns -1, and then `room` is a number that the type says can't exist.

What happened? Everywhere else in this book, when you wrote a promise on a function, Pia checked the body against it. Here there is no body to check. The result type and the `ensures` of an `extern` are taken on your word, and everything that calls it is proved as if they were true. The proof of `room` is fine. What you told it wasn't.

## Promise as little as you can

So say only what C itself guarantees. An `int32_t` is some 32-bit number, and that's all we know:

<!-- example: careful.pia -->
```ocaml
let litres = int{0..1000}
let sensor_error = type | NoAnswer | OutOfRange of i32

let sensor_read () : i32
  ensures true
= extern "sensor_read"

let read_level () : result litres sensor_error
= let raw = sensor_read () in
  if raw = -1 then Err NoAnswer
  else if raw < 0 || raw > 1000 then Err (OutOfRange raw)
  else Ok raw
```

`ensures true` is a promise of nothing. Now look at the last line. `raw` is an `i32` and the result needs `litres`, so Pia has to prove that `raw` is in range, and it can, because of the line above it. Take that line out and it can't.

Nothing here depends on the driver being right about levels. If it returns -1, or 70000, or something new after an update, `read_level` says so, and the rest of the program only ever sees a level that could be one. The check costs two comparisons, and it's the last time anyone has to make it.

Make this the habit: a thin `extern` that promises almost nothing, and one Pia function beside it that checks what came back and promises a lot. Keep the `extern` inside the module, and list only the Pia function in the interface.

Suppose you did promise too much, and the code checks the value as well. Is that check still there when the program runs? Yes. The proof takes the promise as true, but the compiler doesn't remove a check because of something that it only has on your word ([codegen](../codegen.md#ranges) has the details, and the flag that changes it). Don't lean on that, though. The check may catch the bad value, and everything that you proved about it is still wrong. Promise less.

What if you leave the contract out altogether? Then Pia wants to hear that you meant it:

<!-- example: bare.pia -->
<!-- expect: fail -->
```ocaml
let sensor_reset () : i32
= extern "sensor_reset"

let restart () : i32
= sensor_reset ()
```

```console
$ piac --verify bare.pia
bare.pia:5:3: error: 'sensor_reset' is a foreign function without a contract, so only 'unsafe sensor_reset ...' can call it; or give its declaration a 'requires' or 'ensures', even 'ensures true'
  = sensor_reset ()
    ^
```

`unsafe sensor_reset ()` is allowed, and the word stays in the code for the next reader to find. Writing the contract is better.

## What C needs from you

Trust goes the other way too. The driver keeps the last few readings, and this function copies them out:

```c
/* Copies the last readings, n at most, and returns how many it copied. */
size_t sensor_log(size_t n, uint16_t *into);
```

C gets a pointer and a number. If the number is bigger than the buffer, `sensor_log` writes past the end of it, over whatever is there. C can't check, because a pointer doesn't know how long its buffer is. But Pia does know, so write down what the function needs as a `requires`:

<!-- example: log.pia -->
<!-- expect: fail -->
```ocaml
let sensor_log (n : usize) (into : out [u16]) : usize
  requires n <= len into
  ensures result <= n
= extern "sensor_log"

let latest (into : out [u16; 8]) : int{0..8}
= sensor_log 16 into
```

```console
$ piac --verify log.pia
...
log.pia:7:3: failed: the precondition of 'sensor_log' holds
...
```

Ask for 8 and it proves. This is the good half of the bargain. A `requires` on an `extern` isn't trusted at all: it's proved at every call, like any other. You have taken a rule that lived in a comment, or in someone's head, and every call in your program now has to obey it.

So be generous with `requires` on C functions, and mean with `ensures`.

This one does have an `ensures`, `result <= n`, and `latest` needs it to fit the answer into `int{0..8}`. Someone has to believe that line. We'll come back to it.

## Ask what you are trusting

In a big program, how would you find all such lines? Ask for them:

<!-- example: latest.pia -->
```ocaml
let sensor_log (n : usize) (into : out [u16]) : usize
  requires n <= len into
  ensures result <= n
= extern "sensor_log"

let latest (into : out [u16; 8]) : int{0..8}
= sensor_log 8 into
```

```console
$ piac --verify --trust-report latest.pia
latest.pia:1:1: trusted: the contract of the foreign function 'sensor_log' (C symbol 'sensor_log')
1 trusted item
...
```

Each line of the trust report that says `trusted:` is something that no proof covers and a person has to believe. Read it before you ship, and read it again when it gets longer.

There is one thing that the report can't put on a line of its own. C code can write anywhere in your program's memory. If `sensor_log` has a bug and writes where it shouldn't, it can spoil a value that Pia proved things about, and no contract will save you. That's a reason to have little C, and to know which C you have.

## Taking your own word for it

Sometimes the thing you want to rely on isn't C at all. Say the pump's maker tells you that it never runs for longer than the water lasts. You can't prove that from the code, because it's a fact about a pump. `assume` tells Pia to take it as given:

<!-- example: drain.pia -->
<!-- expect: fail -->
```ocaml
let drain (level : int{0..1000}) (minutes : int{0..60}) : int{0..1000}
= assume level >= minutes * 10;
  level - minutes * 10
```

```console
$ piac --verify drain.pia
...
drain.pia:2:3: error: 'assume' is only allowed in a file marked '@trusted' (ADR 0023), since nothing checks it: prove the fact with 'assert' or a lemma, make it a 'requires' if callers can promise it, or mark the file '@trusted' on a line of its own
...
```

The error lists better ideas first, and the second one is right for us. With `requires level >= minutes * 10`, whoever calls `drain` has to show it, and they can look at the level before they start the pump. An `assume` would have been true on the maker's word and false on the day that someone fitted a different pump.

If you do need one, put `@trusted` at the top of the file:

<!-- example: pump.pia -->
```ocaml
@trusted

let drain (level : int{0..1000}) (minutes : int{0..60}) : int{0..1000}
= assume level >= minutes * 10;
  level - minutes * 10
```

```console
$ piac --verify --trust-report --why pump.pia
...
pump.pia:4:3: trusted: the 'assume' in 'drain'
  used by: pump.pia:5:9
1 trusted item
...
```

`--why` adds which proofs used it, here the subtraction on line 5. Keep such a file small, so that the mark at the top says something. A wrong `assume` is worse than a missing check, because a false statement can prove anything that comes after it.

## Building it with the C

A program needs the C code itself as well as its declaration. With `coal`, put the file in the package's `c/` folder and name it in `coal.toml`, with the reason you trust it:

```toml
[[c]]
source = "c/sensor.c"
reason = "the sensor's driver, as its maker sent it"
```

I put `read_level` in a module `Gauge.Sensor`, and a `main` beside it that prints one line for each case. Then I ran it with the sensor unplugged:

```text
$ coal run
coal: not proved, trusted as C code: c/sensor.c: the sensor's driver, as its maker sent it
coal: built 9 modules, 2 compiled; 8 new goals, 5 solved; every goal has a signed proof
The sensor doesn't answer.
```

The first line comes with every build. It isn't a warning to get rid of. It's there so that nobody forgets.

## Test what you can't prove

We still owe an answer about `result <= n`. No proof will give it, but we can try the function and see. `G.check` calls a function with many values, picked at random and at the edges, and compares each answer with the contract. It needs something to pass as the buffer, so here is a small function that has one:

<!-- untested: needs the library's interfaces; built, run and tested as a coal package when it was written -->
```ocaml
let copied (n : int{0..8}) : usize
  ensures result <= n
= let into : mutable [u16; 8] = zeros in
  sensor_log n into

@test G.check copied
```

Pia proves `copied`, of course, from what we said about `sensor_log`. Since that proof rests on something trusted, `coal test` runs it too:

```text
$ coal test
...
coal: testing Gauge.Sensor
22 proved, 0 failed, 0 skipped
src/Gauge/Sensor.pia:36:7: failed: the property 'copied' does not hold at n = 0, result = 5 [run 1; 0 rows discarded, seed 2222305659841799423]
  call: copied 0
1 run cases: 0 passed, 1 failed, 0 not decided
coal: tested 1 module, 1 failed
```

Everything was proved and the contract is false. We asked for no readings at all, and the driver said 5. It returns how many readings it *has*, not how many it copied, and the comment in the C was wrong. A program that believed it would have gone on to read five numbers out of a buffer that holds none.

With that fixed in the C, the test passes:

```text
1 run cases: 1 passed, 0 failed, 0 not decided
coal: tested 1 module, 0 failed
```

A test that passes isn't a proof. It tried some values, on this machine, with this version of the driver. But it's a great deal better than a comment, and it runs again whenever the maker sends you a new one.

## Which one to use

- To call C, write an `extern` with a contract. Put everything that C needs in `requires`, and as little as you can in the result type and `ensures`.
- Check what C returns in a Pia function beside it, and let the rest of the program see only that function.
- If a caller could show that something is true, use `requires`. If the code already makes it true, use `assert`. Use `assume` when neither can work, in a small file marked `@trusted`.
- When an `ensures` on C code has to say something, test it.
- Before you ship, read the trust report.

## Try it

1. In `careful.pia`, leave out `raw < 0 ||`. Does it still prove? What about `raw > 1000`? Read the goal that fails.
2. The driver has a function `void sensor_name(size_t n, uint8_t *into)`, which writes the sensor's name and a zero byte, and needs room for at least 16 bytes. Declare it. What goes in `requires`?
3. Give an `extern` that returns an `i32` the contract `ensures result < 0 && result > 0`. What can you prove in a function that calls it? Why does nobody complain?
4. Take `drain` and replace the `assume` with a `requires`. Then write a function that calls it only when it may, and returns the old level otherwise.

That is the end of the third part. You can now build programs of any shape, and you know which parts of them rest on proof and which on trust. From here on we go back to the proofs themselves, and to what you can do when Pia needs more help than an invariant.
