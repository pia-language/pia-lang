# Keeping a secret

The gate at the foot of the biggest tank opens with a code. You walk up to the keypad, type eight digits, and if they're right, the gate swings open. The function behind it is short, and by now you could write it in your sleep:

<!-- example: gate.pia -->
```ocaml
(** Is this the code that opens the gate? *)
let opens (typed : [u8]) (code : [u8]) : bool
  requires len typed = 8 && len code = 8
  ensures result <==> forall (i in 0 .. 8). typed.[i] = code.[i]
= let i : mutable usize = 0 in
  while i < 8 && typed.[i] = code.[i]
    invariant i <= 8
    invariant forall (k in 0 .. i). typed.[k] = code.[k]
    decreases 8 - i
  do i <- i + 1 done;
  i = 8
```

It opens for the right code and for no other. The `ensures` says so, and it's proved. Yet somebody with a stopwatch can get in before lunch.

## What a stopwatch sees

The loop stops at the first digit that's wrong. That's what you'd want, usually, since there's no point in going on. But it means that a code with a wrong first digit is turned down a little sooner than one with a right first digit and a wrong second.

So type any eight digits and measure how long it takes. Change the first digit until the answer comes a bit later. Now you know the first digit. Do the same with the second. There are a hundred million codes of eight digits, and this way you need eighty tries at most.

The difference is tiny, a few billionths of a second. People have measured differences like that across a network, by trying each one many times and taking an average. Real systems have been broken this way.

Our contract didn't see it, because a contract is about what a function returns. What the function *gives away* is a different question, and for that we have to say what is secret.

## Saying that it's secret

`Pia.Leak` in the library has a type for this. A `secret u8` is a `u8` that the rest of the program can carry around but not look at. `hide` makes one. Here's the same loop, with a secret code:

<!-- example: gate_secret.pia -->
<!-- flags: --iface-path=$(piac --library-dir) -->
<!-- expect: fail -->
```ocaml
import Pia.Leak.Leak { secret, hide }

(** Is this the code that opens the gate? *)
let opens (typed : [u8]) (code : [secret u8]) : bool
  requires len typed = 8 && len code = 8
  ensures result <==> forall (i in 0 .. 8). typed.[i] = code.[i].raw
= let i : mutable usize = 0 in
  while i < 8 && hide typed.[i] = code.[i]
    invariant i <= 8
    invariant forall (k in 0 .. i). typed.[k] = code.[k].raw
    decreases 8 - i
  do i <- i + 1 done;
  i = 8
```

```console
$ piac --verify --iface-path=$(piac --library-dir) gate_secret.pia
gate_secret.pia:8:33: error: '=' is not defined on Pia.Leak.secret<u8>, which is secret: its answer would be public; Pia.Leak exports the operations that keep a secret
    while i < 8 && hide typed.[i] = code.[i]
                                  ^
```

You can't compare two secrets with `=` and get a `bool`, because then the program could branch on it, and a branch takes a time that somebody can measure. You can't use one as an index, or divide by it, for the same reason.

What you can do is work on secrets and get secrets. The library has comparisons that give a `secret bool`, sums, shifts, and a `select` that picks one of two secrets without a branch. For us it has `same_bytes`, which looks at every digit whatever it finds:

<!-- example: gate_kept.pia -->
<!-- flags: --iface-path=$(piac --library-dir) -->
```ocaml
import Pia.Leak.Leak { secret, hide_all, reveal, same_bytes }

(** Is this the code that opens the gate? *)
let opens (typed : [u8]) (code : [secret u8]) : bool
  requires len typed = 8 && len code = 8
  ensures result <==> forall (i in 0 .. 8). typed.[i] = code.[i].raw
  tells forall (i in 0 .. 8). typed.[i] = code.[i].raw
= reveal (same_bytes (hide_all typed) code)
```

It's shorter than the loop was. `hide_all` makes secrets of what was typed, so that the two can be compared. `same_bytes` gives a `secret bool`. And `reveal` turns that into an ordinary `bool`, because sooner or later the gate has to open or stay shut, and everybody can see which.

The `ensures` is the one we had. `.raw` is the value inside a secret, and only contracts may use it.

## Saying what gets out

`reveal` is the hole in the wall. There has to be one, since a program that never tells anyone anything about its secrets is no use. So you have to say what goes through it, in a `tells` clause. Ours says that this function tells whether the code that was typed is the right one. Leave the line out, and Pia asks for it:

```text
failed: what 'Pia.Leak.reveal<bool>' tells is the same whatever the secrets are, as this function has no 'tells'
```

Is it only a comment, then? No, it's proved. Pia imagines two runs of the function, with two different codes and the same digits typed. If the `tells` clause is the same for both, then everything that gets revealed has to be the same too. If it isn't, something got out that the clause doesn't mention.

That finds mistakes which have nothing to do with time. Suppose we want to be helpful to someone who mistyped:

<!-- example: gate_helpful.pia -->
<!-- flags: --iface-path=$(piac --library-dir) -->
<!-- expect: fail -->
```ocaml
import Pia.Leak.Leak { secret, hide_all, reveal, same_bytes }

let answer = type | Open | CheckFirstHalf | CheckSecondHalf

(** Is this the code, and if not, which half should they look at again? *)
let opens (typed : [u8]) (code : [secret u8]) : answer
  requires len typed = 8 && len code = 8
  tells forall (i in 0 .. 8). typed.[i] = code.[i].raw
= let all = hide_all typed in
  if reveal (same_bytes all.[0 .. 4] code.[0 .. 4]) = false then CheckFirstHalf
  else if reveal (same_bytes all.[4 .. 8] code.[4 .. 8]) = false then CheckSecondHalf
  else Open
```

```console
$ piac --verify --iface-path=$(piac --library-dir) gate_helpful.pia
...
gate_helpful.pia:10:6: failed: 'Pia.Leak.reveal<bool>' tells no more than this function's 'tells'
  counterexample: len typed = 8, len code.raw = 8, what one run tells = true, what another tells = false
...
```

Every comparison here takes the same time for any code, so the stopwatch is no use. It isn't needed. There are ten thousand first halves, and the keypad tells you when you have the right one. Then there are ten thousand second halves. That's twenty thousand tries in place of a hundred million. Home wireless routers had this very mistake in the eight-digit PIN that lets a new device join, and it was [found in 2011](https://kb.cert.org/vuls/id/723755).

Pia puts it this way. Take two codes that are both different from what was typed. The clause says "wrong" for both, so nobody should be able to tell them apart. But one has the right first half and the other hasn't, and this function tells you which.

You could get it to prove by writing two `tells` clauses, one for each half. Then it's out in the open, for someone to read and say "no". Pia can prove that a function tells no more than it says. Whether it *should* tell that much is up to you, and that's why the trust report lists every `tells` in the program:

```text
gate_kept.pia:7:3: trusted: that 'opens' may tell 'forall (i in 0 .. 8). typed.[i] = code.[i].raw'
```

## All the way down

There's one more party that could spoil this, and it's the compiler. It likes to make programs faster. It might see that `same_bytes` could stop early, and put back the very branch that we took such care to leave out. This has happened to careful C code: in 2024, some versions of Clang were found to do it to an [encryption library](https://github.com/antoonpurnal/clangover), and the key could be read off in minutes.

So Pia looks at the machine code as well, after the optimiser has finished with it. If a secret reaches a branch, an address, a division, or an instruction that nobody has measured, you get an error and no object file. A function that held a secret also wipes its registers and its part of the stack before it returns, so that nothing is left lying around for the next one to find.

What's left is in the trust report. An instruction that takes the same time on the processors that were measured might not on yours. And none of this stops attacks like Spectre, where the processor runs ahead of the program down a path that it was never going to take. [Hardware attacks](../hardware-attacks.md) says what is covered and what isn't.

## Which one to use

- If someone who shouldn't know a value could learn something by watching your program, make it a `secret`, and do it where the value comes in.
- Compare secrets with `same` or `same_bytes`, and choose between them with `select`.
- Call `reveal` as late as you can and as seldom as you can, on a single answer if possible.
- Read each `tells` as if you were the one trying to get in.
- Don't invent your own cryptography. The library has [hashes and signature checks](../library.md#hashes-and-signature-checks) that are proved against their standards.

## Try it

1. Take the `tells` line out of `gate_kept.pia`. What are the two runs in the counterexample?
2. The gate now has a day code and a night code, and either will do. Write it with a single `reveal`. Then write it with two. What does the second one give away?
3. Write `larger`, which takes two `secret u32` and returns the larger one, still secret. You'll need `less` and `select`. Does it need a `tells`?
4. Write a function that reveals only the last digit of the code, and says so. Now change the clause to claim that it tells no more than whether that digit is odd.

This is the end of Part 4. You can now say what a program does, how close it gets, how long it takes, and what it gives away, and have each of them proved. In the next part we stop writing programs for a while, and write programs that write them.
