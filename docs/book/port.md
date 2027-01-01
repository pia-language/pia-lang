# Port and prove

Most of the programs that you'll work on are there already, and they aren't written in Pia. You can't rewrite them all, and you shouldn't. But now and then there's one small function that you've never quite trusted. This chapter is about taking such a function out, finding out whether it's right, and putting something better in its place.

## The function

The station by the river sends its name and its state to the controller as text. The line is slow, and the text arrives in pieces. This C function puts them together:

```c
/* Adds a piece of a message to the text. What doesn't fit is dropped. */
void add_piece(char *text, uint32_t max, uint32_t *length,
               const char *piece, uint32_t n) {
    uint32_t copy = *length + n > max ? max - *length : n;
    memcpy(text + *length, piece, copy);
    *length += n;
}
```

Read it slowly. `max` is the size of `text`, and `*length` is how much has come so far. If the new piece doesn't fit, only as much is copied as there's room for. Somebody has thought about the end of the buffer. It has been running for years.

Is it right? Make up your mind before you go on.

## Say the same thing in Pia

The first step is to write down what the C does, not what it should do. Don't mend anything on the way, or you'll never know what was wrong.

A pointer and its size become a slice, which knows how long it is. So `max` is `len text`, and `n` is `len piece`. The length that C changes through a pointer goes in as one number and comes out as another:

<!-- example: port.pia -->
<!-- expect: fail -->
```ocaml
(** Adds a piece of a message to the text, and returns the new length. What doesn't fit is dropped. *)
let add_piece (text : inout mutable [u8]) (length : usize) (piece : [u8]) : usize
= let copy =
    if length + len piece > len text then len text - length else len piece in
  for i in 0..copy do
    text.[length + i] <- piece.[i]
  done;
  length + len piece
```

There are no contracts in it yet. We only ask whether it can go wrong at all:

```console
$ piac --verify port.pia
port.pia:4:15: failed: '+' does not overflow usize
  counterexample: len text = 0, length = 18446744073709551607, len piece = 18446744073709551615, result = 36893488147419103222
port.pia:4:52: failed: '-' does not overflow usize
  counterexample: len text = 67108865, length = 67108867, len piece = 67108862, result = -2
...
4 proved, 2 failed, 0 skipped
```

## Read the counterexamples

Take each one and ask: can this happen?

The first has a length of eighteen quintillion. No station sends that much. With the 32 bits of the C it would only take four billion, which isn't as far off as it sounds, but let's put it aside.

The second has nothing strange in it except for its size. There's a text with room for some number of bytes, and a length that is *two more than that*. Then the room that's left is `max - length`, which is -2.

Can the length be more than the size? Look at the last line of the C. It adds `n`, all of it, and not only what was copied. So when a piece is cut off, the length goes past the end, and it stays there. And the next time, the function works out how much room is left.

In C, that subtraction doesn't fail. The numbers are unsigned, so 16 minus 22 is a bit more than four billion, and `memcpy` gets that as the number of bytes to copy.

## Make it happen

A counterexample is about the port. To be sure that it's about the C as well, turn it into a few calls and run them. Here with a text of 16 bytes:

```c
add_piece(text, 16, &length, "Reservoir", 9);
add_piece(text, 16, &length, " north", 6);
add_piece(text, 16, &length, ": ready", 7);
add_piece(text, 16, &length, "\n", 1);
```

Nine and six are 15. The third piece is cut to a single byte, just as it should be, and the length is now 22. Up to here everything works, and if you'd tested that a long piece is cut off, your test would have passed. Then comes one more byte:

```text
$ ./station
Segmentation fault
```

You aren't the first to meet this one. In 2022 the same mistake was found in zlib, which is in nearly every computer and phone. It had been copying a header that arrived in pieces, and its room was `max - length` too. There's [a page about it](../cases/zlib-gzip-extra.pia.md).

## Mend it

The length should never be more than the size. Say so, on the way in and on the way out:

<!-- example: safe.pia -->
```ocaml
(** Adds a piece of a message to the text, and returns the new length. What doesn't fit is dropped. *)
let add_piece (text : inout mutable [u8]) (length : usize) (piece : [u8]) : usize
  requires length <= len text
  ensures result <= len text
= let room = len text - length in
  let copy = if len piece > room then room else len piece in
  for i in 0..copy do
    text.[length + i] <- piece.[i]
  done;
  length + copy
```

The room is worked out first, and the `requires` makes sure that it can't be negative. The comparison has changed too. `length + len piece` could overflow, and `len piece > room` can't, and with that the first counterexample is gone as well. Finally, we return how much there really is.

Everything proves. It can't write outside the text, whatever anybody sends.

## Is it right, though?

Here's another one that proves, with the same contract:

<!-- example: lazy.pia -->
```ocaml
(** Adds a piece of a message to the text, and returns the new length. What doesn't fit is dropped. *)
let add_piece (text : inout mutable [u8]) (length : usize) (piece : [u8]) : usize
  requires length <= len text
  ensures result <= len text
= let room = len text - length in
  let copy = if len piece > room then room else len piece in
  length
```

It drops everything. It's perfectly safe, and no use to anybody. The contract said that the length stays in bounds, and that's all it said.

So what is `add_piece` *for*? Three things: the length grows by the piece, or up to the end of the text. What was in the text before is still there. And after it comes the piece. Since we want to call the function from C, we put them in an interface marked `@abi(c)`:

<!-- example: text.pia -->
```ocaml
module Station.Text : Text

interface Text @abi(c) = sig
  (** Adds a piece of a message to the text, and returns the new length. What doesn't fit is dropped. *)
  let add_piece : (text : inout mutable [u8]) -> (length : usize) -> (piece : [u8]) -> usize
    requires length <= len text
    ensures result = (if len piece <= len text - length then length + len piece else len text)
    ensures forall (i in 0..length). text.[i] = (old text.[i])
    ensures forall (i in length..result). text.[i] = piece.[i - length]
end

let add_piece (text : inout mutable [u8]) (length : usize) (piece : [u8]) : usize
= let room = len text - length in
  let copy = if len piece > room then room else len piece in
  for i in 0..copy
    invariant forall (k in 0..length). text.[k] = (old text.[k])
    invariant forall (k in length..length + i). text.[k] = piece.[k - length]
  do
    text.[length + i] <- piece.[i]
  done;
  length + copy
```

The body is the same one. What's new are two invariants, and they're the last two of the promises, for as far as the loop has got. Now try to cheat. If you return `length`, or begin at the wrong end of the piece, or write one byte too early, something fails.

```console
$ piac --verify text.pia
...
12 proved, 0 failed, 0 skipped
```

We began with "can it go wrong" and now we have "it does what it should". The first question you can ask of any function, without knowing what it's for, and it finds most of the bugs that end up in the news. The second takes more thought. Whether it's worth it depends on the function.

## Put it back

With `--emit=obj`, `piac` writes an object file that a C compiler can link:

```sh
piac --emit=obj -o text.o text.pia
cc main.c text.o -o station
```

On the C side it's declared like this. A slice is a pointer and a length:

```c
size_t add_piece(char *text, size_t max, size_t length,
                 const char *piece, size_t n);
```

And with the same four pieces as before:

```text
$ ./station
16: Reservoir north:
```

The rest of the program is the same C as yesterday, and knows nothing about Pia. Remember that it can't read a `requires` either. If some C code calls this with a length of 22 for a text of 16, no proof will help. Where Pia calls Pia, that can't happen. At the border, somebody has to look. So start the length at 0, and only ever pass on what the function gave you.

## Which one to use

- Pick a small function that handles sizes, or data from outside. That's where these mistakes live.
- Port what's there, line by line, and keep the mistakes.
- Ask first whether it can go wrong, with no contracts. Then read each counterexample and decide: can it happen, or is there a promise that the callers keep and nobody has written down? Then write it down.
- Make the bug happen in the old code before you tell anyone about it.
- Then say what the function is for, and prove that.
- If you can't swap it, mend the C and keep the port. It tells you why the C is right, and when somebody changes the C, they can change the port first.

## Try it

1. Maybe the caller needs to know how long the whole message was, also if it didn't fit. Then the length has to go on counting. Mend `port.pia` in that way, as zlib did.
2. Make a version for C callers that can't be called wrongly: take away the `requires`, and decide what to do when the length is too big.
3. Change `safe.pia` so that it also says whether anything was dropped. What should the contract say about it?
4. Choose one of the [famous bugs](../cases/index.md). Read only the C at the top of the page, port it, and see whether you get the same counterexample. Then find a function of your own.

## That's the end

You started with a tank and a number that was allowed to be too big. Since then you've proved loops and states, threads and floats, and a controller as a whole. You've written theories, and programs that write them for you.

What stays the same all the way through is a way of working. Say what must be true. Let Pia look for a case where it isn't. When it finds one, be glad that it was Pia, and now, and not the school's cellar in the middle of the night.

The [language tour](../tour.md) has every feature with an example, and [the library](../library.md) has what others have proved already. When you've built something, we'd like to hear about it.
