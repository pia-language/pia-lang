# Who owns a value

The water for the tank comes from the town's main, through a supply valve that our program opens and closes. Opening it is easy. The trouble in programs like this is remembering to close it, on every path, once, and not touching it afterwards. Files, locks and memory all have the same trouble. This chapter is about how a function says what it will do with the things it is given, and how Pia holds it to that.

## Lent to read

Every parameter you have seen so far, apart from the one in `correct`, was *borrowed*. The caller still owns the value, and the function may look at it. That is the default, so you don't write anything. If the function tries to do more, it isn't compiled:

<!-- example: pour_lent.pia -->
<!-- expect: fail -->
```ocaml
let litres = int{0..1000}

let pour (level : litres) (amount : int{0..50}) : unit
  requires level + amount <= 1000
= level <- level + amount
```

```console
$ piac --verify pour_lent.pia
pour_lent.pia:5:3: error: 'level' is not mutable; declare it as 'let level : mutable T = ...'
...
```

So when you read a call such as `highest readings`, you know from the signature that the readings are the same afterwards. You don't have to open the function to find out.

## Lent to change

`inout mutable` lends a value to be changed. The caller gets it back when the call returns, with whatever the function wrote:

<!-- example: pour_inout.pia -->
```ocaml
let litres = int{0..1000}

let pour (level : inout mutable litres) (amount : int{0..50}) : unit
  requires level + amount <= 1000
  ensures level = old level + amount
= level <- level + amount

let deliveries () : litres
  ensures result = 30
= let level : mutable litres = 0 in
  pour level 10;
  pour level 20;
  level
```

`deliveries` proves because `pour` says what it did to the level. A function that changes something should nearly always have an `ensures` with an `old` in it.

## The same memory twice

There is a mistake that only shows up when one thing is lent to a function twice. `save` copies today's readings to another slice. Someone wants to move every reading along by one, to make room for a new one at the front, and notices that `save` can do it:

<!-- example: make_room.pia -->
<!-- expect: fail -->
```ocaml
let litres = int{0..1000}

let save (today : [litres]) (kept : inout mutable [litres]) : unit
  requires len today = len kept
  ensures forall (k in 0 .. len kept). kept.[k] = today.[k]
= for i in 0 .. len kept
    invariant forall (k in 0 .. i). kept.[k] = today.[k]
  do kept.[i] <- today.[i] done

let make_room (day : inout mutable [litres]) : unit
  requires len day > 1
= save day.[0 .. len day - 1] day.[1 ..]
```

`day.[0 .. len day - 1]` is a slice of all the readings but the last, and `day.[1 ..]` is all but the first. No readings are copied to make a slice. Both look at the memory of `day`.

Follow it by hand on `[7; 8; 9]`. The first step writes 7 over the 8. The second step reads the place where the 8 was, finds the 7, and writes that over the 9. The day ends up as `[7; 7; 7]`. C has two functions for copying memory because of this, and picking the wrong one is a bug that people still ship.

```console
$ piac --verify make_room.pia
...
make_room.pia:12:8: failed: the arguments for 'kept' and 'today' of 'save' do not overlap
  counterexample: len day = {{[0-9]+}}
...
9 proved, 1 failed, 0 skipped
```

`save` itself is right. It was proved on the understanding that nobody else reads or writes `kept` while it works, so each call has to show that this is so. Slices of one buffer are fine as long as they don't meet:

<!-- example: save_morning.pia -->
```ocaml
let litres = int{0..1000}

let save (today : [litres]) (kept : inout mutable [litres]) : unit
  requires len today = len kept
  ensures forall (k in 0 .. len kept). kept.[k] = today.[k]
= for i in 0 .. len kept
    invariant forall (k in 0 .. i). kept.[k] = today.[k]
  do kept.[i] <- today.[i] done

let save_morning (day : inout mutable [litres]) : unit
  requires len day = 48
= save day.[0 .. 24] day.[24 .. 48]
```

## Given away

Now the supply valve. Opening it gives us something that stands for the open valve, and closing it uses that thing up:

<!-- example: supply_path.pia -->
<!-- expect: fail -->
```ocaml
let litres = int{0..1000}

let supply = type { rate : int{1..50} } @linear

let open_supply (rate : int{1..50}) : supply = { rate = rate }

let close_supply (s : moved supply) : unit = let { rate } = s in ()

let top_up (level : litres) (rate : int{1..50}) : litres =
  let s = open_supply rate in
  if level + s.rate > 1000 then level
  else (
    let after = level + s.rate in
    close_supply s;
    after
  )
```

In a real controller these two functions would also send a signal to the valve. Two words in them are new:

- `moved` says that the caller gives the value away. After `close_supply s`, `s` belongs to `close_supply`, which takes it apart with `let { rate } = s` and is done with it.
- `@linear` on the type says that a `supply` has to be used up exactly once. It can't be copied, and it can't be forgotten.

`top_up` forgets it. When there is no room for the water, it returns early and leaves the main running:

```console
$ piac --verify supply_path.pia
supply_path.pia:10:3: error: 's' has the @linear type supply, so it must be consumed on every path out of its scope, by passing it as 'moved' or returning it; it is consumed on only some paths
...
```

The message mentions another way out, which is to return the value. Then the caller owns it, and has to close it or pass it on in turn. At any moment somebody owns the open valve, and you can find out who by reading types.

Looking at a `supply` doesn't use it up. `after_minute` below only borrows it, so it can be called as often as we like while the valve is open. The mistake this time is that the valve closes too soon:

<!-- example: closed_early.pia -->
<!-- expect: fail -->
```ocaml
let litres = int{0..1000}

let supply = type { rate : int{1..50} } @linear

let open_supply (rate : int{1..50}) : supply = { rate = rate }

let close_supply (s : moved supply) : unit = let { rate } = s in ()

let after_minute (level : litres) (s : supply) : litres =
  if level + s.rate <= 1000 then level + s.rate else 1000

let two_minutes (level : litres) (rate : int{1..50}) : litres =
  let s = open_supply rate in
  let first = after_minute level s in
  close_supply s;
  let second = after_minute first s in
  second
```

```console
$ piac --verify closed_early.pia
closed_early.pia:16:35: error: 's' was moved to 'close_supply' at 15:16, so it can no longer be used here
...
```

Closing it twice gets the same error, and so does keeping a second copy with `let other = s` and then using `s`. Move the `close_supply` line down by one and the program is accepted.

These are errors and not failed goals. There are no numbers to think about and no counterexample. Pia follows each value from where it is made to where it ends, and nothing is left to check when the program runs.

## Closed without being asked

Writing `close_supply` on every path gets tiresome, and for many things there is only one sensible way to finish. If a type has a function called `drop`, Pia calls it for you wherever an owner goes out of use:

<!-- example: supply_drop.pia -->
```ocaml
let litres = int{0..1000}

let supply = type { rate : int{1..50} }

let drop (s : moved supply) : unit = let { rate } = s in ()

let open_supply (rate : int{1..50}) : supply = { rate = rate }

let top_up (level : litres) (rate : int{1..50}) : litres =
  let s = open_supply rate in
  if level + s.rate > 1000 then level else level + s.rate
```

This is the `top_up` that forgot, and now it is right. The valve is closed on both paths, and the compiler put the calls there. A `supply` still has one owner at a time and can still be given away, in which case the new owner's `drop` is the one that runs.

Which should you use? Choose `drop` when finishing is always the same and can't go wrong, as with giving memory back. Choose `@linear` without a `drop` when the person writing the code ought to decide, because there are two ways to finish, or because finishing can fail and somebody has to hear about it.

## Promising not to write

Sometimes you own something that you are allowed to change, and for a few lines you want to be sure that you don't. Put those lines in a `read` block:

<!-- example: read_block.pia -->
<!-- expect: fail -->
```ocaml
let litres = int{0..1000}

let clear (day : inout mutable [litres]) : unit
= for i in 0 .. len day do day.[i] <- 0 done

let first_then_clear (day : inout mutable [litres]) : litres
  requires len day > 0
= let first : mutable litres = 0 in
  read day do
    clear day;
    first <- day.[0]
  done;
  first
```

```console
$ piac --verify read_block.pia
read_block.pia:10:11: error: 'day' is only read in the 'read' block at 9:3, so it cannot be passed to 'clear', which may write it
...
```

The two lines are in the wrong order, and without the block this would compile and always return 0. With `clear day` after the `done`, it is accepted.

## Reading a signature

You can now read most of what a Pia function will do to your values before you call it:

| The parameter | What happens to your value |
| --- | --- |
| `(s : supply)` | It is looked at, and you still have it. |
| `(s : inout mutable supply)` | It may be changed, and you still have it. |
| `(s : moved supply)` | It is gone. Somebody else finishes it. |

When you write a function, take the first row that lets it do its work.

## Try it

1. Fix `make_room` by writing its own loop. Which end do you have to start from? Use a `while` loop that counts down, and promise `forall (k in 1 .. len day). day.[k] = old day.[k - 1]`.
2. Write `change_rate`, which takes an open `supply` and a new rate, and returns an open `supply`. Who owns the valve before the call, and who owns it after?
3. Add a second way to finish a `supply`, `hand_over`, that leaves the valve open for the operator and returns its rate. Does `drop` still make sense for this type?
