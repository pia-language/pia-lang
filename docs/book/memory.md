# Memory that grows

Every array in this book so far had a length that somebody else chose. The caller passed in a day of levels, or the type said `[shift; 2]`. A real log gets longer while the program runs, and a town can add a tank. For that you need memory that you ask for as you go, and asking brings two questions that arrays never had. What if there is none left? And who gives it back?

## A log that grows

The library has a list that grows, called `vec`. This program copies a day of levels into one, finds the highest, and gives the memory back:

<!-- example: log.pia -->
<!-- flags: --iface-path=$(piac --library-dir) -->
```ocaml
import Pia.Mem.Alloc.Allocators { oom }
import Pia.Mem.Heap.Heaps { global }
import Pia.Mem.Vec.Vectors as V

let log = V.vec u32 (global u32) program

let note (l : inout mutable log) (level : u32) : result unit oom
  requires V.valid l
  ensures V.valid l
  ensures (match result with
           | Ok -> l.len = old l.len + 1
           | Err _ -> l.len = old l.len)
= V.push l level

let highest (l : borrowed log) : u32
  requires V.valid l
= let top : mutable u32 = 0 in
  for i in 0 .. l.len do
    let level = V.get l i in
    if level > top then top <- level
  done;
  top

let day (levels : [u32]) : result u32 oom =
  let l : mutable = V.empty<u32> ? in
  let full : mutable bool = false in
  for i in 0 .. len levels
    invariant V.valid l
  do
    match note l levels.[i] with
    | Ok -> ()
    | Err _ -> full <- true
  done;
  let top = highest l in
  V.free l;
  if full then Err OutOfMemory else Ok top
```

There are a few new things here, so take them one at a time.

`V.vec u32 (global u32) program` is the type of a list of `u32`. The part in the middle says where its memory comes from. Something that hands out memory is called an *allocator*, and `global u32` is the one that the library keeps for every `u32` in the program. `program` says how long that memory may be used for, which is until the program ends. Most of the time you will write these two the same way, so give the whole type a name and use that.

`V.valid l` says that the list is in good order: its memory is its own, and it holds no more than it has room for. You don't need to know how it says it. Every function in the library that changes a list asks for a valid one and leaves a valid one, and you pass the fact along, in contracts and in the loop's invariant.

`oom` is short for out of memory. `V.empty` and `V.push` can both run out, so they return a `result`, like the sensor that could fail in the chapter on [errors](errors.md). In many languages a list that can't grow ends your program, or throws something that you find out about later. Here you can't get at the list without saying what happens when there isn't one. The contract of `note` adds what you would want to know next: when there is no room, the log is as long as it was before.

The library comes with the tools. `coal` finds it without being told, and when you use `piac` directly, you say where it is:

```console
$ piac --verify --iface-path=$(piac --library-dir) log.pia
...
log.pia:19:17: proved: the precondition of 'Pia.Mem.Vec.get<u32, Pia.Mem.Heap.global<u32>>' holds [presburger]
...
```

The line shown is the call to `V.get` in `highest`, which asks for a position below the list's length. The report is longer than your program, and most of it is about the library at the type you chose, so that what it promises for any type is known to be true for a `u32`.

## Giving it back

Leave out the line that says `V.free l`:

<!-- example: leak.pia -->
<!-- expect: fail -->
<!-- flags: --iface-path=$(piac --library-dir) -->
```ocaml
import Pia.Mem.Alloc.Allocators { oom }
import Pia.Mem.Vec.Vectors as V

let start (level : u32) : result usize oom =
  let l : mutable = V.empty<u32> ? in
  match V.push l level with
  | Ok -> Ok l.len
  | Err e -> (V.free l; Err e)
```

```console
$ piac --verify --iface-path=$(piac --library-dir) leak.pia
leak.pia:5:3: error: 'l' has the @linear type Pia.Mem.Vec.vec<u32, Pia.Mem.Heap.global<u32>>, so it must be consumed on every path out of its scope, by passing it as 'moved' or returning it; it is consumed on only some paths
...
```

You have seen `@linear` before, on the valve that had to be closed. A list owns its memory, and somebody has to end it. This program remembered when things went wrong and forgot when they went right. A program with that mistake works when you try it. It grows by a little every time `start` is called, and it stops some weeks later, in the middle of the night.

The opposite mistake is to use the list after it was given back. Somebody else may have that memory by then, and you would read their numbers, or write over them:

<!-- example: after.pia -->
<!-- expect: fail -->
<!-- flags: --iface-path=$(piac --library-dir) -->
```ocaml
import Pia.Mem.Alloc.Allocators { oom }
import Pia.Mem.Vec.Vectors as V

let start () : result usize oom =
  let l : mutable = V.empty<u32> ? in
  V.free l;
  Ok l.len
```

```console
$ piac --verify --iface-path=$(piac --library-dir) after.pia
after.pia:7:6: error: 'l' was moved to 'Pia.Mem.Vec.free<u32, Pia.Mem.Heap.global<u32>>' at 6:10, so it can no longer be used here
...
```

Both of these are old and expensive kinds of bug. Some languages avoid them with a *garbage collector*, which looks for unused memory while your program runs. Pia doesn't have one. The rules from [Who owns a value](owners.md) are enough, and they cost nothing when the program runs. The library's lists don't have a `drop` today, so you write the `free` yourself, and the compiler tells you where it is missing.

## Many tanks, found by number

The town numbers its tanks, but not from 0, and with gaps. To find a tank by its number you want a *map*, which keeps a value for each key. The library's `flat_hash_map` finds a key in about the same time however many there are:

<!-- example: town.pia -->
<!-- flags: --iface-path=$(piac --library-dir) -->
```ocaml
import Pia.Core.Option.Optional { option }
import Pia.Mem.Alloc.Allocators { oom }
import Pia.Mem.Heap.Heaps { global }
import Pia.Mem.HashMap.HashMaps as M

(** The litres in each tank, by the tank's number. *)
let town = M.flat_hash_map u32 u32 (global u32) (global u32) (global u8) program

let level_of (t : borrowed town) (tank : u32) : option u32
  requires M.valid t
= M.get t tank

let total (t : borrowed town) : u64
  requires M.valid t
= let sum : mutable u64 = 0 in
  for tank in t do sum <- sum +| tank.value done;
  sum

let morning () : result u64 oom =
  let t : mutable = M.empty<u32, u32> ? in
  let added = M.put t 7 400 && M.put t 12 650 in
  let sum = total t in
  M.free t;
  if added then Ok sum else Err OutOfMemory
```

The map takes three allocators, for the keys, for the values, and for some notes it keeps to search faster. Otherwise it works like the list. It can run out of memory, in which case `put` returns false, and it must be given back. A `for` loop visits every entry, and each one has a `key` and a `value`. They come in no useful order.

`level_of` returns an `option`, because there may be no such tank. If you are sure that there is, you can write `t.[tank]`, as you would with an array. But are you sure?

<!-- example: sure.pia -->
<!-- expect: fail -->
<!-- flags: --iface-path=$(piac --library-dir) -->
```ocaml
import Pia.Mem.Heap.Heaps { global }
import Pia.Mem.HashMap.HashMaps as M

let town = M.flat_hash_map u32 u32 (global u32) (global u32) (global u8) program

let level_of (t : borrowed town) (tank : u32) : u32
  requires M.valid t
= t.[tank]
```

```console
$ piac --verify --iface-path=$(piac --library-dir) sure.pia
...
sure.pia:8:3: failed: the precondition of 'Pia.Mem.HashMap.value<u32, u32, Pia.Mem.Heap.global<u32>, Pia.Mem.Heap.global<u32>, Pia.Mem.Heap.global<u8>>' holds
...
```

`t.[tank]` is a call to the map's `value`, and its contract asks that the key is there. With an array, Pia wants to know that the index is below the length. With a map, it wants to know that the key was put in. Ask first, with `M.contains t tank`, and inside that `if` the same line proves.

## Which one to use

- An array, `[u32]`, when the length is known before you start, or belongs to the caller. It needs no allocator and can't run out.
- `vec`, when you add at the end and read by position.
- `flat_hash_map`, when you look things up by a key.
- `btree_map`, when you also want the keys in order, such as every tank between 100 and 200.

[The library's page](../library.md) has the rest, with what each of them promises.

The levels in this chapter are `u32`, where the rest of the book says `int{0..1000}`. The library's containers give back whatever their elements hold, so they ask every element type how to do that, and so far only plain numbers and `bool` have an answer. [Issue 2522](https://github.com/pia-language/pia-lang/issues/2522) is about the others.

## Try it

1. Change `highest` to loop to `l.len + 1`, and see what Pia says about `V.get`.
2. Write `remove`, which takes a tank out of the town with `M.erase`. What does it return when there was no such tank?
3. Write `pour`, which adds litres to a tank if the town has it. Use `t.[tank] <- ...` to write the new level.
