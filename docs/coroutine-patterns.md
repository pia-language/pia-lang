# Coroutine patterns

Shapes that come up again and again with [`Pia.Coro`](library.md#pia-coro), each with an example that is proved and run by the repository's tests, what the proof gives you, and when to use something else. A coroutine here has a stack of its own, so it can stop at any depth of calls ([ADR 0119](adr/0119-coroutines-on-stacks-proved-big-enough.md)).

| You want to | Use |
| --- | --- |
| hand out the items of a recursive structure one at a time | [a generator over a recursion](#generator) |
| parse or decode input that arrives in pieces | [a parser that asks for input](#ask) |
| join steps that each keep a state of their own | [a pipeline](#pipeline) |
| hand out big items without copying each | [a lending generator](#lending) |
| run many things at once, and wait for them | tasks, which are [designed and not built yet](concurrency.md) |

## A generator over a recursion { #generator }

The generator is the plain recursive walk with a `yield` in the middle. It needs no explicit stack of nodes still to visit, and the consumer stops when it has what it wants.

<!-- source: tests/std/Inputs/coro_patterns/tree.pia -->
<!-- untested: a module with an interface, which //tests/std:coro_patterns_test proves and runs -->
```ocaml
(* A generator over a recursion: the keys of a tree in order, with no state
   kept but the coroutine's own stack. *)
module Patterns.Tree : Trees

import Pia.Mem.Alloc.Allocators
import Pia.Coro.Coroutines { yielder, cancelled, make_deep, resume, yield, cancel }
import Pia.Coro.Stack.Frames { frames, frames_mono, frames_one, frames_call, frames_within }
import Pia.Coro.Step.Steps { step }

(* A tree as a buffer of nodes: a child of 0 is no child. *)
let node = type { key : u64; left : u32; right : u32 }

interface Trees @abi(c) = sig
  let node = type { key : u64; left : u32; right : u32 }
  let first_over : (ns : borrowed [node]) -> (root : u32) -> (low : u64) -> u64
end

let rec walk (ns : borrowed [node]) (k : borrowed inout mutable yielder u64 u8) (i : u32) (d : int{0..64}) : result unit cancelled @frame(512)
  costs stack <= frames (d + 1) (frame walk) +| 1024
  decreases d
= frames_mono 1 (d + 1) (frame walk);
  frames_one (frame walk);
  if d > 0 && i > 0 && i < len ns then
    (frames_call d (d + 1) (frame walk);
     let n = ns.[i] in
     walk ns k n.left (d - 1)?;
     yield k n.key?;
     walk ns k n.right (d - 1)?;
     Ok ())
  else Ok ()

(* The walk of a tree at most `high` high, and the stack that it needs. *)
let keys = let (r : region) => type { nodes : borrowed(r) [node]; root : u32; high : usize } where high <= 64

let room (r : region) (g : borrowed keys r) : usize
  ensures result = 1536 + (g.high + 1) * 512
= 1536 + (g.high + 1) * 512

let apply (r : region) (g : moved keys r) (k : borrowed inout mutable yielder u64 u8) (x : moved u8) : bool @frame(512)
  costs stack <= room g
= frames_within (g.high + 1) (frame walk) 512;
  match walk g.nodes k g.root g.high with | Ok () -> true | Err _ -> false

(* The first key over `low`, or 0. The walk stops there: `cancel` ends it. *)
let first_over (ns : borrowed [node]) (root : u32) (low : u64) : u64
= match make_deep { nodes = ns; root = root; high = 32 } with
  | Err _ -> 0
  | Ok c ->
    let g : mutable = c in
    let found : mutable u64 = 0 in
    let left : mutable usize = len ns in
    while g.live && found = 0 && left > 0 decreases left do
      (match resume g 0 with
       | Yielded key -> (if key > low then found <- key)
       | Done _ -> ());
      left <- left - 1
    done;
    cancel g;
    found
```

What the proof guarantees:

- **The stack is deep enough.** `walk`'s bound is over `d`, its measure, `room` turns it into bytes for a tree at most `high` high, and `make_deep` takes a stack that big. A tree that is deeper than `high` is cut short by `d > 0`, not by an overflow.
- **The tree outlives the walk and is not written during it.** The coroutine borrows `nodes`, so writing them before `cancel` is an error.
- **Nothing is left behind.** `cancel` is required. It resumes a walk that has not ended once more with `Err Cancelled`, which each level passes on with `?`.

Use a loop with an index instead when the structure is flat: it needs no second stack. A resume costs about 9 ns there and back ([the numbers](performance.md)).

## A parser that asks for input { #ask }

A recursive parser that reads from a socket runs out of input in the middle of a nested item. Here it calls `yield` wherever that happens, and the driver resumes it with the next byte when there is one. The parser is written as if all its input were there.

<!-- source: tests/std/Inputs/coro_patterns/ask.pia -->
<!-- untested: a module with an interface, which //tests/std:coro_patterns_test proves and runs -->
```ocaml
(* A parser that stops for more input wherever it is: it asks for each byte
   with `yield`, from any depth of its recursion. *)
module Patterns.Ask : Asks

import Pia.Mem.Alloc.Allocators
import Pia.Coro.Coroutines { yielder, cancelled, make_deep, resume, yield, cancel }
import Pia.Coro.Stack.Frames { frames, frames_mono, frames_one, frames_call, frames_within }
import Pia.Coro.Step.Steps { step }

interface Asks @abi(c) = sig
  let nested_sum : (first : borrowed [u8]) -> (second : borrowed [u8]) -> u64
end

(* ASCII: 40 is '(', 41 is ')' and 48 to 57 are the digits.
   The digits up to a ')' summed, with each '(' a sum of its own. `yield`
   asks for the next byte, from however deep in the nesting it is. *)
let rec sum (k : borrowed inout mutable yielder u32 u8) (d : int{0..64}) : result u64 cancelled @frame(512)
  costs stack <= frames (d + 1) (frame sum) +| 1024
  decreases d
= frames_mono 1 (d + 1) (frame sum);
  frames_one (frame sum);
  let t : mutable u64 = 0 in
  let i : mutable u32 = 0 in
  let more : mutable bool = true in
  let over : mutable bool = false in
  while more && i < 4096 decreases 4096 - i do
    (match yield k i with
     | Err _ -> (over <- true; more <- false)
     | Ok b ->
       if b >= 48 && b <= 57 then t <- t +| (b - 48)
       else if b = 41 then more <- false
       else if b = 40 && d > 0 then
         (frames_call d (d + 1) (frame sum);
          match sum k (d - 1) with
          | Ok inner -> t <- t +| inner
          | Err _ -> (over <- true; more <- false)));
    i <- i + 1
  done;
  if over then Err Cancelled else Ok t

let nest = type { deep : usize } where deep <= 64

let room (g : borrowed nest) : usize
  ensures result = 1536 + (g.deep + 1) * 512
= 1536 + (g.deep + 1) * 512

let apply (g : moved nest) (k : borrowed inout mutable yielder u32 u8) (x : moved u8) : u64 @frame(512)
  costs stack <= room g
= frames_within (g.deep + 1) (frame sum) 512;
  match sum k g.deep with | Ok t -> t | Err _ -> 0

(* Feeds it what has arrived, one piece at a time. *)
let nested_sum (first : borrowed [u8]) (second : borrowed [u8]) : u64
= match make_deep { deep = 16 } with
  | Err _ -> 0
  | Ok c ->
    let g : mutable = c in
    let total : mutable u64 = 0 in
    (if g.live then (match resume g 0 with | Yielded _ -> () | Done t -> total <- t));
    for i in 0 .. len first do
      if g.live then (match resume g first.[i] with | Yielded _ -> () | Done t -> total <- t)
    done;
    for i in 0 .. len second do
      if g.live then (match resume g second.[i] with | Yielded _ -> () | Done t -> total <- t)
    done;
    cancel g;
    total
```

What the proof guarantees:

- **Hostile input cannot overflow the stack.** `(` nests at most `deep` levels, since `sum`'s measure is `d`. The bound is part of the program, not a test of it.
- **Input ends safely anywhere.** When no more comes, `cancel` ends the parser and each level's `Err` arm runs.
- **`resume` is only called while the parser runs.** Leaving out `if g.live` is a failed goal.

A real parser is sent a buffer and not a byte, and asks again when it has read it all. Use a parser that is a state machine when its states are few and flat, as a line splitter's are.

## A pipeline { #pipeline }

Each stage is a coroutine with its state in its own locals, and one driver moves the values between them.

<!-- source: tests/std/Inputs/coro_patterns/pipeline.pia -->
<!-- untested: a module with an interface, which //tests/std:coro_patterns_test proves and runs -->
```ocaml
(* A pipeline of two coroutines: the driver hands each value of the first to
   the second. running_sum adds up the numbers below n, at most `most` of them. *)
module Patterns.Pipeline : Pipelines

import Pia.Mem.Alloc.Allocators
import Pia.Coro.Coroutines { yielder, make, resume, yield, cancel }
import Pia.Coro.Step.Steps { step }

interface Pipelines @abi(c) = sig
  let running_sum : (n : u64) -> (most : u64) -> u64
end

let running_sum (n : u64) (most : u64) : u64
= let source = let [n] (k : borrowed inout mutable yielder u64 u64) (x : moved u64) : u64 =>
    (let over : mutable bool = false in
     let i : mutable u64 = 0 in
     while i < n && over = false decreases n - i do
       (match yield k i with | Ok _ -> () | Err _ -> over <- true);
       i <- i + 1
     done;
     i) in
  let stage = let [most] (k : borrowed inout mutable yielder u64 u64) (x : moved u64) : u64 =>
    (let v : mutable u64 = x in
     let sum : mutable u64 = 0 in
     let over : mutable bool = false in
     let i : mutable u64 = 0 in
     while i < most && over = false decreases most - i do
       sum <- sum +| v;
       (match yield k sum with | Ok w -> v <- w | Err _ -> over <- true);
       i <- i + 1
     done;
     sum) in
  match make source with
  | Err _ -> 0
  | Ok a ->
    match make stage with
    | Err _ -> (cancel a; 0)
    | Ok b ->
      let from : mutable = a in
      let to : mutable = b in
      let last : mutable u64 = 0 in
      let left : mutable u64 = most in
      while from.live && to.live && left > 0 decreases left do
        (match resume from 0 with
         | Yielded v -> (match resume to v with | Yielded w -> last <- w | Done _ -> ())
         | Done _ -> ());
        left <- left - 1
      done;
      cancel from;
      cancel to;
      last
```

What the proof guarantees:

- **There is no queue to size.** Only one value is on its way at a time, so a source cannot run ahead of a slow stage, and nothing can deadlock: one thread runs all of it.
- **Every stage ends**, on every path: a coroutine that is not consumed is an error, so the source is cancelled where making the stage fails too.

A stage cannot own the stage before it yet ([#1866](https://github.com/pia-language/pia-lang/issues/1866)), so the driver joins them. Use a function call for a stage that keeps no state, and tasks with a bounded channel, when they land, for stages that should run at the same time.

## A lending generator { #lending }

`yield` moves a value out. `lend` hands over a view of the coroutine's own buffer, which it fills again for the next one.

<!-- source: tests/std/Inputs/coro_patterns/rows.pia -->
<!-- untested: a module with an interface, which //tests/std:coro_patterns_test proves and runs -->
```ocaml
(* A generator that lends one buffer again and again, where one that yielded
   the rows themselves would copy each. *)
module Patterns.Rows : Brightest

import Pia.Mem.Alloc.Allocators
import Pia.Coro.Coroutines { yielder, lent, make, next, lend, cancel }
import Pia.Coro.Step.Steps { step }

interface Brightest @abi(c) = sig
  let brightest : (rows : u32) -> u8
end

(* Fills one row at a time in its own buffer, and lends it. *)
let brightest (rows : u32) : u8
= let paint = let [rows] (k : borrowed inout mutable yielder (lent u8) u8) (x : moved u8) : u32 =>
    (let row : mutable [u8; 64] = zeros in
     let y : mutable u32 = 0 in
     let over : mutable bool = false in
     while y < rows && over = false decreases rows - y do
       for i in 0 .. 64 do row.[i] <- (y + i) % 251 done;
       (match lend k row with | Ok _ -> () | Err _ -> over <- true);
       y <- y + 1
     done;
     y) in
  match make paint with
  | Err _ -> 0
  | Ok c ->
    let g : mutable = c in
    let most : mutable u8 = 0 in
    let left : mutable u32 = rows in
    while g.live && left > 0 decreases left do
      (match next g 0 with
       | Yielded row -> for i in 0 .. len row.at do (if row.at.[i] > most then most <- row.at.[i]) done
       | Done _ -> ());
      left <- left - 1
    done;
    cancel g;
    most
```

What the proof guarantees:

- **The view is never stale.** `next` lends from `g`, so keeping a row past the next `next` or `cancel` is an error, and the coroutine does not write the buffer until it is resumed.
- **Reading it stays in bounds**, with `len row.at` as the only length that the consumer needs.

Use `yield` when the item is small, or when the consumer keeps it.
