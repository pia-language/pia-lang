# Coroutine patterns

Shapes that come up again and again with [`Pia.Coro`](library.md#pia-coro) and the [green threads](library.md#green-threads) of `Pia.Task.Fibre` and `Pia.Task.Crew`, each with an example that is proved and run by the repository's tests, what the proof gives you, and when to use something else. A coroutine here has a stack of its own, so it can stop at any depth of calls ([ADR 0119](adr/0119-coroutines-on-stacks-proved-big-enough.md)).

| You want to | Use |
| --- | --- |
| hand out the items of a recursive structure one at a time | [a generator over a recursion](#generator) |
| parse or decode input that arrives in pieces | [a parser that asks for input](#ask) |
| join steps that each keep a state of their own | [a pipeline](#pipeline) |
| hand out big items without copying each | [a lending generator](#lending) |
| cut input up in one function and act on it from deep in another | [both kinds together](#mixed) |
| split a job, and put the answers together | [scatter and gather](#scatter) |
| change a shared state only once everyone has read it | [epochs](#epochs) |
| wait until another task has done something | [an explicit wake-up](#handoff) |
| let one task own a state, and others ask it | [request and reply](#reply) |
| do many things at once with bounded memory | [fan out and in](#stages) |
| stop the others once one has the answer | [the first answer](#first) |
| give up on what takes too long, or slow down | [a time limit, and a pace](#limit) |
| serve connections with a fixed group of tasks | [leader and followers](#followers) |
| exchange results without ever waiting | [islands](#islands) |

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

Here the driver joins the stages. A stage can also own the one before it, resume it as it needs values and cancel it at its end; then only the last stage is seen from outside. Make such a stage with `make_owning source undo body`: its body takes `source` before the yielder, and `undo` cancels it if the stage itself is cancelled before it began. Use a function call for a stage that keeps no state, and tasks with a bounded channel (`Pia.Task.Crew.Chan`) for stages that should run at the same time.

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

## Both kinds together { #mixed }

A generator that only stops in its own body needs no stack: its state is a frame of a few words, inside the coroutine's own ([generators](tour.md#generators)). So let the flat part of the work be a stackless generator, here the one that cuts text into numbers, and keep the stack for the part that has to stop inside a call.

<!-- source: tests/std/Inputs/coro_patterns/mixed.pia -->
<!-- untested: a module with an interface, which //tests/std:coro_patterns_test proves and runs -->
```ocaml
(* Both kinds of coroutine: a stackless generator cuts the text into
   numbers, and a coroutine with a stack of its own adds them up and yields
   the sum of each line that ends from inside a function it calls. *)
module Patterns.Mixed : Mixes

import Pia.Mem.Alloc.Allocators
import Pia.Coro.Coroutines { yielder, make, resume, yield, cancel }
import Pia.Coro.Step.Steps { step }

interface Mixes @abi(c) = sig
  let line_sums : (text : borrowed [u8]) -> (sums : inout [u64]) -> usize
end

(* A number, or the last of its line, which is zero where a line ends with no
   number before it. *)
let token = type | Number of u32 | Last of u32

(* ASCII: 10 ends a line, 48 to 57 are the digits, and anything else ends a
   number. *)
let tokens (text : borrowed [u8]) : gen token
= let n : mutable u32 = 0 in
  for i in 0 .. len text invariant len yielded <= i do
    let b = text.[i] in
    if b >= 48 && b <= 57 then n <- (n % 100'000'000) * 10 + (b - 48)
    else
      (let found = n in
       n <- 0;
       if b = 10 then yield Last found
       else if found > 0 then yield Number found)
  done

(* Whether whoever reads the sums still does. *)
let ended (k : borrowed inout mutable yielder u64 u8) (sum : u64) : bool
= match yield k sum with | Ok _ -> false | Err _ -> true

let line_sums (text : borrowed [u8]) (sums : inout [u64]) : usize
= let body = let [borrowed text] (k : borrowed inout mutable yielder u64 u8) (x : moved u8) : u64 =>
    (let sum : mutable u64 = 0 in
     let over : mutable bool = false in
     for t in tokens text do
       if over = false then
         (match t with
          | Number n -> sum <- sum +| n
          | Last n -> (over <- ended k (sum +| n); sum <- 0))
     done;
     sum) in
  match make body with
  | Err _ -> 0
  | Ok c ->
    let g : mutable = c in
    let n : mutable usize = 0 in
    for i in 0 .. len sums invariant n <= i do
      if g.live then
        (match resume g 0 with
         | Yielded v -> (sums.[i] <- v; n <- i + 1)
         | Done _ -> ())
    done;
    cancel g;
    n
```

What the proof guarantees:

- **The text is only read.** Both the generator and the coroutine borrow it, and it stays lent until `cancel`.
- **The generator cannot outlive the loop that walks it**, so nothing of it is left when the coroutine is cancelled half way through a line.

Use the generator alone when the consumer can do its work in the body of the `for` loop.

## Scatter and gather { #scatter }

Each part of the job goes to a green thread, `spawn` lends it its share of the input, and `join` gives its answer. The parts take turns on one OS thread, so this is for parts that wait, or that must let others run, and does not make a computation faster.

<!-- source: tests/std/Inputs/coro_patterns/scatter.pia -->
<!-- untested: a module with an interface, which //tests/std:coro_patterns_test proves and runs -->
```ocaml
(* Scatter and gather: a green thread for each half of the rows, each letting
   the others run as it goes, and the answers put together at the end. *)
module Patterns.Scatter : Scatters

import Pia.Mem.Alloc.Allocators
import Pia.Task.Fibre.Fibres { fibre, run, spawn, join, rest }

interface Scatters @abi(c) = sig
  let largest_of : (xs : [u32]) -> u32
end

let largest (k : borrowed inout mutable fibre) (xs : borrowed [u32]) : u32
= let most : mutable u32 = 0 in
  for i in 0 .. len xs do
    (if most < xs.[i] then most <- xs.[i]);
    if i % 64 = 63 then rest k
  done;
  most

let both (k : borrowed inout mutable fibre) (xs : borrowed [u32]) : u32
= let half = len xs / 2 in
  let low = xs.[0 .. half] in
  let high = xs.[half .. len xs] in
  match spawn (let [borrowed low] (k : borrowed inout mutable fibre) : u32 => largest k low) with
  | Err _ -> largest k xs
  | Ok other ->
    let b = largest k high in
    let a = join k other in
    if a < b then b else a

let largest_of (xs : [u32]) : u32
= match run (let [borrowed xs] (k : borrowed inout mutable fibre) : u32 => both k xs) with
  | Err _ -> 0
  | Ok most -> most
```

What the proof guarantees:

- **Nobody writes the rows while a green thread reads them.** What its body borrows stays lent until `join`.
- **No green thread is left behind.** Its handle is `@linear`, so a path that does not join it is an error.
- **Running out of memory is a case to handle.** `spawn` allocates one block, and here its `Err` does the whole job in place.

Use [`Pia.Exec`](library.md#fork-and-join) for a computation that should use every core.

## Epochs { #epochs }

A game's players, or the cells of a simulation, act on one shared state in rounds. In each round everyone reads the same state, and it changes only after the last of them has finished. What each one wants to do is its result, and one piece of code applies them all, in an order of its own.

<!-- source: tests/std/Inputs/coro_patterns/epochs.pia -->
<!-- untested: a module with an interface, which //tests/std:coro_patterns_test proves and runs -->
```ocaml
(* Epochs over a shared state: in each round both players choose what to do
   from the same state, which nobody writes meanwhile, and the state changes
   once both have chosen. *)
module Patterns.Epochs : Rounds

import Pia.Mem.Alloc.Allocators
import Pia.Task.Fibre.Fibres { fibre, run, spawn, join, rest }

interface Rounds @abi(c) = sig
  let fight : (first : u32) -> (second : u32) -> (rounds : u8) -> u32
end

(* How hard player `who` hits: a quarter of their health, chosen after a few
   steps that let the others run. *)
let act (k : borrowed inout mutable fibre) (health : borrowed [u32]) (who : usize) : u32
= for i in 0 .. 3 do rest k done;
  if who < len health then health.[who] / 4 + 1 else 0

(* One round, or false when there is no memory for the other player. *)
let round (k : borrowed inout mutable fibre) (health : borrowed inout mutable [u32]) : bool
  requires len health = 2
= let now = health.[0 .. 2] in
  match spawn (let [borrowed now] (k : borrowed inout mutable fibre) : u32 => act k now 1) with
  | Err _ -> false
  | Ok other ->
    let given = act k now 0 in
    let taken = join k other in
    health.[0] <- health.[0] -| taken;
    health.[1] <- health.[1] -| given;
    true

(* What the first player has left after the rounds. *)
let left (k : borrowed inout mutable fibre) (first : u32) (second : u32) (rounds : u8) : u32
= let health : mutable [u32; 2] = [first; second] in
  let ok : mutable bool = true in
  for r in 0 .. rounds do (if ok then ok <- round k health) done;
  health.[0]

let fight (first : u32) (second : u32) (rounds : u8) : u32
= match run (let [first, second, rounds] (k : borrowed inout mutable fibre) : u32 => left k first second rounds) with
  | Err _ -> 0
  | Ok health -> health
```

What the proof guarantees:

- **Everyone in a round sees the same state.** Moving a write to `health` above the `join` is an error: "'health' is lent to 'other', so nobody writes it until 'other' is consumed".
- **The order they ran in does not matter.** Nobody writes anything that another reads, so the round's result depends only on the state it began with.

A player whose action takes several rounds keeps what is left of it in the state, not on a stack, since what a green thread borrows ends with the round.

## An explicit wake-up { #handoff }

From here on the tasks run on several OS threads ([`Pia.Task.Crew`](library.md#green-threads-on-several-os-threads)), so two of them may run at the same moment. Here one waits for what another does. An `event` is a flag that a task can wait for: `until` returns once it is set, at once if it is already, and `set` lets everyone who waits go on. A task that waits costs nothing until then, where a loop around `rest` would run each time round.

<!-- source: tests/std/Inputs/coro_patterns/handoff.pia -->
<!-- untested: a module with an interface, which //tests/std:coro_patterns_test proves and runs -->
```ocaml
(* An explicit wake-up: one task hands numbers to another through a place for
   one. Each waits for an event that the other sets, so they take turns. *)
module Patterns.Handoff : Handoffs

import Pia.Mem.Alloc.Allocators
import Pia.Task.Crew.Crews { hand, run, spawn, join }
import Pia.Task.Crew.Lock.Locks { mutex, mutex_of, into_inner }
import Pia.Task.Crew.Signal.Signals as S { event, make_event, set, clear, until }

interface Handoffs @abi(c) = sig
  (** The sum of the numbers from 1 to `n`, as the one that takes them adds them up. *)
  let handed : (n : u8) -> u32
end

(* The place, and what its two sides wait for. *)
let place = type { spot : mutex u32; room : event; full : event } @linear

let put (k : borrowed inout mutable hand) (p : borrowed place) (x : u32) : unit
= until k p.room;
  clear p.room;
  Pia.Task.Crew.Lock.lock k p.spot (let [x] (it : inout mutable u32) : unit => it <- x);
  set k p.full

let take (k : borrowed inout mutable hand) (p : borrowed place) : u32
= until k p.full;
  clear p.full;
  let x = Pia.Task.Crew.Lock.lock k p.spot (let (it : inout mutable u32) : u32 => it) in
  set k p.room;
  x

let gives (k : borrowed inout mutable hand) (p : borrowed place) (n : u8) : unit
= for i in 0 .. n do put k p (i + 1) done

let takes (k : borrowed inout mutable hand) (p : borrowed place) (n : u8) : u32
= set k p.room;
  match spawn k (let [borrowed p, n] (k : borrowed inout mutable hand) : unit => gives k p n) with
  | Err _ -> 0
  | Ok other ->
    let sum : mutable u32 = 0 in
    for i in 0 .. n do sum <- sum +| take k p done;
    join k other;
    sum

let events () : result (event, event) Pia.Mem.Alloc.oom
= match make_event with
  | Err e -> Err e
  | Ok a -> (match make_event with | Err e -> (S.close a; Err e) | Ok b -> Ok (a, b))

let both (k : borrowed inout mutable hand) (n : u8) : u32
= match events () with
  | Err _ -> 0
  | Ok (room, full) ->
    match mutex_of 0u32 with
    | Err _ -> (S.close room; S.close full; 0)
    | Ok spot ->
      let p = { spot = spot; room = room; full = full } in
      let sum = takes k p n in
      let { spot = s; room = r; full = f } = p in
      let _ = into_inner s in
      S.close r;
      S.close f;
      sum

let handed (n : u8) : u32
= match run 2 (let [n] (k : borrowed inout mutable hand) : u32 => both k n) with
  | Err _ -> 0
  | Ok sum -> sum
```

What the proof guarantees:

- **No wake-up is lost.** `until` looks at the event and stands in line under one lock, so a `set` that comes between the two is seen.
- **The number is never read while it is written.** It lies behind a `mutex`, whose data is reached only by the function that `lock` runs.
- **The place outlives both sides.** The task that puts borrows it, and closing an event that a task may still use is an error.

The proof does not show that a wake-up comes. If every task waits for another, none goes on and the program does not end. This is the building block that the next patterns save you from: use a channel to hand values over, a `promise` for one answer, a `barrier` for a round that everyone has to finish, and `join` to wait for a task's end.

## Request and reply { #reply }

One task owns a state that others want to use. They do not lock it: each sends a request, with a promise of an answer in it, and waits for the other half of the promise.

<!-- source: tests/std/Inputs/coro_patterns/reply.pia -->
<!-- untested: a module with an interface, which //tests/std:coro_patterns_test proves and runs -->
```ocaml
(* Request and reply: a task that owns a table answers those who ask. Each
   request brings the promise that its answer keeps, so the answer goes to the
   one who asked, and a request that is dropped unanswered does not compile. *)
module Patterns.Reply : Replies

import Pia.Mem.Alloc.Allocators
import Pia.Task.Crew.Crews { hand, run, spawn, join }
import Pia.Task.Crew.Chan.Chans as C { sender, receiver, send, recv }
import Pia.Task.Crew.Promise.Promises { promise, future, make_promise, keep, take }

interface Replies @abi(c) = sig
  (** The sum of what the owner says when it is told to add each of `1 .. n` to its total and to say what that is then. *)
  let ask_all : (n : u8) -> u64
end

let request = type { add : u64; answer : promise u64 } @linear

(* The owner of the total, which no lock guards. It ends once nobody can ask. *)
let own (k : borrowed inout mutable hand) (asked : moved receiver request) : unit
= let total : mutable u64 = 0 in
  let left : mutable u64 = max u64 in
  while left > 0
    decreases left
  do
    left <- left - 1;
    match recv k asked with
    | Err _ -> left <- 0
    | Ok r ->
      let { add = more; answer } = r in
      total <- total +| more;
      keep k answer total
  done;
  C.close_with k asked (let [borrowed k] (r : moved request) : unit =>
    (let { add = _; answer } = r in keep k answer 0))

let ask (k : borrowed inout mutable hand) (owner : borrowed sender request) (x : u64) : u64
= match make_promise<u64> with
  | Err _ -> 0
  | Ok made ->
    let { promise = answer; future = said } = made in
    let r : request = { add = x; answer = answer } in
    (match send k owner r with
     | Ok -> ()
     | Err back -> (let { add = _; answer = unkept } = back in keep k unkept 0));
    take k said

let ask_each (k : borrowed inout mutable hand) (owner : moved sender request) (n : u8) : u64
= let sum : mutable u64 = 0 in
  for x in 0 .. n do sum <- sum +| ask k owner (x + 1) done;
  C.close k owner;
  sum

let both (k : borrowed inout mutable hand) (n : u8) : u64
= match C.make<request> 4 with
  | Err _ -> 0
  | Ok made ->
    let { tx; rx } = made in
    match spawn k (let [moved rx] (k : borrowed inout mutable hand) : unit => own k rx) with
    | Err body -> (C.close k tx; body k; 0)
    | Ok owner ->
      let sum = ask_each k tx n in
      join k owner;
      sum

let ask_all (n : u8) : u64
= match run 2 (let [n] (k : borrowed inout mutable hand) : u64 => both k n) with
  | Err _ -> 0
  | Ok sum -> sum
```

What the proof guarantees:

- **Every request is answered.** A `promise` is `@linear`, so a path that forgets one is an error, also where the owner ends with requests still in the channel. `close_with` gives those back one at a time, where `close` would have to drop them.
- **Only the owner touches the state**: it is a local variable of its body.
- **The answer goes to the one who asked.** Each request holds its own promise, so answers cannot be mixed up, in whatever order they come.

Use a [`mutex`](library.md#green-threads-on-several-os-threads) when the work on the state is a few steps and never waits. An owner is worth its two switches for each request when it has to wait in the middle, for a socket or a disk, or when the state must be changed in the order of the requests.

## Fan out and in { #stages }

One task gives out the work, several do it at the same time, and one puts the results together. Two numbers bound the memory that this takes: how many tasks the scope lets run at once, and how many results the channel holds.

<!-- source: tests/std/Inputs/coro_patterns/stages.pia -->
<!-- untested: a module with an interface, which //tests/std:coro_patterns_test proves and runs -->
```ocaml
(* Fan out and in: one task hands each number to a task of its own, at most
   four at a time, and all of them send what they made to one that adds it up.
   The channel has room for eight, so those that get ahead wait. *)
module Patterns.Stages : Stages

import Pia.Mem.Alloc.Allocators
import Pia.Task.Crew.Crews { hand, run, spawn, join }
import Pia.Task.Crew.Chan.Chans as C { sender, receiver, send, recv }
import Pia.Task.Crew.Scope.Scopes as S { scope }

interface Stages @abi(c) = sig
  (** The sum of the squares of `0 .. n`. *)
  let sum_of_squares : (n : u16) -> u64
end

let square (k : borrowed inout mutable hand) (x : u16) (sums : borrowed sender u64) : unit
= let y : u64 = x in
  match send k sums (y * y) with | Ok -> () | Err _ -> ()

let hand_out (k : borrowed inout mutable hand) (n : u16) (sums : moved sender u64) : unit
= (match S.make_bounded 4 with
   | Err _ -> for x in 0 .. n do square k x sums done
   | Ok made ->
     let s : mutable scope = made in
     for x in 0 .. n do
       match S.start k s (let [x, borrowed sums] (k : borrowed inout mutable hand) : unit => square k x sums) with
       | Ok -> ()
       | Err _ -> square k x sums
     done;
     S.close k s);
  C.close k sums

let add_up (k : borrowed inout mutable hand) (squares : moved receiver u64) : u64
= let sum : mutable u64 = 0 in
  let left : mutable u64 = max u64 in
  while left > 0
    decreases left
  do
    left <- left - 1;
    match recv k squares with
    | Ok x -> sum <- sum +| x
    | Err _ -> left <- 0
  done;
  C.close k squares;
  sum

let both (k : borrowed inout mutable hand) (n : u16) : u64
= match C.make<u64> 8 with
  | Err _ -> 0
  | Ok made ->
    let { tx; rx } = made in
    match spawn k (let [n, moved tx] (k : borrowed inout mutable hand) : unit => hand_out k n tx) with
    | Err body -> (C.close k rx; body k; 0)
    | Ok h ->
      let sum = add_up k rx in
      join k h;
      sum

let sum_of_squares (n : u16) : u64
= match run 4 (let [n] (k : borrowed inout mutable hand) : u64 => both k n) with
  | Err _ -> 0
  | Ok sum -> sum
```

What the proof guarantees:

- **Nobody runs ahead.** `start` waits while four tasks run, and `send` waits while the channel is full. So a slow reader slows down the workers, and they slow down the one who gives out the work: backpressure all the way, with no code for it.
- **The reader learns when all is done.** `recv` gives `Err Closed` once every sender is closed, and a sender that is never closed is an error.
- **No task outlives the scope.** What the tasks borrow, here the sender, stays lent until `close`, which waits for them all.

This is a worker pool too: a task is cheap enough to start one for each item, so the pool is just the bound of `make_bounded`. Send the result with the number of its item if the order matters. For a computation on arrays with no waiting in it, use [`spread`](concurrency.md) or [`Pia.Exec`](library.md#fork-and-join), which cost less for each item.

## The first answer { #first }

Several tasks look for the same thing, and when one has it the others can stop. An event says so, and each task asks now and then whether it is set.

<!-- source: tests/std/Inputs/coro_patterns/first.pia -->
<!-- untested: a module with an interface, which //tests/std:coro_patterns_test proves and runs -->
```ocaml
(* The first answer ends the search: each task looks through a share of the
   numbers, and one that finds what they look for says so, which the others see
   the next time they ask. *)
module Patterns.First : Firsts

import Pia.Mem.Alloc.Allocators
import Pia.Task.Crew.Crews { hand, run, rest }
import Pia.Task.Crew.Scope.Scopes as S { scope }
import Pia.Task.Crew.Signal.Signals { event, make_event, set, is_set, close }

interface Firsts @abi(c) = sig
  (** Whether one of `xs` is `x`. *)
  let some_is : (xs : [u32]) -> (x : u32) -> bool
end

let look (k : borrowed inout mutable hand) (xs : borrowed [u32]) (x : u32) (found : borrowed event) : unit
= let i : mutable usize = 0 in
  while i < len xs
    decreases len xs - i
  do
    (if xs.[i] = x then set k found);
    i <- i + 1;
    if i % 1024 = 0 then
      (if is_set found then i <- len xs else rest k)
  done

let search (k : borrowed inout mutable hand) (xs : borrowed [u32]) (x : u32) (found : borrowed event) : unit
= match S.make with
  | Err _ -> look k xs x found
  | Ok made ->
    let s : mutable scope = made in
    let share = len xs / 8 + 1 in
    for i in 0 .. 8 do
      let lo = if i * share < len xs then i * share else len xs in
      let hi = if len xs - lo > share then lo + share else len xs in
      let part = xs.[lo .. hi] in
      match S.start k s (let [borrowed part, x, borrowed found] (k : borrowed inout mutable hand) : unit => look k part x found) with
      | Ok -> ()
      | Err _ -> look k part x found
    done;
    S.close k s

let find (k : borrowed inout mutable hand) (xs : borrowed [u32]) (x : u32) : bool
= match make_event with
  | Err _ -> false
  | Ok found ->
    search k xs x found;
    let yes = is_set found in
    close found;
    yes

let some_is (xs : [u32]) (x : u32) : bool
= match run 4 (let [borrowed xs, x] (k : borrowed inout mutable hand) : bool => find k xs x) with
  | Err _ -> false
  | Ok yes -> yes
```

What the proof guarantees:

- **A task stops only where it says so.** Nothing ends a task from outside, so it can never leave a lock held or a file open.
- **The input stays readable until the last one has ended**, also those that are still at work when the answer is known, since `close` on the scope waits for them.

The number of steps between two looks is a choice: more of them cost less, and fewer end the search sooner. Tasks that wait for a socket and not for the processor are stopped with [`stop`](library.md#green-threads-on-several-os-threads), which makes their waits return `Err Stopped`. A coroutine of `Pia.Coro` that nobody needs any more is ended with `cancel`.

## A time limit, and a pace { #limit }

`limit_to` gives a stream a number of nanoseconds for each wait from then on, and a `read` that takes longer returns an error. `sleep` keeps a pace: at most one message for each rest.

<!-- source: tests/std/Inputs/coro_patterns/limit.pia -->
<!-- untested: a module with an interface, which //tests/std:coro_patterns_test proves and runs -->
```ocaml
(* A time limit: a task reads what another sends, and gives up when nothing has
   come for a while. The other one keeps a pace: it rests between two sends. *)
module Patterns.Limit : Limits

import Pia.Mem.Alloc.Allocators
import Pia.Task.Crew.Crews { hand, run, spawn, join }
import Pia.Task.Crew.Io.Ios { stream, pair, read, write_all, limit_to, sleep, close }

interface Limits @abi(c) = sig
  (** How many of `n` bytes, sent `pace` nanoseconds apart, come before `most` nanoseconds go by with none. *)
  let heard : (n : u8) -> (pace : u64) -> (most : u64) -> u64
end

let speak (k : borrowed inout mutable hand) (s : moved stream) (n : u8) (pace : u64) : unit
= let one : [u8; 1] = [1] in
  for i in 0 .. n do
    (match sleep k pace with | Ok -> () | Err _ -> ());
    match write_all k s one with | Ok -> () | Err _ -> ()
  done;
  close k s

let listen_to (k : borrowed inout mutable hand) (s : moved stream) (most : u64) : u64
= let buf : mutable [u8; 64] = zeros in
  let sum : mutable u64 = 0 in
  let left : mutable u64 = max u64 in
  while left > 0
    decreases left
  do
    left <- left - 1;
    (match limit_to k s most with | Ok -> () | Err _ -> left <- 0);
    match read k s buf with
    | Err _ -> left <- 0
    | Ok n -> if n = 0 then left <- 0 else sum <- sum +| n
  done;
  close k s;
  sum

let both (k : borrowed inout mutable hand) (n : u8) (pace : u64) (most : u64) : u64
= match pair k with
  | Err _ -> 0
  | Ok two ->
    let { a; b } = two in
    match spawn k (let [n, pace, moved b] (k : borrowed inout mutable hand) : unit => speak k b n pace) with
    | Err body -> (body k; listen_to k a most)
    | Ok other ->
      let sum = listen_to k a most in
      join k other;
      sum

let heard (n : u8) (pace : u64) (most : u64) : u64
= match run 2 (let [n, pace, most] (k : borrowed inout mutable hand) : u64 => both k n pace most) with
  | Err _ -> 0
  | Ok sum -> sum
```

What the proof guarantees:

- **The stream is closed on every path**, also after a limit has passed: a `stream` is `@linear`.
- **A read that gave up has written nothing** that the caller could take for data, since only `Ok n` says how many bytes came.

To let several tasks share one rate, give each a permit of a `semaphore` that one task fills at the pace you want. The limits are about time, so no proof is about them: that they are kept depends on the machine.

## Leader and followers { #followers }

A server's tasks all do the same: wait for a connection, answer it, wait again. Nobody hands out connections. The one at the head of the line, the leader, has the next, and as it goes to answer it another takes its place.

<!-- source: tests/std/Inputs/coro_patterns/followers.pia -->
<!-- untested: a module with an interface, which //tests/std:coro_patterns_test proves and runs -->
```ocaml
(* Leader and followers: every task of the group does the same, and no one
   hands out the work. One waits for the next connection, and when it has one,
   another takes its place at the listener while it answers. *)
module Patterns.Followers : Followers

import Pia.Mem.Alloc.Allocators
import Pia.Sys.Net.Net { address, host }
import Pia.Task.Crew.Crews { hand, run }
import Pia.Task.Crew.Scope.Scopes as S { scope }
import Pia.Task.Crew.Io.Ios { stream, listener, listen, address_of, accept, connect, read, write_all, stop, close }

interface Followers @abi(c) = sig
  (** Asks a group of `members` tasks `n` times, each time on a new connection, and gives how many answers were right. *)
  let answers : (members : u8) -> (n : u16) -> u32
end

(* Sends back one more than the byte that came. *)
let answer (k : borrowed inout mutable hand) (s : moved stream) : unit
= let buf : mutable [u8; 1] = zeros in
  (match read k s buf with
   | Err _ -> ()
   | Ok _ ->
     buf.[0] <- buf.[0] +| 1;
     match write_all k s buf with | Ok -> () | Err _ -> ());
  close k s

(* One of the group, until the listener is stopped. *)
let serve (k : borrowed inout mutable hand) (l : borrowed listener) : unit
= let left : mutable u64 = max u64 in
  while left > 0
    decreases left
  do
    left <- left - 1;
    match accept k l with
    | Ok s -> answer k s
    | Err _ -> left <- 0
  done

let ask (k : borrowed inout mutable hand) (at : address) (x : u8) : bool
= match connect k at 0 with
  | Err _ -> false
  | Ok s ->
    let buf : mutable [u8; 1] = [x] in
    let right =
      (match write_all k s buf with
       | Err _ -> false
       | Ok ->
         match read k s buf with
         | Err _ -> false
         | Ok n -> n = 1 && buf.[0] = x +| 1) in
    close k s;
    right

let ask_all (k : borrowed inout mutable hand) (l : borrowed listener) (n : u16) : u32
= let right : mutable u32 = 0 in
  (match address_of l with
   | Err _ -> ()
   | Ok at -> for i in 0 .. n do (if ask k at (i % 200) then right <- right +| 1) done);
  right

let group (k : borrowed inout mutable hand) (l : borrowed listener) (members : u8) (n : u16) : u32
= match S.make with
  | Err _ -> 0
  | Ok made ->
    let s : mutable scope = made in
    let started : mutable bool = true in
    for i in 0 .. members do
      match S.start k s (let [borrowed l] (k : borrowed inout mutable hand) : unit => serve k l) with
      | Ok -> ()
      | Err _ -> started <- false
    done;
    let right = if started then ask_all k l n else 0 in
    stop k l;
    S.close k s;
    right

let both (k : borrowed inout mutable hand) (members : u8) (n : u16) : u32
= match listen k { host = V4 0x7F00'0001; port = 0 } 64 with
  | Err _ -> 0
  | Ok l ->
    let right = group k l members n in
    close k l;
    right

let answers (members : u8) (n : u16) : u32
= match run 4 (let [members, n] (k : borrowed inout mutable hand) : u32 => both k members n) with
  | Err _ -> 0
  | Ok right -> right
```

What the proof guarantees:

- **The listener outlives the group**: it is lent to each task until the scope is closed.
- **Every connection is closed**, whatever became of it, since `answer` owns its stream.

A connection stays with one task, and so with one processor's caches, and is not passed through a queue. It also bounds the server: with `members` tasks, no more connections than that are served at once and the rest wait in the listener. Start a task for each connection in a scope instead when connections stay open for long.

## Islands { #islands }

Each task works on a state of its own and now and then tells its neighbour what it has found, as in a genetic algorithm with migration. No task ever waits for another: `offer` gives the value back if the neighbour's channel is full, and `poll` says so if there is nothing to receive.

<!-- source: tests/std/Inputs/coro_patterns/islands.pia -->
<!-- untested: a module with an interface, which //tests/std:coro_patterns_test proves and runs -->
```ocaml
(* Islands: each task improves a number of its own, and now and then offers its
   best to its neighbour. No island ever waits for another: a neighbour that is
   behind misses an offer, and one that has none goes on with its own. So a
   ring of them, where each would wait for the next, cannot get stuck. *)
module Patterns.Islands : Archipelago

import Pia.Mem.Alloc.Allocators
import Pia.Task.Crew.Crews { hand, run, spawn, join }
import Pia.Task.Crew.Chan.Chans as C { sender, receiver, offer, poll }

interface Archipelago @abi(c) = sig
  (** The best of two islands that start from `a` and `b`, after `rounds`. *)
  let best_of : (a : u32) -> (b : u32) -> (rounds : u16) -> u32
end

(* One step of a search that would be long, towards a multiple of 1,000. *)
let improve (x : u32) : u32 = if x % 1000 = 0 then x else x +| 1

let larger (a : u32) (b : u32) : u32 = if a < b then b else a

let live (k : borrowed inout mutable hand) (start : u32) (rounds : u16) (next : moved sender u32) (last : moved receiver u32) : u32
= let best : mutable u32 = start in
  for i in 0 .. rounds do
    best <- improve best;
    if i % 16 = 15 then
      ((match offer k next best with | Ok -> () | Err _ -> ());
       (match poll k last with | Ok x -> best <- larger best x | Err _ -> ());
       Pia.Task.Crew.rest k)
  done;
  C.close k next;
  C.close k last;
  best

let settle (k : borrowed inout mutable hand) (a : u32) (b : u32) (rounds : u16) (there : moved C.ends u32) (back : moved C.ends u32) : u32
= let { tx = to_b; rx = from_a } = there in
  let { tx = to_a; rx = from_b } = back in
  match spawn k (let [b, rounds, moved to_a, moved from_a] (k : borrowed inout mutable hand) : u32 => live k b rounds to_a from_a) with
  | Err body ->
    let x = live k a rounds to_b from_b in
    larger x (body k)
  | Ok other ->
    let x = live k a rounds to_b from_b in
    larger x (join k other)

let ring (k : borrowed inout mutable hand) (a : u32) (b : u32) (rounds : u16) : u32
= match C.make<u32> 1 with
  | Err _ -> larger a b
  | Ok there ->
    match C.make<u32> 1 with
    | Err _ -> (let { tx; rx } = there in C.close k tx; C.close k rx; larger a b)
    | Ok back -> settle k a b rounds there back

let best_of (a : u32) (b : u32) (rounds : u16) : u32
= match run 2 (let [a, b, rounds] (k : borrowed inout mutable hand) : u32 => ring k a b rounds) with
  | Err _ -> larger a b
  | Ok x -> x
```

What the proof guarantees:

- **A ring of tasks cannot get stuck**, since none of them waits. With `send` and `recv` in their place, each could wait for the next.
- **Each island's state is its own.** Only the values that are sent are seen by another, and a value that cannot be sent to another thread is an error.

What each island receives depends on when it ran, so two runs may differ. Here the result does not, as the best of all is taken at the end. Use [epochs](#epochs) when each run has to give the same.
