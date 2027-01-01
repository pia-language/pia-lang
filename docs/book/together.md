# Several things at once

The pump runs while somebody has a shower. In the program of this book they have taken turns so far, and that was a simplification. Real controllers do several things at once, and some of the worst bugs live there. They appear when two things happen in an unlucky order, perhaps once a month, and they are gone when you look. This chapter shows the ways Pia has of doing things at the same time, and what it proves so that the order can't hurt you.

## The same thing for every tank

It rains, and every tank in town gets 10 litres. With a `for` loop you would visit one tank after the other. They have nothing to do with each other, so why not do them all at the same time?

<!-- example: rain.pia -->
```ocaml
let litres = int{0..1000}

let rain (tanks : borrowed inout mutable [litres]) : unit =
  spread i in 0 .. len tanks do
    if tanks.[i] <= 990 then tanks.[i] <- tanks.[i] + 10 else tanks.[i] <- 1000
  done
```

`spread` is a loop whose rounds run at the same time, on as many processors as the machine has. Nobody says which round comes first.

That is safe only if no round touches what another one writes. Here is one where they do. Neighbouring tanks are joined by a pipe, and each one evens out with the tank before it:

<!-- example: race.pia -->
<!-- expect: fail -->
```ocaml
let litres = int{0..1000}

let even_out (tanks : borrowed inout mutable [litres]) : unit
  requires len tanks >= 2
= spread i in 1 .. len tanks do
    tanks.[i] <- (tanks.[i - 1] + tanks.[i]) / 2
  done
```

```console
$ piac --verify race.pia
...
race.pia:6:19: failed: the iteration owns the cell it reads in 'tanks' (c = i)
...
```

The full report names two rounds that meet, and the tank they meet at. Say that round 5 reads tank 4. Has round 4 evened it out by then, or not? It depends on which processor was faster, so the answer may change from one run to the next. This is called a *data race*. Pia gives each round its own cell of the array, the one with its number, and this round reads somebody else's.

The repair is to read from one array and write to another. Nobody writes `before` while the loop runs, so every round may read all of it:

<!-- example: even.pia -->
```ocaml
let litres = int{0..1000}

let even_out (before : [litres]) (after : borrowed inout mutable [litres]) : unit
  requires len before >= 2 && len after = len before
= after.[0] <- before.[0];
  spread i in 1 .. len before do
    after.[i] <- (before.[i - 1] + before.[i]) / 2
  done
```

## Waiting without standing still

Much of what a controller does is waiting: for a sensor to answer, or for a minute to pass. While one part waits, another could work. A function that may stop in the middle and go on later is marked `@suspends`, and the program runs such functions as *tasks*:

<!-- example: tasks.pia -->
<!-- flags: --iface-path=$(piac --library-dir) -->
```ocaml
import Pia.Task.Tasks { pause, run, spawn, join }

let litres = int{0..1000}

let lowest (street : borrowed [litres]) : litres @suspends
  ensures forall (k in 0 .. len street). result <= street.[k]
= let low : mutable litres = 1000 in
  for i in 0 .. len street
    invariant forall (k in 0 .. i). low <= street.[k]
  do
    (if street.[i] < low then low <- street.[i]);
    wait pause
  done;
  low

let lowest_of_two (north : borrowed [litres]) (south : borrowed [litres]) : litres @suspends
  ensures forall (k in 0 .. len north). result <= north.[k]
  ensures forall (k in 0 .. len south). result <= south.[k]
= match spawn (lowest north) with
  | Ok other ->
    let s = wait (lowest south) in
    let n = wait (join other) in
    if n < s then n else s
  | Err first ->
    let n = run first in
    let s = wait (lowest south) in
    if n < s then n else s
```

`wait pause` is a place where `lowest` stops and lets others have a turn. In a real program it would wait for the next sensor there. `wait (lowest south)` runs `lowest` to its end, and gives others a turn whenever it stops.

`spawn` starts a task that runs beside this one. It needs memory to do so, and when there is none it hands the task back, in `Err first`, for you to run on the spot. `join` waits until the task has ended, and gives you its result.

See what the proof has to work with. `lowest_of_two` promises something about both streets, and it knows it from the contract of `lowest`, as if it had called the function twice. Who ran when doesn't come into it.

What if somebody changes a street while a task is still looking at it?

<!-- example: lent.pia -->
<!-- flags: --iface-path=$(piac --library-dir) -->
<!-- expect: fail -->
```ocaml
import Pia.Task.Tasks { pause, run, spawn, join }

let litres = int{0..1000}

let lowest (street : borrowed [litres]) : litres @suspends
= let low : mutable litres = 1000 in
  for i in 0 .. len street do
    (if street.[i] < low then low <- street.[i]);
    wait pause
  done;
  low

let check (street : borrowed inout mutable [litres]) : litres @suspends
  requires len street > 0
= match spawn (lowest street) with
  | Ok other ->
    street.[0] <- 0;
    wait (join other)
  | Err first -> run first
```

```console
$ piac --verify --iface-path=$(piac --library-dir) lent.pia
lent.pia:17:5: error: 'street' is lent to 'other', so nobody writes it until 'other' is consumed: a task that reads it runs beside this one
...
```

This is lending, as in [Who owns a value](owners.md). The street is lent to the task until you join it, and while something is lent to be read, nobody writes it. The handle `other` is `@linear`, too. You can't forget to join a task, so none is left running when you think everything has stopped.

## Sending things

Two tasks that run side by side often have something to tell each other. The sensor has readings, and the controller wants them as they come. A *channel* is a pipe for values, with an end to send and an end to receive:

<!-- example: channel.pia -->
<!-- flags: --iface-path=$(piac --library-dir) -->
```ocaml
import Pia.Task.Tasks { run, spawn, join }
import Pia.Chan.Chans { make, send, recv, close, sender, receiver }

let litres = int{0..1000}

let report (outlet : moved sender litres) (readings : borrowed [litres]) : unit @suspends
= let listening : mutable bool = true in
  for i in 0 .. len readings do
    if listening then
      (match wait (send outlet readings.[i]) with
       | Ok -> ()
       | Err _ -> listening <- false)
  done;
  close outlet

let count_full (inlet : moved receiver litres) : u32 @suspends
= let full : mutable u32 = 0 in
  let more : mutable bool = true in
  for i in 0 .. 1'000 do
    if more then
      (match wait (recv inlet) with
       | Ok level -> if level = 1000 then full <- full +| 1
       | Err _ -> more <- false)
  done;
  close inlet;
  full

let day (readings : borrowed [litres]) : u32 @suspends
= match make<litres> 4 with
  | Err _ -> 0
  | Ok { tx; rx } ->
    match spawn (report tx readings) with
    | Err late -> (close rx; run late; 0)
    | Ok sensor ->
      let full = wait (count_full rx) in
      wait (join sensor);
      full
```

The channel has room for 4 values. When it is full, `send` waits, and when it is empty, `recv` does. So neither side can run away from the other.

Each side also hears when the other has gone. When the sensor closes its end and everything it sent has arrived, `recv` returns an error, and the controller knows that the day is over. The two ends are `@linear`, like the valve, so neither side can walk away and leave the other waiting for ever.

What you send is no longer yours. If a reading were something big, with memory of its own, the receiver would own it from then on, and the sender couldn't touch it. That is why tasks that talk through a channel don't race.

## One tank, two hands

Sometimes several tasks really have to change the same thing. The pump fills the tank and the tap draws from it, whenever either of them likes. Then you need a *lock*, which lets one of them in at a time:

<!-- example: lock.pia -->
<!-- flags: --iface-path=$(piac --library-dir) -->
```ocaml
import Pia.Task.Tasks { spawn, join, run }
import Pia.Sync.Locks { mutex, mutex_of, lock, into_inner }

let tank = type { level : int{0..1000}; room : int{0..1000} }
  where level + room = 1000

let fill (t : borrowed mutex tank) (inflow : int{1..50}) : bool @suspends
= wait (lock t (let [inflow] (now : inout mutable tank) : bool =>
    if inflow <= now.room then
      (now <- { level = now.level + inflow; room = now.room - inflow }; true)
    else false))

let draw (t : borrowed mutex tank) (outflow : int{1..50}) : bool @suspends
= wait (lock t (let [outflow] (now : inout mutable tank) : bool =>
    if outflow <= now.level then
      (now <- { level = now.level - outflow; room = now.room + outflow }; true)
    else false))

let minute (t : borrowed mutex tank) : unit @suspends
= match spawn (fill t 30) with
  | Ok pump ->
    let drawn = wait (draw t 20) in
    let filled = wait (join pump) in
    ()
  | Err late ->
    let filled = run late in
    let drawn = wait (draw t 20) in
    ()
```

The tank is inside the lock, and there is only one way to reach it. You hand `lock` a lambda, and it is called with the tank when it is your turn. You can't forget to take the lock, because without it there is no tank to talk about, and you can't forget to give it back, because that happens when the lambda ends.

What may the lambda rely on? It can't know the level, since somebody else may have been there a moment ago. It knows what is true of every `tank`, which is that level and room come to 1000. And it has to leave it true for the next one. So the promise you wrote on the type, for one task, now holds between all of them.

Forget the room when you draw, and this is what you get:

<!-- example: half.pia -->
<!-- flags: --iface-path=$(piac --library-dir) -->
<!-- expect: fail -->
```ocaml
import Pia.Sync.Locks { mutex, lock }

let tank = type { level : int{0..1000}; room : int{0..1000} }
  where level + room = 1000

let draw (t : borrowed mutex tank) (outflow : int{1..50}) : bool @suspends
= wait (lock t (let [outflow] (now : inout mutable tank) : bool =>
    if outflow <= now.level then
      (now <- { level = now.level - outflow; room = now.room }; true)
    else false))
```

```console
$ piac --verify --iface-path=$(piac --library-dir) half.pia
...
half.pia:4:22: failed: the postcondition holds
...
```

Line 4 is the `where`. The lambda gives back a tank in which the two numbers don't add up, so it isn't a tank.

There is one more bug that locks are famous for. One task has the first lock and waits for the second, another has the second and waits for the first, and both wait for ever. Here it can't happen, because the function you hand to `lock` isn't allowed to wait for anything, and that includes another lock.

## Which one to use

- `spread`, when you do the same work on many things and want it done faster.
- Tasks, when the program would otherwise stand still while it waits. All the tasks in this chapter share one processor. The library can also [run them on several](../library.md#green-threads-on-several-os-threads).
- A channel, when one task makes something and another uses it. Try this before a lock, because afterwards each thing has one owner.
- A lock, when there is one thing and several tasks change it.

## Try it

1. Write `rain` so that tank `i` gets `10 + i % 5` litres. Then give tank `i` what overflows from tank `i - 1`, and see what Pia says.
2. Let two sensors report to the same controller. `clone tx` gives you a second sender. When does `recv` say that the day is over?
3. Add a third number to the tank, for the water that was ever drawn. What can you still promise in the `where`?
