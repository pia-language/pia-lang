# What a call may keep

When you lend something to a function, you get it back when the function returns. We've relied on that since [the chapter on owners](owners.md), and it's true of every function that does its work and is finished.

Some functions aren't finished when they return. You tell the radio to send a packet, and the call comes back at once. The radio sends the packet later, when it gets a turn. Until then it holds on to something of yours.

## Yesterday's mistake, sent tomorrow

The controller reports to the town twice a day. Before we look at it in Pia, here's how it goes wrong in C. The program fills a packet with the morning's level and hands it to the radio. The call returns, and everything looks fine. In the evening it writes the new level into the same packet and hands that over. If the radio was busy all day, the town gets the evening's level twice, and nobody ever sees the morning's. On a bad day the radio is in the middle of sending while the program writes, and then the town gets half of one and half of the other.

It hardly ever happens when you test it, because on your desk the radio is never busy.

Here's the same program in Pia:

<!-- example: report.pia -->
<!-- expect: fail -->
```ocaml
(** Memory for a packet of n readings, from C, for as long as the program runs. *)
let new_packet (n : usize) : borrowed(program) mutable [u16] @length(n)
  requires 1 <= n && n <= 100
  ensures len result = n
= extern "packet_new"

(** Hand a packet to the radio, which sends it when it next gets a turn. *)
let send (packet : borrowed(program) [u16]) : unit
  ensures true
= extern "radio_send"

let report (morning : u16) (evening : u16) : unit
= let p : mutable = new_packet 1 in
  p.[0] <- morning;
  send p;
  p.[0] <- evening;
  send p
```

```console
$ piac --verify report.pia
report.pia:16:3: error: this was lent to 'packet', which borrows from 'program', so that call may have kept it, and a later one may lend it again: it cannot be written after the call; declare 'packet' without 'program' if the call does not keep it, or assert that it gave it back, with 'writable'
    p.[0] <- evening;
    ^
```

The word that does it is `program`, in the type of `send`. `borrowed(program)` says that what you pass must last as long as the program does. A function only asks for that if it might still want the thing after it has returned. So Pia takes it that the radio may be reading the packet from then on, and you can't write to it.

`new_packet` has the same word in its result, and there it's good news: the memory it gives you does last that long. An array that lives inside `report` doesn't, and you couldn't pass one.

The simplest repair is to take a new packet for the evening:

<!-- example: two_packets.pia -->
```ocaml
(** Memory for a packet of n readings, from C, for as long as the program runs. *)
let new_packet (n : usize) : borrowed(program) mutable [u16] @length(n)
  requires 1 <= n && n <= 100
  ensures len result = n
= extern "packet_new"

(** Hand a packet to the radio, which sends it when it next gets a turn. *)
let send (packet : borrowed(program) [u16]) : unit
  ensures true
= extern "radio_send"

let report (morning : u16) (evening : u16) : unit
= let p : mutable = new_packet 1 in
  p.[0] <- morning;
  send p;
  let q : mutable = new_packet 1 in
  q.[0] <- evening;
  send q
```

## When the function is written in Pia

`send` was C, so Pia had only the declaration to go by. When you write such a function yourself, its body shows what it does. Here's a queue of one, which keeps the packet in the module's state:

<!-- example: queue.pia -->
<!-- expect: fail -->
```ocaml
let waiting = type { packet : [u16] }
let nothing () : waiting = { packet = [] }
let queue : mutable waiting = nothing ()

(** Keep the packet until the radio gets a turn. *)
let send (packet : [u16]) : unit
= queue.packet <- packet
```

```console
$ piac --verify queue.pia
queue.pia:7:3: error: 'send' stores in the state 'queue' a value borrowed from 'packet', which may end before the program does; a state holds only loans from 'program', which outlives every call (ADR 0120); if what 'packet' borrows is from 'program', say so, as in '(packet : borrowed(program) [u16])'
  = queue.packet <- packet
    ^
```

An ordinary parameter is lent for as long as the call, and so it can't be put somewhere that lasts longer. Write `(packet : borrowed(program) [u16])` and it proves. Then every caller has to pass something that lasts, and knows that it may be kept.

You can't make this mistake by forgetting, then. With C you can. If you declare `radio_send` with a plain `[u16]`, you've told Pia that the radio is done with the packet when the call returns, and Pia believes you. When you write an `extern`, look in the manual for the sentence that begins "the buffer must remain valid until".

## It didn't keep it after all

Sometimes you do get it back. This radio has a short queue, and when that's full it says no. It returns `false`, and it hasn't kept anything. You'd like to use the packet again then, and it would be right to. Say so in the contract:

<!-- example: refused.pia -->
```ocaml
(** Memory for a packet of n readings, from C, for as long as the program runs. *)
let new_packet (n : usize) : borrowed(program) mutable [u16] @length(n)
  requires 1 <= n && n <= 100
  ensures len result = n
= extern "packet_new"

(** Hand a packet to the radio. If its queue is full, it says no and keeps nothing. *)
let send (packet : borrowed(program) mutable [u16]) : bool
  ensures result = false ==> writable packet
= extern "radio_send"

let report (morning : u16) (evening : u16) : unit
= let p : mutable = new_packet 1 in
  p.[0] <- morning;
  if send p then ()
  else
    (assert writable p;
     p.[0] <- evening)
```

`writable packet` means that nobody else is holding the packet's memory, so you may write to it. The `ensures` promises that whenever the answer is `false`. In `report` we're on the branch where it was, so the assertion proves, and from there on the packet is ours again:

```console
$ piac --verify refused.pia
...
refused.pia:17:6: proved: nothing else may hold 'p' [presburger]
...
```

You have to write that `assert`. It's how you tell Pia, and the next person who reads it, that you've thought about who has the packet.

The `mutable` in the type of `send` has a meaning too. It asks for the packet to write in it, and not only to read, because this radio puts its checksum at the end. What you lend to be written you can't even read after the call, until you have it back. The weaker claim `readable x` says that others may be reading `x` but nobody writes it.

In a loop it's an invariant that says what the earlier rounds left you with:

<!-- example: insist.pia -->
```ocaml
(** Memory for a packet of n readings, from C, for as long as the program runs. *)
let new_packet (n : usize) : borrowed(program) mutable [u16] @length(n)
  requires 1 <= n && n <= 100
  ensures len result = n
= extern "packet_new"

let send (packet : borrowed(program) mutable [u16]) : bool
  ensures result = false ==> writable packet
= extern "radio_send"

(** Try a few times, with the newest reading each time. *)
let insist (level : u16) : bool
= let p : mutable = new_packet 2 in
  let sent : mutable bool = false in
  for i in 0 .. 5
    invariant sent = false ==> writable p
  do
    if sent = false then
      (assert writable p;
       p.[0] <- level;
       p.[1] <- i;
       sent <- send p)
  done;
  sent
```

Up to five tries, each with what we know at that moment, and the packet is written only as long as the radio hasn't taken it. Leave out the invariant and the assertion fails, with a message that says the loop doesn't tell what became of `p`.

## Promising not to keep it

There's a promise in the other direction as well. Write `@stores()` after a function's type, and you promise that it keeps nothing. For a function of your own Pia checks it. For C it's on your word, and sometimes you need it: a function may want memory that lasts for some other reason and still be finished with it when it returns.

Pia works these out for your own functions, even where you don't write them, and puts them in the interface for other modules to use. Write `@stores()` yourself when others depend on it. Then nobody can change the function so that it starts to keep things without hearing about it.

## Which one to use

- If a function is done with what it was lent when it returns, use a plain parameter. That's nearly all of them.
- If it goes on using it, write `borrowed(program)`, above all on an `extern`.
- If it keeps it only sometimes, say when you get it back, with `writable` in an `ensures`.
- Don't reuse a buffer that something else may be reading, even if it has always worked.

## Try it

1. In `report.pia`, declare `send` with `(packet : [u16])`. What does Pia say now, and who's to blame when the town gets the wrong level?
2. Use one packet with room for two readings. Send `p.[0 .. 1]` in the morning and `p.[1 .. 2]` in the evening. Does Pia let you write the second half while the radio has the first? Which goal says so?
3. Repair `queue.pia`, and then put `@stores()` on `send`. What happens?
4. Write a `report` for the repaired `queue.pia` that passes it an array of its own, `let p : mutable [u16; 2] = [level; 0]`. Why isn't it allowed?

That is the end of the third part. You can now build programs of any shape, and you know which parts of them rest on proof and which on trust. From here on we go back to the proofs themselves, and to what you can do when Pia needs more help than an invariant.
