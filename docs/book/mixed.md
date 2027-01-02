# Sensors of different kinds

The town has ten tanks now, and they weren't all built in the same year. Some have a pressure sensor at the bottom, some have an arm with a float on it. Which tank has which is written in a file, and the program reads it when it starts.

In the chapter on [concepts](concepts.md) we wrote `has_room` once, for any kind of sensor. There, the compiler could see which kind each call was about. What do we do when nobody knows until the program runs?

## One list, two kinds

Here are the two sensors, and the concept they both meet:

<!-- example: two_kinds.pia -->
<!-- expect: fail -->
```ocaml
let litres = int{0..1000}

let meta Sensor (t : type) : concept = sig
  let level : (s : t) -> litres
end

let pressure = type { millibar : u8 }
let level (s : pressure) : litres =
  if s.millibar < 100 then s.millibar * 10 else 1000

let float_arm = type { degrees : int{0..90} }
let level (s : float_arm) : litres = s.degrees * 11

let both (a : pressure) (b : float_arm) : litres =
  let sensors : [pressure; 2] = [a; b] in
  level sensors.[1]
```

```console
$ piac --verify two_kinds.pia
two_kinds.pia:15:37: error: expected pressure, found float_arm
    let sensors : [pressure; 2] = [a; b] in
                                      ^
```

The values of a slice all have the same type, and for a good reason. They lie next to each other, each as big as the last, and that's how `sensors.[1]` is found.

## Write down the kinds you know

You already have an answer to this, from the chapter on [states](states.md). If there are two kinds of sensor and you know them both, make a variant:

<!-- example: known.pia -->
```ocaml
let litres = int{0..1000}

let pressure = type { millibar : u8 }
let float_arm = type { degrees : int{0..90} }

let sensor = type | Pressure of pressure | Arm of float_arm

let level (s : sensor) : litres
= match s with
  | Pressure p -> if p.millibar < 100 then p.millibar * 10 else 1000
  | Arm a -> a.degrees * 11

let highest (sensors : [sensor]) : litres
= let top : mutable litres = 0 in
  for i in 0 .. len sensors do
    let now = level sensors.[i] in
    if now > top then top <- now
  done;
  top
```

There's a lot to like about this. It needs no memory that could run out, and when you add a third kind, `match` shows you every place that has to deal with it. If you can write the list of kinds down, stop here.

But say you're making a package for other towns. They have sensors that you've never heard of, and they can't add a case to your variant. What they can do is meet your concept.

## A box for anything that is a sensor

`box Sensor` is a type for a value of *some* type that meets `Sensor`. Which one it is, is settled while the program runs:

<!-- example: mixed.pia -->
<!-- flags: --iface-path=$(piac --library-dir) -->
```ocaml
import Pia.Mem.Alloc.Allocators { oom }

let litres = int{0..1000}

let box = let (@unsized t : type) (r : region) =>
  type { slot : borrowed(r) mutable [t]; state : int }

let meta Sensor (t : type) : concept = sig
  let level : (s : t) -> litres
end

let pressure = type { millibar : u8 }
let level (s : pressure) : litres =
  if s.millibar < 100 then s.millibar * 10 else 1000

let float_arm = type { degrees : int{0..90} }
let level (s : float_arm) : litres = s.degrees * 11

(** What the file says is on a tank. *)
let kind = type | Pressure | Arm

let connect (k : kind) : result (box Sensor) oom
  ensures (match result with | Ok s -> full s | Err _ -> true)
= match k with
  | Pressure -> (let s : pressure = { millibar = 0 } in make Heap s)
  | Arm -> (let s : float_arm = { degrees = 0 } in make Heap s)

let highest (sensors : borrowed [box Sensor]) : litres @allow(box_dispatch)
  requires forall (i in 0 .. len sensors). full sensors.[i]
= let top : mutable litres = 0 in
  for i in 0 .. len sensors do
    let now = level sensors.[i] in
    if now > top then top <- now
  done;
  top

let two_tanks (first : kind) (second : kind) : result litres oom
= let a = connect first ? in
  let b = connect second ? in
  let sensors : [box Sensor; 2] = [a; b] in
  Ok (highest sensors)
```

Take it from the top.

The definition of `box` says how a box is laid out. Copy it as it stands. The language knows what to do with a type of that name and shape, and you won't have to look inside one.

`make Heap s` puts a sensor in a box. A small one fits in the box itself. A big one needs memory of its own, and that can run out, so `make` returns a `result`, as everything did in the chapter on [memory](memory.md). Look at the two lines in `connect`. One makes a box from a `pressure` and the other from a `float_arm`, and both are a `box Sensor`. This is where Pia checks that each of them really meets the concept.

A box can be empty, if what was in it has been moved out. `full s` says that there is something in it, and you can't ask an empty box for its level. So `connect` promises a full box, and `highest` asks for full ones.

`level sensors.[i]` is the call that we wanted. The program looks at what kind of sensor is in the box, and calls the `level` that belongs to it.

Who gives the memory back? Each box owns what is in it. `a` and `b` move into the array, and when the array goes out of use at the end of `two_tanks`, the boxes go with it. `highest` only reads them, so it takes them `borrowed`.

## What you know about a box

Inside `highest`, what does Pia know about a sensor? Only what `Sensor` says: that a level is between 0 and 1000. That's enough for the proof, and it's all that there is. Nobody can prove that the sensor in the box is right about the water, or even that it's one of the two in this file.

It's the same bargain as a contract. The concept is the whole of what the two sides know about each other, so whatever your program needs from every sensor has to be in there. And whatever is in there has been proved of each type that was ever put in a box.

There's a price when it runs, too. With `has_room` from the other chapter, the compiler makes a copy for each kind of sensor, and the call costs nothing extra. Here it has to look up which `level` to call, each time round the loop. Pia points that out with a warning, and `@allow(box_dispatch)` is how you say that you meant it.

Now and then you do want to know what's in the box. Ask it:

<!-- untested: goes on from mixed.pia, and proved with it when it was written -->
```ocaml
let has_arm (s : borrowed box Sensor) : bool
  requires full s
= is<float_arm> s
```

If you find yourself asking often, you have a list of kinds after all, and a variant would serve you better.

## Which one to use

- If the compiler can see which type it is, write generic code with a concept. It's the fastest, and you can prove the most about it.
- If the type is known only when the program runs, and you can name all the kinds, use a variant.
- If others will add kinds that you don't know about, use a box over a concept. Put everything you rely on in the concept.

## Try it

1. Take `requires` off `highest`. What does Pia say, and about which line?
2. Add a third sensor, a `sonar` that measures how far down the water is. Count the places you had to change in `mixed.pia`, and then do the same in `known.pia`.
3. Add a `margin` to the concept, as in the chapter on concepts, and write `highest` so that it allows for it. Could you have forgotten to give one of the sensors a margin?
4. Write `connect` for a file that holds numbers, 0 for a pressure sensor and 1 for an arm. What do you return when it says 7?
