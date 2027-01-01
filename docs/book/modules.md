# Modules and packages

Every program in this book so far has been one file, and some of them repeat half of the one before. A real controller has a part that knows about the tank, a part that talks to the sensors and a part that decides, and different people write them. This chapter is about cutting a program into pieces, and about what one piece may know of another.

## A package

In the first chapter, `coal new` made a folder that `coal` can build. Such a folder is a *package*. Make one for the town's controller:

```text
$ coal new town
coal: made town
```

Inside it, `coal.toml` says what the package is called and where the program starts:

```toml
[package]
name = "town"
version = "0.1.0"
modules = "Town"
main = "Town.Main"
```

The code is in `src`. Each file there is a *module*, and its name follows from where it is: `src/Town/Main.pia` holds the module `Town.Main`. You never list the files or say in which order to build them, because `coal` reads that from the imports.

## What the others can see

The part that knows about the tank goes into a file of its own, `src/Town/Control.pia`:

<!-- example: weak_control.pia -->
```ocaml
module Town.Control : Control

interface Control = sig
  (** What the tank can hold. *)
  let litres = int{0..1000}

  (** Adds the inflow, and stops when the tank is full. *)
  let fill : (level : litres) -> (inflow : u16) -> litres
    ensures result >= level
end

let room (level : litres) : litres = 1000 - level

let fill (level : litres) (inflow : u16) : litres
= if inflow <= room level then level + inflow else 1000
```

The first line gives the module's name, and says that what it offers is the *interface* `Control`. The interface lists the names that other modules may use, each with its type and its contract. `room` isn't in the list, so it is this module's own business, and another module that tries to import it is told that there is no such thing.

The contract of `fill` is written in the interface and nowhere else. The `fill` below has to keep it.

The program imports the interface, and names what it wants from it:

<!-- example: weak_main.pia -->
<!-- flags: --iface-path=. -->
<!-- expect: fail -->
```ocaml
module Town.Main

import Town.Control.Control { litres, fill }

(** A delivery of 100 litres, to a tank that has room for it. *)
let deliver (level : litres) : litres
  requires level <= 900
  ensures result = level + 100
= fill level 100

let main () : u8 = if deliver 850 = 950 then 0 else 1
```

`coal run` stops at `deliver`, and tells you the `piac` command that shows why:

```text
$ coal run
src/Town/Main.pia:8:3: unproved: the postcondition holds in 'deliver'
piac: error: build/obj/Town.Main.pending.o: 1 of 2 goals have no signed proof, so the object is not checked; prove them with piac --verify
coal: Town.Main is not proved; `piac --verify --iface-path=build/iface src/Town/Main.pia` shows why
```

Here are the same two files checked by hand. The first command writes down the interface, which is a step that `coal` does for you, and the second proves the program against it:

```console
$ piac --emit=interface -o . weak_control.pia
```

```console
$ piac --verify --iface-path=. weak_main.pia
weak_main.pia:8:3: failed: the postcondition holds
  counterexample: level = {{[0-9]+}}
weak_main.pia:11:23: proved: the precondition of 'deliver' holds [presburger]
1 proved, 1 failed, 0 skipped
```

Read `fill` and you can see that `deliver` is right. Pia hasn't read it. From another module, all it knows of `fill` is the interface, and the interface says only that the level won't go down. Within one file, Pia will sometimes look inside a small function like this one. Across modules it never does.

So the repair goes where the gap is, in the interface:

<!-- example: control.pia -->
```ocaml
module Town.Control : Control

interface Control = sig
  (** What the tank can hold. *)
  let litres = int{0..1000}

  (** Adds the inflow, and stops when the tank is full. *)
  let fill : (level : litres) -> (inflow : u16) -> litres
    ensures level + inflow <= 1000 ==> result = level + inflow
    ensures level + inflow > 1000 ==> result = 1000
end

let room (level : litres) : litres = 1000 - level

let fill (level : litres) (inflow : u16) : litres
= if inflow <= room level then level + inflow else 1000
```

```text
$ coal run
coal: built 2 modules, 2 compiled; 5 new goals, 3 solved; every goal has a signed proof
```

The program has nothing to print. Its exit status is 0, so the delivery came out right.

## Why it stays shut

It may seem stubborn of Pia not to look. See what you get for it. Somebody decides that `room` is more trouble than it is worth, and writes `fill` another way:

```ocaml
let litres = int{0..1000}

let fill (level : litres) (inflow : u16) : litres
  ensures level + inflow <= 1000 ==> result = level + inflow
  ensures level + inflow > 1000 ==> result = 1000
= if level + inflow > 1000 then 1000 else level + inflow
```

With that body in `Control.pia`, build again:

```text
$ coal build
coal: built 2 modules, 1 compiled; 3 new goals, 3 solved; every goal has a signed proof
```

One module was proved and compiled again, and it was the one that changed. `Town.Main` was proved against the interface, which is as it was, so its proof still holds. That would be just as true of a hundred modules that use `fill`. Whoever owns a module can change anything behind its interface, and if the module still proves, nobody else needs to hear about it.

It works in the other direction too. If you find that you can't prove something about a function you import, don't read its code to see what it happens to do. Ask for the promise to be in the interface.

## A type nobody can forge

In the chapter on owners, a `supply` stood for an open valve. There was a hole in that. Anybody who writes `{ rate = 50 }` has a `supply`, and no valve was opened. In one file you can keep an eye on this. In a module, you can rule it out:

<!-- example: supply.pia -->
```ocaml
module Town.Supply : Supply

interface Supply = sig
  (** The supply valve, while it is open. *)
  let supply = type { rate : int{1..50} } @linear @sealed

  let open_supply : (rate : int{1..50}) -> supply
    ensures result.rate = rate

  let close_supply : (s : moved supply) -> unit
end

let open_supply (rate : int{1..50}) : supply = { rate = rate }

let close_supply (s : moved supply) : unit = let { rate } = s in ()
```

```console
$ piac --emit=interface -o . supply.pia
```

`@sealed` says that only this module can make a `supply` or change a field of one. Other modules can read its rate, hand it around and give it back:

<!-- example: forged.pia -->
<!-- flags: --iface-path=. -->
<!-- expect: fail -->
```ocaml
import Town.Supply.Supply { supply, open_supply, close_supply }

let forged () : supply = { rate = 50 }
```

```console
$ piac --verify --iface-path=. forged.pia
forged.pia:3:26: error: Town.Supply.supply is sealed: only Town.Supply can make one or replace its fields, so it cannot be built here; use the functions Town.Supply exports
...
```

Now a function that takes a `supply` knows that `open_supply` was called to make it. One thing is still up to the other modules. They may take a `supply` apart, as `close_supply` does, and then it is used up though the valve is open.

## Tests, beside the proofs

If everything is proved, what is left to test? The contract. A proof shows that the code does what the contract says, and it can't tell you whether the contract says what you meant. A few examples that you worked out by hand are a good check on that. Import the library's test generator and put the examples at the end of `Control.pia`:

<!-- untested: part of a module in a package; coal test runs it with the library -->
```ocaml
import Pia.Test.Gen.Gen as G

@test G.examples fill [[950; 30; 980]; [950; 80; 1000]; [0; 0; 1]]
```

The import goes at the top, under the module's name. Each example has the arguments first and the answer last. `coal test` runs them:

```text
$ coal test
...
coal: testing Town.Control
5 proved, 0 failed, 0 skipped
src/Town/Control.pia:18:7: failed: example 3: 'fill' returned 0 at level = 0, inflow = 0, where it expects 1
3 run cases: 2 passed, 1 failed, 0 not decided
coal: tested 1 module, 1 failed
```

The third example is wrong, and the function isn't. That is worth knowing too. Anything marked `@test` is left out of the program that `coal build` makes.

## Using someone else's package

Another team writes the program for the pump, and wants our `fill`. Their `coal.toml` names our package and says where it is:

```toml
[dependencies]
town = { path = "../town" }
```

It can also be a git repository with a tag. After that they import `Town.Control.Control` as we did.

Our package reaches them as source, and their `coal` proves it on their machine before it links anything. They don't have to trust that we ran the proofs, or that the files weren't changed on the way. If a goal doesn't prove, there is no program.

The program that comes out carries a *certificate*, which lists the modules in it and what each was proved against. `pia-cert check` reads it, so somebody who has only the program can ask what stands behind it. [Building packages with coal](../coal.md) has the rest: versions, C code, and goals that you choose to accept without a proof.

## Try it

1. Make the `town` package, with the interface that is too weak, and repair it yourself. Then change the body of `fill` and watch what `coal build` does again.
2. Put `valve`, `tank`, `tick` and `turn` from the chapter on states into a module. Which names belong in the interface? Should `tank` be sealed, when its `where` already rules out the bad ones?
3. Import `room` from `Town.Main` without adding it to the interface. Read the error, then decide whether it ought to be listed, and with what contract.
