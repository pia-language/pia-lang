# Building packages with coal

**coal** is Pia's build tool: "COAL Orders, Assembles and Links". Give it a folder of Pia modules, and it finds what each one imports, proves them side by side, compiles them and links a program. It links a module only when every goal in it has a signed proof, and that gate is itself proved, because coal is written in Pia ([ADR 0138](adr/0138-coal-builds-proved-packages.md)).

coal is in the toolchain download, beside `piac` and `pia-cert`, in the prebuilt `latest` now and in releases from the next minor one on ([how to install it](agents.md)). Besides those it needs a C compiler, `cc`, on your `PATH`.

## A first package

```text
$ coal new tally
coal: made tally
$ cd tally
$ coal run
key 9eeabb83f2ec504caf63ba671e86b5626d7fffb874fab5719298846ef6cae2d5
coal: made this machine's key in /home/you/.coal/key/
coal: built 1 module, 1 compiled; 2 new goals, 2 solved; every goal has a signed proof
```

`coal new` writes a `coal.toml`, a `.gitignore` and `src/Tally/Main.pia`:

<!-- example: Main.pia -->
```ocaml
module Tally.Main

(** The larger of a and b. *)
let larger (a : u32) (b : u32) : u32
  ensures result >= a && result >= b
  ensures result = a || result = b
= if a < b then b else a

let main () : u8 = if larger 2 3 = 3 then 0 else 1
```

| Command | What it does |
| --- | --- |
| `coal new <folder>` | makes a package that builds |
| `coal check` | proves and compiles every module, and stops there |
| `coal build` | the same, and links the program to `build/bin/<name>` |
| `coal run [<argument>...]` | the same, and runs it with the arguments; coal's exit status is the program's |

`--jobs=<n>` says how many programs coal runs side by side, from 1 to 64 (4 if not given). 
## The standard library

Import a module of the [library](library.md) and build: there is nothing to declare. The download holds the library compiled and proved, in `lib/pia` beside `piac`, with a list of its files' hashes. The key that Pia's own builds sign with signed that list, for that very `piac`. coal takes a library module only if the list vouches for each of its files, so it proves none of them again, and a file that was changed, added or taken from another toolchain stops the build.

`--library=<folder>` uses the library's source instead, from the folder that holds its `Pia/`, such as `pia-lang/lib`. coal then proves the modules you import, once, and keeps them. Use it to build against a library you are changing.

## coal.toml

```toml
[package]
name = "tally"
version = "0.1.0"
modules = "Tally"        # every module here is Tally or Tally.*
main = "Tally.Main"      # leave it out for a library
```

A module's path is its name: `src/Tally/Count.pia` holds `Tally.Count`. There is no list of files, flags or build order, because coal finds those out. A key or table that coal does not know is an error with its line, so a misspelt one is never passed over.

Dependencies, `[dependencies]`, are designed but not built yet: coal reads them, says so and stops.

### Goals you accept unproved

Some obligations have nothing a solver could decide, such as a loop with no `decreases`. coal does not link a module with one, unless `coal.toml` accepts it by the function's name and gives a reason:

```toml
[[allow-unproved]]
goal = "Tally.Main.half"
reason = "it halves its number until that is below 100"
```

Every build prints what is accepted and why, and the program's certificate lists each one, so `pia-cert check --require-proved` refuses it. This is `piac`'s `--allow-unproved`, so a goal that was tried and failed cannot be accepted this way.

## When a goal fails

coal names the goal, links nothing and says how to see more:

```text
$ coal build
src/Tally/Main.pia:5:3: unproved: the postcondition holds in 'larger'
piac: error: build/obj/Tally.Main.pending.o: 1 of 2 goals have no signed proof, so the object is not checked; prove them with piac --verify
coal: Tally.Main is not proved; `piac --verify --iface-path=build/iface src/Tally/Main.pia` shows why
```

## What it does again, and what it keeps

coal keeps signed proofs and compiled modules in `~/.coal`, or in `$COAL_HOME`, for all your packages. A module is compiled again when its source, the interfaces it imports, the goals you accept in it, or `piac` changed. A goal is solved again only when its own bytes or the solver changed. So after an edit to one function, most goals of its module are not solved again, and no other module is touched unless an interface changed.

Everything it reads back is checked against its hash. A damaged entry is made again.

## Whose proofs count

The first build makes a key pair for this machine, in `~/.coal/key`, which only you can read. The tools sign every proof with it, and the gate takes only proofs with that signature. So a proof that is damaged, copied from another machine or written by some other program opens nothing. It is no protection from someone who can read your files.

The program's certificate names the key. `pia-cert check` lists it as trusted beyond the proofs, and `pia-cert check --require-released` refuses it: a build from a laptop is never taken for one that the project's own builders made ([provenance](provenance.md)).
