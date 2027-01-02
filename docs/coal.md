# Building packages with coal

**coal** is Pia's build tool: "COAL Orders, Assembles and Links". Give it a folder of Pia modules, and it finds what each one imports, proves them side by side, compiles them and links a program. It links a module only when every goal in it has a signed proof, and that gate is itself proved, because coal is written in Pia ([how, and where the proof stops](cases/coal.md); [ADR 0138](adr/0138-coal-builds-proved-packages.md)).

coal is in the toolchain download, beside `piac` and `pia-cert`, in the prebuilt `latest` now and in releases from [0.3.0](releases/0.3.0.md) on ([how to install it](agents.md)). Besides those it needs a C compiler, `cc`, on your `PATH`.

## A first package

```text
$ coal new tally
coal: made tally
$ cd tally
$ coal run
key 9eeabb83f2ec504caf63ba671e86b5626d7fffb874fab5719298846ef6cae2d5
coal: made this machine's key in /home/you/.coal/key/
coal: built 4 modules, 1 compiled; 6 new goals, 6 solved; every goal has a signed proof
Hello, world!
```

`coal new` writes a `coal.toml`, a `.gitignore` and `src/Tally/Main.pia`:

<!-- untested: needs the library; tools/coal/tests/library_test.sh builds and runs it -->
```ocaml
module Tally.Main

import Pia.Io.Console.Console { print }

(** The larger of a and b. *)
let larger (a : u32) (b : u32) : u32
  ensures result >= a && result >= b
  ensures result = a || result = b
= if a < b then b else a

let main () = print "Hello, world!\n"
```

The other three modules are the library's, for [`print`](library.md#text-to-the-screen).

| Command | What it does |
| --- | --- |
| `coal new <folder>` | makes a package that builds |
| `coal check` | proves and compiles every module, and stops there |
| `coal build` | the same, and links the program to `build/bin/<name>` |
| `coal run [<argument>...]` | the same, and runs it with the arguments; coal's exit status is the program's |
| `coal test` | does what `check` does, and runs the package's [tests](#tests) |
| `coal update` | moves each git dependency's [pin](#dependencies) to where its tag is now |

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

A module's path is its name: `src/Tally/Count.pia` holds `Tally.Count`. A file that a module embeds, `@embed(file = "list.txt")`, goes beside it: `src/Tally/list.txt`. There is no list of modules, flags or build order, because coal finds those out. A key or table that coal does not know is an error with its line, so a misspelt one is never passed over.

### Goals you accept unproved

Some obligations have nothing a solver could decide, such as a loop with no `decreases`. coal does not link a module with one, unless `coal.toml` accepts it by the function's name and gives a reason:

```toml
[[allow-unproved]]
goal = "Tally.Main.half"
reason = "it halves its number until that is below 100"
```

Every build prints what is accepted and why, and the program's certificate lists each one, so `pia-cert check --require-proved` refuses it. This is `piac`'s `--allow-unproved`, so a goal that was tried and failed cannot be accepted this way.

## Dependencies

A package can use another that is in a folder, or in a git repository at a tag or a commit:

```toml
[dependencies]
geometry = { path = "../geometry" }
codec = { git = "https://example.org/codec", tag = "v1.2.0" }
bits = { git = "https://example.org/bits", commit = "3f1c9a4e0b7d25c8816fa2b09de47c5310b8ee62" }
```

The name on the left is the `name` in that package's own `coal.toml`. Import its modules by their names, as you would your own. A dependency comes as source, and coal proves it here like the rest; the store means that it does so once.

- **You import what you ask for.** A module can import its own package, the packages that its `coal.toml` names, and the library. What a dependency depends on is that package's, until you name it too.
- **No two packages share a name or a prefix.** If two of them have modules under the same prefix, or one package is asked for in two places or at two versions, the build stops before anything compiles.
- **Goals are accepted by you alone.** Only the `[[allow-unproved]]` entries of the package being built count. A dependency that needs one does not build until you accept that goal yourself.
- **A package from git cannot depend on a folder**, because the folder would be one on your machine.

coal fetches with the `git` on your `PATH`, with your own access to private repositories. It turns the repository's hooks off, and hands git nothing from a `coal.toml` that git could take for an option.

### coal.lock

The first build with a git dependency writes `coal.lock` beside `coal.toml`. It has the commit that each tag was at, and the SHA-256 of the source: its `coal.toml` and all that is in `src/` and `c/`. Commit the file, so that everyone builds the same thing.

A build never moves a pin. If a tag moves, you stay at the commit you had, and need no network for it. If the source for that commit is not what `coal.lock` says, the build stops. `coal update` looks at the tags again and writes where they are now. A dependency given by `commit` cannot move at all.

## C code

A function that you declare with `extern` needs its C code from somewhere. The C library is always there. For anything else, put the code in the package's `c/` folder and name it in `coal.toml`:

```toml
[[c]]
source = "c/clock.c"
reason = "eleven lines over clock_gettime, and tested"

[[c]]
library = "c/libzstd.a"
reason = "zstd 1.5.6, built from its release"
```

A `source` is a C file, which coal compiles with `cc -O2`, looking for headers beside it and in `c/`. A `library` is an archive or an object, `.a` or `.o`, already built for your machine. They are linked in the order you give. Shared libraries and those of the system, such as `-lz`, cannot be named: a program is linked from what is in its packages.

No proof covers C code. What you state about an `extern` is trusted, and a stray write in C can break what was proved of the Pia beside it. So each entry gives a reason, and every build prints them:

```text
coal: not proved, trusted as C code: c/clock.c: eleven lines over clock_gettime, and tested
```

[`Pia.Test.Gen`](meta.md#run-cases) can test an `extern` against its contract, and `coal test` links the same C code.

A dependency's C code is trusted by you alone, as its unproved goals are. A build stops at a package that has some, until this package's `coal.toml` names it with a reason:

```toml
[dependencies]
codec = { git = "https://example.org/codec", tag = "v1.2.0", trust-c = "we read its c/ at v1.2.0" }
```

## Programs with a `spread`

A [`spread`](tour.md#parallel-loops) calls `Pia.Task.Spread`, which comes with `piac` as `libpia_spread.a`, in the `lib/` beside it. coal links it into a program that has one, in its own modules or in those it imports, and into no other. It is linked statically, so the program needs nothing beside it on another machine. On macOS a spread with `@place(gpu)` links with the Metal shim there too.

## Programs that embed sessions

A package that imports [`Pia.Repl`](embedding.md#from-a-pia-program) can prove and run definitions while it runs. The library that does the work, `libpia`, comes with `piac` in the same `lib/`. coal links it into a program whose modules import `Pia.Repl`, and into no other, and every build of one says so, because it is C++ that no proof covers:

```text
coal: not proved, trusted as C code: libpia, which comes with piac: Pia.Repl calls it to prove and run cells
```

As with the spread runtime, the program looks for the library where your toolchain has it, so take `lib/libpia.so` (`libpia.dylib` on macOS) along to another machine.

## Programs that use TLS

[`Pia.Tls`](library.md#pia-tls) calls BoringSSL, which comes with `piac` as `libpia_tls.a`, in the same `lib/`. coal links it into a program whose modules import `Pia.Tls`, or a module under it, and into no other, and says so in every build:

```text
coal: not proved, trusted as C code: BoringSSL, which comes with piac as libpia_tls: Pia.Tls calls it for TLS
```

It is linked statically, so the program needs nothing beside it on another machine, and no C++ compiler on yours. Its names begin with `bssl_bzl_`, so a package may have an OpenSSL too. BoringSSL is under Apache 2.0: if you give your program to others, give them `libpia_tls.LICENSE`, which is beside the library. When BoringSSL has a security fix, take a newer toolchain and build again.

## Tests

A proof covers what a contract says. A test is for the rest: that a function gives the values you expect, and that a C function you declare with `extern` keeps the contract it is trusted for. [`Pia.Test.Gen`](meta.md#run-cases) writes tests from contracts and tables of examples. Put them beside the code, each behind `@test`, which leaves it out of an ordinary build:

<!-- untested: a package's module, which coal builds with the library -->
```ocaml
module Tally.Count : Count

import Pia.Core.Ascii.Ascii
import Pia.Test.Gen.Gen as G

interface Count = sig
  (** How many of a and b are digits. *)
  let digits : (a : u8) -> (b : u8) -> int{0..2}
end

let digits (a : u8) (b : u8) : int{0..2}
= let n : u8 = (if Pia.Core.Ascii.is_digit a then 1 else 0) in
  if Pia.Core.Ascii.is_digit b then n + 1 else n

@test G.cases digits
@test G.examples digits [[48; 65; 1]; [48; 49; 2]]
```

Or put them in modules of their own under `tests/`, laid out as `src/` is: `tests/Tally/Tests/Counts.pia` holds `Tally.Tests.Counts`. Those modules can import the package's and one another. The package's cannot import them, and `coal build` leaves them out.

With the last example's 2 written as 1, by mistake:

```text
$ coal test
coal: built 4 modules, 0 compiled; 0 new goals, 0 solved; every goal has a signed proof
coal: testing Tally.Count
34 proved, 0 failed, 0 skipped
src/Tally/Count.pia:16:7: failed: example 2: 'digits' returned 2 at a = 48, b = 49, where it expects 1
18 run cases: 17 passed, 1 failed, 0 not decided
coal: tested 1 module, 1 failed
```

`coal test` tests each module under `tests/`, and each under `src/` that has an `@test` item. For each it runs `piac --test --run-proved`, linked with the modules it imports, which come through the same gate as a program's. It shows only what did not pass, and exits with 1 if anything failed.

## When a goal fails

coal names the goal, links nothing and says how to see more:

```text
$ coal build
src/Tally/Main.pia:5:3: unproved: the postcondition holds in 'larger'
piac: error: build/obj/Tally.Main.pending.o: 1 of 6 goals have no signed proof, so the object is not checked; prove them with piac --verify
coal: Tally.Main is not proved; `piac --verify --iface-path=build/iface src/Tally/Main.pia` shows why
```

## What it does again, and what it keeps

coal keeps signed proofs and compiled modules in `~/.coal`, or in `$COAL_HOME`, for all your packages. A module is compiled again when its source, the interfaces it imports, the goals you accept in it, or `piac` changed. One that embeds a file, or imports one that does, is compiled again when any file of its package that is not a module changed. A goal is solved again only when its own bytes or the solver changed. So after an edit to one function, most goals of its module are not solved again, and no other module is touched unless an interface changed.

Everything it reads back is checked against its hash. A damaged entry is made again.

## Whose proofs count

The first build makes a key pair for this machine, in `~/.coal/key`, which only you can read. The tools sign every proof with it, and the gate takes only proofs with that signature. So a proof that is damaged, copied from another machine or written by some other program opens nothing. It is no protection from someone who can read your files.

The program's certificate names the key. `pia-cert check` lists it as trusted beyond the proofs, and `pia-cert check --require-released` refuses it: a build from a laptop is never taken for one that the project's own builders made ([provenance](provenance.md)).

You can mint the key yourself. coal makes one only when `~/.coal/key` holds none, so put a pair of your own there first, and it signs with that:

```sh
mkdir -p -m 700 ~/.coal/key
pia-cert keygen --name=acme-laptops ~/.coal/key/local.secret ~/.coal/key/local.pub
```

An organisation can go further and build its own Pia, whose tools trust its builder and not this project's: [A fork with its own keys](provenance.md#a-fork-with-its-own-keys).
