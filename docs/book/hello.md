# Hello, Pia

You will need a Mac with Apple silicon or a Linux machine on x86-64, a terminal, and a C compiler called `cc`, which most machines used for programming already have. This line installs Pia's tools, and running it again later brings them up to date:

```sh
curl -fsSL https://raw.githubusercontent.com/pia-language/pia-lang/main/tools/release/pia-update | sh
```

The tools go into `~/.local/bin`. If your terminal can't find `coal` afterwards, add that folder to your `PATH`.

## A first program

`coal` is the tool that builds Pia programs. Ask it for a new one, and run it:

```text
$ coal new hello
coal: made hello
$ cd hello
$ coal run
key 7f7a61cfc78024d53c3f94dad5aba748fe7c9014a44ccaa8e3da340f4b64c23c
coal: made this machine's key in /home/you/.coal/key/
coal: built 4 modules, 1 compiled; 6 new goals, 6 solved; every goal has a signed proof
Hello, world!
```

The last line is the program's. The ones above it are `coal`'s, and the key is made only once, the first time you build anything on this machine. We will come to the proofs in a moment. First look at what `coal new` wrote. The program is in `src/Hello/Main.pia`, and this is the part of it that says hello:

<!-- example: hello.pia -->
<!-- untested: needs Pia.Io.Console's interface; docs/library.md proves the same program, and tools/coal/tests/library_test.sh builds and runs it -->
```ocaml
import Pia.Io.Console.Console { print }

let main () = print "Hello, world!\n"
```

A Pia program starts at `main`. This one has a single thing to do, which is to print a line, and `\n` ends the line. `print` comes from the library that is installed with the tools, and the first line of the file says so. A name that is not part of the language is either defined in the file or listed in an `import`, so you can always find where it came from.

Change the greeting, and run it again. You have written a Pia program.

## What was proved

`coal` also put a function in the file that the program never calls. It is there to show you what Pia is for:

<!-- example: larger.pia -->
```ocaml
let larger (a : u32) (b : u32) : u32
  ensures result >= a && result >= b
  ensures result = a || result = b
= if a < b then b else a
```

The last line is the code: if `a` is less than `b` then the answer is `b`, and otherwise it is `a`. The two lines that start with `ensures` are promises about the answer. It is at least as large as both numbers, and it is one of them.

In most languages those two lines would be a comment, and you would have to hope that the comment is true. Pia reads them and proves them. Break the function and see. Swap the last two letters, so that the code gives you the smaller number:

<!-- example: smaller.pia -->
<!-- expect: fail -->
```ocaml
let larger (a : u32) (b : u32) : u32
  ensures result >= a && result >= b
  ensures result = a || result = b
= if a < b then a else b
```

`coal run` now refuses:

```text
$ coal run
src/Hello/Main.pia:7:3: unproved: the postcondition holds in 'larger'
...
```

It points at the first promise, on line 7, and there is no program to run. To find out why, ask `piac`, the compiler that `coal` was calling all along. Here is the function in a file of its own:

```console
$ piac --verify smaller.pia
smaller.pia:2:3: failed: the postcondition holds
  counterexample: a = {{[0-9]+}}, b = {{[0-9]+}}
smaller.pia:3:3: proved: the postcondition holds [{{[a-z]+}}]
1 proved, 1 failed, 0 skipped
```

The first promise is broken, and Pia gives you two numbers that break it. The second still holds, since the smaller number is one of the two as well.

A test would have called `larger` with a few pairs of numbers and compared the answers. There are more pairs of `u32` numbers than any test could try, about 18 billion billion of them. When Pia says *proved*, it means the promise holds for every pair, and it found that out by reasoning about the code without running it. That is how every program in this book is checked, and it is why `coal` can say that every goal has a proof before it hands you a program.

Put the letters back before you go on.

## When hello fails

Even this program can go wrong. On Linux there is a file called `/dev/full` that behaves like a full disk, and you can send the greeting there:

```text
$ ./build/bin/hello > /dev/full
pia: main failed: NoSpace
```

The program noticed, said what the trouble was, and told the shell that it had failed. Hello world in C, as it is usually written, says nothing at all here and reports success.

You didn't write any code for that, and Pia wouldn't let you overlook it. `print` gives back a result that says whether the text was written. `main` ends with that result, so a failure reaches the shell. When there are two lines to print, the first result needs somewhere to go too:

<!-- untested: needs Pia.Io.Console's interface; tests/std/Inputs/console_run.pia runs `?` after print -->
```ocaml
import Pia.Io.Console.Console { print }

let main () =
  print "Hello, world!\n"?;
  print "The tank is empty.\n"
```

The `?` means "if this failed, stop here and pass the error on". Leave it out and `coal` stops you:

```text
src/Hello/Main.pia:6:3: error: this result is never used; pass its error on with '?', or 'match' it
```

Failing sensors get a chapter of their own later. For now it is enough to know that an error in Pia can't be dropped by accident.

## Trying things out

For a small question you don't need a program. `pia repl` reads one definition or expression at a time, proves it, and tells you the answer. Start it and type these lines, one by one:

<!-- repl: first.pia -->
```ocaml
let next (n : u8) : u8 = n + 1
let next (n : u8) : u8 requires n < 255 = n + 1
next 41
next 255
```

This is what comes back:

```console
$ pia repl < first.pia
[1]:1:28: failed: '+' does not overflow u8
  counterexample: n = 255, result = 256
[1]: error: 1 obligation failed; nothing was committed
next : (n : u8) -> u8  (* 1 proved *)
- : u8 = 42
[4]:1:1: failed: the precondition of 'next' holds
[4]: error: 1 obligation failed; nothing was committed
```

A `u8` is a whole number from 0 to 255, so there is no next one after 255, and the first definition is turned down. The second says that it must not be asked about 255, and is accepted. Then `next 41` is 42, and `next 255` is refused before it runs.

Press Ctrl-D to leave. The next chapter looks at `requires` and `ensures` properly, with something at stake.

## Try it

1. Make the program greet you by name.
2. In `larger`, delete the line `ensures result = a || result = b` and change the code so that the promise that is left still holds but the function is useless. How large an answer can you give?
3. In the REPL, write `smaller`, with promises to match, and try it on a few numbers.
