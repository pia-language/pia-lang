# 145. A string literal is bytes the verifier knows, `print` returns its error, and `main` may return a result

Date: 2026-12-28

Status: Proposed. Dean asked for string literals and `print` in the next minor release ([#2238](https://github.com/pia-language/pia-lang/issues/2238)), and chose on the [design doc](https://claude.ai/artifact/U6P8zd9Q1ztb2YP7A6692H) that a `print` that fails returns the error, that every function is imported, `print` too, that literals have a type of their own, and that there are raw ones. The rest is for review. All of it is built. Builds on [ADR 0028](0028-error-propagation-and-cleanup.md) (errors), [ADR 0039](0039-module-and-interface-syntax.md) (imports) and [ADR 0048](0048-buffers-whose-elements-hold-slices.md) (slices of slices).

## Context

The first program of the Pia book could not be written. A string literal worked only inside a metaprogram, so a program spelled its text as a list of numbers, and to show it, made a `Pia.Sys.Fs.file` for descriptor 1 and took the result apart. Hello world was eight lines, and none of them was about hello.

Three parts of the compiler read a string's escapes and disagreed. In a metaprogram `"\0"` was the digit 0 and `"\q"` was `q`, without a word.

## Decision

This is a whole program:

```ocaml
import Pia.Io.Console.Console { print }

let main () = print "Hello, world!\n"
```

### 1. A string literal is bytes

`"Hello"` is read-only data that lasts as long as the program. It is a `[u8]`, unless a `[u8; n]` is expected; then it is that array, and a literal that is not `n` bytes long is an error. The verifier knows the length and every byte.

- **The bytes are the UTF-8 of the characters.** No zero byte is added. C needs one, so `"name\0"` says so.
- **The escapes are `\n`, `\t`, `\r`, `\0`, `\"`, `\\` and `\x41`.** Any other is an error, so a later release can give one a meaning without changing a program. One function reads them for the whole compiler.
- **A literal is never written.** Passing one as `out` or `inout` is an error. A `mutable [u8; n]` that starts as one is a copy.
- **The type `str`** in the design's sketches is text known to be UTF-8. It is not built. When it is, a literal can be one where a `str` is expected, as it is an array today where one is expected, and programs that use `[u8]` keep their meaning.

### 2. `print` returns its error

`Pia.Io.Console` exports `print`, to standard output, and `print_error`, to standard error. Each takes a `[u8]`, writes exactly those bytes, and returns `result unit Pia.Sys.Fs.errno`. They are ordinary Pia over `Pia.Sys.Fs.write_all`, and the compiler knows nothing of how they work.

A `print` can fail: the disk is full, or the program was started with standard output closed. What each language does with a hello world whose output is `/dev/full`:

| Language | What it says | Exit status |
| --- | --- | --- |
| C, `printf` | nothing | 0 |
| Python 3, `print` | a traceback | 1 |
| Rust, `println!` | a panic | 101 |
| Pia, `print` | `pia: main failed: NoSpace` | 1 |

Every other failure in Pia is a `result`, so this one is too. The cost is a `?` after each `print` but the last. Stopping the program from inside `print` was the other choice. It would let any call end a proved program before its cleanup ran.

`print` is imported like any other function. An earlier draft let a file name it with no import; one name with a rule of its own was not worth the line it saved. A file that calls `print` and has none is told the import to write.

### 3. A literal has a type of its own

Dean asked for it on the design doc: a function can say that it must have a literal, and operations between literals have a meaning of their own.

`literal` is the type of text the compiler knows in full. It turns into a `[u8]` or a `[u8; n]` where one is expected, which is all that section 1 says. A `[u8]` never turns into a `literal`.

```ocaml
import Pia.Io.Console.Console { print_error }

let complain (what : literal) = print_error ("error: " ++ what ++ "\n")
```

- **`++` joins two literals** into one, while compiling. Neither side may be a `[u8]`.
- **`s.[lo .. hi]` is a literal** when both bounds are known while compiling, and otherwise a `[u8]`, whose bounds are proved.
- **`len s`, `s.[0]` and `s = t`** are constants. Equality compares the bytes, never where they are stored.
- **A choice between two literals** made while running is a `[u8]`, and so is the type a generic takes from a literal.
- **The binary holds a literal's bytes only if the running program reads them.** They have no symbol, and equal literals may share storage. So a program cannot rely on finding one in its binary, nor use one to hide a secret.
- **A function with a `literal` parameter is made for each literal it is given**, as a generic is for each type, and its contract is proved for each. One that nothing calls is not proved, and piac says so. An interface exports it with its definition, as it does a generic, and an importer makes and proves its own.
- **A function whose result is a `literal`** takes only literals, has no contract, and is worked out where it is called.
- **A `let` that says `[u8]`, or a `mutable` one, holds bytes**, not a literal.

### 4. `main` may return a result

`main` returned a unit or an integer. It may now return a `result` of one of those. `Ok` gives the exit status, and 0 when it holds nothing. An `Err` writes `pia: main failed: ` and the error's name to standard error, and exits with 1. This is the form in which the launch already reports an `@init` that failed ([ADR 0033](0033-module-initialisation-and-registries.md)), which exits with 70.

In a `main` whose type is not written, the first `?` settles it: the error is the one that `?` passes on. Any other function still writes its type to use `?`, since its callers read it.

### 5. A `match` may compare strings

`match` on a `[u8]` takes string literals as patterns and needs an arm that takes the rest:

```ocaml
let run (command : [u8]) : u8 =
  match command with
  | "build" -> 1
  | "test" -> 2
  | _ -> 64
```

It means the comparisons it stands for: the length, and then each byte. So inside an arm the verifier knows the length and every byte of what was matched, and no invariant is written.

### 6. Raw string literals

Dean asked for raw literals on the design doc, as C++ has them, so that a regular expression or a page of text is not written in escapes. `R"(` starts one and `)"` ends it:

```ocaml
let number = R"(\d+\.\d+)"
let call = R"re("\((\w+)\)")re"
```

- **Every character is itself**, with no escapes. Blanks and line ends stay as written, the first line end too. A line end is one `\n` whatever the file uses, so a checkout on Windows does not change the program.
- **A word before `(`** and after `)` lets the text hold `)"`. It is C++'s: at most 16 characters, and no blank, quote, parenthesis or backslash.
- **It is a string literal** in every other way: its type, `++`, patterns, and in metaprograms and attributes.
- **`R` stays a name.** Only `R"`, a word and `(` with nothing between them start a raw literal. A constructor or metaprogram `R` applied to a string that has a `(` so near its start needs a space now, `R "(a)"`.

## How it is built

1. String literals, one reader of escapes, and the migration rule `string-escapes`.
2. `Pia.Io.Console`, and a `main` that returns a result.
3. String patterns.
4. `coal new` makes a package that says hello, and the book's first chapter.
5. The type `literal` and its operations.
6. Raw string literals.

## Consequences

- **Breaking.** An unknown escape was accepted, and `\0` and `\x` inside a metaprogram change their meaning. `piac migrate` drops a backslash that did nothing, and reports the other two, since only a person knows which was meant ([migrations](../migrations.md)).
- **Nothing is buffered.** Each `print` is one write to the system. A program that writes many small pieces should gather them first. A buffered writer belongs with formatting.
- **A number cannot be printed yet** without turning it into bytes first, with `Pia.Core.Charconv`. Formatting is its own design, `Pia.Text.Format` ([ADR 0040](0040-cpp23-standard-library-in-pia.md), [ADR 0051](0051-variadic-generics-and-foreign-varargs.md)).

The [checklist](README.md#before-you-propose-an-adr):

- **Strongest guarantee by default.** A failed write is reported by default, and ignoring one is written out: `let _ = print s in`.
- **Deferred steps.** `str`, formatting and buffering are later designs. Without them `print` still does all that its name says for bytes.
- **No workarounds.** `print` takes the text and nothing else.
