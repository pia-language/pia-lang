# Embedding sessions in a program

A program can hold Pia sessions of its own and give them definitions while it runs: a database that compiles each query, a server that takes rules from its operators, a tool that lets people script it. Each definition is proved before it joins the session, as in [`pia repl`](repl.md), and a cell that is not proved changes nothing. The library has a C interface, [`src/embed/pia.h`](https://github.com/pia-language/pia-lang/blob/main/src/embed/pia.h), and [ADR 0139](adr/0139-embedded-repl-sessions.md) has the design.

What works today is submitting cells, within limits, cancelling them, calling a definition from C through a pointer that follows its redefinitions, and forking a session. A Pia program does the same through [`Pia.Repl`](#from-a-pia-program), where misuse does not compile.

## A first session

```c
#include "embed/pia.h"

#include <stdio.h>
#include <string.h>

int main(void) {
  pia_session *s = pia_session_new(NULL);
  const char *cell = "let mean (a : u8) (b : u8) : u8 "
                     "ensures result <= a || result <= b "
                     "= a / 2 + b / 2";
  pia_result *r = NULL;
  pia_status status = pia_submit(s, cell, strlen(cell), &r);
  fputs(pia_result_text(r), stdout); /* what it proved, or why not */
  pia_result_free(r);
  pia_session_free(s);
  return status == PIA_INSTALLED ? 0 : 1;
}
```

With Bazel, a C or C++ target depends on `//src/embed`. Without it, use what comes in the [toolchain download](agents.md), in the prebuilt `latest` now and in releases from [0.3.0](releases/0.3.0.md) on: `lib/libpia.so` (`libpia.dylib` on macOS) and `include/embed/pia.h`. With `PIA` as the folder of `piac`, such as `~/.local/pia`:

```sh
cc -o host host.c -I$PIA/include -L$PIA/lib -lpia -Wl,-rpath,$PIA/lib
```

The library exports only names that start with `pia_`, so the LLVM and Z3 inside it cannot meet another copy in your program. The `pia` tool runs from the same file. To run the program on another machine, take the library along and give the link an rpath that finds it there.

Every submission ends in one status, and only the first one changes the session:

| Status | Meaning |
| --- | --- |
| `PIA_INSTALLED` | everything in the cell is proved and in place |
| `PIA_REFUSED` | something is wrong or not proved; the result says what, with a counterexample where there is one |
| `PIA_OVER_LIMIT` | the cell reached a limit, which the result names |
| `PIA_CANCELLED` | `pia_cancel` ended it |
| `PIA_BUSY` | another thread is in this session |
| `PIA_INVALID` | an argument is not usable, such as an empty cell or a REPL command |

A goal proved on the way to a refusal or a limit stays proved, so submitting the cell again goes on from there. `pia_redefine` replaces definitions and `pia_forget` removes one. `pia_result_text` is what `pia repl` prints, and `pia_result_json` what [`pia repl --json`](repl.md) does.

## Calling a definition

`pia_export` gives a definition an address that C can call. The host says what it relies on, as the definition up to its `=`, and the definition has to meet that contract, which may promise less than the definition's own:

```c
typedef uint8_t (*mean_fn)(uint8_t, uint8_t);

/* The mean of 20 and 40, by the session's newest definition of it. */
int call_mean(pia_session *s) {
  const char *relies = "let mean (a : u8) (b : u8) : u8 "
                       "ensures result <= a || result <= b";
  pia_function f = NULL;
  if (pia_export(s, relies, strlen(relies), &f, NULL) != PIA_INSTALLED)
    return -1;
  int mean = ((mean_fn)f)(20, 40);
  pia_release(s, f);
  return mean;
}
```

- **A call runs the newest definition.** The address stays the same when a cell replaces `mean` or anything it calls. A call that has started ends in the definitions it started with, all from the same cell, and their code is freed by the next cell after the last such call returns.
- **The contract stays.** While the export is out, a cell that would break it is refused, and so is one that would change what its words mean, by replacing a type or a spec function it names. `pia_release` ends the export and lifts this.
- **C is not checked.** The host has to call through the function's real type, which [the C ABI](codegen.md#c-abi) gives, and to meet its `requires`.
- **Calls may overlap**, from any threads and during a cell, on the stack of the thread that calls. A function that uses a [state](repl.md), a static such as a default heap, or an imported module is the exception, since those are one thread's at a time, and an interface does not say whether its module keeps any. Such calls take turns, over the whole session, and wait while a cell changes what they use. Give threads a session each to run them side by side.
- **An export costs** about 20 ns a call, for the count that keeps its code alive. Calls inside the session cost nothing extra. A cell checks and compiles again what each export reaches, but makes new machine code only where that has changed.

## Forking a session

`pia_session_fork` makes a new session that starts with all that another one has defined. A database can prepare one session with its schema and its library, and fork it for each query:

```c
/* Runs one query in a session of its own, with less time than the schema
 * had. */
pia_status prepare(pia_session *schema, const char *query, pia_result **why) {
  pia_session *s = NULL;
  pia_status status = pia_session_fork(schema, &s);
  if (status != PIA_INSTALLED)
    return status;
  pia_session_set_limit(s, PIA_LIMIT_DEADLINE_MS, 5000);
  status = pia_submit(s, query, strlen(query), why);
  pia_session_free(s); /* or export the query's function, and keep it */
  return status;
}
```

The definitions come with their proofs, so the fork proves only what is new, and the states come with the values they have at that moment. What compiled modules and statics keep starts again, and exports stay with the session they were made in. From then on the two share nothing: each can be used on its own thread, and either may end first. While a thread is in the parent, forking it says `PIA_BUSY`.

A fork of a session with fifty small definitions takes 1 ms and, with a first definition of its own, 2.5 MB. Beside a large import a fork's cells take as long as the parent's: with one definition that uses `Pia.Mem.HashMap`, about 1 s for a definition that does not use the map and 3 s for one that does ([#1783](https://github.com/pia-language/pia-lang/issues/1783)).

## Threads

A cell is proved on the thread that submits it, and the library starts no thread of its own. It brings a stack for that work, so the host's thread may have a small one. Sessions share nothing, so a program may use many at once, each on one thread at a time. `pia_options_set_threads` gives a session's cells more solver threads, which the library then starts. A session's code that runs a `spread` is the other exception: it uses one pool of worker threads, one per core, which the first `spread` starts and all sessions share, as in a compiled program.

## Limits

Each limit is for one cell. Zero turns one off. `pia_options_set_limit` sets one for the sessions made with those options, and `pia_session_set_limit` changes it for one session's next cells:

```c
pia_session *small_session(void) {
  if (pia_api_version() != PIA_API_VERSION)
    return NULL; /* the library is not the one this was compiled for */
  pia_options *o = pia_options_new(); /* the defaults below */
  pia_options_set_limit(o, PIA_LIMIT_DEADLINE_MS, 5000);
  pia_session *s = pia_session_new(o); /* copies the options */
  pia_options_free(o);
  return s;
}
```

`pia_result_work`, `pia_result_nodes` and `pia_result_ms` say what a cell took, in the units of the first, third and fourth rows, so a program can set its limits from what its own cells need.

| Limit | Counts | Default |
| --- | --- | --- |
| `PIA_LIMIT_WORK` | Z3's resource count, over all of the cell's goals; the same on every machine | 200,000,000 |
| `PIA_LIMIT_SOLVER_MEMORY` | bytes Z3 holds at a time, on each solver thread | 1 GiB |
| `PIA_LIMIT_NODES` | syntax nodes after expansion, the session's own definitions and imports included | 2,000,000 |
| `PIA_LIMIT_DEADLINE_MS` | wall-clock time | 60,000 |

For scale, a definition that inserts into a `Pia.Mem.HashMap` and reads from it takes 4.5 million of the work and 131,000 of the nodes, nearly all of them the import's.

- **Work** is counted after each query, and a query may take no more than what was left when its goal began. A goal that needs several queries can go over by one of them.
- **Solver memory** is looked at where Z3 polls its own limits, and Z3 can allocate a good deal between two polls. A query that grew to 1.9 GB without a limit ended with the process 276 MB larger under a limit of 128 MB, and 479 MB larger under one of 256 MB. Leave room for twice the limit. Z3 takes about 40 MB to start a query, so a limit below 64 MB refuses nearly everything.
- **The compiler's own memory**, in MLIR and LLVM, cannot be counted for each session. The limit on nodes stands in for it.
- **The deadline** and `pia_cancel` interrupt Z3. Between queries they are looked at from one pass to the next, so a cell with many definitions can take some time more.

No limit stops code that runs. So a session defines and does not run: it refuses a bare expression, does not evaluate constants, and does not let metaprograms call compiled code. `pia_options_set_evaluate` turns all three on, for a program that trusts what it submits. The initial value of a [state](repl.md) is computed either way.

## Modules

A cell can `import` a compiled module, as in [`pia repl`](repl.md). `pia_options_add_interface_path` names a directory of `.piai` files, and `pia_options_add_module` an object file.

## From a Pia program

`Pia.Repl` is the same library for a program written in Pia. `R.exports "f" t` declares `f`, which gives the session's own function `f` as a [function reference](tour.md) of the arrow type `t`:

<!-- example: priced.pia -->
<!-- flags: --iface-path=. -->
```ocaml
import Pia.Repl.Repl as R
import Pia.Core.Option.Optional

let rule = type (cents : int{0..1000000}) -> u32
  ensures result <= cents

R.exports "discount" rule
R.submits "add_default" "let discount (cents : int{0..1000000}) : u32 = 0"

(* The price under the rule that `text` defines, or the full price if the
   session refuses the text or what it defines is not a `rule`. *)
let price (s : R.session) (text : [u8]) (cents : int{0..1000000}) : u32
  ensures result <= cents
= let _ = R.installed (R.redefine s text) in
  match discount s with
  | None -> cents
  | Some f -> cents - f cents

let main () : i32 =
  match R.options_new with
  | None -> 1
  | Some options ->
    (let made = R.start options in
     R.options_free options;
     match made with
     | None -> 1
     | Some s ->
       (let ready = R.installed (add_default s) in
        R.finish s;
        if ready then 0 else 1))
```

`price` proves that it never subtracts too much, whatever text arrives while the program runs. The proof rests on the contract of `rule`, which the session proves of a function before it gives it out:

```console
$ piac --emit=interface -o . lib/Pia/Core/Order.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Core/Option.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Repl.pia
$ piac --verify --iface-path=. --trust-report priced.pia
...
priced.pia:7:1: trusted: that the function reference 'c_discount' returns meets Pia.Core.Option.option<rule>
...
```

- **A session, its options and a receipt are `@linear`**, so a path that forgets to end one does not compile, nor does using one after its end.
- **A reference is lent from its session.** Calling it after `R.finish s`, or returning it without `borrowed(s)`, does not compile, also when a record or another function has carried it there.
- **The contract travels as text**, since the session proves it in an environment of its own. So `exports` takes contracts that mean the same there: integer, range, float and `bool` types and arrays and slices of them, core operations, `len`, indexing, `old`, `if` and quantifiers. It refuses anything that names the program's own types or functions.
- **`check_f`** says why there is no `f`: it gives the receipt of the export. `R.text` and `R.json` copy a receipt's words into a buffer of the caller's.
- **The trust report** lists the library's functions and each exported contract. The program trusts the session for them, and the session proves them.

A Bazel `pia_binary` that uses it has `//lib/Pia:repl` in its `deps` and `//src/embed:from_pia` in its `cc_deps`. A [`coal`](coal.md#programs-that-embed-sessions) package only imports it: coal links the library that came with `piac`. Submitting proves the cell on the thread that calls. A sender that a scheduler can start is planned for a later release ([#1730](https://github.com/pia-language/pia-lang/issues/1730)).

## What can go wrong

A crash inside Z3 or LLVM takes the host down with it, since they run in its process. The memory of a type's default heap is not given back when a session ends, so a program that makes many sessions that use containers should give them allocators of their own.
