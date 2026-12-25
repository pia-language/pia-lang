# Embedding sessions in a program

A program can hold Pia sessions of its own and give them definitions while it runs: a database that compiles each query, a server that takes rules from its operators, a tool that lets people script it. Each definition is proved before it joins the session, as in [`pia repl`](repl.md), and a cell that is not proved changes nothing. The library has a C interface, [`src/embed/pia.h`](https://github.com/pia-language/pia-lang/blob/main/src/embed/pia.h), and [ADR 0139](adr/0139-embedded-repl-sessions.md) has the design.

What works today is submitting cells, within limits, and cancelling them. Calling a definition through a C function pointer that follows its redefinitions, forking a session and the Pia interface come next ([#1607](https://github.com/pia-language/pia-lang/issues/1607)).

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

With Bazel, a C or C++ target depends on `//src/embed`. The releases do not have the library yet.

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

## Threads

A cell is proved on the thread that submits it, and the library starts no thread of its own. It brings a stack for that work, so the host's thread may have a small one. Sessions share nothing, so a program may use many at once, each on one thread at a time. `pia_options_set_threads` gives a session's cells more solver threads, which the library then starts.

## Limits

Each limit is for one cell. Zero turns one off.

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

## What can go wrong

A crash inside Z3 or LLVM takes the host down with it, since they run in its process. The memory of a type's default heap is not given back when a session ends, so a program that makes many sessions that use containers should give them allocators of their own.
