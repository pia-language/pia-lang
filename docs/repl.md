# The REPL

`pia repl` is an interactive Pia session. Each definition you enter joins a persistent environment, as in a Lisp REPL, and later input can use it, ask about it and redefine it. Nothing is relaxed for interactive use: a definition joins the environment only when every proof obligation in the whole environment is proved, and an expression is proved before it is compiled and run. The design is [ADR 0031](adr/0031-verified-repl-and-live-environment.md).

Build it with:

```sh
bazel build //tools/pia
alias pia="$PWD/bazel-bin/tools/pia/pia"
```

## A session

<!-- repl: session.pia -->
```ocaml
let sum (a : u8) (b : u8) : u16
  ensures result >= a
= a + b
sum 200 100
let limit : u8 = 200
let bump (a : u8) : u8 = a + 1
let bump (a : u8) : u8 requires a < 255 = a + 1
let bump (a : u8) : u8 requires a < 200 = a + 1
:redef let bump (a : u8) : u8 requires a < 200 = a + 1
bump 41
bump 250
:type sum 1 2
:env
```

Each cell is proved first. `bump` in cell 4 can overflow, so it is refused with a counterexample, and cell 5 adds the precondition that rules it out. Cell 6 tries to define `bump` again, which the no-shadowing rule forbids, so cell 7 replaces it with `:redef`. Calling `bump 250` fails its precondition at compile time, so it never runs:

```console
$ pia repl < session.pia
sum : (a : u8) -> (b : u8) -> u16  (* 2 proved *)
- : u16 = 300
limit : u8 = 200
[4]:1:28: failed: '+' does not overflow u8
  counterexample: a = 255, result = 256
[4]: error: 1 obligation failed; nothing was committed
bump : (a : u8) -> u8  (* 1 proved *)
[6]:1:1: error: 'bump' is already defined in cell [5]; Pia does not allow shadowing (ADR 0022), so name it bump' or replace it with :redef
bump : (a : u8) -> u8  (redefined)  (* 1 proved *)
- : u8 = 42
[9]:1:1: failed: the precondition of 'bump' holds
[9]: error: 1 obligation failed; nothing was committed
sum 1 2 : u16
[1] let sum : (a : u8) -> (b : u8) -> u16
[3] let limit : u8
[7] let bump : (a : u8) -> u8
```

On a terminal, `pia repl` prints a banner and reads cells with a line editor: arrows and the usual Emacs keys move and edit, Up and Down step through the history (kept in `~/.pia_history`), and Ctrl-D leaves.

## Cells

A cell is one input: Pia code, or a command that starts with `:`. Code can hold several top-level items. A definition goes on to the next line until its `=`, so a header can be followed by its contracts on the lines below, and a cell also goes on while a bracket, a comment, a string or a quote is open, or while the last line ends with a token that needs more, such as an operator, `then` or `in`. On a terminal an empty line ends a cell early. On a pipe, a cell ends where the next line starts at column 1.

Each cell is checked together with the environment, as one program:

- **Definitions** (`let`, types, `let meta` metaprograms and operators) join the environment if everything verifies. A constant's value is shown with its type.
- **Expressions** are evaluated. Any expression can start at column 1, such as `1 + 2`, on its own or after a definition in the same cell; in a file only a metaprogram's call can. A line that starts with `-` at column 1 starts a new expression too, so a subtraction that goes on to the next line indents it. Each one becomes a hidden constant that is verified like any definition, so a call outside a precondition fails before anything runs. It is then compiled for the host with the ORC JIT and run, and its value is shown as `- : type = value`. Expressions do not join the environment.
- **Metaprograms run** as they do in a file: operators declared in earlier cells apply to later ones, `@derive(eq)` adds its functions, and a top-level call of a `let meta` function adds the items it returns.

A cell is a transaction. If any obligation fails, or is not proved and not accepted with `:allow`, nothing in the cell is committed, and the failures are shown with their counterexamples. So the environment is always a program that verifies.

Locations are written `[cell]:line:col`, counting lines within the cell.

## Redefinition

Pia has no shadowing ([ADR 0022](adr/0022-metaprogram-hygiene.md)), and the REPL keeps that rule: defining a name that already exists is an error that suggests a primed name such as `bump'`. To replace a definition, use `:redef`. The new definition is checked in place of the old one together with everything else, so each definition that uses it is proved again against the new one. If any of those proofs breaks, the redefinition is refused, and nothing changes.

`:forget name` removes a definition the same way. It is refused while anything still uses it.

A name that a metaprogram call generated belongs to that call: redefine the call instead.

## Live redefinition

`:spawn <expr>` proves an expression, then runs it on a thread of its own, so the session carries on while it runs. Redefining a function the task uses swaps the new code into the running task, as in Lisp, as long as the change is proved safe for code that is already running ([ADR 0031](adr/0031-verified-repl-and-live-environment.md)):

- **Every definition is called through a slot.** In the REPL, a call from one definition to another loads the callee's current code from its slot. Committing a redefinition stores the new code in the slot, so each call that starts afterwards runs it, while calls already running finish on the code they started in. The engine holding old code stays alive until no task uses it.
- **A refinement swaps at once.** The task's code was proved against the old definition's contract. So the new definition's body is proved against that old contract as well as its own, as a hidden function: its obligations under the old `requires`, and the old `ensures`. If that proof holds and the type is unchanged, the swap is safe for the running task wherever it is, and the result says `swapped into running task 1`.
- **Any other change swaps together with its callers.** If the new body does not meet the old contract, or its type changed (also when a record type it uses changed), the code that calls it was proved against something that no longer holds. The redefinition and everything that uses it are verified again, as always, and then the changed definition and every definition that calls it are swapped together, at a moment when no task is running any of them. Calls into that set from outside it wait while the set drains, for at most two seconds. Their callers outside the set relied only on contracts that did not change, so they carry on. If a task never leaves the set, for example because its own expression calls a definition in it, nothing is committed until the task finishes.
- **Everything else is the same as without tasks.** Definitions no running task can reach change freely. `:forget` and `:reset` wait for the tasks that need what they would remove.

To find that moment, code that a task may run counts its calls in progress, one counter per definition. That costs a few nanoseconds per call, so the REPL counts only in code compiled while a task runs or for `:spawn`. Compiled programs never count.

Quitting ends the tasks that are still running. A `spread` in a cell or a task runs in parallel, as in a compiled program.

<!-- repl: live.pia -->
```ocaml
let step (a : u64) : u64
  requires a < 1000
  ensures result = 1
= 1
let total (n : u64) : u64
  requires n <= 8000000000
= let s : mutable u64 = 0 in
  for i in 0 .. n
    invariant s <= 2 * i
  do s <- s + step 5 done;
  s
:spawn total 1000000000
:redef let step (a : u64) : u64 requires a < 1000 ensures result = 1 = 2 - 1
:redef let step (a : u64) : u64 requires a < 1000 ensures result <= 2 = 2
:wait 1
```

```console
$ pia repl < live.pia
step : (a : usize) -> usize  (* 1 proved *)
total : (n : usize) -> usize  (* 4 proved *)
task 1 (total 1000000000) running
step : (a : usize) -> usize  (redefined, swapped into running task 1)  (* 2 proved *)
[5]: error: 'step' no longer refines what running code was proved against (the new body does not meet the old contract: the postcondition holds (the old contract at [4]:1:44)), so it can only be swapped together with 'total', which calls it, at a moment when no task is running any of them, but task 1 stayed inside 'total' for 2000 ms; nothing was committed (wait for the task with :wait)
task 1 (total 1000000000) done: usize = 1000000000
```

The second `step` would still let `total` verify, but `total` was proved against `result = 1`, and the task never leaves `total`, so the change waits for it. With one more level of calls, the same change goes through while the task runs:

<!-- untested: the final value depends on when the swap happens -->
```ocaml
let chunk (k : u64) : u64
  requires k <= 1000
  ensures result <= 2 * k
= let s : mutable u64 = 0 in
  for i in 0 .. k
    invariant s <= 2 * i
  do s <- s + step 5 done;
  s
let many (n : u64) : u64
  requires n <= 8000000
= let s : mutable u64 = 0 in
  for i in 0 .. n
    invariant s <= 2000 * i
  do s <- s + chunk 1000 done;
  s
:spawn many 1000000
:redef let step (a : u64) : u64 requires a < 1000 ensures result <= 2 = 2
:wait 2
```

```console
task 2 (many 1000000) running
step : (a : usize) -> usize  (redefined, swapped into running task 2 at a moment when no task was running 'chunk' or 'step')  (* 1 proved *)
task 2 (many 1000000) done: usize = 1497312000
```

`chunk` still verifies with the new `step`, and `many` relies only on `chunk`'s contract, which did not change. So `step` and `chunk` are swapped together between two calls of `chunk`. Every call of `chunk` ran wholly on the old code or wholly on the new, which is why the value is a multiple of 1000.

### Boxes

A box over a concept, such as `box Shape` ([tour](tour.md#boxes-over-concepts)), works in the REPL as in a compiled program, and its table follows the redefinition rules above ([ADR 0071](adr/0071-function-references.md#6a-tables-in-the-repl)). The session derives each table from the type, the concept and the functions that implement it, and keeps it out of reach of cells and metaprograms:

- **A table's entry calls the implementation through its slot.** Redefining `area` for `square` with a body proved against its old contract changes the slot, not the table, so a task's live boxes call the new body from their next call on.
- **An implementation that no longer meets the concept is refused.** The use check of `square` against `Shape` is one of the definitions proved again, and its failed goal is named `Shape<square>`.
- **A concept does not change while a task's code names it.** Adding, removing or reordering a requirement lays out every table for the concept again, and the running code indexes the old layout, so the change waits for the task. With no task running, the concept changes and every table is made again.

Boxes live only in tasks and cells, since state holds integers and bools. So a type whose layout changes waits for the tasks that use it, as any type does (see [Limits](#limits)), and no table of an old layout outlives its task.

### Metaprograms that change the environment

The REPL gives metaprograms the environment as data, through `Pia.Live`: `listing ()` lists every definition, and `redefine x` turns the definitions in the syntax `x` into replacements ([metaprograms](meta.md#comments-and-literate-programs)). A metaprogram's changes take exactly the same path as a `:redef` cell, so nothing it does can install code that is not proved, and a definition a running task uses is swapped in only if it refines the old one:

```ocaml
let meta faster () =
  redefine `( let step ($!a : u64) : u64 requires $!a < 1000 ensures $!result = 1 = 1 + 0 )
```

`Pia.Live` exists only in the REPL. `piac` refuses `redefine`, and compiled programs call functions directly, with no slots.

## State

A `let` with no parameters whose type says `mutable` is a *state*: a value that persists from cell to cell, which definitions can read and change ([ADR 0031](adr/0031-verified-repl-and-live-environment.md)). Its `invariant` is a fact that every definition must keep:

<!-- repl: state.pia -->
```ocaml
let count : mutable u8
  invariant count <= 100
= 0
let bump () : unit = if count < 100 then count <- count + 1 else ()
bump ()
bump ()
count
let tick () : unit = count <- count + 1
:redef let count : mutable u16 invariant count <= 1000 = old count * 10
count
```

```console
$ pia repl < state.pia
count : mutable u8 = 0  (* 1 proved *)
bump : () -> unit  (* 5 proved *)
- : unit = ()
- : unit = ()
- : u8 = 2
[1]:2:19: failed: 'tick' keeps the invariant of 'count'
[6]: error: 1 obligation failed; nothing was committed
count : mutable u16 = 20  (redefined, migrated from mutable u8)  (* 3 proved *)
- : u16 = 20
```

`tick` could take `count` past 100, so it is refused, and the failure points at the invariant it would break.

- **How it is proved.** Every definition that uses a state, directly or through a call, takes it as a `borrowed inout mutable` one-element buffer, so the verifier treats it like any other buffer. Each such definition requires the invariant and ensures it, every loop in it has the invariant as a loop invariant, and a definition that never writes the state ensures it is unchanged. The initial value is proved to meet the invariant. Since an invariant holds whenever no call is in progress, a redefinition of a function that uses a state keeps the invariant too: its contract includes it.
- **Migration.** `:redef` of a state starts it again from its new initial value, unless the value names `old count`, the value of the definition it replaces. Then the new value is computed from the old one, and proved to meet the new type and the new invariant for every old value the old invariant allows. Above, `old count * 10` fits in `u16` and stays at most 1000 because the old `count` is at most 100. Going back to `u8` with `old count` would be refused, since `old count` may be 1000.
- **Tasks.** A state that a running task uses belongs to the task until it finishes. Reading it, writing it, redefining it or forgetting it waits for the task, so a task and the session never race on it. Functions that use it can still be redefined while the task runs, as above: a new body that keeps the old contract, and with it the invariant, is swapped into the task.
- **Cells.** A cell can be a statement, such as `count <- 7`, and its result is checked against the invariant like any definition's.

A state is an integer or a `bool` for now. Compiled programs have the same state, proved the same way, as [module state](tour.md#module-state) ([ADR 0120](adr/0120-one-default-heap-per-type-in-module-state.md)).

## Imports

A cell can import an interface of a compiled module, as a file does ([ADR 0039](adr/0039-module-and-interface-syntax.md)). Its functions are then proved against the interface's contracts, and calls run the module's own code:

```sh
piac --emit=interface -o build pixels.pia
piac --emit=obj --target=x86_64-unknown-linux-gnu -o build/pixels.o pixels.pia
pia repl --iface-path=build --module=build/pixels.o
```

`--iface-path=DIR` says where `import M.I` finds `M.I.piai`, and each `--module=FILE` names an object file that `piac --emit=obj` or `pia_library` made. A session links the object behind an import, and the objects that one needs in turn, once, when a cell imports it. The checks are those of a [link](abi.md#layer-2-the-certificate-check): the object must provide the very interface the cells are proved against, by its certificate. Goals its module accepted unproved are listed. With `--no-run`, an import needs only the interface.

- **State.** A module's state lasts until the session ends or `:reset`. Its init runs when it is linked, after the inits it needs, and its state is dropped at the end ([ADR 0033](adr/0033-module-initialisation-and-registries.md)).
- **A state that an interface lists** ([theories](theories.md#a-state-that-an-interface-lists)) can stand in the contracts and asserts of cells, as `ensures C.n = 0`. The module holds its value.
- **Statics.** A static of a type ([ADR 0120](adr/0120-one-default-heap-per-type-in-module-state.md)), such as the default heap that containers allocate from, has one instance per type in a session, shared by cells and modules. An instance at a type that `:redef` changes starts again. One that is `@per_thread` is one for each thread, in cells and modules alike; a session's own state cannot be. Modules may have `@locked` states and states made of atomic cells, and so may a session's own generic types have tables of cells; its other states cannot be either.
- **An import is one entry of the environment.** `:env` lists it, and `:forget M.I` takes it out once nothing uses it. The session reads each interface once, so changing the file on disk changes nothing until `:reset`.
- **Tasks.** A module's functions may keep state, and an interface does not say which do. So while a background task that uses imported modules or statics runs, other cells cannot run code that uses any.

## Commands

| Command | |
| --- | --- |
| `:type <expr>` | the type of an expression, or of a definition |
| `:proof [<name>]` | a definition's obligations and how each was proved, or a summary of all of them |
| `:env` | the environment's definitions, with the cell each came from |
| `:source <name>` | a definition's source |
| `:redef <code>` | replace the definitions of the names `code` defines |
| `:forget <name>` | remove a definition that nothing uses |
| `:allow [<spec>]` | accept unproved obligations in a function, or at `[cell]:line[:col]`; with no argument, list what is accepted |
| `:limit [<n>]` | show or set the solver's limit per obligation, in Z3's resource count; 0 is no limit |
| `:spawn <expr>` | run an expression as a background task (see [Live redefinition](#live-redefinition)) |
| `:tasks` | the tasks, running or done, with their values |
| `:wait <n>` | wait for task `n` to finish, and show its value |
| `:load <file>` | run a file as one cell; for a literate `.pia.md` file, its `pia` blocks |
| `:reset` | empty the environment |
| `:help [<topic>]` | the list of commands and guide topics, or one topic of the language guide (see [MCP server](#mcp-server)) |
| `:quit` | leave |

`pia repl` takes the same `--allow-unproved=<spec>` flag as `piac`, and `--meta-cycles=N`, `--solver-rlimit=N` (the solver's limit per obligation, also `:limit`), `--timeout-ms=N` (a wall-clock safety net per obligation, ten minutes unless given) `--iface-path=DIR` and `--module=FILE` (see [Imports](#imports)), and `--no-run` (verify, but never compile or run). Files named on the command line are loaded first, each as one cell.

## What a cell costs

The environment is always a program that holds together, but a cell does not prove it all again. A cell that only adds functions, or only evaluates, leaves every earlier proof standing, so it looks just at the definitions it uses. One that changes, forgets or adds anything else verifies the whole environment, and solves only what it changed: the session keeps each proof under a hash of the goal's whole query, the key of [piac's proof cache](verifier.md), so a cell solves only the goals no earlier cell proved: its own, and those of any definition a `:redef` changed what is known about. After the 159 goals of [sediment transport](sediment.pia.md)'s first steps, for example, `1 + 1` solves nothing. Nor does a cell compile everything: it compiles the definitions its expression reaches that no earlier cell compiled, except while a background task is running, when a cell compiles the whole environment so that the task's next calls find the current code.

Whether a goal is proved does not depend on how busy the machine is. The solver's limit is Z3's deterministic resource count, 200,000,000 per obligation, which is a minute or so of work for most goals. An error says when a goal reached it, and `:limit <n>` raises it for the cells that follow. A goal proved under one limit stays proved under any other.

## JSON output

`pia repl --json` reads one JSON request per line and writes one JSON result per line, for scripts and tools. A request:

```json
{"id": 1, "code": "let sum (a : u8) (b : u8) : u16 = a + b"}
```

and its result, broken over lines here:

```json
{"cell": 1, "events": [
  {"kind": "proof", "method": "intervals", "name": "sum", "status": "proved", "text": "'+' does not overflow u16", "where": {"cell": 1, "column": 37, "line": 1}},
  {"kind": "defined", "name": "sum", "type": "(a : u8) -> (b : u8) -> u16"}], "id": 1, "ok": true}
```

`id` is copied from the request, if it has one. `--input=text` and `--output=json` mix the two: cells read as text, results written as JSON.

Each event has a `kind`:

| Kind | Fields | |
| --- | --- | --- |
| `defined`, `redefined` | `name`, `type`, `value`, `text` | a definition joined the environment; `value` for a constant; `type` is `type`, `meta` or `operator` for those items; `text` says which running tasks a redefinition was swapped into |
| `removed` | `name` | `:forget` removed it |
| `value` | `type`, `value` | an expression's value |
| `type` | `text`, `type` | `:type`'s answer |
| `proof` | `name`, `status`, `text`, `method`, `counterexample`, `where` | one obligation: `status` is `proved`, `failed`, `unproved` or `allowed`, `text` the claim, `counterexample` an object of names and values |
| `error` | `text`, `where` | |
| `info` | `text` | command output and notes |
| `task` | `name`, `text`, `type`, `status`, `value` | a background task: `name` is its number, `text` its expression, `status` `running` or `done`, and `value` its value once done |

`where` is `{"cell", "line", "column"}`. The exit status is 1 if any cell failed.

A cell that reached the verifier also has `stats`, what its proof took: `cell_ms`, `verify_ms`, `solve_ms` (wall clock, over `threads` solver threads) and `run_ms` (milliseconds); `compiled`, how many functions of the environment were compiled to run the cell; `cell_goals`, `cell_intervals` and `cell_smt` for the cell's own goals; `goals`, `proved`, `failed`, `unproved` and `allowed` for the cell and the definitions it was checked with; `kept`, how many of those a proof the session kept answered; `smt`, how many went to the solver, and `cost`, Z3's resource count for them; and `costliest`, the slowest of those: up to three of the cell's own, then up to three of the environment's, each with `name`, `text`, `status`, `ms`, `cost`, `where` and `cell` (true for the cell's own). The text output leaves them out, since times differ from run to run.

## MCP server

`pia mcp` serves a persistent REPL session over the Model Context Protocol (stdio transport), so an agent such as Claude can use Pia interactively. It has exactly two tools, in the style of Code Mode:

- **`execute {code, wait_ms?, json?}`** runs a cell, code or a command, in the session. It waits up to `wait_ms` (10 seconds by default) and returns the cell's result as the text `pia repl` prints. A cell that is still running returns its job number instead.
- **`poll {job, wait_ms?, json?}`** waits for a job and returns its state (`queued`, `running` or `done`) and, once it is done, its result.

With `json: true`, a result also carries the job, its state and the JSON result above as structured content. It is off by default because some clients, Claude Code among them, show the agent the structured content in place of the text, and the events are several times longer than the text.

A tool result is an error when the cell failed, so the agent sees failed proofs and counterexamples as errors to fix. The [agent skills](agents.md) teach an agent how to work with it.

The server also teaches the language itself, for agents that have no skills loaded:

- **Its `instructions`** (which clients put in the agent's context when it connects) are a primer of under 2 KB: the binding form, bounded integers, where contracts go, no shadowing, comments, and the list of guide topics.
- **`:help <topic>`**, sent through `execute`, returns one section of the guide: `syntax`, `facts`, `shapes`, `pitfalls`, `contracts`, `loops`, `termination`, `specs` and more (`:help` lists them). The same text is served as MCP resources, `pia://guide/<topic>`.
- **Every result says what its proof took**, after the REPL's text: the time for the cell, split into verifying (and the solver), running, and parsing and compiling; how many goals the cell raised and how each was proved, how many the environment has, and how many of them all were answered by proofs the session kept; and the slowest solver goals, the cell's own and the environment's apart, with their locations and Z3 resource counts.
- **A failed cell ends with hints**, one line per kind of failure, such as `hint: arithmetic is checked at the operands' width: ... (:help facts)`. They are only in the server's results, not in `pia repl`'s output.

The guide is cut from the `pia-language`, `pia-contracts` and `pia-mcp` skills when the server is built (`src/repl/embed_guide.py`), so it says what the skills say, and their examples are proved by the skills test. To use it from Claude Code:

```sh
claude mcp add pia -- "$PWD/bazel-bin/tools/pia/pia" mcp
```

### Claude driving a session

Here is Claude using the server from Claude Code to work through the examples on these pages. Each `>>>` is a tool call and each `<<<` is its result, verbatim apart from the edge detector's list of functions, which is cut short. The server was started in the repository's root, so `:load` takes paths from there. A result is the same text `pia repl` prints, and `(isError)` marks a cell that failed.

```text
>>> execute {"code": "let bump (a : u8) : u8 = a + 1"}
<<< (isError) [1]:1:28: failed: '+' does not overflow u8
  counterexample: a = 255, result = 256
[1]: error: 1 obligation failed; nothing was committed
>>> execute {"code": "let bump (a : u8) : u8 requires a < 200 ensures result = a + 1 = a + 1"}
<<< bump : (a : u8) -> u8  (* 2 proved *)
>>> execute {"code": "let double (a : u8) : u16 requires a < 100 ensures result = a + a = bump a + a - 1"}
<<< double : (a : u8) -> u16  (* 4 proved *)
>>> execute {"code": "double 41"}
<<< - : u16 = 82
>>> execute {"code": ":redef let bump (a : u8) : u8 requires a < 10 ensures result = a + 1 = a + 1"}
<<< (isError) [3]:1:69: failed: the precondition of 'bump' holds
  counterexample: a = 64
[5]: error: 1 obligation failed; the redefinition is not committed
>>> execute {"code": ":redef let bump (a : u8) : u8 requires a < 255 ensures result = a + 1 = a + 1"}
<<< bump : (a : u8) -> u8  (redefined)  (* 2 proved *)
>>> execute {"code": "let count : mutable u8\n  invariant count <= 100\n= 0"}
<<< count : mutable u8 = 0  (* 1 proved *)
>>> execute {"code": "let tick () : unit = if count < 100 then count <- count + 1 else ()"}
<<< tick : () -> unit  (* 5 proved *)
>>> execute {"code": "tick ()"}
<<< - : unit = ()
>>> execute {"code": "let tick' () : unit = count <- count + 1"}
<<< (isError) [7]:2:19: failed: 'tick'' keeps the invariant of 'count'
[10]: error: 1 obligation failed; nothing was committed
>>> execute {"code": ":redef let count : mutable u16 invariant count <= 1000 = old count * 10"}
<<< count : mutable u16 = 10  (redefined, migrated from mutable u8)  (* 3 proved *)
>>> execute {"code": ":reset"}
<<< the environment is empty
>>> execute {"code": ":load examples/edges/edges_buggy.pia"}
<<< (isError) [13]:13:29: failed: the index is within bounds
  counterexample: len src = 2311472508747907072, w = 0, m = 2311472508747907071, index = 2311472508747907072, length = 2311472508747907072
[13]:15:31: failed: the index is within bounds
  counterexample: len src = 17329207052307791873, w = 8255452159714263041, m = 9073754892593528831, index = 17329207052307791873, length = 17329207052307791873
[13]: error: 2 obligations failed; nothing was committed
>>> execute {"code": ":load examples/edges/edges.pia"}
<<< luma : (r : u8) -> (g : u8) -> (b : u8) -> u8  (* 6 proved *)
gray : (rgb : [u8]) -> (dst : out mutable [u8]) -> unit  (* 8 proved *)
mean_at : (src : [u8]) -> (w : usize) -> (m : usize) -> u8  (* 28 proved *)
...
edges : (rgb : [u8]) -> (w : usize) -> (luma_buf : out mutable [u8]) -> (smooth : out mutable [u8]) -> (dst : out mutable [u8]) -> unit  (* 3 proved *)
>>> execute {"code": ":reset"}
<<< the environment is empty
>>> execute {"code": ":load docs/cases/heartbleed.pia.md"}
<<< heartbeat : (req : [u8]) -> (resp : out mutable [u8]) -> usize  (* 22 proved *)
>>> execute {"code": ":load docs/cases/binary-search.pia.md"}
<<< search : (xs : [i32]) -> (key : i32) -> i32  (* 24 proved *)
>>> execute {"code": ":env"}
<<< [16] let heartbeat : (req : [u8]) -> (resp : out mutable [u8]) -> usize
[17] let search : (xs : [i32]) -> (key : i32) -> i32
>>> execute {"code": "let spin (n : u64) : u64 =\n  let i : mutable u64 = 0 in\n  while i < n\n    invariant i <= n\n    decreases n - i\n  do i <- i + 1 done;\n  i"}
<<< spin : (n : usize) -> usize  (* 4 proved *)
>>> execute {"code": ":spawn spin 3000000000"}
<<< task 1 (spin 3000000000) running
>>> execute {"code": ":wait 1"}
<<< task 1 (spin 3000000000) done: usize = 3000000000
```

Here is what each step shows:

- **Contracts.** The first `bump` can overflow, so it is refused with the input that breaks it. The second adds a precondition and an `ensures`, and `double` is proved from `bump`'s contract alone, before `double 41` runs.
- **Redefinition is checked against its users.** Tightening `bump` to `a < 10` would break `double`, which calls it with `a < 100`, so the error points at that call in cell 3 and nothing changes. Loosening it to `a < 255` is accepted, and `double` is proved again.
- **State.** `tick'` could take `count` past 100, so it is refused at the invariant. The `:redef` of `count` migrates its value to `u16` through `old count`, and the migration is proved for every value the old invariant allows.
- **Files.** `:load` runs a file as one cell. The buggy edge detector is refused with counterexamples ([the demo](demo.md) explains its bug), and the fixed one is proved. A literate `.pia.md` file runs its `pia` blocks, so the [Heartbleed](cases/heartbleed.pia.md) and [binary search](cases/binary-search.pia.md) case studies load as they stand. `:reset` comes first because the two edge files define the same names, and Pia does not allow shadowing.
- **Tasks.** `:spawn` returns at once, while the task runs on its own thread. A cell that takes longer than `wait_ms` returns a job number to `poll` instead.

The transcript is not checked by the documentation tests, since they cannot run an agent. Every cell's output is the REPL's text, which the sessions above are checked against.

[Debugging C++ with the REPL](repl-debugging.md) follows a longer session, in which Claude uses the server to decide whether a piece of C++ has a bug.

## The session API

Every front end is a thin layer over two C++ classes in `src/repl`, so the planned Jupyter kernel ([#64](https://github.com/pia-language/pia-lang/issues/64)) will share them too:

- **`pia::repl::Session`** holds the environment. `execute(cell)` runs one cell and returns a `CellResult`: its number, whether it succeeded, and its events. `render` turns that into the text `pia repl` prints and `toJson` into the JSON above. `Session::isComplete(text)` tells a front end whether a cell needs more lines.
- **`pia::repl::Kernel`** runs a session on a worker thread. `submit(cell)` queues a cell and returns a job number; `poll(job, wait)` returns its state, and its result once it is done. Jobs run one at a time, in order.

Neither is part of the Pia runtime. Compiled programs never contain the session, the JIT or the environment.

## Limits

- Each cell parses the whole environment again and lowers what it uses, though it solves only new goals and compiles only what it runs. That is quick for interactive sizes: with 200 one-goal definitions loaded, `1 + 1` takes about 0.15 s.
- A library whose definitions a cell reaches is lowered again with every such cell. Importing `Pia.Mem.HashMap` adds about 0.7 s to each cell; a definition that calls one using the map takes about 2 s, and calling such a definition about 8 s the first time and 5 s after that ([#1783](https://github.com/pia-language/pia-lang/issues/1783)).
- Values of integer, `bool`, `unit` and record types can be shown. Arrays and slices cannot be returned yet, so they cannot be shown either.
- Everything [not compiled yet](status.md#known-limitations) is not available in the REPL either.
- A task cannot be stopped before it finishes. Its termination is proved, but that does not bound how long it takes.
- Swaps happen one definition at a time. A change to a group of definitions that a running task uses is accepted only if each one refines its old contract. A change to a type, or to a function's type, waits for the tasks that use it: migrating live values to a new layout is designed but not built.
- Tasks have no I/O yet, so the only thing they produce is their value.
