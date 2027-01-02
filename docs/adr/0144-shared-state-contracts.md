# 144. Functions share a named state: interfaces list it, `@changes` promises what a call moves, the theory guards each step, and sides say what other threads may do

Date: 2026-12-28

Status: Accepted (Dean, 2026-12-30). Dean asked for contracts that depend on each other through a shared state, such as a pop that is valid only when the container is not empty, from functions up to theories and models (2026-12-28). On the [design doc](https://claude.ai/artifact/F7WkEVB8seUJBRkjbRvdD7) Dean decided that a function says what it changes with a mark, `@changes(steps)`, that a step's guard is written once, on the theory's step, and that threads belong in this ADR, built last. Nothing is built, except that piac now refuses a guard it would not check ([#2205](https://github.com/pia-language/pia-lang/issues/2205)). Builds [ADR 0039](0039-module-and-interface-syntax.md) section 7 (module state in interfaces), and extends [ADR 0036](0036-library-theories.md) (theories) and [ADR 0141](0141-what-may-be-read-and-written.md) (the walk, derived marks).

## Context

A push and a pop belong together: each is valid only in some states of the container, and each leaves it in another. Pia can say this today with a theory whose sort is the container's history, as long as everything is in one module. These programs were run with piac `0.2.0+1608` (main at fe5767ad):

| Program | What piac says |
| --- | --- |
| A stack value that carries its state, `items : Stack.items`, with `pop` requiring `count > 0` | proved, and a second pop after one push is refused |
| The same over module state, with an unrelated call between push and pop | proved |
| Generic code over a concept whose `pop` requires `count (items s) > 0` | proved, and code that pops without asking is refused |
| Those contracts in the module's interface | error: exporting state is not built yet |
| Module state whose type is only a theory's sort | error: spec-only state cannot be a whole module state |
| An invariant that ties one state to another | error: an invariant can name only its own state |
| A sender and a receiver that each carry the queue's depth | fails: after a send, the receiver's copy still says 0 |
| A contract that names `@locked` state | error: another thread may change it as soon as the function returns |

So it stops at the interface, at the second handle, and at the second thread. The library pays for that: `Pia.Task.Crew.Chan` cannot say that a receive takes what a send put there, and its `pull` has to `assume` that the slot it reads is full.

## Decision

A **state** is a value of a theory's sort that has a name and no bytes at run time. A **step** is a function of the theory from one state to the next, such as `push` or `pop`. Contracts say which step a function takes.

### 1. A step's guard is written once, on the step

```text
let theory Stack = sig
  let sort items
  let spec none : items
  let spec count : (s : items) -> int
  let spec push : (s : items) -> items
  let spec pop : (s : items) -> items
    requires count s > 0                 \ when this step is allowed

  let axiom none_count ensures count none = 0
  let axiom count_low (s : items) ensures count s >= 0
  let axiom push_count (s : items) ensures count (push s) = count s + 1
  let axiom pop_count (s : items) requires count s > 0
    ensures count (pop s) = count s - 1
end
```

- **Where it is a goal.** Code that applies a guarded step, to assign a state or in an `assert`, proves the guard there. So every function that pops, in every module, gets the same goal, and none can forget it.
- **In a contract**, `ensures steps = Stack.pop (old steps)` is well formed only where the guard follows from what stands before it: the function's `requires`, and the clauses to its left. Otherwise it is an error that names the guard. An importer reads the need for a value to pop in `requires`, and never has to look into the theory for it.
- **In an axiom**, a guarded step is applied only under its guard, as `pop_count` does. The model gives the step a definition for every state, and what it says where the guard fails is never used.
- **A total step has no guard.** A drain promises an empty stack and can do that from any stack, so its function has no `requires` (Dean, 2026-12-28).

### 2. An interface lists a state, and `@changes` says what a call moves

```text
module Undo : History

interface History = sig
  let steps : fixed Stack.items          \ others name it in contracts, never write it

  let push : (e : edit) -> unit @changes(steps)
    requires Stack.count steps < 64
    ensures steps = Stack.push (old steps)

  let pop : () -> edit @changes(steps)
    requires Stack.count steps > 0
    ensures steps = Stack.pop (old steps)

  let last : () -> edit                  \ no mark: steps is unchanged
    requires Stack.count steps > 0
end

let data : mutable [edit; 64] = zeros
let used : mutable u32 = 0
let steps : mutable Stack.items
  invariant used <= 64 && Stack.count steps = used
  = Stack.none
```

- **A state with no bytes.** Module state may have a theory's sort, or another spec-only type. Only spec code reads it, the assignment `steps <- Stack.pop steps` is erased, and it needs no storage, lock or `@init`.
- **An invariant may name other states of its module.** It is a goal wherever one of them has changed and a call or a return could let others see it. That is what ties the bytes to the state: a `pop` that changes `used` and forgets `steps` fails.
- **`fixed`, as ADR 0039 has it.** An importer names the state in contracts, assertions and invariants, and only the owning module assigns it.
- **`@changes(s)` is a promise.** For a state that an interface lists, the mark is written by hand and is in the interface hash. A listed state that a function may change and does not name is an error at the function, with the call or the assignment that changes it. A listed state that is not named is proved to be as it was, and callers may use that.
- **Other states** keep the derived mark of ADR 0141: piac works `@changes` out from the body.
- **Part of a parameter.** `@changes(d.depth)` on an `inout d` says that every other field is as it was, which authors write out by hand today.
- **In a concept**, a requirement may carry `@changes`, and each instance is proved to change nothing else.
- **Calls back.** Before code that may come back, through a function reference or a box, the invariant must hold, and after it only the invariant is known. That is today's rule, with `@reenters`.

Because a state says what a call does, it also shows when a call does nothing. A lint, `redundant_call`, warns about a call that is proved to leave each state it may change as it was, when nothing uses its result: the second of two drains. To keep proofs cheap, it asks only where a postcondition fixes the new state without `old`, as those of `drain`, `clear` and `close` do.

### 3. A state may have a name of its own

A queue has a sender and a receiver. Neither value can hold the queue's state, because the other would not see it change. So the owning module declares one state for each name, in the way that a generic type has one static for each type:

```text
let line (id : int) : mutable Chan.chan = Chan.empty

let sender = type { at : u64; spec id : int } @linear @sealed
let receiver = type { at : u64; spec id : int } @linear @sealed

interface Queue = sig
  let line (id : int) : fixed Chan.chan

  let make : () -> ends
    ensures result.tx.id = result.rx.id && old (unused result.tx.id)
    ensures Chan.waiting (line result.rx.id) = 0

  let send : (t : borrowed sender) -> (x : u32) -> unit @changes(line t.id)
    ensures line t.id = Chan.send (old (line t.id))

  let recv : (r : borrowed receiver) -> u32 @changes(line r.id)
    requires Chan.waiting (line r.id) > 0
    ensures line r.id = Chan.recv (old (line r.id))
end
```

- **Every other name is unchanged.** `@changes(line t.id)` says that `line k` is as it was for each `k` other than `t.id`.
- **Only the owner makes names.** `unused k` holds of a name that nothing has been given, and `make` proves it of the one it hands out. Names are spec-only integers that are never used again, so two queues cannot share one.
- **Only states with no bytes** may have a name. One with bytes would be a container.

Passing the states of all queues by hand, as one extra parameter, already proves what matters: a send then a receive is allowed when the ids are equal and refused when they differ, and a send to one queue leaves another's count as it was.

### 4. Sides: what other threads may do

Where another thread can move a state, a fact is of use only if that thread cannot break it. The theory says which **side** may take each step, and how many may hold it:

```text
let theory Chan = sig
  let sort chan
  let spec waiting : (c : chan) -> int
  let spec send : (c : chan) -> chan
  let spec recv : (c : chan) -> chan
    requires waiting c > 0

  let side sender @many = send           \ any number of holders
  let side receiver = recv               \ one holder
  ...
end

let receiver = type { at : u64; spec id : int } @linear @sealed @side(Chan.receiver id)
```

- **A clause must stand.** A clause about a state that threads share gets one more goal: it still holds after any step that somebody else may take, with that step's guard assumed. Somebody else is every other side, and the function's own side too when it is `@many`. A clause that does not stand is an error that names the step.
- **What follows.** `waiting c > 0` stands for the only receiver, since a send never lowers it. "There is room" does not stand for one of many senders. A sender that needs it takes a step of its own, `reserve`, and holds what it reserved.
- **Who holds a side.** A value of a type marked `@side`. The type must be `@linear` and `@sealed`, so the value cannot be copied and only the owner makes it. For a side that is not `@many`, the owner proves that it makes one for each name.
- **`old` in a shared state** means the state just before the function's own step, not at the call. A postcondition such as `line r.id = Chan.recv (old (line r.id))` does not stand, as senders go on sending. The function promises what does, for example of the values this receiver has taken.
- **Where the bytes are shared as well**, the link between them and the state still rests on a trusted `assume` with a Lean model behind it, as in `Pia.Sync` today. This ADR gives those assumes one place and a state to speak of. It does not remove them.

Until this step is built, a contract cannot name a state that threads share, which is today's rule.

`side` is special only after `let` in a theory, so it does not become a reserved word. `@many`, `@side` and `@owns` are attributes.

### 5. A state may own memory

A freed block goes on its heap's list, and its first word becomes a link. From then on only that heap's push and pop may touch it:

```text
let listed (h : int) : mutable List.blocks @owns(List.on) = List.none

let pop : (h : borrowed heap) -> lease @changes(listed h.id)
  requires List.count (listed h.id) > 0
  ensures listed h.id = List.pop (old (listed h.id))
  ensures result.i = List.head (old (listed h.id))
```

`List.on s b` says that block `b` is on the list `s`. While it is true, the state holds the block's memory: ADR 0141's walk counts it as one more holder, so `writable x` is false of a listed block, and a write to one is allowed only in a function marked with `@changes` of its state. Any other write is an error that names the list. When `pop` takes the block off, its memory belongs to the lease that `pop` returns.

### 5a. A record may own memory too (amendment, 2027-01-02)

Status: accepted (Dean, 2027-01-02, leases first and then the heap's list). Not built yet. Section 5 puts ownership on a module state. The library's memory is not in one: a pool, a slab and a heap are records, one for each thread, and their blocks are slices of a field `mem`. So the mark goes on the field.

It is needed for more than the free list. A pool keeps `mem` while others hold leases that view parts of it, and piac takes the module's word that the parts are apart ([#2498](https://github.com/pia-language/pia-lang/issues/2498)). Two programs on the shipped `Pia.Mem.Pool` prove something false that way, with nothing in the trust report:

- `reset` while a block is lent. The next `take` lends the block a second time.
- Two pools with the same `id`, which callers choose. A lease of one is given back to the other.

The field says which blocks are lent, and where each lies:

```text
let pool = let (t : type) (r : region) => type {
  mem : borrowed(r) mutable [t] @lends(taken, place);
  ...
  heap : Blocks.heap; id : int } @linear @sealed

let spec taken (p : pool t r) (x : u64) : bool = Blocks.live p.heap x
let spec place (p : pool t r) (x : u64) : span = { at = x * p.size; size = p.size }
```

While `taken p x`, the elements at `place p x` belong to whoever holds the lease of `x`. The rest of `mem` is the record's. Four rules follow, and each is a goal at the place where it could go wrong:

| Where | The goal |
| --- | --- |
| A lease is built, `{ slot = p.mem.[a .. b]; i = x; owner = p.id }` | `x` was not lent and is now, `a .. b` is `place p x`, and it shares no element with any other lent block |
| The record leaves a function, or a call gets it | the blocks lent are those before, with the leases built added and the leases ended taken away, and each block that stayed lent lies where it lay |
| `mem` is read, written, or passed on as a slice | no lent block has an element there |
| A lease is given back | its `owner` is the record's name |

- **What is said of a lent block's contents.** Nothing, by the record: a contract or an invariant that reads `mem` at a lent block is refused, since the holder may write at any time. When a lease ends, the record knows what its slot held then.
- **The name is the record's own.** It comes from section 3, so `make` proves it unused, as `Pia.Mem.Heap` does by hand with a counter. Callers stop choosing ids.
- **The record is `@linear` and `@sealed`**, or a copy, or a caller that writes `heap`, could lend a block again. `pool` and `slab` are neither today, so their literals outside the library become calls of `make`. That is a breaking change, and it ships a migration rule or a line in the release notes that says why there is none.
- **Without the mark**, a sealed lease is checked as any other value with one owner already is: what it lends must be apart from what its lender still holds. So the exemption that causes #2498 goes away, and with it nothing is trusted silently.

**The free list** then uses the same rule. A listed block is not lent, so the heap may read its link, and nobody else may write it. That proves one of the list's three assumptions, in `word`: that a block's first word is what `push` put there. The other two stay, and the trust report keeps listing them, because they are about other threads' writes (`fetch`) and about a lease that comes back from one (`hand_back`).

**Tried by hand** on a small pool, with the goals written as contracts and today's piac: `take` proves them, and so does the lemma that two blocks are apart. `reset`, and a pool that changes its block size while blocks are lent, do not prove, as they should not. `Slab` and `Tiers` already have the lemma, `apart`. In `Pool`, `Slab` and `Tiers` the field `mem` is used only to build leases; `Spans` and `Heap` also pass free parts of it to `madvise`, which needs the third goal.

**Order.** Leases first, since they prove false things today: the rule on a small pool, then `Pool`, `Slab`, `Tiers`, `Spans` and `Heap`. The free list after that. The rule in `pia-check` and its Lean proof are in the same pull request as the rule.

**What may go wrong.** The second goal speaks of every block, so it may be slow in `Tiers` and `Heap`, whose layout depends on a table of runs. If it is, the layout gets a theory of its own, proved once, instead of a larger limit.

### 6. One name from the theory to the bytes

| Level | What it says of the state | What piac proves |
| --- | --- | --- |
| Theory | its sort, its steps, their guards and sides | the axioms are consistent, by the model |
| Model | what a state is, such as a count or a Lean `List` | every axiom, and that a state exists |
| Concept | that any stack has an `items` view, and which step each function takes | each instance takes that step and no other |
| Interface | the states a module lets others name, and what each function changes | nothing else that is listed changes |
| Function | which step it takes, and what it needs first | the guard, and that the bytes still match |
| Module state | the invariant that ties bytes to the state | it holds between calls |
| Box over a concept | the same contract, through a call nobody can name | only the invariant is known after code that may come back |

### 7. How it is checked

`@changes` is a second analysis on ADR 0141's walk. Its states are "as it was" and "may have changed", they join to the second, and a call's summary is its mark.

Pia's own checker ([#1632](https://github.com/pia-language/pia-lang/issues/1632)) needs three rules that raise goals, and no new kernel:

| Where | The goal |
| --- | --- |
| A step is taken | its guard holds at that point |
| A function returns | each listed state outside its `@changes` is as it was |
| A clause names a state that threads share | it stands after every step of the others |

Two theorems join `tests/lean`. `state_sound` in `Contract.lean` covers interfaces that say nothing of a module's state, so it gets a version for listed states. And the rule for clauses that stand is proved over any order of the threads' steps.

What could make it unsound, and the rule that stops it:

| Risk | Rule |
| --- | --- |
| A function changes a listed state and does not say so | no mark is a promise that is proved, and the error names the change |
| Two queues get the same name | only the owner makes names, and proves each one unused |
| Code called through a reference or a box changes the state | the invariant holds before the call, and only it is known after |
| Another thread changes the state between two lines | a clause may say only what stands |
| Two values claim one receiver's side | the holder is `@linear` and `@sealed`, and the owner proves that it makes one |
| A guard is assumed and never proved | each call of the step has a goal, and `pia-check` refuses a call in code without one |
| The state says one thing and the bytes another | the invariant is a goal of the module that owns both |

## Steps

| Step | What | Waits for | Size |
| --- | --- | --- | --- |
| 1 | Guards: a `requires` on a theory's step is a goal wherever code takes it, and a condition on contracts and axioms that apply it. It replaces the refusal of #2205. Built, below | nothing | S |
| 2 | Listed states: states with no bytes, invariants over several states, states in interfaces, `@changes` as a promise, also for a part of a parameter and in a concept, and the `redundant_call` lint | nothing | L |
| 3 | States with a name, and `unused` | 2 | M |
| 4 | Sides, `@side`, and the goal that a clause stands | 1, 3 | L |
| 5 | States that own memory, `@owns` | 2, and steps 2 and 3 of ADR 0141 | M |
| 6 | The library stated this way: the heap's free list, then `Crew.Chan` and `Handover` | 4, 5 | M |

Sizes compare the steps with each other; they are not durations. Each step brings its rule in Pia's own checker, and that rule's proof in Lean, in the same pull request.

### As built: step 1

- The abstract function has no body. A lemma beside it holds its `requires`, which each call of the step asks as any call asks its callee's (`src/irgen/Guards.cpp`).
- An `ensures` that takes a step is asked of the contract alone, in a copy of the function whose body gives the results and `inout` parameters any value.
- An axiom shows the guards of its steps from its own `requires` and the axioms before it.
- `pia-check` refuses a call in code with no proved goal for the guard. It does not look at calls under a quantifier, and takes piac's word for the guards in axioms and for those a contract shows without its body.
- The rule is proved in `tests/lean/Guards.lean`.

### As built: step 2, first part

- A state of a sort or of `int` is a hidden parameter that is spec state, and codegen erases its ops. `zeros`, which the example uses for `data`, does not exist for arrays: the array is written out.
- `src/sema/State.cpp` gives a function that uses a state, or writes one that an invariant over several names, every state of that invariant. The launch proves that the initial values meet it together.
- A `@locked` or `@per_thread` state, and one that an earlier REPL cell made, cannot stand in an invariant over several states yet: no point in the program is known where all of them are at rest.
- A goal that fails says who broke what, `'clear' keeps the invariant of 'level'`, at the invariant.
- Each state has a frame of its own: a function ensures that each state it does not write is unchanged, and its loops keep that ([#2412](https://github.com/pia-language/pia-lang/issues/2412)).
- A write to part of an array state is made where the part lies ([#2410](https://github.com/pia-language/pia-lang/issues/2410)).
- `pia-check` needs no new rule: the invariant is an ordinary contract clause, and a write to a part is a load, a store and a store back.

### As built: step 2, states in interfaces

- To an importer a listed state is one more state that is threaded through its functions, with no bytes. Its name is whole, `Undo.steps`, under any alias.
- The function that code outside the module enters has the contract of its interface entry, over the states it binds. The definition keeps its own.
- The interface's invariant is proved once, by a function that nothing calls, from what the module keeps.
- A promise is checked on what each function may change, through its calls and drops (`checkChanges` in `tools/piac/piac.cpp`). What it does only by calling code that may come back is left out, as `@reenters` says that.
- What an importer's own functions change is worked out, and written in its interface as `@changes("Undo.steps")`.
- An importer's `main` knows the published invariant and not the first value. It learns the value from a function's `ensures`, or resets it.
- `Contract.lean` has the version of `state_sound` for listed states, `listed_sound`, and a program that goes wrong when an unmarked function changes the state (`mark_needed`).
- `pia-check` accepts these proofs with no new rule: the promises that a module makes of its states are goals. That a call with no mark leaves a state alone it checks itself, below.

### As built: step 2, the marks in the core file

- The core file marks each listed state that an exported function gets and its interface entry does not name in `@changes`: `pia.unchanged`, beside the `pia.state` that gets it (`markUnchanged` in `tools/piac/piac.cpp`). Its format is as it was.
- `pia-check` shows of each that no operation of the function may write the state, through the functions it calls (`leaves` in `tools/pia-check/States.pia`). It counts those it shows, and with `--require-facts` it refuses a file with one that it does not, and names the function.
- A call of another module's function writes a listed state only if that module's interface says so. That module's core file answers for it.
- This is the premise that `listed_sound` in `Contract.lean` has of an unmarked function: its body sets the state nowhere, and calls only others like it.
- Which functions the interface leaves unmarked stays piac's word, as the contracts do. So does what code that comes back may change, which `@reenters` says.

### As built: step 2, part of a parameter

- `@changes(d.depth)` becomes one `ensures` for each field that it does not name, before the contract is used (`takeFieldFrames` in `src/syntax/Interfaces.cpp`). So `pia-check` and the Lean proofs need nothing new.
- Each says that the field holds the same value, bit for bit, so a float that is not a number counts as unchanged. A field whose type cannot be compared in a contract is an error unless the mark names it.
- A mark on an interface's entry also holds a definition with a contract of its own.

### As built: step 2, in a concept

- A requirement with `@changes`, or whose contract names a state, takes the states it speaks of as a function does (`rewriteState` in `src/sema/State.cpp`). Generic code calls it on its contract, as it calls an imported function.
- The function that meets it is held to the contract, with a frame for each state that the contract names and the mark does not. One that may change another listed state does not meet it (`changesBeyond` in `src/irgen/Concepts.cpp`).
- A state that no interface lists may change with no mark, since the concept's module may not know it. An instance whose function takes such a state from its caller is not covered by the generic's proof, and is proved on its own, as for statics (#1894).
- Without a mark or a state in its contract, a requirement is met by a function that uses no module state, or by the entry of an exported one, as before. An instance that calls that entry takes the state from its caller and is proved on its own.
- A call through a box passes no state (#1226), so a requirement that speaks of one cannot be called through a box.
- These are goals and calls that `pia-check` and the Lean proofs already cover, so neither needs a new rule.

### As built: step 2, `redundant_call`

- The lint asks about a call that returns nothing, whose postcondition says without `old` what a state it may change is, and which does nothing else that anyone could see: it calls no C and no code that piac does not have, and changes no atomic cell. The states must have an equality and hold no memory. A `@locked` state and a static are not asked about.
- Once every goal of the file is proved, piac makes the program again with a question after each such call, whether the states are as they were (`warnRedundantCalls` in `tools/piac/Needless.cpp`). What follows does not assume the answer. A question that the solver does not settle within a small budget gives no warning.
- For a theory's state the answer needs an axiom that says when two values are the same, such as that a queue with a count of 0 is `none`.
- It is a warning only. piac does not leave the call out by itself.

### As built: step 3

- **One state, one map.** `let line (id : int) : mutable Chan.chan` is one state whose value is a map from every integer to a `Chan.chan` (`src/syntax/NamedStates.cpp`, type `!pia.names<T>`). `line k` reads it, `line k <- v` stores into it, and the first value is the same for every name. The solver has these three as `select`, `store` and a constant array. So the rules of step 2 for states, frames, invariants and interfaces hold for it as they stand. It takes no memory and leaves no code.
- **`unused`.** A second state beside it, which programs cannot name, says of each name whether it was assigned. `unused k` holds where it says no. Where a module has several states with names, it holds of a name that none of them has used.
- **`@changes(line t.id)`** becomes an `ensures` that the map is the old one with only the value of `t.id` another. That needs no quantifier, which is what keeps these proofs quick. The same is said of the names used, and that `t.id` is not unused again.
- **A function that takes a handle asks `unused t.id = false`.** The example above leaves this out, and `make` could then not be proved to give new names: a call of `send` with a handle that somebody wrote down would use a name that `make` has yet to give. `make` ensures it and every function keeps it, so callers write nothing.
- **`make` picks the name** from a state of its own, `next`, whose invariant says that all from there on are unused. A `u64` could run out, so a name is an `int`.
- **An invariant** of such a state is one for each name, `invariant left id >= 0`.
- **A concept's requirement** may change the state of one name, `@changes(line (name s))`, where `name` is a spec function that the concept asks for.
- **`pia-check`** knows the three operations as it knows an array's (classes 246 to 248 in `tools/pia-check/CoreFile.pia`), and a `forall` over `int`, whose variable has no range (`any_int` in `tools/pia-check/Asked.pia`). `Contract.lean` proves that the mark says neither more nor less than that every other name is as it was (`names_frames`), that no name becomes unused again (`used_stays`), that a new name is apart from every used one (`fresh_apart`), and why a name needs an unbounded type (`int_needed`).
- **Not yet:** the REPL, whose states are integers and `bool`s for now, does not take one.

### As built: step 4

- **`let side`, `@side(Chan.receiver id)`** are as above. `src/syntax/Sides.cpp` reads them and writes the goals in Pia, one lemma for each function that takes a step and each step that somebody else may take (`push__pia_stands_receiver_recv`), and one for a new name (`push__pia_stands_fresh`). So they are proved, cached and checked as any lemma is.
- **`fresh line` is new.** Section 3 has `make` take names from a state of its own, `next`, whose invariant ties it to the names used. With threads, others give names between any two steps, so nothing may be tied to a shared state: no other state's invariant names one, and its own speaks of one name only. Instead `fresh line` is a name that is not used. One exists, as only finitely many are.
- **What `line k` means in a function's proof** is the state of `k` just before the next step that the function takes of it. That is what `old` says above, for every read. So only a function that takes a step needs goals. What the others require, promise or keep in loops is made of clauses that stand.
- **Two forms of the goal.** For a name in the mark, the state after the function's step moves on. For any other name, the state before and the state after move alike, since the function left it alone. In both the step's guard is assumed, and a side that the function holds as its only holder is left out.
- **One step for each call.** What a body knows after its first step has no goal, and need not stand by its second. So a function takes one step on any path, none in a loop, a lambda or a `spread`, and calls nothing that uses the state. The states of a new name are set as often as need be.
- **Who holds a side.** The holder's literal is where the goal is: the name was unused before the function and is used now, or, for a side with `@many`, was used. A side for one holder has one literal in each function, outside loops, and is not `Shareable`. Its field with the name is never assigned. A function that takes a handle over has the state in its mark, and a handle goes to no function that neither borrows it nor has that mark (`checkSides` in `src/irgen/Moves.cpp`).
- **The names of handles were given** is added to each contract that has one, and to each loop, so programs do not write `unused t.id = false`.
- **Tasks.** A function that uses only states with sides may run in several tasks at once, and in a `spread`, which keeps for such a state what a loop does.
- **Proof.** `threads_sound` in `Contract.lean`: a thread that is proved as if it were alone breaks no guard, and ends as it is proved to, in any order of its steps and others'. It rests on the two forms of the goal (`Stands`), and `stands_needed` is a program that goes wrong without them. What others do after a step could have been done before it, which is why one proof serves for all orders.
- **`pia-check`** has a rule for the one new fact, that a `fresh` name is unused (class 250, `picked` in `tools/pia-check/Views.pia`, by `picked_sound` in `CallFacts.lean`). It proves the lemmas as any others. That there is one for every step it takes piac's word for, as it does that a function holds the side it takes a step of: a core file does not say which sides a theory has.
- **Not yet:** a concept's requirement that names a shared state, a handle in a module state, and the REPL.

### As built: step 6, the channel

`Pia.Task.Crew.Chan` has the theory `Flow` and a state `flow (id : int)` for each channel. `sender` has the side of `sent`, for any number of holders, and `receiver` that of `taken`, for one. New are `ready`, which promises `Flow.waiting (flow r.id) > 0`, and `next`, which requires it and so neither waits nor fails. No other signature changed but for the marks.

- **What the channel says of the bytes** is two assumptions, in `next` and where a value is taken: the count in memory, read under the channel's own lock, and `Flow.waiting` agree as far as the step needs.
- **`send` and `recv` may change every channel.** They run other tasks while they wait, and those may use any. So they have `@changes(flow)`, and what a task knew before is forgotten. `offer`, `poll` and `next` do not wait and change one channel. `close_with` runs a function of its caller's, which may send on another, and so changes any too. It first said `@changes(flow r.id)`, and a program in `tests/std` that does so did not prove.
- **Marks that are worked out.** A private function that takes a side over, or calls one that does, has the mark without writing it (`Sides::inferred`), and so does each call of an importer's (`Gen::sidesTaken`). A definition whose interface has the mark takes it from there.
- **The names of handles stay given** across every call, also one that runs other tasks (`Gen::shareStatics`), and in a loop. A lambda is made where the names of the handles it captures were given, and is called where those it is passed were, which are goals there, and it knows so when it runs (`captureSides`, `passSides`, `lambdaSides` in `src/irgen/Moves.cpp`). `given_stays` in `Contract.lean` proves that both are so whatever ran, wherever the handles are kept, and `given_needed` that it takes the goal at each literal. `pia-check` takes piac's word that a fact is one of these, and counts it: a core file does not say which types are handles.
- **`assume` has the goals too.** A function that takes no step, but assumes something of a shared state, now has to promise what stands. `ready` is one.

### As built: step 6, Handover

`Pia.Sync.Handover` has no listed state. What it had left to say is that taking the data does not wait, and only the thread with a number can change whether that is so. The number says it itself: `number` has the spec fields `up` and `up_to_read`, `called`, `stay` and their like set them, and `take_turn`, `start_read` and `start_write` require them. So waiting is a function of its own, and `Pia.Sync` proves that a task that waits for a lock does not hold its thread.

- **A listed state was built first, and proved.** Each number had a state by its name, with one side. But `lock` draws a number, so `lock` changes that state, and each function that uses a mutex had to say `@changes(Pia.Sync.Handover.turn_of)`. A spec field needs no mark, and a loop or a call that runs other tasks does not forget it.
- **When a state is worth listing.** A fact that only the holder of one handle can change belongs in the handle. A state is for what two handles say of one thing, as a channel's two ends do.
- **The rights to give back** (`gap`, `pen`, `glass`) stay as they are: `@linear` values that only this module makes, so nothing about them needs a contract beyond which cell they are for.
- **Slots** have no such fact. Whoever asks first has the data, so nobody can know that `take` will not wait.
- **The Lean proofs did not change.** `stay` only loads, which `Desk.lean` and `Board.lean` allow any call to do, and `take_turn` still reads the turn once, with `acquire`, before it reads the data.

## Alternatives

- **A `writes steps` clause** instead of the mark. It reads like `requires`, but piac already writes `@changes` in interfaces, and ADR 0141 already makes a mark written by hand a promise (Dean, 2026-12-28).
- **Each function's own `requires`** instead of a guard on the step. That is today's way, and nothing notices a function that forgets it (Dean, 2026-12-28).
- **Ghost tokens for shares of a protocol's state**, as in Verus's [tokenized state machines](https://verus-lang.github.io/verus/state_machines/tokenized.html). The handles that a program already has play that part here, so there is nothing extra to pass around.
- **Threads in an ADR of their own.** Listed states and sides use the same names and the same mark, and channels and the heap need both (Dean, 2026-12-28).

## Before you propose an ADR

- **Strongest guarantee by default.** With no mark, a function is proved to change no listed state. A clause about a shared state that does not stand is an error, not a warning.
- **No version numbers.** Every step adds syntax or marks, so each goes to a minor release.
- **Deferred steps.** What ships without the later steps is refused, not weaker. Without step 3, two handles on one state cannot be stated. Without step 4, no contract names a state that threads share. Without step 5, a listed block is guarded as it is today. Leaving a redundant call out of the program is not in these steps, only the warning: the owner would first have to prove that the call changes no private bytes either. Nothing claims it.
- **No workarounds in public APIs.** No parameter exists to carry a state. A handle's `id` is spec-only and says which state the handle is about.
- **Benchmarks.** None promised. States have no bytes and their assignments are erased, so step 6 must leave the instruction counts of the heap and channel benchmarks as they are.

## Consequences

- Push and pop depend on each other through the theory, and neither names the other. A new function on the same state joins by saying which step it takes.
- A module can tell its importers what its functions do to a state without showing how it is stored.
- Listing a state is a commitment: a function that starts to change it breaks the interface, and the hash says so.
- **Proof cost is the main risk.** Each listed state could add a fact to each call. Sharing statics too widely has timed out goals before, so a call carries only the states that the goal reaches, and step 2 is measured on the library before it lands.
- A clause that does not stand is a new kind of error. It often shows a race that was handled by hand, as `Crew.Chan`'s count of room set aside was.
- Theories with a guard on an abstract step, which piac refuses since #2205, are accepted again from step 1. No program that is accepted today changes its meaning, so no migration rule is needed.
