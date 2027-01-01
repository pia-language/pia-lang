# A catalogue of theories

A *theory* teaches the verifier about a domain. It declares new sorts, functions on them that have no body, and axioms about them, and it lives in a library, not in the compiler ([ADR 0036](adr/0036-library-theories.md)). This page is a catalogue of worked theories. Each one shows the theory, a model that proves its axioms, a proof that uses the theory, and a mistake that the theory catches.

!!! note "Status"
    Theories, models and sealing are implemented (ADR 0036, steps 1 to 5), and the documentation test proves every example below with `piac --verify`, and checks that each mistake fails. Consistency checks of trusted theories, `--trust-report --why` and `import ... trusting` (step 4) are implemented too. Theory-building metaprograms (step 5) are implemented too, so every example on this page is proved, and so are solver strategies and tactics (step 6). `piac --verify --check-vacuity` (step 7) checks that no goal proved with a trusted axiom was proved from a contradiction ([verifier.md](verifier.md#theories)).

## How to read an entry

Every theory has the same four parts.

1. **The theory.** A `sig` of sorts (`let sort`), abstract spec functions (`let spec` with no body) and axioms (`let axiom`). Everything in it is spec-only: it can appear in contracts, spec functions and lemmas, and codegen erases it.
2. **The model.** A `struct` that gives each sort a concrete type and each function a definition, so that every axiom becomes a lemma the solver proves. A theory with a proved model cannot contradict itself, so its axioms cannot make the verifier accept a false goal. Then the model is sealed: code that imports the theory sees the axioms, never the model.
3. **A proof that uses it.** A lemma or a function contract that the axioms prove.
4. **A mistake it catches.** A version that is wrong and fails with a counterexample.

Some entries are marked `@allow(trivial_model)`: their axioms also hold when every value of a sort is the same, which piac otherwise reports, since a theory that cannot tell two values apart often says less than it means to ([verifier.md](verifier.md#theories)). These say how values relate and leave open whether any two differ.

Each entry is one program, with the theory, its model and its clients together, so that the documentation test can prove it on its own. A library exports its theory through an interface instead ([Theories across modules](#theories-across-modules)). A client still sees only the theory's axioms, because the model is sealed. The report under each program shows the lines that matter: the client's goals, and the model meeting each axiom. When a theory has a model, a counterexample is found in the model, where everything is concrete, and the report says so: a goal that is false in a model that meets the axioms is not a consequence of them.

An entry also says whether anything in it is **trusted**. A trusted theory has no model that the program can find, so it is declared in a `@trusted` module and imported with `trusting`. Trust covers the whole theory, and the compiler lists every axiom it brings in `piac --trust-report`.

| Theory | What it proves | Trusted | Tested from |
| --- | --- | --- | --- |
| [Lock levels](#lock-levels) | a lock discipline rules out lock-order deadlock | nothing | step 3 |
| [Happens-before](#happens-before-and-memory-orders) | release/acquire publishes data, relaxed does not | nothing | step 3 |
| [The memory model](#the-memory-model-rc11) | RC11's executions, and litmus tests of what they allow | nothing | built in |
| [Probability](#probability) | union bounds on failure; independence as an explicit trust | `independent` only | steps 3 and 4 |
| [Fail-safe control](#fail-safe-control) | a controller falls back to a safe command on a sensor fault | nothing | step 3 |
| [State machines](#state-machines) | a protocol is followed, from a table of transitions | nothing | step 5 |
| [Clocks](#clocks-a-proof-written-by-a-tactic) | elapsed time over many ticks, by induction that a tactic writes | nothing | step 6 |
| [Units of measure](#units-of-measure) | quantities are combined with the right dimensions | nothing | step 3 |
| [Network shapes and bounds](#network-shapes-and-bounds) | layer shapes match and Lipschitz bounds compose | nothing | step 3 |
| [Allocators](#allocators) | a block from `take` aliases no live block, and a given-back block is dead | nothing | step 3 |

The steps are the implementation order of ADR 0036: (1) spec-only `real` and `int`, (2) theories in `@trusted` modules, (3) models and sealing, (4) certificates and `trusting`, (5) theory-building metaprograms, (6) solver strategies and tactics, (7) `--check-vacuity`.

## Lock levels

[ADR 0027](adr/0027-coroutines-and-race-freedom.md) rules out lock-order deadlock with static lock levels: a task may only take a lock above every level it holds. The compiler checks Pia's own `mutex` that way. A library with its own lock discipline, such as a database lock manager or a kernel's spinlock hierarchy, can state the same rule as a theory, and the verifier then checks it in that library's users.

`held` is the set of levels a task holds, and `below h n` says every held level is less than `n`:

<!-- example: levels.pia -->
<!-- expect: fail -->
```ocaml
let level = int{0..63}

let theory Levels = sig
  let sort held
  let spec none : held
  let spec take : (h : held) -> (n : level) -> held
  let spec drop : (h : held) -> (n : level) -> held
  let spec holds : (h : held) -> (n : level) -> bool
  let spec below : (h : held) -> (n : level) -> bool

  let axiom none_below (n : level) ensures below none n
  let axiom take_holds (h : held) (n : level) (m : level)
    ensures holds (take h n) m = (m = n || holds h m)
  let axiom drop_holds (h : held) (n : level) (m : level)
    ensures holds (drop h n) m = (m <> n && holds h m)
  let axiom take_below (h : held) (n : level) (m : level)
    requires below h n && n < m
    ensures below (take h n) m
  let axiom drop_below (h : held) (n : level) (m : level)
    requires below h m
    ensures below (drop h n) m
  let axiom below_held (h : held) (n : level) (m : level) @trigger(below h n, holds h m)
    requires below h n && holds h m
    ensures m < n
end

\ Levels are bits of a u64: bit n is set when level n is held.
let model bits : Levels = struct
  let sort held = u64
  let spec none : u64 = 0
  let spec take (h : u64) (n : level) : u64 = (h | (1 << n))
  let spec drop (h : u64) (n : level) : u64 = h & ~(1 << n)
  let spec holds (h : u64) (n : level) : bool = ((h >> n) & 1) = 1
  let spec below (h : u64) (n : level) : bool = (h >> n) = 0
end

\ accounts are level 2 and the ledger is level 3
let lemma transfer_order (h : Levels.held) : unit
  requires Levels.below h 2
  ensures Levels.below (Levels.take h 2) 3
= ()

let lemma ledger_then_account (h : Levels.held) : unit
  requires Levels.below h 3
  ensures Levels.below (Levels.take h 3) 2
= ()
```

```console
$ piac --verify levels.pia
...
levels.pia:40:3: proved: the postcondition holds [smt]
levels.pia:45:3: failed: the postcondition holds
  counterexample in the model 'bits': h = 0
...
levels.pia:24:5: proved: the model 'bits' meets the axiom 'Levels.below_held' [smt]
22 proved, 1 failed, 0 skipped
```

The model's obligations are bit-vector facts, such as `(h >> n) = 0 && n < m ==> ((h | (1 << n)) >> m) = 0`, which Z3 decides. `piac` proves each axiom as a lemma over the model, and reports it as `the model 'bits' meets the axiom ...`.

A lock manager's `acquire` takes the task's held set as a ghost argument and requires the new level to be above it, and its users prove their own lock orders from the axioms: `transfer_order` proves. Taking the ledger first and then an account, `ledger_then_account`, is the deadlock the rule exists to prevent, and it fails.

The counterexample is in the model: from `h = 0`, taking level 3 sets bit 3, and `3 >> 2` is not 0, so the held set is not below 2. Over the axioms, `take_holds` says the task now holds level 3, and `below_held` says a held level must be below 2. `below_held` needs a written trigger with two terms, since neither `below h n` nor `holds h m` mentions all three of its parameters.

## Happens-before and memory orders

[ADR 0027](adr/0027-coroutines-and-race-freedom.md) counts a happens-before edge from atomics only when the memory orders create one: a `release` store read by an `acquire` load. The usual bug is publishing data with a flag written `relaxed`. As a theory, the rule is four axioms over events:

<!-- example: order.pia -->
<!-- expect: fail -->
```ocaml
let theory Order @allow(trivial_model) = sig
  let sort event
  let spec po : (a : event) -> (b : event) -> bool        \ program order, one thread
  let spec rf : (w : event) -> (r : event) -> bool        \ r reads the value w stored
  let spec releases : (w : event) -> bool                 \ a store at release or stronger
  let spec acquires : (r : event) -> bool                 \ a load at acquire or stronger
  let spec hb : (a : event) -> (b : event) -> bool        \ happens before

  let axiom po_hb (a : event) (b : event) requires po a b ensures hb a b
  let axiom sync_hb (w : event) (r : event)
    requires rf w r && releases w && acquires r
    ensures hb w r
  let axiom hb_trans (a : event) (b : event) (c : event) @trigger(hb a b, hb b c)
    requires hb a b && hb b c
    ensures hb a c
  let axiom hb_irrefl (a : event) ensures hb a a = false
end

\ Every event gets a global time: a sequentially consistent execution.
let stamp = type { thread : u32; time : int; rel : bool; acq : bool; read_from : int }

let model timeline : Order = struct
  let sort event = stamp
  let spec po (a : stamp) (b : stamp) : bool = a.thread = b.thread && a.time < b.time
  let spec rf (w : stamp) (r : stamp) : bool = r.read_from = w.time && w.time < r.time
  let spec releases (w : stamp) : bool = w.rel
  let spec acquires (r : stamp) : bool = r.acq
  let spec hb (a : stamp) (b : stamp) : bool = a.time < b.time
end

let lemma publish (data_w : Order.event) (flag_w : Order.event)
                  (flag_r : Order.event) (data_r : Order.event) : unit
  requires Order.po data_w flag_w && Order.releases flag_w
  requires Order.rf flag_w flag_r && Order.acquires flag_r
  requires Order.po flag_r data_r
  ensures Order.hb data_w data_r
= ()

let lemma publish_relaxed (data_w : Order.event) (flag_w : Order.event)
                          (flag_r : Order.event) (data_r : Order.event) : unit
  requires Order.po data_w flag_w
  requires Order.rf flag_w flag_r && Order.acquires flag_r
  requires Order.po flag_r data_r
  ensures Order.hb data_w data_r
= ()
```

```console
$ piac --verify order.pia
...
order.pia:36:3: proved: the postcondition holds [smt]
order.pia:44:3: failed: the postcondition holds
  counterexample: data_w = Order.event!val!0, flag_w = Order.event!val!1, flag_r = Order.event!val!2, data_r = Order.event!val!3
...
order.pia:16:35: proved: the model 'timeline' meets the axiom 'Order.hb_irrefl' [presburger]
order.pia:23:3: proved: the model 'timeline' gives the sort 'Order.event' a type with a value [smt]
9 proved, 1 failed, 0 skipped
```

The message-passing idiom, `publish`, proves: the data store is before the flag's release store in its thread, the flag's acquire load reads it, and the data load comes after in the reader's thread, so the data store happens before the data load. With the flag stored `relaxed`, there is no `releases flag_w`, and the same goal, `publish_relaxed`, fails. `hb_trans` has two terms in its trigger, since no single term mentions all three events.

Here the counterexample comes from the axioms, not the model, and this entry shows why a model is sealed. In the `timeline` model, every execution is sequentially consistent, so `hb` is just "earlier in time" and `publish_relaxed` would be true. A client sees only the axioms, and they do not prove it, because on real hardware it is false. The model shows the axioms are consistent. It is not what clients reason with. A weaker memory model, such as RC11 for `relaxed`, is a larger theory of the same shape.

## Probability

Failure budgets, retries and randomised algorithms are arguments about probabilities. Here events are abstract and `pr` gives each one a probability:

<!-- example: prob.pia -->
```ocaml
let theory Prob @allow(trivial_model) = sig
  let sort event
  let spec pr : (e : event) -> real
  let spec either : (a : event) -> (b : event) -> event
  let spec both : (a : event) -> (b : event) -> event
  let spec opposite : (a : event) -> event

  let axiom pr_range (e : event) ensures 0.0 <= pr e && pr e <= 1.0
  let axiom union_bound (a : event) (b : event)
    ensures pr (either a b) <= pr a + pr b
  let axiom both_le (a : event) (b : event)
    ensures pr (both a b) <= pr a && pr (both a b) <= pr b
  let axiom complement (a : event) ensures pr (opposite a) = 1.0 - pr a
end

\ An event is only its probability. `either` and `both` take the
\ worst case the axioms allow (the Fréchet bounds).
let chance = type { p : real where 0.0 <= p && p <= 1.0 }

let model bounds : Prob = struct
  let sort event = chance
  let spec pr (e : chance) : real = e.p
  let spec either (a : chance) (b : chance) : chance =
    { p = if a.p + b.p <= 1.0 then a.p + b.p else 1.0 }
  let spec both (a : chance) (b : chance) : chance =
    { p = if a.p + b.p >= 1.0 then a.p + b.p - 1.0 else 0.0 }
  let spec opposite (a : chance) : chance = { p = 1.0 - a.p }
end

let lemma request_budget (a : Prob.event) (b : Prob.event) (c : Prob.event) : unit
  requires Prob.pr a <= 0.001 && Prob.pr b <= 0.001 && Prob.pr c <= 0.001
  ensures Prob.pr (Prob.opposite (Prob.either (Prob.either a b) c)) >= 0.997
= ()
```

A request fails if any of three stages fails. Each stage's failure rate is at most one in a thousand, so `request_budget` proves that the request succeeds at least 99.7% of the time. The refinement on `chance` is what makes the model meet `pr_range`: every `chance` has `0.0 <= p && p <= 1.0`, and each of the model's functions proves it of the `chance` it returns.

**Independence is a trusted axiom.** A tighter bound, such as "two replicas both lose a write with probability at most p²", needs independence, and no deterministic random number generator is truly independent. That is the idealisation every analysis of a randomised algorithm makes, so Pia makes it visible: the axiom lives in a theory with no model, which only a `@trusted` module may declare, and its users import it with `trusting`. Trust covers the whole theory, so `Ideal` holds only the axiom that needs it.

To be proved on its own, this program repeats `Prob` and its model, and declares `Ideal` in the same `@trusted` file. In a library, `Ideal` would be its own module, `Pia.Rand.Ideal`, exported by an interface, and the client would write `import Pia.Rand.Ideal.Ideals trusting` ([Theories across modules](#theories-across-modules)).

<!-- example: ideal.pia -->
```ocaml
@trusted

let theory Prob @allow(trivial_model) = sig
  let sort event
  let spec pr : (e : event) -> real
  let spec either : (a : event) -> (b : event) -> event
  let spec both : (a : event) -> (b : event) -> event
  let spec opposite : (a : event) -> event

  let axiom pr_range (e : event) ensures 0.0 <= pr e && pr e <= 1.0
  let axiom union_bound (a : event) (b : event)
    ensures pr (either a b) <= pr a + pr b
  let axiom both_le (a : event) (b : event)
    ensures pr (both a b) <= pr a && pr (both a b) <= pr b
  let axiom complement (a : event) ensures pr (opposite a) = 1.0 - pr a
end

\ An event is only its probability. `either` and `both` take the
\ worst case the axioms allow (the Fréchet bounds).
let chance = type { p : real where 0.0 <= p && p <= 1.0 }

let model bounds : Prob = struct
  let sort event = chance
  let spec pr (e : chance) : real = e.p
  let spec either (a : chance) (b : chance) : chance =
    { p = if a.p + b.p <= 1.0 then a.p + b.p else 1.0 }
  let spec both (a : chance) (b : chance) : chance =
    { p = if a.p + b.p >= 1.0 then a.p + b.p - 1.0 else 0.0 }
  let spec opposite (a : chance) : chance = { p = 1.0 - a.p }
end

\ Independence is an idealisation: no model of Prob here has it (in
\ `bounds`, two events of probability 0.01 have a joint probability of
\ 0), so it is a theory of its own, trusted, and this file says so.
let theory Ideal = sig
  let spec lost : (replica : u32) -> Prob.event
  let axiom independent (i : u32) (j : u32)
    requires i <> j
    ensures Prob.pr (Prob.both (lost i) (lost j)) = Prob.pr (lost i) * Prob.pr (lost j)
end

import Ideal trusting

let lemma two_replicas : unit
  requires Prob.pr (Ideal.lost 0) <= 0.01 && Prob.pr (Ideal.lost 1) <= 0.01
  ensures Prob.pr (Prob.both (Ideal.lost 0) (Ideal.lost 1)) <= 0.0001
= ()
```

```console
$ piac --verify --trust-report --why ideal.pia
ideal.pia:37:3: the theory 'Ideal' is consistent: the solver found a witness, a model of its axioms
ideal.pia:3:1: the theory 'Prob' has a one-point model, allowed by '@allow(trivial_model)': Prob.pr _ = 1/2
ideal.pia:42:1: trusting the theory 'Ideal'
ideal.pia:37:3: trusted: the axiom 'Ideal.independent', since the theory 'Ideal' has no model
  used by: ideal.pia:46:3
1 trusted item
1 of 27 proved goals rest on a trusted axiom; the other 26 are fully proved
...
27 proved, 0 failed, 0 skipped
```

`Ideal` is consistent with `Prob`'s axioms, but not with its `bounds` model, in which two events of probability 0.01 have a joint probability of 0. That is fine, because clients reason with `Prob`'s axioms and never with the model, and it is a reminder that `bounds` is a worst-case summary, not a probability space. When `Ideal` is compiled, `piac` asks Z3 whether its axioms and the `Prob` axioms they use are consistent, and finds a witness. The trust report lists `Ideal.independent`, and with `--why` the goal `two_replicas` that used it. The other goals, including `Prob`'s model check, rest on nothing trusted.

## Fail-safe control

A controller must do something safe when its inputs cannot be trusted. Which command is safe depends on the plant: a gas valve fails *closed*, a fire door fails *open*. The theory names the safe command and says it keeps a safe plant safe:

<!-- example: tank.pia -->
<!-- expect: fail -->
```ocaml
let command = type | Fill | Hold

let theory Tank @allow(trivial_model) = sig
  let sort plant
  let spec safe : (p : plant) -> bool
  let spec allows : (p : plant) -> (c : command) -> bool
  let spec step : (p : plant) -> (c : command) -> plant

  let axiom hold_allowed (p : plant) requires safe p ensures allows p Hold
  let axiom allowed_safe (p : plant) (c : command)
    requires safe p && allows p c
    ensures safe (step p c)
end

\ A tank that one step of filling raises by up to 10 units.
let tank = type { level : int where 0 <= level && level <= 200 }

let model levels : Tank = struct
  let sort plant = tank
  let spec safe (p : tank) : bool = p.level <= 150
  let spec allows (p : tank) (c : command) : bool =
    match c with
    | Fill -> p.level + 10 <= 150
    | Hold -> true
  let spec step (p : tank) (c : command) : tank =
    match c with
    | Fill -> { level = if p.level + 10 <= 200 then p.level + 10 else 200 }
    | Hold -> p
end

let spec decide (want : command) (sensor_ok : bool) : command =
  if sensor_ok then want else Hold

let lemma fail_closed (p : Tank.plant) (want : command) (sensor_ok : bool) : unit
  requires Tank.safe p
  requires sensor_ok ==> Tank.allows p want
  ensures Tank.safe (Tank.step p (decide want sensor_ok))
= ()

let spec decide_open (want : command) (sensor_ok : bool) : command = want

let lemma fail_open (p : Tank.plant) (want : command) (sensor_ok : bool) : unit
  requires Tank.safe p
  requires sensor_ok ==> Tank.allows p want
  ensures Tank.safe (Tank.step p (decide_open want sensor_ok))
= ()
```

```console
$ piac --verify tank.pia
...
tank.pia:37:3: proved: the postcondition holds [smt]
tank.pia:45:3: failed: the postcondition holds
  counterexample in the model 'levels': p.level = 150, want.tag = 0, sensor_ok = false
...
tank.pia:12:5: proved: the model 'levels' meets the axiom 'Tank.allowed_safe' [presburger]
tank.pia:19:3: proved: the model 'levels' gives the sort 'Tank.plant' a type with a value [smt]
13 proved, 1 failed, 0 skipped
```

The controller, `decide`, passes the operator's command through when the sensor is healthy and the command is allowed, and holds otherwise, so `fail_closed` proves. A controller that keeps doing what it was told when the sensor fails, `decide_open`, which is failing open for a tank, does not.

The counterexample, found in the model, has `sensor_ok = false` and `want = Fill` (tag 0) at a level of 150, where filling would pass the safe limit and nothing says the plant allows it. The real controller in code reads integers from a sensor. It connects to the theory through an abstraction function from its readings to `Tank.plant`, defined in the model's module ([ADR 0036](adr/0036-library-theories.md#connecting-a-theory-to-code)), so its command function is proved with the same lemma.

## The memory model: RC11

`Memory` is the language's memory model, RC11 (Lahav, Vafeiadis, Kang, Hur and Dreyer, 2017), the repaired C11 model ([ADR 0052](adr/0052-atomics.md), section 4). It is built into `piac`, as `Target` is: a program that names `Memory` gets the theory, written in [src/irgen/Memory.pia](https://github.com/pia-language/pia-lang/blob/main/src/irgen/Memory.pia). It is the larger theory of the same shape that the happens-before entry above calls for. An execution is a sort of events with program order `po`, reads-from `rf`, the modification order `mo` and the read-modify-write pairs `rmw`. From-reads `fr`, the extended coherence order `eco`, release sequences `rs`, synchronises-with `sw`, happens-before `hb` and the SC order `psc` are given by lower bounds: each axiom says what makes them hold. RC11's own axioms only forbid: `hb` is irreflexive and `hb ; eco` is too (coherence), nothing comes between a read-modify-write's read and write in `mo` (atomicity), and `psc` and `po ∪ rf` are acyclic, which is said with a rank of each event (the SC order, and no values out of thin air). So whatever follows from the lower bounds holds of every consistent execution, and message passing proves from the axioms:

<!-- example: memory.pia -->
```ocaml
let lemma publish (dw : Memory.event) (fw : Memory.event) (fr : Memory.event)
                  (dr : Memory.event) : unit
  requires Memory.po dw fw && Memory.is_write fw && Memory.releases fw
  requires Memory.is_atomic fw && Memory.rf fw fr && Memory.is_read fr
  requires Memory.is_atomic fr && Memory.acquires fr && Memory.po fr dr
  ensures Memory.hb dw dr
= ()
```

The model `timeline` gives every event a time and makes every relation follow it, which is a sequentially consistent execution, so the axioms are consistent. [tests/memory/theory.pia](https://github.com/pia-language/pia-lang/blob/main/tests/memory/theory.pia) proves it once, when the compiler is tested.

**Litmus tests.** A litmus test is a small concurrent program, a few threads over a few locations, with an outcome that RC11 allows or forbids. The prelude's `litmus` turns one into a lemma. Threads are lists of events: `write loc v` and `read loc r` are plain accesses, `store o loc v`, `load o loc r`, `swap o loc v r` and `fetch_add o loc v r` are atomic, `load_ordered o loc r` is an `@ordered` load, `store_from o loc r` stores what register `r` read, which is a data dependency, and `barrier o` is a fence, each with its order as a string. The outcome is a list of `is r v` (register `r` read `v`) and `final loc v` (the last write to `loc` in `mo` stored `v`):

<!-- example: litmus.pia -->
<!-- expect: fail -->
```ocaml
litmus "mp_rel_acq"
  [ thread [ write "data" 1; store "release" "flag" 1 ]
  ; thread [ load "acquire" "flag" "r1"; read "data" "r2" ] ]
  "forbidden" [ is "r1" 1; is "r2" 0 ]

litmus "mp_rlx"
  [ thread [ store "relaxed" "data" 1; store "relaxed" "flag" 1 ]
  ; thread [ load "relaxed" "flag" "r1"; load "relaxed" "data" "r2" ] ]
  "allowed" [ is "r1" 1; is "r2" 0 ]
```

```console
$ piac --verify litmus.pia
litmus.pia:1:1: proved: no RC11 execution of 'mp_rel_acq' ends with the outcome [smt]
litmus.pia:1:1: proved: no x86-TSO execution of 'mp_rel_acq' ends with the outcome [smt]
litmus.pia:1:1: proved: no Armv8 execution of 'mp_rel_acq' ends with the outcome [smt]
litmus.pia:6:1: failed: no RC11 execution of 'mp_rlx' ends with the outcome
  counterexample: r1 = 1, r2 = 0
litmus.pia:6:1: proved: no x86-TSO execution of 'mp_rlx' ends with the outcome [smt]
litmus.pia:6:1: failed: no Armv8 execution of 'mp_rlx' ends with the outcome
  counterexample: r1 = 1, r2 = 0
4 proved, 2 failed, 0 skipped
```

Each lemma claims that no consistent execution ends with the outcome, as its report says. A forbidden outcome is proved. An allowed one fails, and its counterexample is a witness: an execution that RC11 allows and that ends that way, with each register's value and each `<loc>_final`. A third verdict, `"race"`, claims that no execution has a data race: two accesses to one location, one of them a write and one of them plain, with neither happening before the other. It fails with a racy execution when there is one.

A test has a handful of events, so the lemma is finite. `litmus` numbers the events, starting with an initial write of 0 to each location, and each relation becomes an array of booleans indexed by pairs of events: `rf` with each read reading exactly one write to its location, a rank per write for `mo`, and lower bounds for the derived relations, exactly as in the theory. Each acyclicity is a rank per event. The query is a few thousand clauses over booleans and integers, which Z3 decides in well under a second. Expanding the test takes longer than solving it: the expansion is the interpreter building those clauses.

**The hardware.** Each test is also compiled by each target's table ([ADR 0052](adr/0052-atomics.md), section 5) and checked against that target's hardware model, `Tso` for x86_64 (Owens, Sarkar and Sewell) and `Armv8` for arm64 (the multi-copy-atomic model Arm publishes), which `Memory.pia` defines in the same shape as `Memory`. On x86_64 a load is `mov`, a seq_cst store `xchg`, a read-modify-write lock-prefixed, and only a seq_cst fence an instruction. On arm64 an acquire load is `ldapr`, a seq_cst load `ldar`, a release or seq_cst store `stlr`, and fences `dmb ishld` or `dmb ish`. So each test makes three lemmas, as above: on x86_64 even relaxed message passing is ordered, while Armv8 shows the same weak outcome as RC11. The rule is that every outcome a target allows for the compiled instructions is one the model allows for the source: wherever the RC11 lemma is proved, both hardware lemmas must be, and across the battery they are.

**Where Pia differs from RC11.** Two of RC11's rules are stronger than what plain Armv8 instructions give, so `Memory` asks the program to say where it needs them (ADR 0052, notes from step 3). Release sequences are C++20's: a release store and the read-modify-writes that read it, not later stores of the same thread. And no value comes out of thin air only along orders the program asked for: `ord ∪ rf` is acyclic, where `ord` is program order from a load that acquires or that is written `@ordered (atomic_load relaxed c)` (`load_ordered` in a litmus test). So relaxed load buffering is allowed, as on Armv8, and is forbidden once the loads are `@ordered`, which costs a branch on arm64 and nothing on x86_64.

[tests/memory/](https://github.com/pia-language/pia-lang/tree/main/tests/memory) is the battery, one file per family: message passing with every pairing of orders and fences, store buffering, load buffering, the four coherence shapes, read-modify-write atomicity and release sequences, WRC, ISA2, IRIW, S, R and 2+2W, and races. Each expected result is RC11's. Every test but the races also runs as code: `//tests/memory:litmus_test` compiles its threads with `piac`, runs them together on real cores over hundreds of thousands of copies of its locations, and fails if one ends with an outcome that RC11, or the hardware model of the machine it is on, forbids. It prints how often each allowed outcome showed. CI runs it on x86_64 Linux for every pull request and on Apple silicon for every tested commit on `main`, and never takes a cached result, since the machine can change when nothing in the repository has. A program of real code over atomics is checked in every order by [`piac --every-order`](library.md#every-order).

## State machines

A protocol is a table of states and transitions, and a metaprogram can turn the table into a theory and its model, so a library describes the protocol once as data and nothing about it is trusted. The prelude's `machine` does this (step 5). Its first argument names the theory's sort, then come the type of states, the initial state and the table, one `edge` per transition. A full session proves, and sending after `shutdown` does not:

<!-- example: conn.pia -->
<!-- expect: fail -->
```ocaml
let conn_state = type | Closed | Open | Draining

let theory Conn = machine "conn" conn_state Closed
  [ edge Closed "connect" Open
  ; edge Open "send" Open
  ; edge Open "shutdown" Draining
  ; edge Draining "close" Closed ]

let lemma session (c : Conn.conn) : unit
  requires Conn.at c = Closed
  ensures Conn.at (Conn.close (Conn.shutdown (Conn.send (Conn.connect c)))) = Closed
= ()

let lemma send_after_shutdown (c : Conn.conn) : unit
  requires Conn.at c = Closed
  ensures Conn.allowed_send (Conn.shutdown (Conn.connect c))
= ()
```

```console
$ piac --verify conn.pia
...
conn.pia:11:3: proved: the postcondition holds [smt]
conn.pia:16:3: failed: the postcondition holds
  counterexample in the model 'conn_states': c.tag = 0
...
conn.pia:3:1: proved: the model 'conn_states' meets the axiom 'machine<"conn", conn_state, Closed, #dedff1b9>.close_from_Draining' [presburger]
conn.pia:3:1: proved: the model 'conn_states' gives the sort 'machine<"conn", conn_state, Closed, #dedff1b9>.conn' a type with a value [smt]
15 proved, 1 failed, 0 skipped
```

`machine` is an ordinary metaprogram, written in Pia with `map` and `fold`, so it is total, as a metaprogram that builds a theory must be ([ADR 0035](adr/0035-substitution-failure-and-total-constraints.md)): what it returns becomes hypotheses of proofs. It builds an abstract sort `conn`, the state `at c` of each `c`, and a `start` in the initial state. For each event it builds an abstract function, a predicate saying where the event is allowed, and one axiom per edge saying where it leads. It also builds a model, `conn_states`, in which a `conn` is just its state, and the model proves every axiom, so nothing is trusted. The counterexample comes from that model: from `Closed` (tag 0), `connect` then `shutdown` leads to `Draining`, where `send` is not allowed. For `shutdown`, what it builds amounts to this:

<!-- example: conn_shutdown.pia -->
```ocaml
let conn_state = type | Closed | Open | Draining

let theory Conn @allow(trivial_model) = sig
  let sort conn
  let spec at : (c : conn) -> conn_state
  let spec shutdown : (c : conn) -> conn
  let spec allowed_shutdown : (c : conn) -> bool
  let axiom shutdown_allowed (c : conn) ensures allowed_shutdown c = (at c = Open)
  let axiom shutdown_from_Open (c : conn) requires at c = Open ensures at (shutdown c) = Draining
end

let model conn_states : Conn = struct
  let sort conn = conn_state
  let spec at (c : conn_state) : conn_state = c
  let spec shutdown (c : conn_state) : conn_state = if c = Open then Draining else c
  let spec allowed_shutdown (c : conn_state) : bool = c = Open
end
```

The generated binders are named `c#machine`, a name no source can write, and the member names (`shutdown`, `allowed_shutdown`, `shutdown_from_Open`) are kept, so clients can name them ([ADR 0022](adr/0022-metaprogram-hygiene.md)). One table builds one theory: a second `let theory` with the same call names the same theory, rather than building a second one. The library's socket API requires the event to be allowed, as in `let send (s : socket) ... requires Conn.allowed_send (abs s)`, so a program that sends after shutting down fails at the call.

A variant type and spec functions could say the same thing without a theory. The theory adds three things: the sort `conn` is abstract, so users cannot depend on how a connection is represented; the axioms are small facts rather than definitions to unfold; and one table generates the theory, its model and its proofs, for every protocol a library has. This is how [ADR 0006](adr/0006-contracts-and-module-state.md)'s module state-machine properties can be written by libraries.

## Clocks: a proof written by a tactic

Some facts about a theory need induction: one axiom says what a single step does, and a lemma says what many steps do. The proof is the same every time, the lemma calling itself one step smaller, so a tactic can write it ([ADR 0036](adr/0036-library-theories.md), step 6). A tactic is a metaprogram that `@by(...)` on a lemma runs on the lemma's goal. It returns proof steps, and the verifier proves them like steps written by hand. So a tactic can make a proof possible, but it cannot make a wrong one ([meta.md](meta.md#tactics)).

Here the theory is a clock, with one axiom: a tick adds one to the time. `ticks c n` is `n` ticks from `c`. `induction` writes the step `if n > 0 then elapsed c (n - 1)`, and with it the lemma is proved. Without the step, the same goal fails, and the report says why it may: `ticks` was unfolded only once.

<!-- example: clock.pia -->
<!-- expect: fail -->
```ocaml
let theory Clock = sig
  let sort clock
  let spec time : (c : clock) -> int
  let spec tick : (c : clock) -> clock
  let axiom tick_time (c : clock) ensures time (tick c) = time c + 1
end

let model counter : Clock = struct
  let sort clock = int
  let spec time (c : int) : int = c
  let spec tick (c : int) : int = c + 1
end

let rec spec ticks (c : Clock.clock) (n : int) : Clock.clock
  requires n >= 0
  decreases n
= if n = 0 then c else Clock.tick (ticks c (n - 1))

let meta induction (g : syntax) (on : syntax) : list =
  let args = map (let (p) => if p = name on then `( $on - 1 ) else p) (params g) in
  [ `( if $on > 0 then $(make_call (name g) args) ) ]

let lemma elapsed (c : Clock.clock) (n : int) : unit @by(induction n)
  requires n >= 0
  ensures Clock.time (ticks c n) = Clock.time c + n
  decreases n
= ()

let lemma unaided (c : Clock.clock) (n : int) : unit
  requires n >= 0
  ensures Clock.time (ticks c n) = Clock.time c + n
= ()
```

```console
$ piac --verify clock.pia
...
clock.pia:25:3: proved: the postcondition holds [smt]
clock.pia:31:23: proved: the precondition of 'ticks' holds [presburger]
clock.pia:31:3: failed: the postcondition holds [the solver gave up: smt tactic failed to show goal to be sat/unsat (incomplete quantifiers)]
  hint: a recursive spec function was unfolded only as far as its @fuel allows, so this goal may hold; raise @fuel on the function or the lemma, or prove the fact by induction in a lemma
clock.pia:5:35: proved: the model 'counter' meets the axiom 'Clock.tick_time' [presburger]
8 proved, 1 failed, 0 skipped
```

`induction` reads the goal's parameters with `params g`, replaces `n` with `n - 1`, and builds the call with `make_call`. It recurses on nothing, so it is total, as a tactic must be: like a theory-building metaprogram, it may not read the program, and it must terminate ([ADR 0035](adr/0035-substitution-failure-and-total-constraints.md)). The lemma still needs its `decreases n`, and the recursive call is checked against it, so a tactic that wrote a call that is not smaller would fail to prove it rather than prove the lemma wrongly. Nothing here is trusted: the model `counter`, where a clock is an integer, proves the axiom.

A theory can also choose how Z3 solves its members' goals, as in `let theory Geometry @solver(nlsat) = sig ... end` for nonlinear real arithmetic. Each member without its own `@solver` uses it. A strategy affects only how fast a goal is proved, never whether it is ([verifier.md](verifier.md#solver-strategies-and-tactics)).

## Units of measure

Adding metres to seconds is a type error in physics. Dimensions form a group, and the obvious theory, with axioms for associativity and commutativity, makes Z3 instantiate those axioms over and over. A better theory reduces a dimension to its exponents, which is linear arithmetic, and has no axiom that can loop:

<!-- example: dim.pia -->
<!-- expect: fail -->
```ocaml
let theory Dim = sig
  let sort dim
  let spec metres : (d : dim) -> int       \ the exponent of each base unit
  let spec seconds : (d : dim) -> int
  let spec kilograms : (d : dim) -> int
  let spec length : dim
  let spec time : dim
  let spec mass : dim
  let spec times : (a : dim) -> (b : dim) -> dim
  let spec per : (a : dim) -> (b : dim) -> dim

  let axiom length_exp ensures metres length = 1 && seconds length = 0 && kilograms length = 0
  let axiom time_exp ensures metres time = 0 && seconds time = 1 && kilograms time = 0
  let axiom mass_exp ensures metres mass = 0 && seconds mass = 0 && kilograms mass = 1
  let axiom times_exp (a : dim) (b : dim)
    ensures metres (times a b) = metres a + metres b
         && seconds (times a b) = seconds a + seconds b
         && kilograms (times a b) = kilograms a + kilograms b
  let axiom per_exp (a : dim) (b : dim)
    ensures metres (per a b) = metres a - metres b
         && seconds (per a b) = seconds a - seconds b
         && kilograms (per a b) = kilograms a - kilograms b
  let axiom same (a : dim) (b : dim) @trigger(metres a, metres b)
    requires metres a = metres b && seconds a = seconds b && kilograms a = kilograms b
    ensures a = b
end

let exps = type { m : int; s : int; kg : int }

let model exponents : Dim = struct
  let sort dim = exps
  let spec metres (d : exps) : int = d.m
  let spec seconds (d : exps) : int = d.s
  let spec kilograms (d : exps) : int = d.kg
  let spec length : exps = { m = 1; s = 0; kg = 0 }
  let spec time : exps = { m = 0; s = 1; kg = 0 }
  let spec mass : exps = { m = 0; s = 0; kg = 1 }
  let spec times (a : exps) (b : exps) : exps = { m = a.m + b.m; s = a.s + b.s; kg = a.kg + b.kg }
  let spec per (a : exps) (b : exps) : exps = { m = a.m - b.m; s = a.s - b.s; kg = a.kg - b.kg }
end

let lemma distance : unit
  ensures Dim.times (Dim.per Dim.length Dim.time) Dim.time = Dim.length
= ()

let lemma newton : unit
  ensures Dim.metres (Dim.per (Dim.times Dim.mass Dim.length) (Dim.times Dim.time Dim.time)) = 1
= ()

let lemma speed_is_length : unit
  ensures Dim.per Dim.length Dim.time = Dim.length
= ()
```

```console
$ piac --verify dim.pia
...
dim.pia:43:3: proved: the postcondition holds [smt]
dim.pia:47:3: proved: the postcondition holds [smt]
dim.pia:51:3: failed: the postcondition holds
  false in the model 'exponents'
...
dim.pia:25:5: proved: the model 'exponents' meets the axiom 'Dim.same' [presburger]
dim.pia:31:3: proved: the model 'exponents' gives the sort 'Dim.dim' a type with a value [smt]
10 proved, 1 failed, 0 skipped
```

A quantity library tags each value with a ghost `dim`, and `add` requires equal dimensions. Speed times time is a length (`distance`), and a force is a mass times a length per time squared (`newton`). Treating a speed as a length, `speed_is_length`, fails.

The lemma has no parameters, so there are no values to show: it is false in the model, where `per length time` has `seconds` -1 and `length` has 0. The `@trigger` on `same` is the one written by hand: it fires only when two dimensions' exponents are both in the query, which is when equality could matter.

## Network shapes and bounds

The worked example of [ADR 0036](adr/0036-library-theories.md#worked-example) is a theory `Lip` of neural network layers, with a `shapes` model in which a layer is its input width, output width and a Lipschitz bound. A residual block proves both its shape and `lip <= 3.0` from five axioms, and a residual around a layer whose widths differ fails at compile time. That entry also shows where trust enters: claiming that `lip` bounds the true Lipschitz constant of a kernel is a trusted axiom, and it is listed.

## Allocators

An allocator promises a few things about the blocks it hands out: a block it hands out was not live, its memory is apart from every other block's, and a block given back is dead until it is handed out again. Each allocator keeps those promises with its own data structure, such as the free stack of [tests/verify/pool.pia](https://github.com/pia-language/pia-lang/blob/main/tests/verify/pool.pia), and proving them there takes quantifiers over the pool's arrays. A theory states them once, as facts about an abstract heap, so the users of any allocator reason with small axioms instead ([ADR 0041](adr/0041-allocator-semantics-as-a-theory.md)):

<!-- example: alloc.pia -->
<!-- expect: fail -->
```ocaml
let blk = int{0..63}

let theory Alloc = sig
  let sort heap
  let spec none : heap
  let spec live : (h : heap) -> (b : blk) -> bool
  let spec take : (h : heap) -> (b : blk) -> heap
  let spec give : (h : heap) -> (b : blk) -> heap
  let spec base : (b : blk) -> int              \ where the block's 16 bytes start

  let axiom none_live (b : blk) ensures live none b = false
  let axiom take_live (h : heap) (b : blk) (c : blk)
    ensures live (take h b) c = (c = b || live h c)
  let axiom give_live (h : heap) (b : blk) (c : blk)
    ensures live (give h b) c = (c <> b && live h c)
  let axiom apart (b : blk) (c : blk) @trigger(base b, base c)
    requires b <> c
    ensures base b + 16 <= base c || base c + 16 <= base b
end

\ The live blocks are bits of a u64, and block b is bytes 16b to 16b + 15.
let model bits : Alloc = struct
  let sort heap = u64
  let spec none : u64 = 0
  let spec live (h : u64) (b : blk) : bool = ((h >> b) & 1) = 1
  let spec take (h : u64) (b : blk) : u64 = (h | (1 << b))
  let spec give (h : u64) (b : blk) : u64 = h & ~(1 << b)
  let spec base (b : blk) : int = b * 16
end

\ A block that was not live, once taken, is apart from every live block.
let lemma fresh_apart (h : Alloc.heap) (a : blk) (b : blk) : unit
  requires Alloc.live h a && Alloc.live h b = false
  ensures Alloc.live (Alloc.take h b) a
  ensures Alloc.base a + 16 <= Alloc.base b || Alloc.base b + 16 <= Alloc.base a
= ()

\ docs/stdlib.md's reuse: take a, give it back, take b, which may be a's
\ old block. b is live, and a is dead between the give and the take.
let lemma reuse (h : Alloc.heap) (a : blk) (b : blk) : unit
  requires Alloc.live h a = false
  requires Alloc.live (Alloc.give (Alloc.take h a) a) b = false
  ensures Alloc.live (Alloc.give (Alloc.take h a) a) a = false
  ensures Alloc.live (Alloc.take (Alloc.give (Alloc.take h a) a) b) b
= ()

\ Wrong: a block given back is not live.
let lemma use_after_give (h : Alloc.heap) (a : blk) : unit
  ensures Alloc.live (Alloc.give h a) a
= ()
```

```console
$ piac --verify alloc.pia
alloc.pia:34:3: proved: the postcondition holds [smt]
...
alloc.pia:49:3: failed: the postcondition holds
  counterexample in the model 'bits': h = 12297829382473034410, a = 2
...
alloc.pia:18:5: proved: the model 'bits' meets the axiom 'Alloc.apart' [smt]
19 proved, 1 failed, 0 skipped
```

`fresh_apart` and `reuse` prove from the axioms alone, with no quantifier in sight, and `use_after_give` fails: using a block after giving it back is the use-after-free the theory exists to rule out. In the counterexample, `h` is `0xAAAA...AAAA`, whose bit 2 is clear, so block 2 is dead after the give. The `bits` model proves every axiom, so nothing is trusted.

A running allocator follows the theory through spec-only state ([ADR 0041](adr/0041-allocator-semantics-as-a-theory.md)): a field of a spec-only type, such as `heap : Alloc.heap`, which the verifier sees and codegen erases, with no new keyword. [tests/verify/pool_alloc.pia](https://github.com/pia-language/pia-lang/blob/main/tests/verify/pool_alloc.pia) is the pool with such a field. Its `take_slot` sets `p.heap <- Alloc.take p.heap s` and ensures `p.heap = Alloc.take (old p.heap) b.i` and `Alloc.live (old p.heap) b.i = false`; its `give_slot` requires `Alloc.live p.heap b.i`. The pool proves once, in the spec `ok`, that its arrays match the heap: a slot is live in the heap exactly when it sits at or above the free stack's top. Its users prove from `Alloc`'s axioms alone, as `reuse` there does. Each pool also has a spec-only `id`, and each block a spec-only `owner`: `give_slot` requires `b.owner = p.id`, so a block goes back only to the pool that handed it out, at no run-time cost (tests/verify/pool_owner_errors.pia shows the failure). Size classes compose pools: in [tests/verify/size_classes.pia](https://github.com/pia-language/pia-lang/blob/main/tests/verify/size_classes.pia), `general` holds a 16-byte and a 64-byte pool, `alloc n` takes from the smallest class that holds `n` bytes, and `free` gives the block back to the pool of its class. Generic code reaches an allocator through the `Allocator` concept, whose requirements are stated with the theory: in [tests/verify/vec_allocator.pia](https://github.com/pia-language/pia-lang/blob/main/tests/verify/vec_allocator.pia), `Allocator a t r` requires `held : a -> Alloc.heap` and an `alloc` that leaves the heap unchanged when it fails, and a vector that stores an allocator of any such type proves that a failed `push` leaves the allocator's heap alone. The library's freeing allocators follow the same plan with a theory of their own, [`Pia.Mem.Blocks`](library.md#memory), whose heap is modelled in Lean by a set of block numbers and so has no bound ([ADR 0100](adr/0100-freeing-allocators.md)).

The same module's `Listed` is a theory of the list that a heap links through the first words of blocks it got back. The heap keeps a `list` beside its `heap`, sets it to `push` or `rest` of what it was with each write to such a word, and proves in one spec, `placed`, that every block on the list is live and in no other place. What a word in memory says is assumed where it is read, `first (rest l)`, and nowhere else, so a take that forgot to move the list on would not prove.

## The target

`Target` is a theory built into the compiler ([ADR 0049](adr/0049-targets-are-theories.md)). It names the facts about the machine a proof may use: pointer width, byte order, the alignment allocations get, page size, cache line and the widest native vector. Each target Pia compiles for is a model of it. A program that names `Target` gets the theory, and the model of the target it is compiled for, with no import:

```ocaml
let lemma big_pages : unit ensures Target.page_size >= 4096 = ()

let fits_in_page (n : usize) : usize
  requires n <= 4096
  ensures result <= Target.page_size
= n
```

The program sees only the axioms, which hold on every target, so it proves the same way for Apple silicon and for x86_64 Linux. `Target.page_size = 4096` does not prove, because the page is 16384 bytes on Apple silicon: the model is sealed, like any other. Each axiom must hold on every build of the architectures Pia targets, not just on today's two triples, which is why the pointer width is a value of each model rather than an axiom. The theory and its models, as compiled into `piac`:

<!-- source: src/irgen/Target.pia -->
```ocaml
(* Pia.Target (ADR 0049, section 3): the facts about the machine that a
   proof may use, as a theory with one model per target. piac adds the
   theory, and the model of the target it compiles for, to every program
   that names `Target`, so no import is needed. A program sees only the
   axioms: what holds on every target. A function marked `@target(m)`
   also sees its own model's values, and is compiled only for that target.

   Each axiom must hold on every build of the architectures Pia targets,
   not only on today's triples, so a later triple can never break a
   target-generic proof. That is why pointer width is a model value and
   not an axiom: x86_64 runs 32-bit pointers in compatibility mode and
   under the x32 ABI.

   The models are proved to meet the axioms when the compiler is tested
   (tests/verify/target_theory.pia), not in each program that uses them. *)

let theory Target = sig
  let spec ptr_bits : usize
  let spec little_endian : bool
  let spec max_align : usize    \ the alignment Pia.Mem.alloc guarantees
  let spec page_size : usize
  let spec cache_line : usize   \ the destructive interference size
  let spec vector_bits : usize  \ the widest vector the CPU runs natively
  let spec rmw_flags : bool     \ an atomic add sets overflow and carry flags
  let spec store_releases : bool  \ every atomic store releases (TSO)
  let spec load_acquires : bool   \ every atomic load acquires (TSO)
  let spec masked_bits : usize  \ the narrowest lane a vector load or store can mask, 0 if none
  let spec l1d_bytes : usize    \ one core's level 1 data cache, on the target's smallest part
  let spec l2_bytes : usize     \ the level 2 cache one core sees, on the target's smallest part
  let spec heap_bytes : usize   \ the address space the default heaps may reserve (piac --heap-bytes)
  let spec rope_shift : usize   \ a Pia.Text.Rope leaf holds 2^rope_shift bytes

  let spec is_pow2 (n : usize) : bool = popcount n = 1

  let axiom ptr_pow2 ensures is_pow2 ptr_bits && ptr_bits >= 32
  let axiom little ensures little_endian
  let axiom align_16 ensures max_align = 16
  let axiom page_pow2 ensures is_pow2 page_size && page_size >= 4096
  let axiom line_pow2 ensures is_pow2 cache_line && cache_line >= 64
  let axiom vector_min ensures vector_bits >= 128
  (* The cache sizes size a buffer (ADR 0114): a whole number of lines up
     to a quarter of L1, then pages up to L2, then eighths of L2. Each
     step must be a whole number of the one before, so the sizes are whole
     lines and grow with what is asked for. These say it with constant
     divisors, which the solver decides cheaply in every query that names
     a cache fact: a line is 64 or 128 bytes and a page 4, 16 or 64 KiB on
     every arm64 and x86_64 part, so a quarter of L1 that is a whole 4 KiB,
     and an L2 that is a whole 64 KiB, are whole lines and pages. *)
  let axiom line_sizes ensures cache_line = 64 || cache_line = 128
  let axiom page_sizes ensures page_size = 4096 || page_size = 16384 || page_size = 65536
  let axiom l1d_lines ensures
    l1d_bytes >= 16384 && l1d_bytes <= 1073741824 && l1d_bytes % 16384 = 0
  let axiom l2_pages ensures
    l2_bytes > l1d_bytes && l2_bytes <= 1073741824 && l2_bytes % 65536 = 0
  (* The default heaps of a process reserve this much address space between
     them (Pia.Mem.Heap.start), committed only as it is used: half for the
     pool that every type's blocks up to 32 KiB are cut from
     (Pia.Mem.Spans), and half for larger blocks, whose tiers take a
     quarter of theirs for blocks up to 2 MiB and a half up to 128 MiB.
     256 MiB is the least that gives the last tier one span; 512 GiB the
     most the pool can number. A build sets it with `piac --heap-bytes=n`
     (#1375), and the model is then proved to meet this axiom in that
     build. *)
  let axiom heap_range ensures
    heap_bytes >= 268435456 && heap_bytes <= 549755813888
  (* A rope's leaves are all one power-of-two size (ADR 0133), at least
     4 KiB and at most 1 GiB. Each model gives its base page; the pattern
     suite measures it with huge pages on and off. *)
  let axiom rope_range ensures rope_shift >= 12 && rope_shift <= 30
  (* rmw_flags has no axiom: the targets differ, and no proof may depend
     on it. Codegen reads it to lower an atomic add's overflow check
     (ADR 0052, section 2). store_releases and load_acquires differ too:
     only a `@target(x86_64_linux)` item sees that they hold there, and
     codegen emits its relaxed accesses as release and acquire to match,
     then checks after optimisation that they still are (section 6). Nor
     has masked_bits: codegen reads it to give a vectorised loop a masked
     tail rather than a scalar one (#674). *)
end

(* Apple silicon: 16 KiB pages, 128-byte cache lines, 128-bit NEON, with
   no masked loads or stores, and LSE atomics, whose `ldadd` sets no
   flags. The caches are an M1 performance core's: 128 KiB of L1 data,
   and the 12 MiB L2 its cluster shares; later parts have as much or
   more. The default heaps reserve 512 GiB of the 47-bit user
   address space between them. *)
let model arm64_macos : Target = struct
  let spec ptr_bits : usize = 64
  let spec little_endian : bool = true
  let spec max_align : usize = 16
  let spec page_size : usize = 16384
  let spec cache_line : usize = 128
  let spec vector_bits : usize = 128
  let spec rmw_flags : bool = false
  let spec store_releases : bool = false
  let spec load_acquires : bool = false
  let spec masked_bits : usize = 0
  let spec l1d_bytes : usize = 131072
  let spec l2_bytes : usize = 12582912
  let spec heap_bytes : usize = 549755813888
  let spec rope_shift : usize = 14
end

(* x86_64 Linux at x86-64-v3: 4 KiB pages, 64-byte lines, 256-bit AVX2,
   whose `vmaskmov` masks 32- and 64-bit lanes, and a `lock`-prefixed add that sets the overflow and carry flags.
   The caches are the smallest of the x86-64-v3 parts, Haswell's: 32 KiB
   of L1 data and 256 KiB of L2 per core. The default heaps reserve
   512 GiB of the 47-bit user address space between them. *)
let model x86_64_linux : Target = struct
  let spec ptr_bits : usize = 64
  let spec little_endian : bool = true
  let spec max_align : usize = 16
  let spec page_size : usize = 4096
  let spec cache_line : usize = 64
  let spec vector_bits : usize = 256
  let spec rmw_flags : bool = true
  let spec store_releases : bool = true
  let spec load_acquires : bool = true
  let spec masked_bits : usize = 32
  let spec l1d_bytes : usize = 32768
  let spec l2_bytes : usize = 262144
  let spec heap_bytes : usize = 549755813888
  let spec rope_shift : usize = 12
end
```

Each model is proved to meet the axioms when the compiler is tested ([tests/verify/target_theory.pia](https://github.com/pia-language/pia-lang/blob/main/tests/verify/target_theory.pia)), not again in every program that uses it. Code that needs one target's own values says so with `@target(m)`, after the return type like `@overflow`:

```ocaml
let take_page (n : usize) : usize
  requires n <= Target.page_size
  ensures result = n
= n

let huge_page_count (bytes : usize) : usize @target(x86_64_linux)
  requires bytes <= 1000000
  ensures result * Target.page_size >= bytes
= (bytes + 4095) / 4096

let whole_page (x : u8) : usize @target(x86_64_linux)
  ensures result = 4096
= take_page 4096
```

A function marked `@target(m)` is compiled, and proved, only for the target whose model is `m`, and its proofs see `m`'s values as well as the axioms. So `huge_page_count` can use the page size of 4096, and `whole_page` meets `take_page`'s target-generic precondition with it. Only a function for the same target may use one, on every target: a target-generic function that called `whole_page` would be an error even on x86_64, so a program that compiles for one target compiles for the others. [tests/verify/target_items.pia](https://github.com/pia-language/pia-lang/blob/main/tests/verify/target_items.pia) proves functions for both targets.

Code can also use the constants as values. `Target.cache_line` in a function body compiles to 128 on Apple silicon and 64 on x86_64, while its proof still sees only the axioms. `if Target.is m then a else b` is folded when the program is compiled, so `a` is compiled only for `m`'s target and `b` only for the others, and `a` may call `@target(m)` functions:

```ocaml
let wide (x : u8) : usize @target(x86_64_linux) = Target.vector_bits

let vector_width (x : u8) : usize
  ensures result >= 128
= if Target.is x86_64_linux then wide x else Target.vector_bits
```

[tests/codegen/target_values.pia](https://github.com/pia-language/pia-lang/blob/main/tests/codegen/target_values.pia) checks the values each target compiles to.

The models are also asked of the machine. `//tests/target:target_test` is compiled by `piac` like any program and compares each value of its target's model with what the computer it runs on reports: the page size from the kernel, the alignment `malloc` gives over thousands of sizes, the cache line and cache sizes, the widest vector, the flags an atomic add leaves, and the address space a heap may reserve. A value that stands for the smallest part, such as `l1d_bytes`, must be no more than the machine has, and the others must be equal. A fact added to the theory with no question for the machine fails the test too. CI runs it every time on both targets.

## Counting over a buffer

An axiom can take a buffer, so a theory can name facts about a buffer's contents without its clients seeing how they are computed. `Pia.Compress.Huffman` proves its canonical code this way: `Canon.count l k b` is how many of the first `k` code lengths in `l` equal `b`, and `Canon.sum` is their Kraft sum. The axioms say what one more element does, so a loop over `l` reasons one step at a time, and no query unfolds a recursive definition. A buffer in an axiom is its elements and its length to the solver; a read past the length is 0, so an axiom cannot say more than its model, which reads the same way.

```ocaml
let spec tally (l : [u8]) (k : int{0..320}) (b : int{1..15}) : int{0..320} @fuel(1)
  requires k <= len l
  ensures result <= k
  decreases k
= if k = 0 then 0
  else (let k' : int{0..319} = k - 1 in tally l k' b + (if l.[k'] = b then 1 else 0))

let theory Hist = sig
  let spec count : (l : [u8]) -> (k : int{0..320}) -> (b : int{1..15}) -> int{0..320}
  let axiom count_zero (l : [u8]) (b : int{1..15}) ensures count l 0 b = 0
  let axiom count_step (l : [u8]) (k : int{0..320}) (k1 : int{0..320}) (b : int{1..15})
    @trigger(count l k1 b, count l k b)
    requires k1 = k + 1 && k < len l
    ensures count l k1 b = count l k b + (if l.[k] = b then 1 else 0)
end

let model hist : Hist = struct
  let spec count (l : [u8]) (k : int{0..320}) (b : int{1..15}) : int{0..320}
  = if k <= len l then tally l k b else 0
end

let lemma at_most (l : [u8]) (k : int{0..320}) (b : int{1..15}) : unit
  requires k <= len l
  ensures Hist.count l k b <= k
  decreases k
= if k > 0 then (let k' : int{0..319} = k - 1 in at_most l k' b) else ()
```

`count_step` takes `k1` beside `k`, rather than `k + 1`, because a trigger cannot hold arithmetic, and both are `int{0..320}`, the type the callers pass, since a conversion in the call would hide the term from the trigger. A buffer of buffers cannot be an axiom's parameter: the solver would need each element's length too. A query whose axioms quantify over buffers runs without Z3's model-based quantifier instantiation, which searches arrays for a long time before giving up, so a false goal fails at once, as "the solver gave up", with no counterexample ([theory_buffers.pia](../tests/verify/theory_buffers.pia)).

## Steps with a guard

Some functions of a theory only make sense for some values: a pop needs a stack that holds something. A `requires` on the abstract function says so once. It is the step's **guard**, and every contract, lemma and line of code that takes the step proves it there, in every module.

<!-- example: guard.pia -->
<!-- expect: fail -->
```ocaml
let theory Stack = sig
  let sort items
  let spec none : items
  let spec count : (s : items) -> int
  let spec push : (s : items) -> items
  let spec pop : (s : items) -> items
    requires count s > 0

  let axiom none_count ensures count none = 0
  let axiom count_low (s : items) ensures count s >= 0
  let axiom push_count (s : items) ensures count (push s) = count s + 1
  let axiom pop_count (s : items) requires count s > 0
    ensures count (pop s) = count s - 1
end

let many = type { n : int where n >= 0 }
let model counts : Stack = struct
  let sort items = many
  let spec none : many = { n = 0 }
  let spec count (s : many) : int = s.n
  let spec push (s : many) : many = { n = s.n + 1 }
  let spec pop (s : many) : many = if s.n > 0 then { n = s.n - 1 } else s
end

let stack = type { data : [u32; 64]; n : usize; items : Stack.items }
let spec ok (s : stack) : bool = s.n <= 64 && Stack.count s.items = s.n

let get (s : inout mutable stack) : u32
  requires ok s && Stack.count s.items > 0
  ensures ok s && s.items = Stack.pop (old s.items)
= let i = s.n - 1 in
  s.n <- i;
  s.items <- Stack.pop s.items;
  s.data.[i]

let forgets (s : inout mutable stack) : unit
  requires ok s
= s.items <- Stack.pop s.items
```

`get` proves. `forgets` takes the step where nothing says that there is a value to pop, and fails:

```
guard.pia:38:14: failed: the precondition of 'Stack.pop' holds [the solver gave up: smt tactic failed to show goal to be sat/unsat (incomplete quantifiers)]
...
24 proved, 1 failed, 0 skipped
```

- **In a contract**, a step stands only where the contract itself shows its guard: in the `requires`, in an `ensures` before it, or to the left of `&&` or `==>`. That the body checks first is not enough, since a caller reads only the contract. For a function that may find the stack empty, write `ensures result ==> Stack.count (old s.items) > 0` before `ensures result ==> s.items = Stack.pop (old s.items)`.
- **In an axiom**, the guard must follow from the axiom's own `requires`, as in `pop_count`.
- **The model** defines the step for every value. What it says where the guard fails is never used.
- **A step that is always allowed has no guard.** Emptying a stack works on an empty one too, so a `clear` takes no `requires`.

The guard works in a [theory over types](#theories-over-types) and across modules too, where the interface carries it ([step_guards.pia](../tests/verify/step_guards.pia), [step_guards_types.pia](../tests/verify/step_guards_types.pia), [tests/modules/step_guards.pia](../tests/modules/step_guards.pia)). How piac checks it is in [theories in the verifier](verifier.md#theories).

## A state that is a theory's value

A theory's value can stand in a module's state, and then contracts speak of the whole module as they speak of a record. `used` and `data` below are what the code keeps, `steps` is what they mean, and the invariant on `steps` says how the two agree ([ADR 0144](adr/0144-shared-state-contracts.md), section 2):

<!-- example: undo.pia -->
<!-- expect: fail -->
```ocaml
let theory Stack = sig
  let sort items
  let spec none : items
  let spec count : (s : items) -> int
  let spec push : (s : items) -> items
  let spec pop : (s : items) -> items
    requires count s > 0
  let axiom none_count ensures count none = 0
  let axiom count_low (s : items) ensures count s >= 0
  let axiom push_count (s : items) ensures count (push s) = count s + 1
  let axiom pop_count (s : items) requires count s > 0
    ensures count (pop s) = count s - 1
end
let many = type { n : int where n >= 0 }
let model counts : Stack = struct
  let sort items = many
  let spec none : many = { n = 0 }
  let spec count (s : many) : int = s.n
  let spec push (s : many) : many = { n = s.n + 1 }
  let spec pop (s : many) : many = if s.n > 0 then { n = s.n - 1 } else s
end

let data : mutable [u32; 64] = [0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0]
let used : mutable usize = 0
let steps : mutable Stack.items
  invariant used <= 64 && Stack.count steps = used
  = Stack.none

let put (x : u32) : unit
  requires Stack.count steps < 64
  ensures steps = Stack.push (old steps)
= data.[used] <- x;
  used <- used + 1;
  steps <- Stack.push steps

let get () : u32
  requires Stack.count steps > 0
  ensures steps = Stack.pop (old steps)
= used <- used - 1;
  steps <- Stack.pop steps;
  data.[used]

let forgets () : u32
  requires Stack.count steps > 0
= used <- used - 1;
  data.[used]

let echo (x : u32) : u32
  requires Stack.count steps < 64
= put x; get ()
```

`put` and `get` prove, and `echo` may call `get` because `put` left a value there. `forgets` takes a value out and leaves `steps` as it was, so the invariant fails:

```
undo.pia:26:24: failed: the postcondition holds [the solver gave up: smt tactic failed to show goal to be sat/unsat (incomplete quantifiers)]
...
57 proved, 1 failed, 0 skipped
```

- **It has no bytes.** A state of a theory's sort, or of another type that only contracts can use, such as `int`, is not in the compiled program, and neither are the assignments to it. Code that reads one to compute something is refused.
- **An invariant may name other states of its module.** A function that uses one of them takes all that the invariant speaks of. It may rely on the invariant, and leaves it true, also where it names only `used`. So does a function that reaches them through a call, a drop or an operator.
- **The first values** are proved to meet it together.
- **Code that comes back**, through a function reference or a box, finds the invariant true, and after it only the invariant is known.
- **Not yet:** a state that is `@locked` or `@per_thread`, and one that an earlier [REPL](repl.md#state) cell made, can stand only in an invariant of its own.

The examples in [states_together.pia](../tests/verify/states_together.pia), [states_together_errors.pia](../tests/verify/states_together_errors.pia) and [state_logical.pia](../tests/verify/state_logical.pia) show each rule.

## A state that an interface lists

Other modules can speak of a module's state when an interface lists it as `fixed`. They name it in their contracts and never write it ([ADR 0144](adr/0144-shared-state-contracts.md), section 2). Here is the interface of the module above, with eight slots:

<!-- untested: an interface alone; tests/modules/Inputs/undo_history.pia is the tested module -->
```ocaml
interface History = sig
  let theory Stack
  let steps : fixed Stack.items invariant Stack.count steps <= 8
  let used_now : () -> usize ensures Stack.count steps = result
  let put : (x : u32) -> unit @changes(steps)
    requires Stack.count steps < 8
    ensures steps = Stack.push (old steps)
  let get : () -> u32 @changes(steps)
    requires Stack.count steps > 0
    ensures steps = Stack.pop (old steps)
end
```

A module that imports it can then promise things about the stack, and piac proves that no `get` runs on an empty one:

<!-- untested: needs the interface; tests/modules/state_listed.pia is the tested copy -->
```ocaml
import Undo.History as U

let both (x : u32) : u32
  requires U.Stack.count U.steps < 8
= U.put x; let n = U.used_now () in U.get ()

let twice () : u32
  requires U.Stack.count U.steps = 1
= U.get (); U.get ()    \ failed: the precondition of 'Undo.get' holds
```

- **`@changes(steps)` is a promise.** You write it by hand for each listed state that a function may change. A function that may change one and does not name it is an error, at the assignment or the call that changes it. So `both` knows that `used_now` left `steps` as it was.
- **Only the module writes it.** An importer that assigns a listed state gets an error, and so does one whose code reads it: code calls a function, such as `used_now`, and its `ensures` says what the result has to do with the state. A state that has bytes, such as a counter, can be listed too, by the same rules.
- **The `invariant` in the interface** is what importers know when they know nothing else, such as when `main` starts or after a call that may change the state and does not say how. It must follow from the module's own invariants, which stay private.
- **The interface's contracts name listed states only**, since an importer could not read the others. The definition's own contract may name any.
- **A module in between** says nothing by hand. If its function calls `put`, piac records in its interface that it may change `Undo.steps`, and its contracts may name that state, as `marked` does in [listed_between.pia](../tests/modules/Inputs/listed_between.pia).
- **A call that changes nothing is a warning.** Where a postcondition says what a state is, as `ensures Stack.count steps = 0` of a `clear`, and piac proves that the state is that already, the lint `redundant_call` says to leave the call out ([idioms](idioms.md#the-lints)).
- **A concept's requirement** can carry `@changes(steps)` too, and its contract can name the state, so generic code knows what each call does to it ([concepts](tour.md#concepts)).
- **Not yet:** a listed state is one that a single task uses.

The examples are [state_listed.pia](../tests/modules/state_listed.pia), [state_listed_through.pia](../tests/modules/state_listed_through.pia), with a module in between and code that comes back, and the mistakes in [state_changes_errors.pia](../tests/irgen/state_changes_errors.pia) and [state_listed_unproved.pia](../tests/modules/state_listed_unproved.pia).

## A state with a name of its own

A module that hands out queues or files has a state for each one, and no value can hold it: a sender and a receiver would each have a copy. So the module declares one state for each name, and a handle carries the name ([ADR 0144](adr/0144-shared-state-contracts.md), section 3):

<!-- example: queues.pia -->
<!-- expect: fail -->
```ocaml
let theory Chan = sig
  let sort chan
  let spec empty : chan
  let spec waiting : (c : chan) -> int
  let spec send : (c : chan) -> chan
  let spec recv : (c : chan) -> chan
    requires waiting c > 0
  let axiom none () ensures waiting empty = 0
  let axiom sent (c : chan) ensures waiting (send c) = waiting c + 1
  let axiom got (c : chan) requires waiting c > 0
    ensures waiting (recv c) = waiting c - 1
end
let model counts : Chan = struct
  let sort chan = int
  let spec empty : chan = 0
  let spec waiting (c : chan) : int = c
  let spec send (c : chan) : chan = c + 1
  let spec recv (c : chan) : chan = c - 1
end

let sender = type { at : u64; spec id : int }
let receiver = type { at : u64; spec id : int }
let ends = type { tx : sender; rx : receiver }

let line (id : int) : mutable Chan.chan = Chan.empty
let next : mutable int
  invariant forall (k : int). k >= next ==> unused k
= 0

let make () : ends @changes(line result.tx.id, next)
  ensures result.tx.id = result.rx.id && old (unused result.tx.id)
  ensures unused result.tx.id = false
  ensures Chan.waiting (line result.rx.id) = 0
= line next <- Chan.empty;
  next <- next + 1;
  { tx = { at = 0; id = next - 1 }; rx = { at = 0; id = next - 1 } }

let push (t : borrowed sender) (x : u32) : unit @changes(line t.id)
  requires unused t.id = false
  ensures line t.id = Chan.send (old (line t.id))
= line t.id <- Chan.send (line t.id)

let pop (r : borrowed receiver) : u32 @changes(line r.id)
  requires unused r.id = false && Chan.waiting (line r.id) > 0
  ensures line r.id = Chan.recv (old (line r.id))
= line r.id <- Chan.recv (line r.id); 0

let relay () : u32
= let a = make () in
  let b = make () in
  push a.tx 1;
  push b.tx 2;
  pop a.rx

let crossed () : u32
= let a = make () in
  let b = make () in
  push a.tx 1;
  pop b.rx
```

`relay` proves: a send to `b` leaves `a` with what it had. `crossed` sends to one queue and takes from the other, which is empty, and fails:

```
queues.pia:59:3: failed: the precondition of 'pop' holds [the solver gave up: smt tactic failed to show goal to be sat/unsat (incomplete quantifiers)]
...
62 proved, 1 failed, 0 skipped
```

- **`line k` is the state of the name `k`**, in contracts, invariants and spec state, for any `int`. `line k <- v` changes it. The names never run out, as an `int` has no greatest value.
- **`@changes(line t.id)`** says that the state of every other name is as it was. The mark may name several, `@changes(line a, line b)`, and one that the call gives, `line result.id`.
- **`unused k`** holds until a state of the name `k` is assigned. No function makes a name unused again, which a function with a mark promises by itself. `make` keeps the least name that no queue has had in a state of its own, whose invariant says that all from there on are unused.
- **A function that takes a handle asks that its name is used**, `requires unused t.id = false`. Otherwise someone could write a handle down with a name that `make` has yet to give. `make` ensures it, and it stays so, so the callers have nothing to do.
- **It has no bytes**, so its type must have none either: a theory's sort or `int`. A table with bytes is a container.
- **An interface lists it** as `let line (id : int) : fixed Chan.chan`, and a [concept's requirement](tour.md#concepts) may change it, `@changes(line (name s))`.
- **Not yet:** a cell of the [REPL](repl.md#state) cannot declare one.

The examples are [state_named.pia](../tests/verify/state_named.pia), [state_named_concept.pia](../tests/verify/state_named_concept.pia) and [state_named_unproved.pia](../tests/verify/state_named_unproved.pia), and across modules [named_queue.pia](../tests/modules/Inputs/named_queue.pia), [state_named.pia](../tests/modules/state_named.pia) and [state_named_unproved.pia](../tests/modules/state_named_unproved.pia).

## A state that threads share

A queue's two ends are for two threads. Then what one of them knows can change while it looks away: a sender that has just sent cannot say that something is waiting, as the receiver may have taken it. So the theory says who may take each step, its **sides**, and piac asks of what each function promises that nobody else can make it untrue ([ADR 0144](adr/0144-shared-state-contracts.md), section 4):

<!-- example: shared.pia -->
<!-- expect: fail -->
```ocaml
let theory Chan = sig
  let sort chan
  let spec empty : chan
  let spec waiting : (c : chan) -> int
  let spec send : (c : chan) -> chan
  let spec recv : (c : chan) -> chan
    requires waiting c > 0
  let side sender @many = send
  let side receiver = recv
  let axiom none () ensures waiting empty = 0
  let axiom sent (c : chan) ensures waiting (send c) = waiting c + 1
  let axiom got (c : chan) requires waiting c > 0
    ensures waiting (recv c) = waiting c - 1
end
let model counts : Chan = struct
  let sort chan = int
  let spec empty : chan = 0
  let spec waiting (c : chan) : int = c
  let spec send (c : chan) : chan = c + 1
  let spec recv (c : chan) : chan = c - 1
end

let sender = type { at : u64; spec id : int }
  @linear @sealed @side(Chan.sender id)
let receiver = type { at : u64; spec id : int }
  @linear @sealed @side(Chan.receiver id)
let ends = type { tx : sender; rx : receiver }

let line (id : int) : mutable Chan.chan
  invariant Chan.waiting (line id) >= 0
= Chan.empty

let make () : ends @changes(line result.tx.id)
  ensures result.tx.id = result.rx.id
= let spec i : int = fresh line in
  line i <- Chan.empty;
  { tx = { at = 0; id = i }; rx = { at = 0; id = i } }

let push (t : borrowed sender) (x : u32) : unit @changes(line t.id)
= line t.id <- Chan.send (line t.id)

let ready (r : borrowed receiver) : bool
  ensures result ==> Chan.waiting (line r.id) > 0
= false

let pop (r : borrowed receiver) : u32 @changes(line r.id)
  requires Chan.waiting (line r.id) > 0
= line r.id <- Chan.recv (line r.id); 0

let drain (r : borrowed receiver) (n : usize) : unit @changes(line r.id)
= for i in 0 .. n do
    if ready r then (let _ = pop r in ()) else ()
  done

let fan (t : borrowed sender) (n : usize) : unit @changes(line t.id)
= spread i in 0 .. n do push t 1 done

let push_one (t : borrowed sender) : unit @changes(line t.id)
  ensures Chan.waiting (line t.id) > 0
= line t.id <- Chan.send (line t.id)
```

`pop` may rely on what `ready` said, however long ago that was: others can only send, which leaves more waiting. `push_one` promises what the receiver can undo, and fails:

```console
$ piac --verify shared.pia
...
shared.pia:59:3: failed: this still holds after the step 'recv', which another thread may take
  counterexample in the model 'counts': t.at = 0, t.id = 2, the name that changes = 2, its state before that step = 1
...
203 proved, 1 failed, 0 skipped
```

- **First ask whether a state is needed.** A fact that only the holder of one handle can change is simpler as a spec field of the handle, which needs no mark and which no loop or call forgets. `up` of a `number` in [`Pia.Sync.Handover`](library.md#writing-a-lock) says that its turn has come. Use a state for what two handles say of one thing.
- **`let side receiver = recv`** in the theory lists the steps that one holder may take, several with commas. `let side sender @many = send` may have any number of holders. A theory with sides is one whose states threads share, and a module has one state of it, [with names](#a-state-with-a-name-of-its-own).
- **`@side(Chan.receiver id)`** marks the type of a value that holds the side, of the state that its field `id` names. The type is `@linear` and `@sealed`, so nobody copies one or makes one up. A side for one holder is made once for each name, by the function that is the first to use the name, and only one task at a time can use it. One that is `@many` can be made again from another, and a `spread` can share it.
- **`fresh line`** is a name that no state has had, for the function that makes the handles: `let spec i : int = fresh line in ...`. There always is one. That the names of handles were given is asked for and promised without being written, in loops too.
- **What stands.** Each clause of a function that takes a step has a goal for every step that somebody else may take, with that step's guard assumed, and one for a new name. Somebody else is every other side, and the function's own unless it holds the only one. A clause that does not stand is an error that names the step.
- **`old (line r.id)`** is the state just before the function's own step, not at the call. `ensures line r.id = Chan.recv (old (line r.id))` does not stand, since senders go on.
- **One step for each call.** A function takes one step of a shared state on any path, and calls nothing else that uses it: between two steps others may take theirs. A loop or a `spread` calls a function that takes the step.
- **Handing a side over.** After a function took a handle for good, `(r : moved receiver)`, nobody can say what its new holder does, so the state of that name may change. In a module that has the state, an exported function says so, `@changes(line r.id)`, in its interface or its definition. piac works it out for a private one, and for an importer's functions.
- **A lambda may hold a side** that it borrows or takes over, and steps through it when it runs. What its caller knows of the state is forgotten where a call may run it, as after any call that may run other tasks. That the names of handles were given is never forgotten.
- **An assumption** of a trusted function about a shared state is held to the same: what the function promises from it has to stand after the steps of others.
- **An invariant** of a shared state is about one name, `invariant Chan.waiting (line id) >= 0`, and no other state's invariant speaks of it.
- **What it does not show** is that the bytes do what the state says. In a real queue `ready` reads an atomic, and that what it reads has to do with `line r.id` is still an [`assume`](tour.md) with a reason, as in `Pia.Sync`.
- **Not yet:** a concept's requirement cannot name a shared state, and a module state cannot keep a handle.

That a thread which is proved as if it were alone breaks no guard among others, in any order of all their steps, is proved in Lean (`threads_sound` in [Contract.lean](https://github.com/pia-language/pia-lang/blob/main/tests/lean/Contract.lean)). The examples are [state_sides.pia](../tests/verify/state_sides.pia) and [state_sides_unproved.pia](../tests/verify/state_sides_unproved.pia), and across modules [sided_queue.pia](../tests/modules/Inputs/sided_queue.pia) and [state_sides.pia](../tests/modules/state_sides.pia), and for a generic module [sided_pipe.pia](../tests/modules/Inputs/sided_pipe.pia) and [its importer](../tests/modules/sided_pipe.pia). The library's channel between tasks, [`Pia.Task.Crew.Chan`](library.md), is stated this way.

## Theories over types

A theory can take types, `let theory S = let (t : type) => sig ... end`, the way a generic type does (#1404). Every sort of `S` is then a generic type, `S.set t`, and every spec function, axiom and lemma takes `t` first. Inside the theory its members are written plainly, `set` and `mem s x`, and mean `S.set t` and `S.mem<t> s x`. A client generic in `t` is proved once, over a stand-in for `t`, from the axioms at that stand-in, and its instances are discharged by that proof; a client at `u16` proves from the axioms at `u16`. A constant names its instance, `S.empty<u16>`.

```ocaml
let theory S = let (t : type) => sig
  let sort set
  let spec empty : set
  let spec mem : (s : set) -> (x : t) -> bool
  let spec ins : (s : set) -> (x : t) -> set
  let axiom empty_mem (x : t) ensures mem empty x = false
  let axiom ins_mem (s : set) (x : t) ensures mem (ins s x) x
  let axiom ins_keeps (s : set) (x : t) (y : t)
    requires mem s y
    ensures mem (ins s x) y
end

let model flag : S = struct
  let sort set = bool
  let spec empty : set = false
  let spec mem (s : set) (x : t) : bool = s
  let spec ins (s : set) (x : t) : set = true
end

let lemma keeps_both (t : type) (s : S.set t) (x : t) (y : t) : unit
  ensures S.mem (S.ins (S.ins s x) y) x && S.mem (S.ins (S.ins s x) y) y
= ()

let bag = let (t : type) => type { spec abs : S.set t; n : u32 }

let put (t : type) (b : bag t) (x : t) : bag t
  ensures S.mem result.abs x
= { abs = S.ins b.abs x; n = b.n }
```

The model is generic in the same parameters, so the model check is proved once for every `t`. A parameter may carry a concept, `(k : type where Eq k)`, which every member then requires. A record can hold a sort of its own type parameter as a spec-only field, as `bag` does, which is how a container states its contents through a theory. An interface exports a theory over types like any other, `let theory S`, and its artifact keeps the parameters ([tests/modules/theory_over_types.pia](../tests/modules/theory_over_types.pia)). A Lean model, `let model m : S = by lean N`, is a structure over the parameters, and over `same` for a `Pia.Core.Order.Eq` parameter (and `less` too for `Pia.Core.Order.Ord`, with its strict weak order laws), and states that it has a value for every inhabited type (as every SMT sort is) and every equivalence on it ([tests/lean/maps.pia](../tests/lean/maps.pia), proved by an association list in `Maps.lean`). The library's [`Pia.Theory.Assoc`](../lib/Pia/Theory/Assoc.pia), the theory of what an associative container holds, is one, modelled in `AssocProofs.lean`, and [tests/std/theory_assoc_use.pia](../tests/std/theory_assoc_use.pia) proves from it over any key type and at `u32`. [`Pia.Theory.Sorted`](../lib/Pia/Theory/Sorted.pia) adds ranks for ordered maps under `Ord`, modelled by sorted lists in `SortedProofs.lean` ([tests/std/theory_sorted_use.pia](../tests/std/theory_sorted_use.pia)). A container refines one by holding a theory map as a spec field, its view, that every writer updates, and an opaque invariant, `agree`, that ties the view to the container's storage: `Pia.Mem.Map`'s concepts `OrderedAssociative` and `HashedAssociative` are stated this way, as are `OrderedSet` and `HashedSet`, and `flat_map` and `flat_set` meet the ordered ones and `flat_hash_map`, `flat_hash_set`, the sparse tables and the node tables the hashed ones ([tests/std/map_theory.pia](../tests/std/map_theory.pia)). Only the library's `Eq` and `Ord` are taken, because the model assumes their laws, and a local concept of the same name may state fewer. An axiom of a theory over types may carry `@trigger(...)`. Not yet: the model copies that find a counterexample to a false goal, so a false goal that needs one runs to the solver's timeout rather than failing at once ([theory_over_types.pia](../tests/verify/theory_over_types.pia), [theory_over_types_errors.pia](../tests/irgen/theory_over_types_errors.pia)).

## Theories across modules

A library exports a theory by listing it in an interface, `let theory T` ([ADR 0088](adr/0088-theories-cross-module-boundaries.md)). The interface artifact carries the theory's declaration, its sorts, abstract functions and axioms, but not its model, which stays sealed in the library. The declaration is part of the interface's hash, so a changed axiom makes importers prove again. `piac --emit=interface` records the theory's status beside it: `@modelled` when the module has a model that proves every axiom, or `@trusted` when it has none.

<!-- untested: needs the interface artifact of Lib.Gauge, built with --emit=interface; tests/modules/theories.pia proves it -->
```ocaml
module Lib.Gauge : Gauges

interface Gauges = sig
  let theory Gauge
end

let theory Gauge = sig
  let sort reading
  let spec value : (r : reading) -> u8
  let axiom value_small (r : reading) ensures value r <= 100
end

let level = type { v : u8 where v <= 100 }

let model levels : Gauge = struct
  let sort reading = level
  let spec value (r : level) : u8 = r.v
end
```

An importer names the theory's items through the module, `Lib.Gauge.Gauge.value`, or through an alias, `G.Gauge.value` after `import Lib.Gauge.Gauges as G`, and proves against its axioms as the library does:

<!-- untested: needs the interface artifact of Lib.Gauge -->
```ocaml
import Lib.Gauge.Gauges as G

let lemma small (r : G.Gauge.reading) : unit
  ensures G.Gauge.value r <= 100
= ()
```

A modelled theory needs nothing more: its axioms are facts a model proved, and the importer's `--trust-report` lists none of them. A trusted theory needs `import M.I trusting`. Without it the import is an error that names the axioms, and with it they are trusted items in the importer's report. A theory that names a type of its module must have that type listed by the interface too, as an exported generic must. An interface's contracts, and the bodies of the spec functions it exports, can name the theory's items, `T.f x`, which importers see as `M.T.f x` ([theory_in_spec.pia](../tests/modules/theory_in_spec.pia)): `Pia.Float.Exp`'s `exp` states its error against `RealExp.rexp`, and a caller proves from that and `RealExp`'s axioms ([float_exp_use.pia](../tests/std/float_exp_use.pia)). [tests/modules/theories.pia](../tests/modules/theories.pia) has both kinds, and [theory_trust_errors.pia](../tests/modules/theory_trust_errors.pia) and [theory_export_errors.pia](../tests/modules/theory_export_errors.pia) the mistakes.

A theory built by a metaprogram crosses modules as the exported metaprogram (`let meta gen : list`), which each importer applies with `let theory T = M.gen args` (ADR 0088, section 3). The importer gets both the theory and its model and proves the model's obligations itself, so nothing is trusted. The generated instance is named canonically after the metaprogram and its arguments, `M.gen<args>`, wherever it is built, so two modules that build the same instance share its sorts, abstract functions and SMT symbols and their proofs combine. A generic type can attach a theory-building metaprogram with `with`, as in `let pack = let (t : type) (k : usize) => type { lanes : [t; k] } with lane_theory t k`: each concrete instance of the type builds the corresponding `M.lane_theory<t, k>` instance once per module, and functions generic over the type can refer to `M.lane_theory<t, k>.vec` and `M.lane_theory<t, k>.at` for their instance's `t` and `k` ([tests/modules/theory_instances.pia](../tests/modules/theory_instances.pia)).

A generated model whose sort is a fixed array, `let sort vec = [$t; $k]`, builds its operations' results with a spec comprehension, `let spec plus ($a : [$t; $k]) ($b : [$t; $k]) : [$t; $k] = [$a.[j] +| $b.[j] for j < $k]` (ADR 0088, section 5), and each instance's model is proved to meet the axioms at its own `k` ([tests/verify/array_for.pia](../tests/verify/array_for.pia)).

## Testing a theory

A theory's sorts give a case space ([ADR 0093](adr/0093-theory-case-spaces-covering-arrays-and-sampling.md)). `G.laws T`, from `Pia.Test.Gen`, builds the terms of each sort of `T` from its constructors, which are its spec functions that return the sort. It instantiates each axiom at every combination of those terms and its other parameters' boundary values, and writes one lemma per combination:

<!-- untested: needs Pia.Test.Gen's interface artifact; tests/std/test_gen_laws.pia proves it -->
```ocaml
import Pia.Test.Gen.Gen as G

let theory Stack = sig
  let sort stack
  let spec empty : stack
  let spec push : (s : stack) -> (x : u8) -> stack
  let spec depth : (s : stack) -> u8
  let axiom empty_depth ensures depth empty = 0
  let axiom push_depth (s : stack) (x : u8)
    requires depth s < 255
    ensures depth (push s x) = depth s + 1
end

let small = type { n : u8 }

let model counts : Stack = struct
  let sort stack = small
  let spec empty : small = { n = 0 }
  let spec push (s : small) (x : u8) : small = { n = if s.n < 255 then s.n + 1 else 255 }
  let spec depth (s : small) : u8 = s.n
end

G.laws Stack
```

- **Terms.** `G.terms T depth doms` gives the terms of each sort. Depth 1 is the sort's variable, which stands for any value of the sort, and the constructors that take no sort, such as `Stack.empty`. Each further depth applies every constructor to the terms so far, such as `Stack.push Stack.empty 255`. A constructor's other parameters take the values that `doms` gives their type, as `[["u8"; [0; 7]]]`, or else their edges. Terms that are the same code are kept once. Each constructor makes at most 16 terms per depth.
- **Rows.** `G.laws` uses depth 2 and gives each axiom's other parameters their edges. It combines the parameters as `G.cases` combines a function's, within 256 rows. `G.laws_with T depth doms budget` sets each of these.
- **Lemmas.** Row `k` of the axiom `push_depth` is the lemma `Stack_push_depth_law_k`, tagged `@case(law, Stack.push_depth, k)`. In the lemma, each sort parameter is replaced by its term, and each other parameter is pinned to its value. When a term is the sort's variable, that variable becomes the lemma's parameter. `Stack.push_depth`'s rows above give 40 lemmas, and each one reports as `case 7: 'Stack.push_depth' holds of these values`.

With a proved model, every instance is proved. A theory with no model has nothing to test its axioms against, so `G.laws` refuses it, and so it does an imported theory, whose model is sealed in its module: call `G.laws` there, behind `@test`.

### Laws against a foreign model

A model whose spec functions are `extern` is **foreign**: it says that C code implements the theory, and piac cannot prove that C code meets the axioms. The file needs no `@trusted`. The axioms stay trusted: `--trust-report` lists each one, as the contract of a foreign function is listed, and an interface records the theory `@trusted`, so an importer writes `trusting` ([ADR 0102](adr/0102-theories-and-models-are-checked-not-trusted.md), section 6). An extern takes and returns integers, so a foreign model carries each sort by an integer, such as a C handle.

`G.laws` then tests the C against the axioms. Each instance becomes a run case, `@case(law_run, T.axiom, k)`, over the sorts' closed terms, since a run needs values, and the edges of the other parameters. `piac --test` compiles a caller for each call of the theory's spec functions in the instance, which calls the model's extern, and a check of the whole instance, the axiom's hypotheses implying its conclusion, on what the calls returned ([contracts as code](meta.md#contracts-as-code)). A passing run is evidence, never a proof, so the axioms stay trusted whatever the runs say ([meta](meta.md#run-cases)).

<!-- untested: needs Pia.Test.Gen's interface artifact and the C below; tests/std/test_gen_laws_foreign.pia runs it -->
```ocaml
import Pia.Test.Gen.Gen as G

let theory Stack = sig
  let sort stack
  let spec empty : stack
  let spec push : (s : stack) -> (x : u8) -> stack
  let spec depth : (s : stack) -> u8
  let axiom empty_depth ensures depth empty = 0
  let axiom push_depth (s : stack) (x : u8)
    requires depth s < 255
    ensures depth (push s x) = depth s + 1
end

let model c_stack : Stack = struct
  let sort stack = u64
  let spec empty : u64 = extern "stack_empty"
  let spec push (s : u64) (x : u8) : u64 = extern "stack_push"
  let spec depth (s : u64) : u8 = extern "stack_depth"
end

@test G.laws Stack
```

Against a C `stack_push` that forgets to count a push of 255 ([tests/std/Inputs/test_gen_laws_foreign.c](../tests/std/Inputs/test_gen_laws_foreign.c)), `piac --test --test-link=stack.c --test-link=gen.o --iface-path=. stack.pia` names each instance the C breaks, and what each call returned:

```text
0 proved, 0 failed, 0 skipped
stack.pia:21:7: passed: case 1: 'Stack.empty_depth' holds of the foreign model 'c_stack' at run time [Stack.depth Stack.empty returned 0]
stack.pia:21:7: passed: case 1: 'Stack.push_depth' holds of the foreign model 'c_stack' at run time [x = 0: Stack.depth Stack.empty returned 0, Stack.depth (Stack.push Stack.empty x) returned 1]
...
stack.pia:21:7: failed: case 4: 'Stack.push_depth' does not hold of the foreign model 'c_stack' at x = 255: Stack.depth Stack.empty returned 0, Stack.depth (Stack.push Stack.empty x) returned 0
...
21 run cases: 16 passed, 5 failed, 0 not decided
```

## Writing a theory

- **Write the model first.** If no model is easy to write, the axioms may say more than you mean. A theory without a model needs `@trusted`, and every user must import it with `trusting`. Keep trusted axioms in a theory of their own, as `Pia.Rand.Ideal` does, since trust covers a whole theory. A model can also live in another module, found by the ADL rule, which suits a theory with several implementations.
- **Say how values differ.** Give the theory a value to start from and axioms that move away from it, such as `size empty = 0` and `size (push s v) = size s + 1`. If the axioms hold when each sort has one value, piac reports `trivial_model`.
- **State what must not follow.** A `@refutable` lemma fails when its claim follows from the axioms, so a theory that is meant to leave something open, as `Target` leaves the page size, stays that way when an axiom is added.
- **Prefer functions into decided theories.** The units theory maps dimensions to integers instead of stating group laws. Axioms that only relate a function's value to its arguments' values give Z3 nothing to loop on.
- **Check the triggers.** `piac --verify-stats` shows the trigger chosen for every axiom. An axiom should fire only on the terms it is about.
- **Seal on purpose.** Clients prove from the axioms only. A fact that is true in the model but not stated as an axiom is a fact clients cannot use, as the happens-before entry shows, and that is usually what you want.
- **Measure.** A theory in the standard library joins the proof benchmark (`tools/bench/corpus.txt`), so a slow axiom shows up as a resource-count regression.
