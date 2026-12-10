# 123. Every function has a safety summary: the guarantees piac proves by default join its interface, facts derived from its body are shown and used inside its module, and become promises only when the author accepts them

Date: 2026-12-10

Status: Accepted (Dean, 2026-12-10), with questions 1 to 3 below answered on decision cards. Implementation is parked until after the release being cut now (0.2.0): every step goes to the next minor release or a later one. The design was reviewed as a visual document first: [Safety guarantees beyond contracts](https://claude.ai/artifact/4Zv8fPiPQgVYTW214LdvSQ).

## Context

Dean asked (2026-12-10) which safety guarantees are not recorded in contracts, and which could be derived from the code beside the contracts people write, so that human and LLM coding and review can refine specifications and implementations step by step, through the LSP, the REPL and an analysis tool.

A function's guarantees fall into three groups:

- **A. Proved by default, written nowhere.** Every index is in bounds, no arithmetic overflows (outside `@overflow(wrap)`), every loop and recursion terminates, leases are given back and loans end (ADRs 0100, 0103), what elements hold is given back (ADR 0114), and cost bounds hold where written (ADR 0062). piac proves each as a goal, and an importer, a reviewer or a model reading the interface learns none of it.
- **B. Not checked today.** Stack depth outside coroutines (ADR 0119), lock order and deadlock (ADR 0027 designed `@level` and `@acquires`; not built), progress of a loop that serves forever (ADR 0053), what a call leaves unchanged when no frame is written, secret flow outside `secret t` (ADR 0104), and what a function guarantees when an allocation fails.
- **C. Derivable from the body.** Result ranges, what is never modified, purity (ADR 0069 computes it), monotonic results, length relations, and the facts a loop exit leaves (`result < len xs ==> xs.[result] = 0`).

Run with piac `0.1.0+1107.58c0b972ec96`:

```ocaml
let first_zero (xs : [u8]) : usize
= let i : mutable usize = 0 in
  while i < len xs && xs.[i] <> 0
    invariant i <= len xs
    decreases len xs - i
  do i <- i + 1 done;
  i
```

All its goals prove, termination among them, and its interface is `let first_zero : (xs : [u8]) -> usize`. Three facts of its body, `result <= len xs`, `forall (j : usize). j < result ==> xs.[j] <> 0` and `result < len xs ==> xs.[result] = 0`, prove as `ensures` with one more invariant line; with those of two other small functions they make 18 goals that prove in 40 ms. A function that writes only `xs.[0]` of an `inout` buffer leaves its callers unable to prove `xs.[1]` unchanged until its author writes the frame by hand. And a loop with no measure, accepted with `--allow-unproved`, builds into an object whose interface, trust report and certificate are those of a proved one ([#1150](https://github.com/pia-language/pia-lang/issues/1150)).

## Decision

### 1. One safety summary per function

piac keeps one record per function, its **safety summary**: each guarantee with its kind, where it comes from, and its status:

| Status | Meaning |
| --- | --- |
| `proved` | a group A guarantee whose goals all proved |
| `derived` | a group C fact of the body, proved, not in the contract |
| `accepted` | a fact the author accepted into the contract: an `ensures` like any other |
| `trusted` | rests on a trusted item (an `assume`, an `extern` contract, a goal accepted with `--allow-unproved`) |
| `unchecked` | a group B guarantee piac does not check yet |

A guarantee that rests on a callee carries the callee's status: a function that calls `spin` above does not terminate as `proved`, whatever its own loops do.

### 2. Group A guarantees join the interface and its hash (Dean, card 1)

The group A guarantees of each exported function are written in its interface entry as a summary line and are part of the interface hash ([ADR 0024](0024-published-proof-certificates.md)), so a change that loses one (a goal accepted with `--allow-unproved`, an `@overflow(wrap)` added, a callee that became trusted) is a breaking change that every importer and `pia-cert check` sees. They are the language's defaults, so promising them costs nothing; recording them makes a skipped proof visible past its module.

### 3. A derived fact is used inside its module only, until accepted (Dean, card 2)

Group C facts are candidates found from the body: intervals and the Presburger stage first, the goal graph of [ADR 0122](0122-a-prover-in-pia-is-a-ladder-of-engines-behind-one-proved-checker.md) and the invariants of [ADR 0121](0121-operation-count-bounds.md) later. Each is proved before it is shown. Inside its module, where the body is visible anyway, a proved derived fact may be used by callers. An importer sees only the contract: a derived fact becomes a promise only when the author accepts it into the contract, as an `ensures`, after which it is in the interface and binds every later body. So a refactor that loses a derived fact breaks nothing outside the module, and every promise is one the author chose.

An author who means a fact to stay free marks it `@free`, and tools stop proposing it.

### 4. Surfaces

The summary is one record, and every surface renders the same record:

| Surface | What it shows |
| --- | --- |
| interface `.piai` | the contract and the group A summary line |
| trust report | a per-function table of proved, accepted, trusted and unchecked guarantees |
| certificate | the group A record of each export, as the interface hash already covers it |
| LSP | the summary on hover, derived facts as inlay hints, a code lens counting them, a quick fix that writes the `ensures` or `@free` |
| REPL and MCP | `:safety f` after a cell; a redefinition lists the guarantees it gained and lost |
| analysis tool | `piac --safety=json` for every function, and `--safety-diff=<base>` between two builds |

`--safety-diff` is the review surface: for each function, the guarantees a change gained and lost, and the derived facts that a new body no longer has. A person or a model reviewing a change reads that list instead of rereading the code.

### 5. Group B guarantees join one at a time, each by its own ADR

Each enters the summary as `unchecked` from the first step, so its absence is visible before it is built. The first is **lock order and deadlock** (Dean, card 3): an ADR building ADR 0027's `@level(n)` and `@acquires(n)`, so a summary can say a function cannot deadlock on lock order. Stack depth, behaviour on failed allocation, progress, frames and secret flow follow, each as its own ADR.

## Steps

| Step | What | Size |
| --- | --- | --- |
| 0 | [#1150](https://github.com/pia-language/pia-lang/issues/1150): goals accepted with `--allow-unproved` in the trust report and the certificate | S |
| 1 | The group A summary from the verifier's outcomes: trust report, `--safety=json`, LSP hover, REPL `:safety` | S |
| 2 | The group A summary line in the interface and its hash; a migration note, since every interface hash changes once | M |
| 3 | `--safety-diff`, and a CI report of it on every PR (a report, never a gate) | S |
| 4 | Derived ranges, purity and length relations from intervals and the Presburger stage, proved, shown and used inside the module | M |
| 5 | The accept quick fix and `@free`, in the LSP and the REPL | S |
| 6 | Derived frames from the body's writes | M |
| 7 | Richer candidates from ADR 0122's goal graph and ADR 0121's invariant extraction | M |
| 8 | Lock order and deadlock, by its own ADR; then the other group B guarantees, one ADR each | L each |

Sizes are relative work. Steps 0, 1 and 3 read what the verifier already decided and change no proof. All of it is parked until 0.2.0 has shipped (Dean, 2026-12-10): no step is in the release being cut now, and each goes to the next minor release or a later one.

## Before you propose an ADR

- **Strongest guarantee by default.** Group A guarantees are already the default; this records them where importers see them, and makes losing one a breaking change. Nothing here relaxes a guarantee: a derived fact adds facts inside a module and promises nothing until accepted.
- **No version numbers.** Steps go to the next minor release or later.
- **Deferred steps.** Group B checks are deferred to their own ADRs. What ships without them is a summary that says `unchecked` for each, which is weaker than nothing only in that it is honest about it; no abstraction claims more than it proves.
- **No workarounds in public APIs.** The interface gains a summary line, not a parameter or a stand-in type.
- **Benchmarks.** None promised.

## Consequences

- Every interface hash changes once, when step 2 adds the summary line. Importers rebuild; no source changes.
- A build that accepts an unproved goal in an exported function changes that function's interface. Libraries that rely on `--allow-unproved` today show it to every importer.
- Derived facts cost proof time inside their module. Candidates are proved in the same run as the module's goals and cached by their queries ([ADR 0115](0115-proofs-keyed-by-their-queries.md)); the cost is reported in the summary so that a costly candidate can be marked `@free`.
- Humans and models review by the same record: the JSON a model reads is the hover a person reads.
