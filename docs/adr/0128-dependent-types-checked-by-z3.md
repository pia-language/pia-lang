# 128. Types may depend on values: costs ride on arrows, indices may be run-time values, two types are equal when Z3 proves their indices equal, and proofs stay out of `type`

Date: 2026-12-11

Status: Accepted (2026-12-11, Dean), with his answers to its four questions on decision cards on 2026-12-10 (below). Scheduled for a later release, in the [Pia in Pia](../roadmap.md#pia-in-pia) milestone (Dean, 2026-12-11), except rung A, which Dean moved into 0.2.0 on 2026-12-16 as the fix for the proof cost of the hash tables' bounds (#1441); rung A is tracked by #1251, rungs B to D by #1596 (Dean, 2026-12-20). The design was reviewed as a visual document first: [Pia dependent types](https://claude.ai/artifact/Xdivq1ChSqLyqvj9M9hsFU).

## Context

Dean asked (2026-12-10), while hash map cost bounds were being built (#711, PR #1203), whether dependent types would let a key's cost be taken out of the concepts. #1203 adds a requirement `weight` to `Eq`, `Hash` and `Release`, because a generic map must bound what `same`, `hash` and `release` cost without knowing the key type, and today a concept can bound one requirement only by another ([ADR 0062](0062-cost-bounds-in-contracts.md) step 3). He then asked what full dependent types would buy Pia beyond that.

Pia is already part of the way there. Types are values ([ADR 0002](0002-single-let-binding-form.md)), a generic type is a function that returns a type, and its parameters may be values (`block t 4`, `grid [4; 4] r`, [ADR 0074](0074-library-types-tensors.md), [ADR 0090](0090-shape-generic-linalg-through-theories-and-metaprograms.md)). Refinements (`int{0..9}`, record `where` invariants) and contracts on arrows (`type of f`, [ADR 0124](0124-type-of-and-modes-of.md)) are dependent in spirit. Two rules stop the rest, as piac on main (5af5433) shows:

```text
let first (r : region) (k : usize) (v : row k r) : u8 ...
error: a value argument must be an integer literal, or a value parameter of the type being defined, for now

let pick (b : bool) : type = if b then u8 else u16
error: the type form 'TypeKind' is not supported yet
```

A function may be generic over a value index that is deduced from its argument's type (`(b : block t n)`), and each `n` is then its own instance, proved and compiled once per value.

## Decision

Four rungs are added, in this order, each its own steps. None needs a new reserved word.

### 1. Rung A: costs ride on arrows, and `cost of f` reads them (Dean, 2026-12-10: later, with `weight` kept until then; 2026-12-16: now, in 0.2.0)

A function's `costs c <= e` clause becomes part of its arrow type, as its `requires` and `ensures` already are in `type of f` (ADR 0124). For each counter, `cost of f` is a spec function over `f`'s parameters, the bound `e`. In a generic proof ([ADR 0043](0043-generic-definitions-proved-once.md)), a requirement's `cost of` is an uninterpreted spec function, as a requirement's result is today. At an instance it is the instance's own bound, substituted. A loop-free instance writes no clause, and piac infers its constant, as now.

```ocaml
let meta Eq (t : type) : concept = sig
  let same : (a : t) -> (b : t) -> bool
  ...
end

let same (a : [u8]) (b : [u8]) : bool
  costs calls <= len b
= ...

let find (t : type where Eq t) (xs : [t]) (x : t) : usize
  costs calls <= total (len xs) (let (j) => 1 + cost of same xs.[j] x)
= ...
```

`total n f` is an opaque saturating sum in `Pia.Math.Cost`, with step lemmas, as `scan` is in #711. Where a cost depends only on its second argument, a lemma turns `total` back into `scan n w`, so goals stay linear. Each requirement has its own cost, so compare, hash and release are bounded separately. Nothing new crosses a module boundary, since an instance's `costs` clause is already in its interface and its hash.

`weight` stays in `Eq`, `Hash` and `Release` until this rung lands (Dean, decision card, 2026-12-10). Dean then moved the whole rung, `weight`'s removal included, into 0.2.0 (decision card, 2026-12-16): the hash tables' bounds restate every callee's bound in full, 45 to 55 saturating terms, and proving them cost NodeHash 15 times and NodeSparse 16 times what it did before the bounds (#1441). A name per cost lets each goal compare names instead. The step that builds the rung removes it from the concepts, with a migration rule that deletes `weight` definitions. `cost of` is a contextual word before `of`, like `modes`, `contract` and `shape`.

### 2. Rung B: indices may be run-time values; an index that decides layout is static (Dean, 2026-12-10)

A parameter's or result's type may name an earlier parameter's run-time value, and the literal-only rule goes:

```ocaml
let split (r : region) (xs : borrowed(r) [u8; n]) (k : usize)
  : (borrowed(r) [u8; k], borrowed(r) [u8; n - k])
  requires k <= n
= ...

let load (r : region) (h : header) (w : borrowed(r) [f32])
  : result (model h.dim h.hidden h.layers r) bad_file
= ...
```

Every index is one of two kinds:

- **Static**, when it decides layout: a by-value `[t; n]`, a record's size. It must be known at compile time, and the function is instantiated per value, as today.
- **Erased**, otherwise. Its value is not stored, or is stored once where the value already keeps it: a slice's length (two words, [ADR 0126](0126-slices-cross-pia-calls-as-two-words.md)) or a tag field (rung C). `[u8; n]` behind a borrow or a pointer is a slice whose length is proved to be `n`. The function is compiled and proved once for every `n`.

`spec` marks an erased index where piac cannot infer it, `(spec n : usize)`. No type is kept at run time, as ADR 0124 already promises, and run-time layout, which would need hidden boxing, is not allowed. An index is a `usize`, so `[u8; n + 1]` raises the same overflow goal as `n + 1` in code.

### 3. Two types are equal when Z3 proves their indices equal (Dean, 2026-12-10)

Sema unifies two types' shapes and collects an equation for each pair of indices. An equation that holds by syntax, after constants are folded, needs nothing more. Each of the rest is a goal, with the hypotheses in scope where the types meet, proved like any other goal: intervals, the Presburger stage ([ADR 0020](0020-presburger-for-affine-goals.md)), then Z3 with int-blasting ([ADR 0066](0066-int-blasting-for-nonlinear-goals.md)). It is in the goal report and the proof cache ([ADR 0115](0115-proofs-keyed-by-their-queries.md)). An equation that fails is a failed goal with a counterexample, not a type error with no explanation. Lean can prove one Z3 cannot, through `by lean` ([ADR 0061](0061-lean-proved-facts.md)).

This is how Dependent ML, ATS and F* decide equality, and not by normalisation as Agda and Lean do, which would need every index function to be total and evaluable, and could not decide arithmetic it cannot compute. Index terms are Pia's spec language. Linear arithmetic over lengths, offsets and shapes is decided, and anything else is a goal that can time out, as a contract can. Type-level metaprograms keep their proved termination ([ADR 0035](0035-substitution-failure-and-total-constraints.md)), and a run-time index cannot be passed to one.

### 4. Rung C: a field's type may name earlier fields

```ocaml
let payload = let (k : frame_kind) (r : region) => match k with
  | Data -> data_frame r
  | Headers -> headers_frame r
  | Settings -> [setting]

let frame = let (r : region) => type {
  length : u24;
  kind : frame_kind;
  body : payload kind r
} where len (bytes body) = length
```

A field whose type is chosen by a match on an earlier field is laid out as a variant whose tag is that field, stored once. A `match` on the field refines the dependent field's type in each arm. A length field may give a slice field's length, replacing a `where len data = n` invariant.

### 5. Rung D: indexed variants

Each constructor may say which index it builds, reusing `:`:

```ocaml
let term = let (s : sort) => type
  | Lit of bool                         : term Bool
  | Const of (w : u16) (v : u64)        : term (Bv w)
  | Add of term (Bv w) * term (Bv w)    : term (Bv w)
  | Ult of term (Bv w) * term (Bv w)    : term Bool
  | Ite of term Bool * term s * term s  : term s
```

A `match` learns the index in each arm, so `eval (t : term s) : value s` has no arm for a wrong sort. With `@linear`, an index is a typestate: `connect (s : moved socket Closed) : result (socket Open) io_error`.

### 6. Proofs stay in contracts, and `type : type` stays (Dean, 2026-12-10)

Propositions are never types, and proofs are never values of types. They stay in `requires`, `ensures`, `where`, spec functions, lemmas and Lean. So Pia keeps `type : type`, with no universe levels: Girard's paradox makes `type : type` inconsistent only as a logic, and Pia's types are not its logic. Proof by reflection still works the way [ADR 0122](0122-a-prover-in-pia-is-a-ladder-of-engines-behind-one-proved-checker.md) plans it, through a checker proved against an ordinary contract, so the prover written in Pia loses nothing (Dean asked, 2026-12-11).

### 7. What goes in a type and what stays a contract

A type index carries a fact every holder of a value must keep: a length, a shape, a resource's state, which variant a tag selects. A contract carries a fact about one call: a relation between inputs and result, a cost or frame clause, anything with a quantifier. A dependent type `[u8; n]` reaches Z3 as the same fact `len s = n` a contract states, so moving a fact into a type moves its goal and does not add one.

## Consequences

- Key types state their cost once, on the function that spends it, and `weight` retires.
- Shapes read at run time (a model's header) are checked once at load, and every operation after it is proved to fit. Shape-generic code is proved and compiled once rather than once per shape.
- Wire formats (HTTP/2 and gRPC frames, the codecs of [ADR 0054](0054-proved-gif-and-inflate-codecs.md)) are declared with their length and tag fields, with no tag stored twice and no cast.
- The prover written in Pia gets well-sorted terms from their types.
- Type checking raises goals. Most index equations are syntactic and cost nothing, and the rest are small and linear. Deeply nested dependent types could multiply them, and the proof benchmark gates that as it gates any goal ([ADR 0099](0099-continuous-performance-and-quality-gates.md)).
- Rungs B to D accept only programs that are rejected today, so they need no migration rule. Rung A's step removes `weight` with one.

### Implementation order

Each step is its own PR, with its tests in `tests/verify`, the skills and the public docs (`tour.md`, `features.md`). Rung A is in 0.2.0 (Dean, 2026-12-16); the rest is for a later release, with the Pia in Pia milestone.

1. **Rung A:** `cost of f`; requirement costs as uninterpreted spec functions in generic proofs; `total` and its lemmas in `Pia.Math.Cost`; HashMap, SparseHash, NodeHash and NodeSparse bounds on it; `weight` removed from the concepts with migration rule `drop-weight`. It lands in three PRs: `cost of g x` for a named function, with each call of `g` added by that name where a bound names it (tests/verify/cost_named.pia); then requirement costs and `total`; then the tables' bounds and `weight`'s removal. In that last step a spec function that reads `cost of` itself, as `hc x = cost of hash x`, means the larger of its costs on calls and on iterations, as one whose lambdas read `cost of` already did, so a bound on either counter can name it and a caller can pass it where a callee's `requires` caps both, as the B+ tree's insert and erase pass `ceil m x`. Reading such a spec per counter was tried and dropped: a value passed into a callee's `spec` parameter has one meaning, so a caller's bound on calls could not match a callee's bound over that value.
2. **Rung B:** run-time indices behind a borrow or a pointer; index equations as goals; static and erased indices; `spec` indices; `split` in `Pia.Core`; `Pia.Linalg` and `Pia.Tensor` shapes from run-time values.
3. **Rung C:** dependent fields, tag-field layout, `match` refinement; `Pia.Codec` and the HTTP/2 framer as first users.
4. **Rung D:** indexed constructors, refinement in arms, typestate with `@linear`; the prover in Pia's terms as first user.

Not planned: propositions as types and universe levels (section 6).

## Checklist ([README](README.md))

- **Strongest guarantee by default.** Every index equation is proved, never assumed, and a type never promises a length the machine cannot hold. Nothing is relaxed.
- **No version numbers in plans.** Rung A is in the release being cut, 0.2.0; every other step is for a later release, in the Pia in Pia milestone.
- **Deferred steps.** Rung A was deferred on a card (2026-12-10) and brought into 0.2.0 on another (2026-12-16). Until it lands, `weight` bounds all three requirements with one number per type, which is looser than per-requirement costs but nothing weaker than its name: it is a proved bound. Rungs B to D add what does not exist, and nothing ships weaker without them.
- **No workarounds in public APIs.** Rung A removes one (`weight` stands in for a function's own cost); its removal is the first step.
- **Benchmarks.** None promised.
