# Migrations

Pia changes before 0.1.0, and sometimes after. Each change after which source that piac accepted is rejected, or means something else, ships a **migration rule** in the same pull request ([ADR 0073](adr/0073-prover-identity-abi-version-and-advisories.md#5-every-breaking-change-ships-a-migration)). A rule finds the old form in your source. If a mechanical rewrite is safe, it rewrites it. If not, it says what to write instead, for you or an agent to decide.

## Running it

`piac migrate <file>...` applies the rewrites of every rule, in the order the changes landed, in place, until none applies. It then proves each file it changed with `piac --verify`, because a rewrite is checked by proof, not trusted. Flags such as `--iface-path=<dir>` are passed on to that proof.

- `--from=<version>` runs only the rules introduced after that piac version. The version is `piac --version`'s first line, or the `prover` line of a certificate the old code was built with (`pia-cert dump`). Without it, every rule runs.
- `--check` writes nothing. It fails when a rewrite would apply, which keeps a repository migrated in CI.

A rule that needs a person prints a line in the shape of a lint, `file:line:col: [rule] what to do`, with the quick fix the language server offers for it. These lines never fail `--check`: only a person can tell whether the old meaning was meant.

## Deprecated forms

When an old form still parses for one release after its change, every build reports it as a `deprecated` warning that names its rule, and the language server offers the rewrite as a quick fix. After that release, the old form is an error. No flag turns the warning off, so old source is never accepted silently.

## The rules

| Rule | Since piac | What changed | What it does |
| --- | --- | --- | --- |
| `box-states` | `0.0.0+801` ([ADR 0046](adr/0046-box-over-a-type-or-a-concept.md#amendment-2026-11-28-a-theory-of-a-boxs-state)) | a box over a concept was full by its type, so a signature said nothing of its state; every contract now states the state of each box over a concept in its signature, and a call through a box requires it full | Adds `requires full b` for each box a function takes and `ensures full b` or `ensures full result` for each it hands back, and for a slice of boxes the same of each element under a `forall`, which keeps the old meaning, so `piac migrate` applies it. A definition that inherits its interface's contract is left alone and the interface's declaration is reported, to edit by hand. Only `piac migrate` runs it: a build reports the missing clause as an error. |
| `hash-map-takes-release` | `0.1.0+1012` ([ADR 0114](adr/0114-owned-strings-and-maps-that-give-back-what-they-hold.md#amendment-2026-12-06-release-t-r-hands-the-lease-back)) | `Pia.Mem.HashMap`'s keys and values meet `Pia.Mem.Release.Release`, so its maps can give back what they hold | Adds `import Pia.Mem.Release.Releases` before `import Pia.Mem.HashMap.HashMaps`, and reports a generic signature over a hash map or set whose key and value types lack `Release`, with what to add; `piac migrate` applies the import |
| `insert-gives-spot` | `0.0.0+940` ([ADR 0112](adr/0112-core-tuples-and-multiple-results.md#8-what-the-maps-return)) | a map's `insert m k v` gave `result bool oom`, true when it added `k`; it now gives `result (spot, bool) oom`, `k`'s spot and that bool, so `let e, inserted = insert m k v ? in e <- w` overwrites with no second search | Reads the old bool out of the tuple, which keeps its meaning, so `piac migrate` applies it: `let b = insert m k v ? in` becomes `let _, b = ...`, a `match` arm `Ok b` becomes `Ok (_, b)`, and a call read in place becomes `(insert m k v ?).1`. A dropped result, or one already read as a tuple, is left alone. A set's `insert s x` keeps its bool. Only `piac migrate` runs it: a build reports the old use as a type error. |
| `keeps-loans` | `0.0.0+883` ([ADR 0103](adr/0103-loans-end-at-writes-unless-kept.md)) | a lent value could be passed `inout`, and nothing checked that the callee kept its loans; now only a `@keeps` parameter may take it | Adds `@keeps` to each `inout` parameter that its function's result or another of its parameters borrows from, as in `take (p : inout mutable pool) : borrowed(p) ticket` or `push (v : borrowed(m) inout mutable vec) (m : inout mutable bump)`, since callers pass it while a loan from it is live; piac then checks that the body replaces no buffer the parameter holds, so `piac migrate` applies it. A call the rule does not cover is reported by piac with the parameter to mark. Only `piac migrate` runs it: a build reports the call as an error. |
| `record-pattern-rest` | `0.0.0+946` ([ADR 0112](adr/0112-core-tuples-and-multiple-results.md)) | a record pattern that named only some fields ignored the rest; now a record pattern names every field, or ends with `; _` to leave the rest | Adds `; _` to each record pattern that may leave fields, which keeps the old meaning, so `piac migrate` applies it. A pattern that names every field of a record declared in the same file is left alone. Only `piac migrate` runs it: a build reports the pattern as an error. |
| `slice-locals-mutable` | `0.1.0+1123` ([#1166](https://github.com/pia-language/pia-lang/issues/1166)) | a slice local bound to a writable buffer could be written, by index or by a call, without `mutable`; now it is declared `mutable`, as `let a : mutable = m` | Adds `mutable` to each local `let` whose body writes an element through its name, or passes it by name to an `inout` or `out` buffer parameter of a function in the same file, which keeps the meaning, so `piac migrate` applies it. A local passed only to an imported function's parameter is reported by piac, which says to declare it `mutable`. Only `piac migrate` runs it: a build reports the write as an error. |
| `heap-makes-owner` | `0.1.0+1135` ([ADR 0120](adr/0120-one-default-heap-per-type-in-module-state.md)) | `Pia.Mem.Heap.make` took the heap's owner id, so two heaps could share one; now `make` picks a fresh owner itself | Drops the id argument of each `make` called through `Pia.Mem.Heap` |
| `type-makes-distinct` | `0.0.0+634` ([ADR 0064](adr/0064-distinct-types.md)) | `let blk = type int{0..63}` used to be another name for `int{0..63}`; it is now a new type, and another name is `let blk = int{0..63}` | Suggests dropping `type` where you meant another name, as a quick fix. A record, a variant or a refinement after `type` was always a new type, so it is not flagged. Only `piac migrate` runs it, since in a build it would flag every distinct type. |
| `vec-takes-freeing` | `0.1.0+1035` ([ADR 0100](adr/0100-freeing-allocators.md)) | `Pia.Mem.Vec`'s vector takes a `Pia.Mem.Pool.Freeing` allocator by move, gives its old buffer back when it grows, reads its buffer as `v.buf.slot`, and is ended by `free` or `reclaim`; its elements meet `Pia.Mem.Release.Release` | Adds the imports Vec's interface names (`Pia.Core.Order.Ops`, `Pia.Core.Option.Optional`, `Pia.Mem.Blocks.Protocol`, `Pia.Mem.Pool.Pools`, `Pia.Mem.Release.Releases`) before `import Pia.Mem.Vec.Vectors`, and reports an item that makes a vector over a bump, which needs a heap and a `free`; `piac migrate` applies the imports |
| `map-takes-freeing` | `0.1.0+1040` ([ADR 0100](adr/0100-freeing-allocators.md)) | `Pia.Mem.Map`'s `flat_map` and `flat_set` take `Pia.Mem.Pool.Freeing` allocators by move, give their old buffers back when they grow, read their buffers as `m.keys.slot` and `m.vals.slot`, and are ended by `free` or `reclaim`; their keys and values meet `Pia.Mem.Release.Release` (#1076) | Adds the imports Map's interface now names (`Pia.Mem.Blocks.Protocol`, `Pia.Mem.Pool.Pools`, `Pia.Mem.Release.Releases`) before `import Pia.Mem.Map.Maps`, and reports an item that makes a flat map or set over a bump, which needs a heap and a `free` that a person or an agent writes. Only `piac migrate` runs it. |

Its test is [tests/migrate/type_makes_distinct.pia](https://github.com/pia-language/pia-lang/blob/main/tests/migrate/type_makes_distinct.pia).

## In CI

Two checks keep the rule from being forgotten:

- A pull request that changes the grammar, the keyword table or the prelude (`src/syntax/Lexer.cpp`, `Token.h`, `Parser.cpp`, `Parser.h`, `Syntax.h`, `Prelude.cpp`), or deletes an ABI baseline, must add or change a rule in `src/migrate/rules/`. If no old source breaks, for example when a change only accepts more programs, a line of its description says why: `no-migration: only accepts more programs`. `tools/migrate/check.py` enforces this, and runs again when the description is edited.
- The Linux CI job runs `piac migrate --check` over `lib/` and `examples/`, so a rule whose rewrite applies there fails until the rewrite is applied in the same pull request.

## Writing a rule

A rule lives in `src/migrate/rules/`, one file each, registered in `src/migrate/Migrate.cpp`. It has an id, the piac version that introduced the change, and a matcher over the parsed syntax tree, before metaprograms run. For each old form, it reports a lint named after the rule, with the rewrite as the lint's edits:

- A safe rewrite is marked preferred, and `piac migrate` applies it. It must be idempotent, and must leave everything outside its span as it was.
- A rewrite that depends on intent is marked not preferred. It is offered as a quick fix, never applied blindly.

A rule for a deprecated form sets `inBuilds`, so piac and the language server report it in every build. Each rule has a test in `tests/migrate`.
