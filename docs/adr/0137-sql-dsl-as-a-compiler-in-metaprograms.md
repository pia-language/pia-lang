# 137. The SQL DSL is a compiler written in metaprograms, each query's output is proved, and a query is a sender the engine schedules

Date: 2026-12-25

Status: Accepted (Dean, decision cards 2026-12-20 and the design doc's LGTM 2026-12-25)

Amends [ADR 0082](0082-release-0-3-0-gates.md) (library 1, the SQL DSL, and library 3, query sessions).

## Context

The data milestone's demo is a SQL server written in Pia ([ADR 0082](0082-release-0-3-0-gates.md)). Each query is compiled in its own embedded REPL session and exports a function reference, so the compiled query drives the engine instead of an engine interpreting a plan (Dean, 2026-11-27). [ADR 0134](0134-pregel-vertex-programs-over-semiring-kernels.md) adds SQL/PGQ graph queries to the milestone.

Dean (2026-12-20): the SQL DSL needs a metaprogram that looks like a compiler. Building it inverts the relationship between the query execution engine and the compiled queries. Later, runtime programs should be able to change definitions in a live environment and still have them proved. He asked whether the building blocks exist yet.

A gap analysis on main at `ec1dc17` ([design doc](https://claude.ai/artifact/PonUVwhM7UoFqFF2e2WoV6)) found these things:

- **Built.** Metaprograms over quoted syntax, expanded to a fixed point ([ADR 0007](0007-metaprogramming-fixed-point-expansion.md), [ADR 0022](0022-metaprogram-hygiene.md)). Schema reflection (`fields`, `field_types`, `type_kind`, `attrs`). Compile-time calls of proved code ([ADR 0097](0097-metaprograms-call-proved-library-code.md)): a proved lexer ran over a SQL string at compile time, and its 38 goals proved. `let rec` types in compiled code. Range pipelines, views and set operators over B+ trees and hash maps ([ADR 0105](0105-ranges-walks-and-set-operators.md)). Monoid folds and `Fork.reduce`, proved equal to the sequential fold. Theories with Lean models. Concept boxes with function references. `spread`, SIMD and GPU lowering. Live redefinition in the REPL ([ADR 0031](0031-verified-repl-and-live-environment.md)).
- **Missing.**
  - Meta values are only integers, bools, strings, syntax, lists and functions. Lists are the only collection, and an expansion has a million steps.
  - Variants do not cross between a metaprogram and compiled code (`variants do not cross between a metaprogram and compiled code yet`).
  - A metaprogram cannot be called where an expression goes (`'seven' is not a function`).
  - A metaprogram's errors point at the expansion site, not into its string argument.
  - There is no relational algebra theory.
  - There are no join, sort, group or window stages.
  - `Pia.Exec` has no task-pool scheduler.
  - There is no embeddable session library.
  - A type change cannot migrate live values.

## Decision

### 1. The compiler is metaprograms, over a grown interpreter

The SQL compiler is written as metaprograms: lexer, parser, binder, planner and code generator (Dean, card 2026-12-20). It is not a compiled library that a metaprogram calls through ADR 0097. The interpreter grows to carry it:

- **Records and variants as meta values**, including recursive (`let rec`) ones. They are built by literals and taken apart by `match`, as code already is. Their types are declared once and serve both metaprograms and compiled code ([#1598](https://github.com/pia-language/pia-lang/issues/1598)).
- **Maps and sets** keyed by strings, integers and syntax, and **string handling** beyond `bytes` and `concat` ([#1599](https://github.com/pia-language/pia-lang/issues/1599)).
- **A step budget sized for a compiler.** It is set per metaprogram or per module, stays deterministic, and `--meta-stats` reports it. The interpreter loop gets faster, so that the budget means seconds ([#1600](https://github.com/pia-language/pia-lang/issues/1600)).

Compile-time calls stay available for code that is already proved Pia, such as a hash or a cost model.

### 2. Variants and `let rec` values cross both ways

Variants (`option`, `result` and a program's own) and recursive values cross between metaprograms and compiled code in both directions: as arguments in the call's arena, and as results back into meta values. Slices may be results. A tree is never encoded as a flat integer node table: that would be a stand-in, and every later DSL would copy it (Dean, card 2026-12-20; [#1601](https://github.com/pia-language/pia-lang/issues/1601)).

### 3. Metaprograms expand where an expression goes, and report errors inside their arguments

A call of a metaprogram that returns `expr` expands in place, under ADR 0022's hygiene. It may also return items to add beside the enclosing definition, such as a query's row type and its meaning ([#1602](https://github.com/pia-language/pia-lang/issues/1602)). `fail` and `note` may name a byte range of a string-literal argument. piac, pia-lsp and the REPL then point inside the literal ([#1603](https://github.com/pia-language/pia-lang/issues/1603)).

### 4. Schemas are record types, and queries are checked against them

A table is a record type with `@derive(table "name" key k)`. The derive gives the table its storage type (a B+ tree map on its key by default) and an entry in the program's catalogue. Binding finds tables by their SQL names through the catalogue and types every expression against the records. A misspelt column or an ill-typed comparison is a compile error that points into the SQL text. A nullable column is an `option` field, and SQL's three-valued logic is the theory's (section 5).

### 5. Each query's output is proved against the meaning of its SQL

The compiler is trusted for nothing (Dean, card 2026-12-20). For each query it emits two things:

- the query's **meaning**, a spec term of the **relational algebra theory**. The theory covers bags with bag equality, three-valued `NULL` logic, select, project, the joins (inner, outer, semi, anti), group and aggregate, windows, recursive CTEs, and `GRAPH_TABLE`, whose meaning comes from `Pia.Theory.Graph`'s reach and path relations (ADR 0134). It has a Lean model ([ADR 0061](0061-lean-proved-facts.md)), and the planner's rewrite laws (predicate pushdown, join reordering, aggregate splitting) are lemmas, so proofs stay cheap ([#1604](https://github.com/pia-language/pia-lang/issues/1604));
- the **code**, whose contract is that what it produces is, as a bag, that meaning. The verifier proves it like any other code.

Queries reason through the theory's contracts and never its internals, following CLAUDE.md's rule for proofs that run out of memory. Because the meaning is a bag, row order is free, which is the room relaxation needs ([ADR 0107](0107-relaxing-a-callee-to-its-callers-contract.md), amended into the milestone by ADR 0082).

The meaning is computed from the parsed query, so the parser is the part whose correctness the proof does not reach. It is a metaprogram, tested by round-tripping through a printer and against the reference database of the demo's query set.

### 6. Plans compile to range pipelines

The code a query compiles to is range pipelines over its tables' containers: `|> filter`, `|> map`, key lookups and set operators, with folds over `Pia.Exec` monoids for aggregates. These are inlined into one loop, with each stage's facts known to the body. Hash join, merge join, sort, group-into-a-map and window frames are added as stages that meet the View laws. Each stage's proof is done once, not once per query ([#1606](https://github.com/pia-language/pia-lang/issues/1606)). Lowering to `spread`, SIMD and the GPU applies to these loops as it does to any kernel.

### 7. A query returns a `Pia.Exec` sender, and the engine schedules it

The query interface is a concept whose operation returns a sender (Dean, card 2026-12-20):

```text
let Query (row : type) (params : type) : concept = {
  plan : borrowed Db.tables -> params -> Exec.sender (Rel.bag row) Db.error
  spec meaning : Db.state -> params -> Rel.bag row
  law correct : plan's Value completion is Rel.same as meaning
}
```

(A sketch: the concept's surface follows the language as it is when this is built.)

The engine has no plan interpreter. Its work is:

1. take a task and its arena;
2. open a snapshot;
3. call `plan` for the query's sender;
4. connect the sender to a receiver;
5. start it on the task pool's scheduler;
6. free the arena when the sender completes.

The sender's own code is the fused loop, and it calls the engine's access paths through their concepts. A parallel plan is `bulk` and `join` over parts. `Value`, `Error` and `Stopped` carry results, failures and cancellation on one path. `Pia.Exec` gains a fixed task-pool scheduler with an arena per task, the adaptors `then`, `let_value` and `on`, and boxed senders. The engine holds a boxed sender for each prepared statement ([#1605](https://github.com/pia-language/pia-lang/issues/1605)). `GRAPH_TABLE` reaches the graph kernels through a sender in the same way (ADR 0134).

### 8. The same compiler runs in piac and in a query's session

- **A query written in a source file** compiles in piac, as `Sql.query "name" "..."` at top level or `Sql.select "..."` where an expression goes.
- **SQL that arrives at run time** compiles in its own session of the embeddable REPL core ([ADR 0081](0081-release-0-2-0-gates.md) library 1, [#1607](https://github.com/pia-language/pia-lang/issues/1607)). The cell is the same metaprogram call, proved and compiled by the session, and the session exports the query's function. A query that fails to prove is refused with its failed goal. For a well-typed query, that failure is a compiler bug.
- **Schema changes are redefinitions.** A replaced view or function that refines its old contract swaps into running queries at once (ADR 0031). A new index changes only which access path the planner picks. `ALTER TABLE` changes a record type, so it needs live values migrated by a proved migration function ([#1608](https://github.com/pia-language/pia-lang/issues/1608)).
- Per-cell proof cost bounds query latency in a session. [#334](https://github.com/pia-language/pia-lang/issues/334) and [#332](https://github.com/pia-language/pia-lang/issues/332) track it.

### 9. The regex DSL goes first

The regex DSL ([#550](https://github.com/pia-language/pia-lang/issues/550)) needs the same new pieces at a tenth of the size: a metaprogram front end, a theory with a Lean model, certified output, and inline literals. Sections 1 to 3 therefore land through the regex DSL, and SQL reuses them (Dean, card 2026-12-20).

## Steps

Tracked by [#1609](https://github.com/pia-language/pia-lang/issues/1609), in this order:

1. Grow the interpreter: records, variants and `let rec` values, then maps, sets and strings, then the budget and loop speed (#1598, #1599, #1600).
2. Variant and `let rec` crossing (#1601).
3. Expression-position metaprogram calls and diagnostics inside string literals (#1602, #1603).
4. The regex DSL on those pieces (#551 to #558).
5. The relational algebra theory with its Lean model (#1604).
6. `Pia.Exec`'s task pool, adaptors and boxed senders (#1605).
7. The join, sort, group and window stages (#1606).
8. `@derive(table)` and the `Sql` metaprograms: selects, filters, key joins and grouping, then the demo's query set. These get their own issue once steps 1 to 3 land.
9. Query sessions on the embeddable REPL core, and live-value migration (#1607, #1608).
10. Storage under the engine: block I/O, pages and the write-ahead log (ADR 0082 libraries 4 and 5).

## How the ADR checklist holds

- **Strongest guarantee by default.** Every query is proved against its meaning, and nothing about the compiler is trusted. Proving the planner's rewrites once and trusting its output was offered and declined. If it is ever added, it is an opt-in speed-up.
- **No version numbers.** Everything here belongs to the data milestone, except the embeddable REPL core, which is the embedding and networking milestone's.
- **Deferred steps.** Storage (step 10) comes after queries compile and run in memory. Until then a table lives in memory, and the demo's crash test waits for storage. That is what ADR 0082 already orders, and no type here is named as durable before it is. `ALTER TABLE` waits for live-value migration (#1608). Until that lands, a type change waits for the queries that use it to finish, as the REPL does today. It is not refused silently, and it is not applied unproved.
- **No workarounds in public APIs.** Trees cross as themselves, never as encoded node tables (section 2). Tables take their storage once, from the derive.
- **Benchmarks.** The demo's throughput report compares every core, SIMD and the GPU against a single-threaded run and against the reference database. It does like-for-like work, frees what it allocates, and gives build times beside run times ([build-times.md](../build-times.md)).

## Consequences

- The metaprogram interpreter becomes a substantial piece of the compiler. Its speed and budget are measured like any compiler phase (`--meta-stats`), and slow phases are filed as performance issues.
- Every later DSL (protobuf, C++ templates, regex v2) gets records, variants, maps and crossing for free.
- Query latency includes proof time and session start-up. Both are measured in the embedding milestone, as ADR 0082 says.
- Proof cost per query is tracked on the proof benchmark once the demo's query set exists.

## Open questions

These are answered when the work starts:

- the concrete surface of meta records and maps;
- how a module declares a larger step budget;
- whether `@derive(table)` picks a storage layout from the key and column traits (as the hash map layout work does) or defaults to the B+ tree.
