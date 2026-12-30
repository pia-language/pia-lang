# 146. The storage engine runs a query's proved code inside its block scan, starts run-time pipelines on proved block stages, and is one engine in memory and on disk

Date: 2026-12-28

Status: Accepted (Dean, 2026-12-30), section 8 included. Sections 3, 4, 5 and 6 record Dean's answers on decision cards (2026-12-28). Nothing here is built

Amends [ADR 0082](0082-release-0-3-0-gates.md) (libraries 4 and 5: block I/O and the embedded database) and fills in step 10 of [ADR 0137](0137-sql-dsl-as-a-compiler-in-metaprograms.md).

## Context

ADR 0137 inverts the query engine: a compiled, proved query is a sender that the engine schedules, and there is no plan interpreter. Dean (2026-12-28) asked for the same inversion one layer down. The storage engine must not interpret operations. Filters and the like are pushed into it and applied at sectors or blocks, and data pipelines compose dynamically with ranges, by JIT or isolated in REPL sessions.

The [design doc](https://claude.ai/artifact/CF1sJ5V9qRBVq7eJ1wTUX4) has the diagrams and worked examples. Prototypes run on main at `f92a2108`, on one core of a 2.1 GHz x86_64 Xeon, found:

- A scan that skips blocks by their least and greatest values, generic over the filter, proves: 87 goals in 0.34 s with one query's filter. A filter that would skip a block it must not is refused with a counterexample.
- In a REPL session that already holds the engine, a new filter is proved and installed in about 95 ms, and its first call takes about 45 ms.
- A call per row costs up to 10 times a call per block of 1,024 rows. Three proved stages that each take a block run within about 5 to 25% of one fused loop, so for simple filters a session's 140 ms pays for itself after about a billion rows on one core (an estimate from those two numbers).
- A two-copy update of three sectors proves crash-safe in 12 goals, from preconditions on each write. Without its first flush, the next write is refused.

## Decision

### 1. The block view is the only thing between a query and the engine

The engine owns which blocks exist, which version of a row is visible, and when to read. The query owns which rows matter, which columns, and what to compute from them. They meet at a **block view**: up to 1,024 rows of a table, one column at a time, with a selection of the rows still kept and the block's zone map (the least and greatest value of each column). What is above it is proved without pages, and what is below it without queries.

### 2. A pushed operation is a concept with a meaning

A filter that can be pushed has a spec function, `keeps`, which is its meaning, and the code the engine calls:

- `may`, asked of a zone map: when it answers false, the filter keeps no value in that range;
- the block test, which clears the rows of the selection it does not keep and touches no others;
- the columns it reads.

The scan is proved once for every filter. Each stage that can be pushed has the law `rows (push f b) = filter f (rows b)`, so a pipeline's meaning does not depend on how much of it was pushed. Folds are pushed as `Pia.Exec` monoids, folded per block and merged. A test on encoded values must keep the same rows as the test on decoded ones.

The engine may run a filter on rows that an earlier filter would have dropped, so a pushed filter has no precondition: it is safe on every row. One that divides by a column handles zero itself, or it is refused.

### 3. A pipeline built at run time starts on block stages and moves to a session's code

(Dean, card.) A pipeline known when the program compiles is fused into the scan. One composed at run time is a range pipeline whose stages are boxes over the block stage concept. The stages were proved with the program, so it starts at once. For a long or repeated query, a fork of a prepared session ([ADR 0139](0139-embedded-repl-sessions.md)) proves and compiles the fused code while the stages run, and the scan changes over between two blocks. Both have the same contract, so the change cannot be seen in the result. If the session refuses the code or reaches its limits, the block stages finish the query.

An expression that no compiled stage can say, such as new arithmetic in SQL text, has no block stages to start on, and waits for its session.

A session exports the whole scan, with the filter in it, and never the filter alone. An exported contract may use only core operations, its parameters and its result, so an engine that received a bare filter could not know its meaning.

### 4. One engine, with the storage in the database's type

(Dean, card.) `db memory`, `db file` and `db raw` are one engine at three storages. Memory mode has no page reads and no log. Its scan, indexes, snapshots and queries are the same proved code. Only a `file` or `raw` database has the commit whose contract says that the data survives a crash, so a program cannot take one for the other.

### 5. The first index is a B+ tree

(Dean, card.) This settles ADR 0082's open question. An LSM tree holds several versions of a row in files that overlap, and skipping a newer file by its zone map can bring back an older version that no longer matches. On a B+ tree a filter on values can be pushed to any block. Leaves store each column on its own, over a run of pages, and a parent's entry holds its child's zone map. The proved in-memory tree is the starting point. An LSM tree may be added later behind the same block view.

### 6. The engine reads and writes pages itself

(Dean, card.) ADR 0082 begins with memory-mapped files, and this replaces that. The kernel may write a changed page of a mapped file at any time, before its transaction commits, so there is no point at which to ask for a proof. The engine uses ordinary reads and writes, `fsync`, and a page pool of its own that pins and evicts pages. Tests use a device held in memory, which can also fail and tear writes on purpose.

- **Pages are 4 KB**, and a scan reads many in one request.
- **Each page has a checksum**, checked when it is read. A mismatch is an error the caller handles.

### 7. Every write is proved safe to crash after

The device theory promises little. A written sector holds its old or its new contents after a crash, each sector on its own and in any order, until a flush returns. That answers ADR 0082's other question: the crash model is per sector, and a torn page is assumed possible. A device that promises whole-page writes is a stronger model of the theory, and lets the log leave out full page images.

Each write requires that recovery from every state a crash could leave gives the old value or the new one, as [PoWER](https://www.usenix.org/conference/osdi25/presentation/leblanc) does (OSDI 2025). It needs only preconditions and no new logic. The write-ahead log, checkpoints and page splits are proved by it. The device's promise is trusted, and the trust report lists it.

### 8. One writer, many readers on snapshots

(Dean, 2026-12-30.) One writer is the simplest rule to prove, and a later ADR can loosen it. One transaction writes at a time, and readers work on snapshots that a writer never changes, so transactions are serialisable. A secondary index is a B+ tree of its own, changed in the transaction that changes its table, and an invariant ties the two. Changing a table's columns while it holds data waits for live-value migration ([#1608](https://github.com/pia-language/pia-lang/issues/1608)).

## Steps

1. The block view, the pushed stages and their laws, over tables in memory ([#2381](https://github.com/pia-language/pia-lang/issues/2381)).
2. Boxed block stages and the change-over to a session. The compiler calls such stages through a box since [#2243](https://github.com/pia-language/pia-lang/pull/2243) ([#2382](https://github.com/pia-language/pia-lang/issues/2382)).
3. The device theory, the crash rule, and a device in memory and one over a file ([#2383](https://github.com/pia-language/pia-lang/issues/2383)).
4. The page pool ([#2384](https://github.com/pia-language/pia-lang/issues/2384)).
5. The log, recovery and checkpoints ([#2385](https://github.com/pia-language/pia-lang/issues/2385)).
6. The B+ tree on pages, with zone maps in parents, and secondary indexes ([#2386](https://github.com/pia-language/pia-lang/issues/2386)).
7. Raw devices on Linux ([#2387](https://github.com/pia-language/pia-lang/issues/2387)).

Steps 1 and 3 need neither each other, SQL nor networking, and can go side by side. Step 2 follows step 1.

## How the ADR checklist holds

- **Strongest guarantee by default.** Every pushed operation, scan and write is proved. Block stages are proved with the program and session code is proved before it runs. No filter is trusted to skip a block.
- **No version numbers.** All of this is the data milestone's.
- **Deferred steps.** Until steps 3 to 6 land, only `db memory` exists, and nothing is named durable. Raw devices (step 7) come last, and until then `db raw` does not exist. More than one writer at a time is not planned here. Running pushed code on the device or in the kernel's driver is left out: a pushed operation holds no pointers into the engine, so it can be added later without changing queries.
- **No workarounds in public APIs.** A database takes its storage once, in its type. Pipelines are range pipelines ([ADR 0105](0105-ranges-walks-and-set-operators.md)), with no second pipeline language.
- **Benchmarks.** Scans are compared with a reference database on the same data and the same columns, starting from the same cache state, with durable commits on both sides or on neither, and with build times.

## Consequences

- The laws in section 2 keep each layer's internals out of the other's goals. In the prototype, a scan stated over raw indices ran for minutes, and one stated over opaque facts about each block proved in under a second.
- The change-over needs the block stages and the session to share the scan's state at a block boundary, so that state is part of the engine's interface.
- An engine with its own page pool is more to build than one on mapped files.
- The relational algebra theory ([#1604](https://github.com/pia-language/pia-lang/issues/1604)) and the join and sort stages ([#1606](https://github.com/pia-language/pia-lang/issues/1606)) build on the block view.

## Open questions

These are answered when the work starts:

- when a query is long enough to ask for a session;
- which encodings of a column come first;
- how a snapshot keeps old rows, and when they are given back.
