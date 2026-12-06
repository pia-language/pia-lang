# 118. Semantic versioning, a roadmap of milestones without version numbers, and the bar for 1.0

Date: 2026-12-06

Status: Accepted (Dean, 2026-12-06)

Supersedes sections 1 and 2 of [ADR 0080](0080-release-0-1-0-gates.md) (the release policy and the tracking labels). Turns [ADRs 0081 to 0085](#4-the-old-release-adrs-become-milestones) from releases into milestones. Replaces the old definition of 1.0 as "the front end written in Pia".

## Context

The roadmap of 2026-11-28 named five releases after 0.1.0, each defined by a demo: 0.2.0 an embeddable REPL and proved networking, 0.3.0 SQL, 0.4.0 C++, 0.5.0 a solver in Pia, and 1.0 a front end written in Pia. ADR 0080 let a release's patch versions keep adding library functions until its demo was complete.

The next release after 0.1.0 was planned as 0.1.1. By 2026-12-06 main had gained new language features (core tuples, several results and destructuring, ADR 0112), new library modules (freeing allocators and the default page heap, ADR 0100; maps and sets, ADR 0092), new flags (`piac -g`, DWARF debug information) and breaking changes with migration rules (a map's `insert` returns a spot and a flag). ADR 0112 had to make an exception to the rule that language changes go to a minor release so that tuples could land in a patch. Under semantic versioning none of that is a patch.

Dean, 2026-12-06:

> Okay. So let's put a hard cut at some point and call it 0.2 and shift everything else in the roadmap appropriately. Help me hold to some discipline here with versioning, so let's make the roadmap vague without committing to specific version numbers. I do want a major release to be competitive with and complimentary to c/C++/Rust and anything that can call a C ABI through FFI.

## Decision

### 1. Versioning follows semantic versioning

- **Before 1.0**, a **minor** release (0.2.0, 0.3.0, ...) carries new features, new syntax, new flags, new library modules or functions, and breaking changes. A **patch** release (0.2.1, 0.2.2, ...) carries fixes only: wrong code, unsound or failing proofs, crashes, performance regressions, packaging and documentation. A patch never adds a keyword, a flag, a library function or a migration rule. If a fix needs one, it waits for the next minor release.
- **From 1.0**, a **major** release carries breaking changes, a minor release features that break nothing, and a patch fixes only.
- **Every breaking change ships a migration rule** ([ADR 0073](0073-prover-identity-abi-version-and-advisories.md), [migrations](../migrations.md)), before and after 1.0.
- **No exceptions.** A feature that someone wants sooner goes into the next minor release, cut sooner; it never rides in a patch.
- **Version numbers are given when a release is cut, never in plans.** Plans, ADRs, issues and docs name the milestone or say "the next minor release", "a later release". The only version a plan may name is the one being cut now, after its cut point is set.

### 2. A release is a cut, not a demo

A minor release is cut when a coherent set of features on main is built, proved, documented on pia-lang.dev and in the skill pack, and covered by the proof benchmark. Its cut point is set once, as a list of what is in, and everything else waits for the next minor release: a hard cut. Work after the cut merges to main at any time.

The tagging gates of ADR 0080 section 1 stay: CI cuts the tag from `main` when `bazel test (Linux x86_64)`, `bazel test (macOS arm64)` and the proof benchmark are green, `piac --version` prints the tag, the trust report for the standard library lists only named trusted items, and the licence audit finds nothing GPL.

Demos no longer gate a release. A milestone (section 4) is complete when its demo is, in whichever release that happens.

### 3. Tracking

Every issue carries one release label:

| Label | Meaning |
| --- | --- |
| `release: 0.2.0` | Inside the cut of the release being made now. The label of a release that has been cut is retired with it. |
| `release: next` | Planned for the next minor release after the one being cut, or the next milestone. |
| `release: later` | Wanted, not yet scheduled. |

An issue may also carry one **theme** label, which says what it is for and never when: `theme: memory and containers` (the 0.2.0 cut), one per milestone (`theme: embedding and networking`, `theme: data`, `theme: c++ interop`, `theme: solver in pia`, `theme: pia in pia`), and `theme: 1.0 bar` for work the [1.0 bar](#5-the-bar-for-10) needs (Dean, 2026-12-06: "I want the theme labels too").

The priorities of ADR 0080 section 2 keep their names with one change: `P0` blocks the tag of the release the issue is labelled for, and `P1` blocks its milestone's demo. Compiler bugs are always `P0` (CLAUDE.md). The area labels are unchanged.

When a release is cut, its label is created from the cut list, issues from `next` that are in the cut move to it, and the rest of the cut-list issues that were not finished move to `next` with a comment.

### 4. The old release ADRs become milestones

The roadmap is an ordered list of milestones. The order is the intent, not a promise, and no milestone names a version.

| ADR | Was | Is now the milestone |
| --- | --- | --- |
| [0081](0081-release-0-2-0-gates.md) | 0.2.0 | **Embedding and networking**: the REPL as a library, proved HTTP/2, TLS through BoringSSL, gRPC |
| [0082](0082-release-0-3-0-gates.md) | 0.3.0 | **Data**: the SQL DSL and a proved embedded database |
| [0083](0083-release-0-4-0-gates.md) | 0.4.0 | **C++ interoperability**: bindings to C++ interfaces, and a proof that Pia subsumes them |
| [0084](0084-release-0-5-0-gates.md) | 0.5.0 | **A solver in Pia**: a SAT and SMT solver written in Pia, beside Z3 |
| [0085](0085-release-1-0-gates.md) | 1.0 | **Pia in Pia**: the front end written in Pia over Pia IR. It no longer defines 1.0 (section 5) |

Each milestone ADR's gates become the milestone's definition of done. Where an accepted ADR written before this one says a step lands "in 0.2.0", "in 0.3.x" and so on, read the milestone in this table; where it says "in 0.1.1", read 0.2.0 if the step is in 0.2.0's cut (section 6) and the next minor release otherwise. ADRs are not rewritten for this; the public pages are.

### 5. The bar for 1.0

1.0 is the first release that makes Pia **competitive with, and complementary to, C, C++ and Rust, and anything that can call a C ABI through an FFI**. It is reached when all of these hold, whichever milestones are done by then:

1. **Competitive.** Code that `piac` generates runs as fast as the fastest C, C++ and Rust entries on the codegen benchmarks ([ADR 0075](0075-codegen-benchmarks-against-c-cpp-rust-zig.md)) and on the demos, doing like-for-like work, with build times published beside run times ([build-times](../build-times.md)). The margins are set when the bar is reviewed for the release, on measurements.
2. **Calling out.** Pia calls C and C++ libraries through bindings generated from their headers, with contracts at the boundary ([ADR 0083](0083-release-0-4-0-gates.md)'s milestone).
3. **Calling in.** Any Pia module can be exported through a stable C ABI with a generated C header, so C, C++, Rust and anything with a C FFI (Go, Zig, Swift, Python and others) can call it, and its proofs travel with it as certificates ([ADR 0024](0024-published-proof-certificates.md)).
4. **Stable.** The language, the standard library's interfaces, the ABI and the module format ([ADR 0079](0079-pia-module-format.md)) hold across 1.x: a 1.x release breaks nothing that an earlier 1.x accepted.

A front end written in Pia is not part of the bar. It stays a milestone.

### 6. The cut for 0.2.0

The release planned as 0.1.1 is 0.2.0. Its cut point is the list on the [roadmap](../roadmap.md#020-the-cut), which Dean set on a decision card (2026-12-06): every issue that was open under `release: 0.1.1` is in the cut. Everything labelled `release: 0.1.2` moves to `release: next`, and so does `Pia.Bench` (ADR 0117), by a second card.

## Consequences

- The version tells a user what to expect: a patch release can be taken without reading the notes, and a minor release before 1.0 may need a migration.
- Plans stop going stale when work moves, because they name milestones rather than numbers. The cost is that a reader cannot tell from the roadmap when a milestone ships; the release notes and [status](../status.md) say what has.
- A release can no longer wait for a demo, so a release's notes say which milestones are complete and which are in progress.
- 1.0 depends on interoperability and speed, not on self-hosting, so the C++ interoperability milestone and the codegen gaps ([#485](https://github.com/pia-language/pia-lang/issues/485)) come before Pia in Pia in importance, whatever order they land in.

## Steps

1. This ADR, the roadmap without version numbers, the versioning policy in CLAUDE.md and on the site, and the 0.1.1 mentions on the public pages changed to 0.2.0 (one PR).
2. Relabel the issues: `release: 0.1.1` to `release: 0.2.0` or `release: next` by the cut, `release: 0.1.2` to `next`, the old `release: 0.2.0` to `next` (P0 to P2) or `later` (P3, P4), `release: 0.4.0` and `release: post-1.0` to `later`; add the theme labels. The retired labels stay on closed issues, for history, and are not used again.
3. Retitle the 0.1.1 dashboard and its sync task to 0.2.0.
4. Cut 0.2.0 when its list is done, with `docs/releases/0.2.0.md`.
