# 99. Every pull request measures the compiler: deterministic counters gate, wall clocks trend, and agents read one report

Date: 2026-12-01

Status: Accepted (Dean, 2026-12-01), with section 8 added at his request: hill-climbing a benchmark with `/goal`. His answers to the three questions are recorded at the end.

Builds on [ADR 0025](0025-sanitizers.md) (sanitizers at the edges of the proof), [ADR 0032](0032-parallel-sliced-cached-proving.md) (proof build time as a tracked benchmark), [ADR 0067](0067-release-0-1-0-a-proved-small-llm.md) (the llama2.c target), [ADR 0075](0075-codegen-benchmarks-against-c-cpp-rust-zig.md) (codegen against C, C++, Rust and Zig) and the agent fast loop of PR #722 (`tools/precheck.sh`, `tools/ci/checks.py`, the `pia-locator` and `pia-prover` agents).

## Context

Dean, 2026-12-01: "One thing I'm a stickler for is code quality and performance. I like micro benchmarks and e2e benchmarks to guide performance engineering. The compiler should really be as performant and correct as possible, efficient with resources, and guide the improvement." He asked for a framework so agents evaluate these continuously, on every change, rather than in a sprint set aside for performance.

### What is measured today

| Signal | Where | Gates a PR? |
| --- | --- | --- |
| Z3 resource count per proved file (223 files) | `tools/bench/proof_bench.py`, 3 Linux shards on PRs that can move it, both passes nightly; macOS shards nightly | yes, +10% per file |
| Proof wall time, one thread and all cores | the same runs | no: gated only against a same-host baseline, which CI never has |
| Codegen instructions (cachegrind) for nqueen, nsieve, matmul, base64 | `tools/bench/codegen_bench.py` in the Linux job | no: report only until wave 1 is complete, then +5% (Dean, 2026-11-28) |
| Codegen wall time | Linux, reported; Apple Silicon nightly is ADR 0075 step 4 | no |
| llama2.c stories tokens per second and process start to exit, against `run.c` | `tools/llm/bench_stories.sh`, by hand on Dean's M3 | no; the 0.1.0 gate was within 3% |
| Build and tests | `bazel test` on Linux x86_64 and macOS arm64 | yes |
| C++ format | `git clang-format` on changed lines | yes |
| Same output from Pia, C, Rust and Zig | each codegen problem's `<problem>_test` | yes |
| Same proof report on one thread and many | `proof_bench.py` | yes |

What is not measured at all:

- **The compiler's own resources.** Nothing records piac's time per phase, its peak memory, how much IR each phase makes, its startup, or its size. The 1.5 seconds piac spent in dyld before `main` on every run (#120) was found by hand.
- **The compiler under sanitizers.** ADR 0025 designs `piac --sanitize` for Pia programs; it is not built, and the compiler itself has never run its tests under ASan, UBSan or TSan, although the verifier runs goals on a thread pool.
- **Fuzzing.** No target exists, though piac reads untrusted input in three places: source, module interfaces (ADR 0079) and proof certificates (ADR 0024).
- **Static analysis.** clang-tidy and the clang static analyzer are #729, open.
- **Micro benchmarks of library kernels and compiler passes.** The codegen benchmark has whole programs; nothing times `Pia.Linalg`, `Pia.Simd` or `Pia.Float` kernels alone, or one pass on a stress input.
- **Where front-end time goes.** Measuring build times found that on `Pia.Text.Json.Write`, encoding goals takes 67 of a 101-second clean verify on one thread, so the proof cache barely helps that module. Encoding is still sequential (ADR 0032), and nothing tracked it.
- **History.** Every benchmark compares with a checked-in baseline. There is no series over commits, so a drift of 2% a week never trips a 10% gate, and nobody can see a trend.

### What went wrong without it

- **The 0.1.0 speed work was a sprint.** `docs/llm-speed.md` records ten rounds on the M3 that took stories260K from 0.53 of `run.c`'s rate to 1.38 and stories15M from 0.71 to 0.98, all in the days before the tag. Several of the fixes (one link-time unit, RoPE angles once a layer, softmax as independent chains, proved `noalias` and `nsw`) would have shown as a gap weeks earlier if a kernel benchmark had run on every PR.
- **A deterministic number is not a stable one.** #645 gave spec functions stable SMT names. Total proof cost moved −0.1%, but 17 files over 1M cost grew by 11% to 111% (#719), and others fell by up to 94%. Z3's search depends on symbol names and declaration order, so a neutral change reshuffles cost between files. The per-file gate fired, the baseline was refreshed to merge, and the regressions became an issue to fix later.
- **Baselines drift.** PR CI benchmarks the merge with main, so when main moves, a PR sees cost changes it did not make (learned on #645, 2026-11-30).

### Constraints

- CI is the build and the merge gate; the iMac runs only the GPU demos (Dean, 2026-11-26). GitHub's hosted runners are shared, so their wall times vary by several percent from run to run.
- A cached Linux CI run takes about 10 minutes. Anything that lengthens the critical path costs every PR.
- An agent's context is the scarce resource: it should read a table of what moved, not a log.
- Optimise on principle (Dean, 2026-11-27): a fix found by a benchmark must speed up every program with that shape, never only the benchmark.

## Decision

### 1. Three tiers: counters gate, clocks trend, comparisons report

Every metric is in exactly one tier.

- **Gate.** Deterministic counters: Z3's resource count, instructions retired under cachegrind, sizes, counts of IR and goals, peak memory. A PR that moves one past its threshold fails a required check. Anything we want to gate must first have a deterministic proxy.
- **Trend.** Wall clocks and rates: proof wall time, codegen wall time, tokens per second, CI build time. They are recorded for every run on main, and a nightly job looks for a sustained change (section 4). They never fail a PR; a sustained change opens an issue.
- **Report.** Absolute comparisons published on pia-lang.dev: Pia against C, C++, Rust and Zig, the model against `run.c`. Each comparison carries build times beside run times (Dean, 2026-12-01).

### 2. The catalogue

| Area | Metric | Unit | Tier | Threshold |
| --- | --- | --- | --- | --- |
| Proofs | Z3 resource count per file (existing) | rlimit units | gate | +10% per file, and +2% for the whole corpus |
| Proofs | SMT encoded per file: queries, assertions, bytes of SMT-LIB | counts | gate | +10% |
| Proofs | metaprogram steps per file (`--meta-stats`, #727) | steps | gate | +10% |
| Proofs | wall time per file, one thread and all cores (existing) | ms | trend | |
| Compiler | instructions retired by piac per phase, front end to object, on the compiler corpus with `--verify` off | instructions | gate | +5% per phase |
| Compiler | MLIR ops after IRGen and after lowering; LLVM instructions before and after O3 | counts | gate | +10% |
| Compiler | peak RSS of piac per corpus file | MiB | gate | +10%, and an absolute budget |
| Compiler | startup: instructions to `piac --version` | instructions | gate | +10%, and an absolute budget |
| Compiler | size of `piac`, `pia` and `pia-lsp` | bytes | gate | +5% |
| Compiler | Bazel build of `//tools/piac` on CI | minutes | trend | |
| Codegen | instructions per problem (existing, ADR 0075) | instructions | gate once wave 1 is ported, as decided | +5% |
| Codegen | text size of each Pia benchmark binary | bytes | gate | +10% |
| Codegen | library kernel micro benchmarks (section 3) | instructions | gate | +5% per kernel |
| Codegen | wall time per problem and kernel, Linux and macOS nightly | ms | trend | |
| End to end | `stories260K` for 64 tokens on Linux, under cachegrind | instructions | gate | +3%, Dean's 0.1.0 margin |
| End to end | `stories15M` and `stories260K` tokens per second and start to exit, against `run.c` | ratio | report, by hand on the M3 with Dean's say-so | |
| End to end | each demo's prove, compile and link time | ms | trend and report | |
| Correctness | the signals of section 5 | | gate or nightly as listed there | |

**Absolute budgets** sit beside the relative thresholds, so a slow creep under the threshold still stops somewhere. Dean sets their values in `tools/bench/gates.toml`; the first proposal is piac startup under 20 ms, proving and compiling a hello world under 1 second, and peak RSS under 1 GiB for any library module.

### 3. One record format, one gate, new micro benchmarks

- **Records.** Every benchmark writes JSON Lines with one record per measurement: `suite`, `name` (a file, problem, kernel or phase), `metric`, `value`, `unit`, `tier`, `host`, `commit`. `proof_bench.py` and `codegen_bench.py` gain `--records`; their current reports stay.
- **One gate.** `tools/bench/gate.py` reads records, the checked-in baselines and `tools/bench/gates.toml` (each metric's tier, threshold and budget), and writes three things: the exit status, a Markdown job summary, and `gate.json`, a short list of what moved for `checks.py` and the agents. The existing proof-cost gate moves into it unchanged.
- **`piac --stats=<file>`.** A new flag writes, as JSON, each phase's wall time (lex and parse, expand, check, IRGen, encode, solve, lower, LLVM optimisation, emit) and the counts the gate uses: tokens, syntax nodes, metaprogram steps, MLIR ops after IRGen and after lowering, goals, SMT bytes, Z3 resource count, LLVM instructions before and after optimisation, object text bytes, and peak RSS. Counts are deterministic; times go to the trend tier.
- **`tools/bench/compiler_bench.py`.** Runs piac under cachegrind on a compiler corpus with `--verify` off, so Z3 is not in the count, and with Valgrind's client requests marking each phase, so instructions are counted per phase. The corpus is the proof corpus's smaller files plus `bench/compiler/`: generated stress inputs that each push one phase (a function with 2,000 statements, 300 nested `if`s, a module with 500 functions, a metaprogram that expands 10,000 times, a 64-parameter generic instanced 100 times). A pass that is quadratic shows here before a user finds it.
- **Kernel micro benchmarks.** `bench/kernels/` holds one small C driver per library kernel (matvec, matmul tile, RMSNorm, softmax, RoPE, exp, sin and cos, `Pia.Simd` dot, sort, inflate block, UTF-8 validate), run at a few sizes under cachegrind, as the codegen problems are. A kernel's Pia instructions are compared with its baseline and, where there is one, with a plain C loop of the same algorithm.
- **One end-to-end counter.** `stories260K` generating 64 tokens under cachegrind runs in a few seconds and moves with every kernel the model uses. It is the deterministic proxy for the M3 number.

### 4. Noise, baselines and runners

- **Counters first.** A metric that cannot be made deterministic does not gate. Thresholds sit at three times the jitter measured on the same commit: the nightly run measures every counter twice and records the spread, and a metric whose spread passes a third of its threshold is reported as noisy and moved to trend until it is fixed.
- **Chaotic proofs.** Z3's cost is deterministic but sensitive to names and order (#719). For goals costing over 10M units, the nightly run also solves with three `smt.random_seed` values and records the median, and the per-file gate uses that median where it exists. A PR whose corpus total moves less than 1% while files move both ways is labelled a reshuffle in the summary, so an agent can tell a search-order change from a slower encoding. Costly goals still get fixed, on principle, by splitting them (the `costly_goal` lint).
- **Baselines track main, and improvements ratchet.** Baselines stay checked in, so a change to one is reviewed. A nightly job compares main's records with them; when any metric has moved more than half its threshold, in either direction, it opens a PR that refreshes those baselines and lists what moved. An improvement is then locked in, and a later PR is measured against what main does now, not against what it did a week ago. Built as `tools/bench/ratchet.py` and CI's `baseline ratchet` job (Dean, 2026-12-02: once performance is reclaimed, lock the gains in): a metric drops when main is cheaper by more than its `ratchet` in `gates.toml` (half its threshold unless set; 1% for the compiler's counters, which do not jitter), and rises only when a PR merged since the baselines last changed accepted it with a `perf-accept` line, so the baseline never drifts up on its own. In a proof run that is a reshuffle (#719), per-file drops are held, since they are Z3's search order rather than gains; they lock in on a later night. The job runs on main's nightly run and opens or updates one pull request from the branch `bench/ratchet`, pushed with a GitHub App's token so the pull request runs its own CI and can enter the merge queue (#1457). A night that raises no budget lands by itself; one with any raise waits for Dean to turn on auto-merge (Dean, 2027-01-02), and the job files a P1 issue for the raises that no open `performance` issue names.
- **History.** CI appends every main run's records to an orphan branch, `bench-data`, one file a day. `tools/bench/history.py <metric> [--since 30d]` prints a series in a terminal. The trend check is nightly: the median of the last 7 runs against the 14 before them, flagged when a Mann-Whitney test gives p < 0.01 and the change is over 5%. A flag opens an issue labelled `perf-trend` with the commits in the range.
- **Runners.** Wall clocks come from GitHub's hosted runners with the CPU model in the record, compared only within one model. The quiet machine is Dean's iMac M3, nightly (question 1): `tools/bench/nightly_m3.sh`, run by a launchd job at 02:00 Sydney time, downloads the binaries CI built for main's head (no Bazel build on the iMac), and runs the wall-clock suites through the build queue (`bazelq --exec`, `--jobs=6` at most): the codegen problems and kernels, `stories15M` and `stories260K` against `run.c` with `bench_stories.sh`, the proof corpus's wall times, and `build_times.py`. It pushes its records to `bench-data` with host `imac-m3`, where they are the trend series that the change detector watches most closely, since one quiet machine gives far tighter wall times than shared runners. It skips a night when the queue is busy or the GPU demos are running, and records the skip. These numbers trend; they do not gate a PR, because they arrive after the merge.

### 5. Correctness signals

| Signal | What it runs | When | Tier |
| --- | --- | --- | --- |
| clang-tidy and the clang static analyzer (#729) | `performance-*`, `readability-*`, `modernize-*`, `bugprone-*` and `clang-analyzer-*` checks that fit `docs/style.md`, on changed lines only, as `git clang-format` runs | every PR touching C++, and in `tools/precheck.sh` | gate |
| The compiler under ASan and UBSan | Bazel config `asan` builds piac, pia and pia-lsp instrumented | PRs touching `src/` or `tools/`: `tests/parser`, `tests/meta`, `tests/irgen` and a verify smoke set, on BuildBuddy; nightly: everything | gate on PRs; a red nightly run is fixed before feature PRs merge, as a red main is |
| The compiler under TSan | the verifier's thread pool, the REPL's tasks, `pia-lsp` | nightly | as above |
| Pia programs under sanitizers | once `piac --sanitize` (ADR 0025) is built: every test binary, demo and benchmark with `--sanitize=address,undefined --sanitize-proved` | nightly | a report in proved code is a compiler bug (ADR 0025): an issue, at the top of the queue |
| Fuzzing | libFuzzer targets in `tests/fuzz/`: lexer and parser, metaprogram expansion within its step budget, the interface reader (ADR 0079), `pia-cert`'s certificate reader, the language server's JSON-RPC, the REPL's JSON lines. Seeded from `tests/` and `lib/` | 60 seconds per target the PR touches; 30 minutes per target nightly, corpus kept between runs | a crash is minimised into `tests/fuzz/regressions/` and fails the PR or opens an issue |
| Differential: generated programs | `tools/fuzz/gen.py` writes well-typed Pia programs that prove by construction, each with a C transcription. Checks: the Pia and C binaries print the same thing; `-O0` and `-O3` print the same thing; the REPL and the compiled program print the same thing | 200 programs on PRs touching `src/`; 10,000 nightly | gate on PRs |
| Verifier mutation testing | mutate proved tests and library modules (weaken a `requires`, shift a bound by one, drop an invariant, flip a comparison) and expect at least one goal to fail. A surviving mutant is a vacuous contract or an unsound rule | nightly, sampled | report, then gate on a fixed set once survivors are triaged |
| Vacuity | `--check-vacuity` over the corpus | nightly | report |
| Determinism | two builds of the corpus give byte-identical objects and reports, on one thread and many | nightly | gate |
| Coverage | `llvm-cov` over the test suite, per directory | nightly; changed lines no test reaches are listed in the PR summary | report |

### 6. Gates, and what to do when one fails

- **One required check.** `quality gate (Linux)` aggregates the counter suites, as `proof benchmark (Linux)` aggregates its shards; the proof shards fold into it. Dean edits the ruleset to require it.
- **Fix it in the PR, or accept it in words.** A regression past a threshold is fixed in the PR, or accepted with a line in the PR description, like `no-migration:`: `perf-accept: <suite>/<name>/<metric> <why>`. `gate.py` reads it from `$PR_BODY`, the history marks the commit, and an accepted regression over twice its threshold opens an issue to win it back. Question 2 asks who may write that line.
- **Never re-baseline to merge.** Only the nightly refresh PR (section 4) and a `perf-accept` change a baseline.
- **Every compiler PR states its cost.** A PR that touches `src/`, `lib/` or `tools/piac` says in a `Performance:` line of its description which gated counters moved by more than 1%, or "no measurable change", copied from `checks.py`.

### 7. How agents read and act

- **`tools/precheck.sh`** gains two steps: clang-tidy on changed lines when it is installed, and a line from `needs_bench.py` saying which benchmarks CI will run. With `--perf`, it builds the branch's piac on BuildBuddy, fetches main's (`tools/cloud/fetch-piac.sh`), and runs `tools/bench/compare.py --base <piac> --head <piac>` on the corpus files the change touches: counters only, in a minute or two.
- **`tools/ci/checks.py`** prints `gate.json` for a failed or moved gate: at most ten rows of suite, name, metric, base, head, change and threshold, and for proof cost the three goals whose cost grew most (from `--goal-times` of both runs). It never prints a benchmark log.
- **A `pia-perf` agent** (`.claude/agents/pia-perf.md`) takes one regression or one hotspot, reproduces it with the base and head piac, finds the cause (the goal-time diff for proof cost, the `--stats` phase diff and a callgrind profile of piac for compiler cost, the IR, the assembly and `llvm-mca` for a kernel), and returns the cause with file and line, before and after numbers, and either a fix as a diff or a `perf-accept` line with its reason. Profiles stay in its context.
- **A `pia-perf` skill** in `.claude/skills/` (compiler development, so not in the user plugin) teaches the records, `gate.py`, each metric's profiling recipe, the reshuffle signature, and the rule to optimise on principle.
- **CLAUDE.md** gains, on acceptance: read the quality gate before asking to merge; fix or `perf-accept` a regression, never re-baseline; write the `Performance:` line; a new pass adds a stress input to `bench/compiler/`, and a new kernel in `Pia.Linalg`, `Pia.Simd` or `Pia.Float` adds a kernel benchmark, in the same PR (`tools/bench/check.py` fails when one is missing, as `tools/skills/check.py` does for skills).
- **A scout, so the work comes to us.** A scheduled agent reads the history and the latest nightly report, picks the three biggest opportunities (the largest gap to C in codegen or kernels, the costliest goals, the slowest phase per input size, any open `perf-trend` issue), and files each as an issue with its evidence and a proposed approach. It opens no PRs. Question 3 asks how often.

### 8. Hill-climbing a benchmark with `/goal`

Dean, on accepting this ADR: "I want to be able to run /goal on perf benchmarks to have you or a dedicated session find potential improvements and hill-climb on it."

Claude Code's `/goal <condition>` keeps a session working, turn after turn, until a small model judges from the transcript that the condition holds, or that it cannot. That evaluator runs nothing itself: it reads what the session printed. So a perf goal is a command whose output says plainly whether the target is met, and a skill that tells the session how to climb towards it without cheating.

- **`tools/bench/goal.py`** is the check. It names one metric from the catalogue of section 2 as `suite/name/metric` (`codegen/nqueen/pia/instructions`, `kernels/matvec_256/pia/instructions`, `proof/lib/Pia/Time.pia/cost`, `compiler/stress_2000_statements/irgen/instructions`, `e2e/stories260K/pia/instructions`), and a target: an absolute value (`--le 8.0e8`), a change against main (`--by -10%`), or a ratio to another metric (`--ratio-le 1.0 codegen/nqueen/control/instructions`). It builds what it needs (on BuildBuddy in a cloud session), measures the metric with the same harness as CI, runs the guardrails below, and prints one line the evaluator can judge, then the detail:

  `GOAL codegen/nqueen/pia/instructions = 88.1M, target <= 1.00x control (93.7M): MET; guardrails: OK; best 88.1M at 3 of 7 tries`

  A guardrail failure prints `NOT MET (guardrail: <which>)` whatever the number.
- **The command.** Dean or the coordinator starts a session, the coordinator or one made for the goal, with:

  `/goal python3 tools/bench/goal.py codegen/nqueen/pia/instructions --ratio-le 1.0 codegen/nqueen/control/instructions prints MET, or 30 turns have passed`

  The turn clause is the budget, since `/goal` has no other. A goal on a wall clock is allowed only for the iMac's nightly series (section 4), with Dean's say-so, because a cloud runner's clock cannot tell a 2% change from noise; everything else climbs on counters.
- **The loop**, taught by a `pia-hill-climb` skill in `.claude/skills/` and helped by the `pia-perf` agent (section 7): measure the baseline; profile where the metric is spent; write down a hypothesis; make one change; measure again with `goal.py`; keep the change if the metric improved and the guardrails pass, otherwise revert it; record the try, kept or not, with its numbers in `bench/goals/<goal>.md`. Each kept change that stands on its own becomes its own PR, with the goal's log in its description, so a climb never lands as one large unexplained diff. When the metric stops moving for five tries, the session says what it tried and stops: a plateau is a result.
- **Guardrails**, checked by `goal.py` on every try, so the evaluator never judges a number reached by breaking something:
  - every test that covers the change passes, and every proof that held still proves, with no new `assume`, `@trusted`, `@allow`, `--allow-unproved` or trusted lowering (`git diff` is searched for them);
  - the program's output is unchanged (`<problem>_test`, the model's text against `run.c`);
  - no other gated counter of the same suite regresses past its threshold;
  - nothing benchmark-specific: the diff under `src/` and `lib/` must not name the benchmark, its file or its inputs, and the change must be one of the kinds that help every program with that shape (a pass, a lowering, a library kernel, a proof that gives the optimiser a fact) (Dean, 2026-11-27). A change that touches only the benchmark's own Pia port is allowed only in the same-algorithm lane's rules of ADR 0075, which keep the port's algorithm the reference's.
- **What a climb reports.** At the end, the goal's log is the report: start and end values, every try with its hypothesis and numbers, the PRs it opened, and what it would try next. The scout (section 7) can propose goals; only Dean or the coordinator starts one.

### 9. Publishing

- **A public page**, `docs/performance.md`, explains what is measured and how, and shows the latest numbers and 90-day trends. A hook at docs build time (`tools/docs/hooks.py`) reads `bench-data` and draws the charts as inline SVG, so the site needs no script and the numbers are never typed by hand.
- **Build times in every comparison.** Every table that compares Pia with another language shows, per program, its build time beside its run time (Dean, 2026-12-01). `tools/bench/build_times.py` (configured by `tools/bench/build_times.json`, published on `docs/build-times.md`, with the rule in ADR 0032's amendment of 2026-12-01 and ADR 0075 section 5) measures the columns: clean build, front end and encoding, proving, code generation, link, rebuild with proofs cached, and run. It writes records in the format of section 3, so those tables are generated from history like the rest.

### 10. Steps

1. This ADR and `docs/performance.md`, describing what runs today.
2. Records, `gate.py`, `gates.toml`; `proof_bench.py` and `codegen_bench.py` write records; `checks.py` reads `gate.json`. No new metric yet.
3. `piac --stats` and `compiler_bench.py` with the first stress inputs, gating.
4. clang-tidy and the analyzer on changed lines (#729), in CI and `precheck.sh`.
5. The `asan` and `tsan` configs, the PR subset and the nightly runs.
6. `bench-data`, `history.py`, the nightly refresh PR, the trend check, the seed median for costly goals.
7. Kernel benchmarks and the `stories260K` counter.
8. The `pia-perf` agent and skill, the CLAUDE.md rules, `tools/bench/check.py`.
9. Fuzz targets, the PR smoke run and the nightly run.
10. Generated programs for differential tests, then verifier mutation testing.
11. Charts on `docs/performance.md`, and build-time columns from records.
12. The scout, weekly.
13. `goal.py` and the `pia-hill-climb` skill, built with step 2 so the first goals can climb the codegen and proof counters that exist today; each new suite joins `goal.py` as it lands.

## Consequences

- Regressions are found in the PR that makes them, by the agent that made them, with a table that names the file and the goal or phase. Performance becomes part of every change, not a sprint before a tag.
- The Linux critical path grows. The counter suites run as parallel jobs after the build, so the target is under 5 extra minutes on a PR; sanitizer, fuzz and differential runs that are not scoped to the change are nightly.
- Instructions are not time. Cache misses, memory bandwidth and vector width can make a kernel slower with fewer instructions. Kernels whose instruction count and wall time disagree in the trend are flagged, and the M3's wall time is the number we publish.
- cachegrind runs on Linux x86_64 only, so a regression specific to arm64 shows only in the nightly macOS trend.
- More baselines to keep. The nightly refresh PR keeps them, so no agent refreshes one by hand.
- A new required check is a ruleset change, which only Dean makes.

## Open questions

1. **Wall-clock gates need a quiet machine.** Recommended: no new machine now. Gate on counters and trend wall times on GitHub's runners; revisit if a regression reaches a published number that the counters missed. The alternatives are a dedicated Linux machine (bare metal, fixed frequency, isolated cores) registered as a self-hosted runner that gates wall time at 3%, or using the iMac nightly, which goes against the iMac rule of 2026-11-26.
2. **Who may accept a regression.** Recommended: the agent, with a `perf-accept:` line and its reason in the PR, which Dean sees in the merged PR and in the history, and an issue for anything over twice the threshold. The alternative is that only Dean accepts, through a `perf-accepted` label, which stops the PR until he looks.
3. **How often the scout runs.** Recommended: weekly, filing up to three issues. Alternatives: nightly, or no scout, leaving trend issues as the only prompt.

## Answers to the open questions

1. **Use the iMac nightly** (Dean, 2026-12-01). The iMac M3 runs the wall-clock suites each night from CI's prebuilt binaries, through its build queue, as section 4 describes. This amends the rule of 2026-11-26 that the iMac runs only the GPU demos: it now also runs this nightly job, and still never builds or tests for a PR. CLAUDE.md's iMac line changes with this ADR's acceptance.
2. **The agent, with a `perf-accept:` line** (Dean, 2026-12-01). An agent may accept a regression past a gate by writing `perf-accept: <suite>/<name>/<metric> <why>` in the PR description. The history marks the commit, and an accepted regression over twice its threshold opens an issue to win it back.
3. **Weekly, up to three issues** (Dean, 2026-12-01). The scout runs once a week and files at most three issues, each with its evidence and a proposed approach. It opens no PRs.
