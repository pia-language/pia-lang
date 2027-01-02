# Cutting a release

A release is a tag on a commit that CI cut and published, with prebuilt
`pia`, `piac` and `pia-lsp` for Linux on x86_64 and macOS on arm64. A minor
release (0.x.0) is cut from `main`; a patch release (0.x.y) is cut from that
minor's `release/0.x` branch, below.
[ADR 0080](adr/0080-release-0-1-0-gates.md#1-the-release-policy) sets the
policy and [ADR 0118](adr/0118-versioning-and-a-roadmap-without-version-numbers.md)
the version numbers: a minor release carries features and breaking changes,
a patch release fixes only.

## macOS is tested after commits land

Pull requests and the merge queue test on Linux only: `bazel test (Linux
x86_64)` and `proof benchmark (Linux)` are the merge gate. macOS runners are
scarce, and a macOS job still waiting in a pull request's run kept that run's
failed Linux jobs from being re-run, so macOS moved after the merge (Dean,
2026-12-14).

- **`main` is tested one commit at a time**, in CI runs named "macOS on
  main": four proof shards,
  `prove (macOS arm64, shard K/4)`, prove the library and leave it in the
  remote cache, then three test shards, `bazel test (macOS arm64, shard K/3)`,
  build and test the rest, while `package (macOS arm64)` builds the release
  binaries beside them. Then `add the library (macOS arm64)` puts coal and
  the proved library in the download and signs the list of its files with the
  builder key (`tools/release/add_library.sh`), as the Linux job does for its
  own. The commits that land while a run is going wait for the next one, which tests
  the head of `main` as it then is. Nothing new on `main`, no run.
- **A job GitHub found no machine for is run again.** GitHub cancels a macOS
  job after about 15 minutes without a machine, so
  `.github/workflows/macos.yml` looks when a CI run ends, on every push to
  `main` and on a schedule, and re-runs what the last run lost, on the same
  commit, up to eight attempts. The jobs that passed keep their results. A run
  where a job really failed is never re-run: `main` moves on to its newest
  commit. A release's run gets the same re-runs until it is published, and
  `main` leaves the machines to it while it is going
  (`tools/ci/macos_main.py`).
- **Every night** CI proves the benchmark corpus on arm64 with a piac built
  for it. It does not repeat the macOS proofs and tests: the runs above cover
  `main`, and a second set would take machines from them. A night after a day
  with no commits proves nothing. A job of it that found no machine is run
  again too.
- **Dean's iMac tests `main` too**, once a night, and a release's commit at any
  hour, while nobody is using it (Dean, 2026-12-26). It runs every macOS proof
  and test, and the lldb and link checks, on the commit that main's newest
  macOS run tests, and reports the commit status `macOS tests (iMac)`. A
  failure on `main` files the same bug as CI's. It is a second opinion that
  waits for no machine: `latest` and releases still need CI's own macOS jobs.
  The iMac asks GitHub for work and is not a registered runner, so no pull
  request can reach it. `tools/imac/install_tests.sh` sets it up, under an
  account that cannot open anyone's files.
- **A red macOS run on `main`** files a `bug` + `P0` issue titled "macOS tests
  fail on main", or adds the run to the open one. It is a compiler bug until
  shown otherwise ([CLAUDE.md](https://github.com/pia-language/pia-lang/blob/main/CLAUDE.md)):
  whoever picks it up adds one `area: …` label, finds the commit that broke it
  (the last green macOS run on `main` is the last good one), and replaces the
  text with a minimal reproduction.
- **The moving `latest` prerelease** takes each platform's build from `main`
  when that platform's own checks pass: Linux after `bazel test (Linux
  x86_64)`, macOS after that and every macOS job. GitHub cancels a macOS shard
  it finds no machine for, and that does not hold the Linux build back. The
  release's notes give the commit each platform's build came from. A versioned
  release still needs both platforms, below.
- **To try a branch on macOS before it lands**, run the workflow by hand on it:
  `gh workflow run ci.yml --ref <branch>`.

## A release needs macOS green on its commit

The release is cut by a manual run of `ci.yml` on `main` with `release` set,
and that run tests the commit on macOS itself. Its `publish-release` job tags
and publishes only when, in that same run and on that same commit:

- every `prove (macOS arm64)` and `bazel test (macOS arm64)` shard passed, and
  `package (macOS arm64)` and `add the library (macOS arm64)` passed,
- `bazel test (Linux x86_64)` passed, with the licence audit,
- the proof benchmark gate passed, and
- `MODULE.bazel` and the Linux `piac --version` say the release's version, and
  `docs/releases/<version>.md` exists.

The keys that sign a release, and the few times a year that one is made, are
on [the release keys](release-signing.md). Until the first roots exist, a
release ships without a signed statement.

If macOS fails, nothing is tagged: fix it on `main` and run the release again.

## Checklist

1. Close or move the release's issues (the `release: …` label) and check that
   no "macOS tests fail on main" issue is open.
2. In one pull request: set `version` in `MODULE.bazel`, finish
   `docs/releases/<version>.md`, and land it through the merge queue. A minor
   release's notes grow with each feature, since `tools/docs/check.py` asks
   for every new name in them. Read them against what merged since the last
   tag, take out the paragraph that says the release is not out and the
   "(in progress)" in `mkdocs.yml`, and say in `docs/status.md` that it is
   the latest. `docs/releases/<version>.md` is also the text of the release
   on GitHub.
3. Cut it from `main`:

    ```sh
    gh workflow run ci.yml -R pia-language/pia-lang --ref main -f release=<version>
    ```

4. Read the run's checks (`python3 tools/ci/checks.py main`). When
   `publish release` is green, the release is on GitHub as `v<version>`.
5. After a minor release, in the next pull request, run
   `python3 tools/docs/check.py --write-released <version>` on the tagged
   commit. It records the names the release has in `tools/docs/released.txt`,
   so that the check asks for later ones in the notes of the release after
   it.

## Patch releases

A patch release fixes only (ADR 0118), but `main` gains features as soon as
the minor release is tagged, so a patch is never cut from `main`. Each minor
release has a branch, `release/<major>.<minor>`, made from its tag the first
time a patch is planned:

```sh
gh api repos/pia-language/pia-lang/git/refs -f ref=refs/heads/release/0.2 \
  -f sha="$(gh api repos/pia-language/pia-lang/git/ref/tags/v0.2.0 --jq .object.sha)"
```

A manual run uses the workflow file of the ref it runs on, so a new branch
first gets the commits that taught CI about `release/**` (#1649) and any CI
fix it needs, cherry-picked like the fixes below.

1. **Issues.** The patch's issues carry `release: <version>` (for example
   `release: 0.2.1`). Each one is a fix: wrong code, an unsound or failing
   proof, a crash, a performance regression, packaging or docs. None adds a
   keyword, a flag, a library function or a migration rule.
2. **Fixes land on `main` first**, through a pull request and the merge
   queue as usual. Then a second pull request into `release/0.x`
   cherry-picks the merged commit (`git cherry-pick -x <sha>`), so the
   branch only ever holds what `main` already proved. A fix that does not
   apply cleanly is adapted in that pull request and says why. A fix that
   needs a feature from `main` waits for the next minor release.
3. **Pushes to `release/**`** run the macOS tests themselves. Pull
   requests into the branch get the usual Linux checks.
4. **Cut it** with the checklist above, on the branch: the version bump and
   `docs/releases/<version>.md` go in a pull request into `release/0.x`, and
   the run is
   `gh workflow run ci.yml -R pia-language/pia-lang --ref release/0.x -f release=<version>`.
   `publish release` refuses a version outside the branch's line (0.3.1 from
   `release/0.2`).
5. **Back on `main`**, a pull request adds the same
   `docs/releases/<version>.md` and its `mkdocs.yml` line, so the published
   docs list every release.

A patch's piac identity is `<version>+<commit count>.<commit>` counted on the
branch, which is lower than `main`'s builds after the tag. Advisory ranges
([ADR 0073](adr/0073-prover-identity-abi-version-and-advisories.md)) order
builds on `main` only; how they cover a patch's builds is open (#1648).
