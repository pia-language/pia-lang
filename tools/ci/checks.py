#!/usr/bin/env python3
"""Summarises a branch's CI in a few lines: each check, and for a failure,
the lines of its log that say what failed.

Usage: python3 tools/ci/checks.py [<branch> | <pr number>] [--all] [--gate] [--log N]

With no argument it reads the current branch. It prints one line per check
run on the branch's newest commit (pending ones too), then, for each failed
check, the log lines that name the failure: Bazel's FAILED and `//target
FAILED in` lines, FileCheck's `error:` and the line after it, proof_bench's
regressions, the quality gate's `gate:` lines, and, when none of those
match, the log's last 20 lines. `--log N` keeps up to N such lines per check
(default 40); `--all` lists the passed checks too. `--gate` prints the
quality gate's `gate:` lines (failures, accepted regressions, totals,
reshuffles) even when it passed, so a PR's Performance line can be copied
from it (ADR 0099).

It reads GitHub's REST API through `gh api` and needs nothing else, so a
session can tell in seconds why a push went red without opening the logs.
The merge gate is `bazel test (Linux x86_64)` and `proof benchmark (Linux)`
(CLAUDE.md). Pull requests have no macOS jobs: macOS is tested on main after
commits land, and `python3 tools/ci/checks.py main` reports those runs.
"""

import json
import re
import subprocess
import sys

REPO = "pia-language/pia-lang"

# What a failure looks like in each kind of log, most specific first.
PATTERNS = [
    r"^FAILED: ",                       # lit: the RUN line that failed
    r"//\S+\s+(FAILED|TIMEOUT|NO STATUS)",  # Bazel's per-target summary
    r"^ERROR: ",                        # Bazel build errors
    r"error: ",                         # compilers, FileCheck
    r"^\S+:\d+:\d+: (error|warning): ", # file:line:col diagnostics
    r"^gate: ",                        # the quality gate (tools/bench/gate.py)
    r"proof_bench: regression",        # a shard's own report
    r"^::error",                        # workflow annotations
    r"^(skills|docs|codemap|migrate): ", # the pure-Python checks
    r"^[+-](?![+-])",                  # clang-format's diff
    r"Traceback|AssertionError",
]
FAILURE = re.compile("|".join(PATTERNS))
TIMESTAMP = re.compile(r"^\d{4}-\d\d-\d\dT[\d:.]+Z ")


def gh(path, raw=False):
    out = subprocess.run(["gh", "api", path], check=True, capture_output=True,
                         text=True).stdout
    return out if raw else json.loads(out)


def head_sha(target):
    if target.isdigit():
        return gh(f"repos/{REPO}/pulls/{target}")["head"]["sha"]
    return gh(f"repos/{REPO}/commits/{target}")["sha"]


def failure_lines(job_id, limit):
    try:
        log = gh(f"repos/{REPO}/actions/jobs/{job_id}/logs", raw=True)
    except subprocess.CalledProcessError:
        return ["(log not available yet)"]
    lines, keep_next = [], False
    for raw in log.splitlines():
        line = TIMESTAMP.sub("", raw).rstrip()
        if keep_next and line:
            lines.append("    " + line)
            keep_next = False
        if FAILURE.search(line) and "##[" not in line:
            lines.append(line)
            # FileCheck's message is on the line after `error:`.
            keep_next = "error: " in line and "CHECK" in line
    if not lines:
        # A check with a message of its own: the end of its log says it.
        tail = [TIMESTAMP.sub("", l).rstrip() for l in log.splitlines()]
        lines = [l for l in tail if l and "##[" not in l][-20:]
    # A message repeated by the summary at the end of a Bazel run adds nothing.
    seen, unique = set(), []
    for line in lines:
        if line not in seen:
            seen.add(line)
            unique.append(line)
    if len(unique) > limit:
        unique = unique[:limit] + [f"... {len(unique) - limit} more"]
    return unique


def gate_lines(runs):
    """The `gate:` lines of the quality gate's log, which tools/bench/gate.py
    prints, whatever its result."""
    for run in runs:
        if run["name"] == "proof benchmark (Linux)" and run["conclusion"]:
            try:
                log = gh(f"repos/{REPO}/actions/jobs/{run['id']}/logs", raw=True)
            except subprocess.CalledProcessError:
                return ["(log not available yet)"]
            lines = [TIMESTAMP.sub("", l).rstrip() for l in log.splitlines()]
            found = [l for l in lines if l.startswith("gate: ")]
            return found or ["(the gate did not run: nothing it measures changed)"]
    return ["(the quality gate has not finished)"]


def main():
    args = sys.argv[1:]
    show_gate = "--gate" in args
    args = [a for a in args if a != "--gate"]
    show_all = "--all" in args
    limit = 40
    if "--log" in args:
        limit = int(args[args.index("--log") + 1])
        del args[args.index("--log"):args.index("--log") + 2]
    args = [a for a in args if a != "--all"]
    target = args[0] if args else subprocess.run(
        ["git", "branch", "--show-current"], check=True, capture_output=True,
        text=True).stdout.strip()
    sha = head_sha(target)
    runs = gh(f"repos/{REPO}/commits/{sha}/check-runs?per_page=100")["check_runs"]
    print(f"{target} at {sha[:12]}: {len(runs)} checks")
    failed = []
    for run in sorted(runs, key=lambda r: r["name"]):
        state = run["conclusion"] or run["status"]
        if state == "failure":
            failed.append(run)
        if show_all or state not in ("success", "skipped", "neutral"):
            print(f"  {state:12} {run['name']}")
    if show_gate:
        print("\n== quality gate")
        for line in gate_lines(runs):
            print("  " + line)
    if not failed:
        passed = sum(r["conclusion"] == "success" for r in runs)
        pending = sum(r["conclusion"] is None for r in runs)
        print(f"  no failures ({passed} passed, {pending} still running)")
        return 0
    for run in failed:
        print(f"\n== {run['name']} ({run['html_url']})")
        for line in failure_lines(run["id"], limit):
            print("  " + line)
    return 1


if __name__ == "__main__":
    sys.exit(main())
