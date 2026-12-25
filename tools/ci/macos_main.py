#!/usr/bin/env python3
"""Tests main on macOS one commit at a time, until every job got a machine.

    python3 tools/ci/macos_main.py [--dry-run]

GitHub gives up on a macOS job it finds no machine for within about 15
minutes and marks it cancelled ("The job was not acquired by Runner of type
hosted"). In December 2026 that was one job in three, so of eight macOS jobs
some were nearly always lost, and no run finished. The next push then tested
another commit from the start.

.github/workflows/macos.yml runs this script on every push to main, when any
CI run ends, and on a schedule. Each time it does at most one thing for main:

- nothing, while a macOS run (ci.yml, dispatched with `macos` set) is going;
- re-run what that run lost, if machines are all it lacked. GitHub re-runs
  the jobs that did not pass and those that wait for them, and keeps the
  others' results, so each attempt has fewer jobs left to find a machine for;
- otherwise start a run on main's newest commit, if it has not had one.

A run in which any job failed, timed out or was cancelled by hand is never
re-run, and one is attempted at most MAX_ATTEMPTS times. A release's run
(dispatched with `release` set) gets the same re-runs, and while one is going
no work starts for main, so that the two do not compete for machines.
"""

import json
import os
import subprocess
import sys

MAX_ATTEMPTS = 8
# ci.yml's run-name for the runs it dispatches.
MAIN_TITLE = "macOS on main"
RELEASE_TITLE = "Release "
LOST = "not acquired by Runner"


def gh(*args):
    done = subprocess.run(["gh", "api", *args], text=True, capture_output=True)
    if done.returncode != 0:
        raise RuntimeError(f"gh api {' '.join(args[:3])}: {done.stderr.strip()}")
    return json.loads(done.stdout) if done.stdout.strip() else None


def verdict(jobs, annotations):
    """What a completed run's newest attempt came to: `passed`, `failed`, or
    `lost` when jobs without a machine are all that went wrong. `annotations`
    gives a job's messages."""
    # A published release is done, whatever its macOS benchmark, which gates
    # nothing, came to.
    if any(job["name"] == "publish release" and job["conclusion"] == "success" for job in jobs):
        return "passed"
    lost = False
    for job in jobs:
        if job["conclusion"] in ("success", "skipped", "neutral"):
            continue
        if job["conclusion"] == "cancelled" and any(LOST in m for m in annotations(job)):
            lost = True
        else:
            return "failed"
    return "lost" if lost else "passed"


def decide(runs, head, judge):
    """(action, run id, why) from ci.yml's dispatched runs, newest first,
    and main's newest commit. `judge` gives a completed run's verdict."""
    def retriable(run):
        return judge(run) == "lost" and run["run_attempt"] < MAX_ATTEMPTS

    releases = [r for r in runs if r["display_title"].startswith(RELEASE_TITLE)
                or r["head_branch"].startswith("release/")]
    going = next((r for r in releases if r["status"] != "completed"), None)
    if going:
        return ("wait", None, f"release run {going['id']} is going")
    # Only the newest: an older try at a release has been given up on.
    release = releases[0] if releases else None
    if release and release["display_title"].startswith(RELEASE_TITLE) and retriable(release):
        return ("rerun", release["id"], f"{release['display_title']} lost jobs to missing machines "
                                        f"(attempt {release['run_attempt']})")

    last = next((r for r in runs if r["display_title"] == MAIN_TITLE and r["head_branch"] == "main"), None)
    if last and last["status"] != "completed":
        return ("wait", None, f"run {last['id']} is testing {last['head_sha'][:9]}")
    if last and retriable(last):
        return ("rerun", last["id"], f"{last['head_sha'][:9]} lost jobs to missing machines "
                                     f"(attempt {last['run_attempt']})")
    if last and last["head_sha"] == head:
        return ("wait", None, f"{head[:9]} is the newest commit and has had its run, {last['id']}")
    return ("start", None, f"{head[:9]} has not been tested on macOS")


def main():
    repo = f"repos/{os.environ.get('GITHUB_REPOSITORY', 'pia-language/pia-lang')}"
    dry = "--dry-run" in sys.argv[1:]

    def annotations(job):
        return [a["message"] for a in gh(f"{repo}/check-runs/{job['id']}/annotations")]

    def judge(run):
        jobs = gh(f"{repo}/actions/runs/{run['id']}/jobs?filter=latest&per_page=100")["jobs"]
        found = verdict(jobs, annotations)
        print(f"run {run['id']} attempt {run['run_attempt']}: {found}")
        if found == "lost" and run["run_attempt"] >= MAX_ATTEMPTS:
            print(f"::warning::run {run['id']} still lacks macOS machines after {MAX_ATTEMPTS} attempts")
        return found

    runs = gh(f"{repo}/actions/workflows/ci.yml/runs?event=workflow_dispatch&per_page=100")["workflow_runs"]
    head = gh(f"{repo}/commits/main")["sha"]
    action, run, why = decide(runs, head, judge)
    print(f"{action}: {why}")
    if dry:
        return
    if action == "rerun":
        gh("-X", "POST", f"{repo}/actions/runs/{run}/rerun-failed-jobs")
    elif action == "start":
        gh("-X", "POST", f"{repo}/actions/workflows/ci.yml/dispatches",
           "-f", "ref=main", "-f", "inputs[macos]=true")


if __name__ == "__main__":
    main()
