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
re-run, and one is attempted at most MAX_ATTEMPTS times. When a macOS job of
main's last run failed, this also files "macOS tests fail on main", or adds
the run to it, unless an issue already names the run: ci.yml's `file macOS
regression` job does that too, but GitHub skips it when a job it waits for
lost its machine, even under always() (#2158). A release's run
(dispatched with `release` set) gets the same re-runs, and while one is going
no work starts for main, so that the two do not compete for machines.

The nightly run's arm64 benchmark gets re-runs too, whatever main's run is
doing: one job at a time, with the jobs that wait for it, so that a Linux job
that failed the same night is not run again.
"""

import json
import re
import os
import subprocess
import sys

MAX_ATTEMPTS = 8
# ci.yml's run-name for the runs it dispatches.
MAIN_TITLE = "macOS on main"
RELEASE_TITLE = "Release "
LOST = "not acquired by Runner"
# The macOS jobs whose failure is a regression on main, as ci.yml names them.
MACOS_JOB = re.compile(r"^(prove|bazel test|package|add the library) \(macOS")
REGRESSION_TITLE = "macOS tests fail on main"
# The nightly run's macOS jobs, as ci.yml names them.
NIGHTLY_JOB = re.compile(r"^(build piac for the benchmark|proof benchmark) \(macOS")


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
        if lost_machine(job, annotations):
            lost = True
        else:
            return "failed"
    return "lost" if lost else "passed"


def lost_machine(job, annotations):
    return job["conclusion"] == "cancelled" and any(LOST in m for m in annotations(job))


def nightly_job(runs, jobs_of, annotations):
    """The macOS job to re-run in the newest nightly run, which is the only one
    the ratchet still wants, or None. `runs` are ci.yml's scheduled ones,
    newest first."""
    last = runs[0] if runs else None
    if not last or last["status"] != "completed" or last["run_attempt"] >= MAX_ATTEMPTS:
        return None
    return next((job for job in jobs_of(last)
                 if NIGHTLY_JOB.match(job["name"]) and lost_machine(job, annotations)), None)


def failed_macos(jobs):
    """The names of the macOS jobs that failed, of a run's newest attempt."""
    return [job["name"] for job in jobs
            if job["conclusion"] == "failure" and MACOS_JOB.match(job["name"])]


def to_file(runs, failed, named):
    """main's last macOS run, if it is done, a macOS job of it failed, and no
    issue names it yet; else None. `failed` gives a run's failed macOS jobs,
    `named` whether an issue already names a run."""
    last = next((r for r in runs if r["display_title"] == MAIN_TITLE and r["head_branch"] == "main"), None)
    if not last or last["status"] != "completed" or not failed(last) or named(last):
        return None
    return last


def release_going(runs):
    """The release run that has not finished, or None."""
    return next((r for r in runs if is_release(r) and r["status"] != "completed"), None)


def is_release(run):
    return run["display_title"].startswith(RELEASE_TITLE) or run["head_branch"].startswith("release/")


def decide(runs, head, judge):
    """(action, run id, why) from ci.yml's dispatched runs, newest first,
    and main's newest commit. `judge` gives a completed run's verdict."""
    def retriable(run):
        return judge(run) == "lost" and run["run_attempt"] < MAX_ATTEMPTS

    releases = [r for r in runs if is_release(r)]
    going = release_going(runs)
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

    seen = {}

    def jobs_of(run):
        if run["id"] not in seen:
            seen[run["id"]] = gh(f"{repo}/actions/runs/{run['id']}/jobs?filter=latest&per_page=100")["jobs"]
        return seen[run["id"]]

    def named(run):
        # The issue as filed and its comments both give the run's address.
        key = f"/actions/runs/{run['id']}"
        issues = gh(f"{repo}/issues?labels=bug&state=all&sort=updated&per_page=50")
        for issue in issues:
            if issue["title"] != REGRESSION_TITLE or "pull_request" in issue:
                continue
            if key in (issue["body"] or ""):
                return True
            if any(key in (c["body"] or "") for c in gh(f"{repo}/issues/{issue['number']}/comments?per_page=100")):
                return True
        return False

    def judge(run):
        jobs = jobs_of(run)
        found = verdict(jobs, annotations)
        print(f"run {run['id']} attempt {run['run_attempt']}: {found}")
        if found == "lost" and run["run_attempt"] >= MAX_ATTEMPTS:
            print(f"::warning::run {run['id']} still lacks macOS machines after {MAX_ATTEMPTS} attempts")
        return found

    runs = gh(f"{repo}/actions/workflows/ci.yml/runs?event=workflow_dispatch&per_page=100")["workflow_runs"]
    head = gh(f"{repo}/commits/main")["sha"]
    action, run, why = decide(runs, head, judge)
    print(f"{action}: {why}")
    failed = to_file(runs, lambda r: failed_macos(jobs_of(r)), named)
    if failed:
        print(f"file: run {failed['id']} failed {', '.join(failed_macos(jobs_of(failed)))}, "
              "and no issue names it")
    nights = gh(f"{repo}/actions/workflows/ci.yml/runs?event=schedule&branch=main&per_page=1")["workflow_runs"]
    night = None if release_going(runs) else nightly_job(nights, jobs_of, annotations)
    if night:
        print(f"rerun: '{night['name']}' of the nightly run {nights[0]['id']} found no machine "
              f"(attempt {nights[0]['run_attempt']})")
    if dry:
        return
    if night:
        gh("-X", "POST", f"{repo}/actions/jobs/{night['id']}/rerun")
    if failed:
        url = f"https://github.com/{repo.removeprefix('repos/')}/actions/runs/{failed['id']}"
        subprocess.run(["sh", os.path.join(os.path.dirname(os.path.abspath(__file__)), "file_macos_regression.sh"),
                        failed["head_sha"], f"macOS on main, attempt {failed['run_attempt']}", url],
                       check=True, env={**os.environ, "GH_REPO": repo.removeprefix("repos/")})
    if action == "rerun":
        gh("-X", "POST", f"{repo}/actions/runs/{run}/rerun-failed-jobs")
    elif action == "start":
        gh("-X", "POST", f"{repo}/actions/workflows/ci.yml/dispatches",
           "-f", "ref=main", "-f", "inputs[macos]=true")


if __name__ == "__main__":
    main()
