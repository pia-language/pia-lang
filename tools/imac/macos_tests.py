#!/usr/bin/env python3
"""Runs Pia's macOS proofs and tests on the iMac, for main and for releases.

    macos_tests.py [--dry-run]

launchd starts this every ten minutes as the user `pia-ci`
(tools/imac/install_tests.sh). Each time it does at most one thing: test one
commit that has no result yet and report it as the commit status CONTEXT, with
a link to the build's page on BuildBuddy. The commit is

- a release's, when a release run of ci.yml is going, at any hour;
- otherwise the one that main's newest macOS run tests, between NIGHT_START
  and NIGHT_LAST_START, one a night.

It never looks at pull requests, and GitHub cannot start anything here: the
iMac is not a registered runner, so a fork's pull request has nothing to aim
at. What it runs has already passed the merge queue.

It starts only when nobody has touched the keyboard or mouse for IDLE_START
seconds, and stops within half a minute of someone coming back, or at
NIGHT_END. Bazel keeps what was built and proved, so the next start goes on
from there.
"""

import datetime
import fcntl
import json
import os
import re
import signal
import subprocess
import sys
import time
import urllib.request
import uuid

REPO = "pia-language/pia-lang"
CONTEXT = "macOS tests (iMac)"
# ci.yml's run-names, as in tools/ci/macos_main.py.
MAIN_TITLE = "macOS on main"
RELEASE_TITLE = "Release "

NIGHT_START = datetime.time(23, 0)
NIGHT_LAST_START = datetime.time(6, 0)
NIGHT_END = datetime.time(9, 30)
IDLE_START = 15 * 60
IDLE_STOP = 60
WATCH_SECS = 30
# kern.memorystatus_vm_pressure_level: 1 normal, 2 warning, 4 critical.
PRESSURE_CRITICAL = 4

HOME = os.path.expanduser("~")
CLONE = os.path.join(HOME, "pia-lang")
STATE = os.path.join(HOME, "state")
SECRETS = os.path.join(HOME, ".config", "pia-ci.json")


def between(now, start, end):
    """Whether a time of day is in [start, end), which may span midnight."""
    return start <= now < end if start <= end else now >= start or now < end


def night_of(now):
    """The date the night of `now` began: 2 AM on the 5th is the 4th's."""
    return (now - datetime.timedelta(hours=12)).date().isoformat()


def choose(runs, now, tested, last_night):
    """(kind, sha) to test, or None. `runs` are ci.yml's dispatched runs,
    newest first; `tested(sha)` says whether a commit has a result; and
    `last_night` is the night on which main last got one."""
    for run in runs:
        release = run["display_title"].startswith(RELEASE_TITLE)
        if release and run["status"] != "completed" and not tested(run["head_sha"]):
            return ("release", run["head_sha"])
    if not between(now.time(), NIGHT_START, NIGHT_LAST_START) or last_night == night_of(now):
        return None
    for run in runs:
        if run["display_title"] == MAIN_TITLE and run["head_branch"] == "main":
            return None if tested(run["head_sha"]) else ("main", run["head_sha"])
    return None


def must_stop(kind, now, idle):
    """Why a run that is going must stop now, or None."""
    if idle < IDLE_STOP:
        return "someone is using the iMac"
    if kind == "main" and not between(now.time(), NIGHT_START, NIGHT_END):
        return "the night is over"
    return None


def parse_idle(ioreg):
    """Seconds since the last key press or mouse move, from ioreg's text."""
    found = re.search(r'"HIDIdleTime" = (\d+)', ioreg)
    if not found:
        raise RuntimeError("ioreg gives no HIDIdleTime")
    return int(found.group(1)) / 1e9


def out(*cmd):
    return subprocess.run(cmd, check=True, text=True, capture_output=True).stdout


def idle_seconds():
    return parse_idle(out("/usr/sbin/ioreg", "-c", "IOHIDSystem", "-d", "4", "-r"))


def pressure():
    return int(out("/usr/sbin/sysctl", "-n", "kern.memorystatus_vm_pressure_level"))


def api(path, token, body=None):
    request = urllib.request.Request(
        f"https://api.github.com/repos/{REPO}/{path}",
        data=json.dumps(body).encode() if body is not None else None,
        headers={"Accept": "application/vnd.github+json",
                 "Authorization": f"Bearer {token}",
                 "User-Agent": "macos-tests"})
    with urllib.request.urlopen(request, timeout=60) as reply:
        return json.load(reply)


def result(statuses):
    """The final state among a commit's statuses, newest first, or None."""
    for status in statuses:
        if status["context"] == CONTEXT and status["state"] in ("success", "failure"):
            return status["state"]
    return None


def say(text):
    print(f"{datetime.datetime.now():%Y-%m-%d %H:%M:%S} {text}", flush=True)


def write_bazelrc(key):
    lines = ["build --jobs=6",
             "build --local_resources=cpu=6",
             "build --local_resources=memory=HOST_RAM*.4",
             "test --local_test_jobs=6",
             "test --test_env=PIA_JOBS=2",
             "build --experimental_disk_cache_gc_max_size=30G"]
    if key:
        # The results page, and what CI's macOS jobs already built where it
        # matches. Nothing is uploaded to the cache: this Xcode is not theirs.
        lines += ["common --config=buildbuddy",
                  "common --remote_upload_local_results=false",
                  f"common --remote_header=x-buildbuddy-api-key={key}",
                  "common --build_metadata=ROLE=IMAC"]
    path = os.path.join(CLONE, "user.bazelrc")
    with open(os.open(path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600), "w") as f:
        f.write("\n".join(lines) + "\n")


def checkout(sha):
    git = ("/usr/bin/git", "-C", CLONE)
    # Release branches are fetched too; tags are what piac's version counts from.
    subprocess.run([*git, "fetch", "--quiet", "--tags", "--force", "origin"], check=True)
    subprocess.run([*git, "checkout", "--quiet", "--force", "--detach", sha], check=True)
    subprocess.run([*git, "clean", "-fdq", "-e", "user.bazelrc"], check=True)
    # The next start runs main's version of this script.
    newest = subprocess.run([*git, "show", "origin/main:tools/imac/macos_tests.py"],
                            text=True, capture_output=True)
    if newest.returncode == 0 and newest.stdout:
        me = os.path.join(HOME, "macos_tests.py")
        with open(me + ".new", "w") as f:
            f.write(newest.stdout)
        os.replace(me + ".new", me)


def watched(kind, cmd, log):
    """Runs cmd in a process group of its own. (exit code, None), or
    (None, why) if it had to be stopped."""
    child = subprocess.Popen(cmd, cwd=CLONE, stdout=log, stderr=log, start_new_session=True)
    while True:
        try:
            return child.wait(timeout=WATCH_SECS), None
        except subprocess.TimeoutExpired:
            why = must_stop(kind, datetime.datetime.now(), idle_seconds())
        if why:
            os.killpg(child.pid, signal.SIGINT)
            try:
                child.wait(timeout=60)
            except subprocess.TimeoutExpired:
                os.killpg(child.pid, signal.SIGKILL)
                child.wait()
            # Bazel's server outlives its client, holds about a gigabyte, and
            # finishes the actions it started unless it goes too.
            subprocess.run(["bazelq", "shutdown"], cwd=CLONE, timeout=120, check=False)
            return None, why


def test(kind, sha, secrets):
    invocation = str(uuid.uuid4())
    keyed = bool(secrets.get("buildbuddy"))
    url = (f"https://app.buildbuddy.io/invocation/{invocation}" if keyed
           else f"https://github.com/{REPO}/commit/{sha}")

    def report(state, description):
        say(f"{sha[:9]} {state}: {description}")
        api(f"statuses/{sha}", secrets["github"],
            {"state": state, "context": CONTEXT, "description": description[:140], "target_url": url})

    checkout(sha)
    write_bazelrc(secrets.get("buildbuddy"))
    report("pending", f"Testing {kind} on the iMac")
    start = time.time()
    with open(os.path.join(STATE, f"{sha[:12]}.log"), "a") as log:
        steps = [("proofs and tests", ["bazelq", "test", "--config=ci", "--keep_going",
                                       f"--invocation_id={invocation}", "//..."])]
        # A release branch may be older than this script.
        if os.path.exists(os.path.join(CLONE, "tools/ci/macos_shipped.sh")):
            steps.append(("lldb and release link checks",
                          ["bazelq", "--exec", "--", "sh", "tools/ci/macos_shipped.sh",
                           os.path.join(HOME, "scratch")]))
        for name, cmd in steps:
            code, why = watched(kind, ["/usr/bin/caffeinate", "-i", "/usr/bin/nice", "-n", "10", *cmd], log)
            if why:
                report("pending", f"Paused: {why}. It goes on when the iMac is next free.")
                return
            minutes = round((time.time() - start) / 60)
            # Bazel's 1 and 3 are a build or a test that failed. Others, such
            # as an unreachable cache or no memory, say nothing about main.
            if code not in (0, 1, 3):
                report("error", f"Could not finish the {name} (exit {code}); it will be tried again")
                return
            if code:
                report("failure", f"The {name} failed after {minutes} min")
                break
        else:
            report("success", f"{' and '.join(name for name, _ in steps)} passed in {minutes} min")
    if kind == "main":
        with open(os.path.join(STATE, "last-night"), "w") as f:
            f.write(night_of(datetime.datetime.now()))


def main():
    dry = "--dry-run" in sys.argv[1:]
    os.makedirs(STATE, exist_ok=True)
    lock = open(os.path.join(STATE, "lock"), "w")
    try:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        return  # a run is going
    idle, level = idle_seconds(), pressure()
    if not dry and (idle < IDLE_START or level >= PRESSURE_CRITICAL):
        return
    with open(SECRETS) as f:
        secrets = json.load(f)
    token = secrets["github"]
    try:
        with open(os.path.join(STATE, "last-night")) as f:
            last_night = f.read().strip()
    except OSError:
        last_night = None
    runs = api("actions/workflows/ci.yml/runs?event=workflow_dispatch&per_page=100", token)["workflow_runs"]
    picked = choose(runs, datetime.datetime.now(),
                    lambda sha: result(api(f"commits/{sha}/statuses?per_page=100", token)) is not None,
                    last_night)
    if dry:
        say(f"idle {idle:.0f} s, memory pressure {level}, would test {picked}")
    elif picked:
        test(*picked, secrets)


if __name__ == "__main__":
    main()
