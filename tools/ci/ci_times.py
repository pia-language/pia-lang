#!/usr/bin/env python3
"""Collects how long CI takes, for the build and CI dashboard.

Usage: python3 tools/ci/ci_times.py [--days N] [--out ci_times.json]
                                    [--cache DIR] [--jobs N]

It reads GitHub's REST API through `gh api` (nothing else is needed) and
writes one JSON file with:

- `runs`: every run of the CI workflow in the last N days (default 14):
  its event, branch, conclusion and times, and each job's queue wait
  (created to started), run time, runner, and its steps' times.
- `prs`: every pull request merged in that window: when it was opened, when
  it was last added to the merge queue, and when it merged.
- `summary`: medians and 90th percentiles per job and step, per event, and
  per day, which is what the dashboard draws.

With `--dashboard DIR` it also writes the CSV files the dashboard reads
(daily.csv, jobs.csv, steps.csv, shards.csv, queue.csv), with days in
Sydney time.

A finished run's jobs never change, so with `--cache DIR` they are kept
there and a refresh fetches only new runs: a two-week refresh then takes
seconds rather than minutes.
"""

import argparse
import concurrent.futures
import datetime as dt
import json
import os
import statistics
import subprocess
import sys

REPO = "pia-language/pia-lang"
WORKFLOW = "ci.yml"


def gh(path):
    out = subprocess.run(["gh", "api", path], check=True, capture_output=True,
                         text=True).stdout
    return json.loads(out)


def ts(s):
    if not s:
        return None
    return dt.datetime.strptime(s, "%Y-%m-%dT%H:%M:%SZ").replace(
        tzinfo=dt.timezone.utc)


def secs(a, b):
    a, b = ts(a), ts(b)
    if a is None or b is None:
        return None
    return max(0, int((b - a).total_seconds()))


def list_runs(since):
    # The API returns at most 1,000 runs for one query, so ask day by day.
    runs = []
    day = dt.date.fromisoformat(since)
    today = dt.datetime.now(dt.timezone.utc).date()
    while day <= today:
        page = 1
        while True:
            data = gh(f"repos/{REPO}/actions/workflows/{WORKFLOW}/runs"
                      f"?per_page=100&page={page}&created={day.isoformat()}")
            runs += data["workflow_runs"]
            if len(data["workflow_runs"]) < 100:
                break
            page += 1
        day += dt.timedelta(days=1)
    return runs


def jobs_of(run, cache):
    path = os.path.join(cache, f"{run['id']}-{run['run_attempt']}.json") \
        if cache else None
    if path and os.path.exists(path):
        with open(path) as f:
            return json.load(f)
    jobs, page = [], 1
    while True:
        data = gh(f"repos/{REPO}/actions/runs/{run['id']}/jobs"
                  f"?per_page=100&page={page}")
        jobs += data["jobs"]
        if len(data["jobs"]) < 100:
            break
        page += 1
    slim = [{
        "name": j["name"],
        "conclusion": j["conclusion"],
        "created": j["created_at"],
        "started": j["started_at"],
        "completed": j["completed_at"],
        "runner": j.get("runner_name"),
        "labels": j.get("labels", []),
        "steps": [{"name": s["name"], "conclusion": s["conclusion"],
                   "secs": secs(s.get("started_at"), s.get("completed_at"))}
                  for s in j.get("steps", [])
                  if s.get("conclusion") not in (None, "skipped")],
    } for j in jobs]
    if path and run["status"] == "completed":
        with open(path, "w") as f:
            json.dump(slim, f)
    return slim


def merged_prs(since):
    prs, page = [], 1
    while True:
        data = gh(f"repos/{REPO}/pulls?state=closed&sort=updated"
                  f"&direction=desc&per_page=100&page={page}")
        for p in data:
            if p["merged_at"] and p["merged_at"] >= since:
                prs.append(p)
        if len(data) < 100 or data[-1]["updated_at"] < since:
            return prs
        page += 1


def queue_times(pr):
    """The last time the PR entered the merge queue, from its timeline."""
    added, page = None, 1
    while True:
        data = gh(f"repos/{REPO}/issues/{pr['number']}/timeline"
                  f"?per_page=100&page={page}")
        for e in data:
            if e.get("event") == "added_to_merge_queue":
                added = e["created_at"]
            if e.get("event") == "ready_for_review":
                pr["_ready"] = e["created_at"]
        if len(data) < 100:
            break
        page += 1
    return {
        "number": pr["number"],
        "title": pr["title"],
        "created": pr["created_at"],
        "ready": pr.get("_ready"),
        "queued": added,
        "merged": pr["merged_at"],
    }


def pct(xs, q):
    xs = sorted(x for x in xs if x is not None)
    if not xs:
        return None
    k = (len(xs) - 1) * q
    lo = int(k)
    hi = min(lo + 1, len(xs) - 1)
    return round(xs[lo] + (xs[hi] - xs[lo]) * (k - lo))


def stats(xs):
    xs = [x for x in xs if x is not None]
    return {"n": len(xs), "p50": pct(xs, 0.5), "p90": pct(xs, 0.9),
            "max": max(xs) if xs else None,
            "sum": sum(xs) if xs else 0}


def job_key(name):
    # Matrix shards share a row: "proof benchmark (Linux, shard 2/3)".
    if "shard" in name:
        return name.split(", shard")[0].split(" shard")[0] + " shards)"
    return name


def summarise(runs, prs):
    by_job, by_step, by_event, by_day = {}, {}, {}, {}
    minutes = {"linux": 0, "macos": 0}
    for r in runs:
        jobs = [j for j in r["jobs"] if j["started"] and j["completed"]]
        day = r["created"][:10]
        if r["conclusion"] == "success" and jobs:
            wall = secs(r["created"], max(j["completed"] for j in jobs))
            by_event.setdefault(r["event"], []).append(wall)
            by_day.setdefault(day, {}).setdefault(r["event"], []).append(wall)
        for j in jobs:
            run_s = secs(j["started"], j["completed"])
            wait_s = secs(j["created"], j["started"])
            if run_s is None:
                continue
            os_ = "macos" if any("macos" in lab for lab in j["labels"]) \
                else "linux"
            minutes[os_] += run_s / 60
            if j["conclusion"] != "success" or run_s < 5:
                continue
            k = job_key(j["name"])
            e = by_job.setdefault(k, {"run": [], "wait": [], "events": {}})
            e["run"].append(run_s)
            e["wait"].append(wait_s)
            e["events"].setdefault(r["event"], []).append(run_s)
            for s in j["steps"]:
                if s["secs"] is None:
                    continue
                by_step.setdefault(k, {}).setdefault(s["name"], []).append(
                    s["secs"])
    queue = [secs(p["queued"], p["merged"]) for p in prs if p["queued"]]
    open_to_merge = [secs(p["created"], p["merged"]) for p in prs]
    return {
        "jobs": {k: {"run": stats(v["run"]), "wait": stats(v["wait"]),
                     "events": {e: stats(x) for e, x in v["events"].items()}}
                 for k, v in by_job.items()},
        "steps": {k: {s: stats(x) for s, x in v.items()}
                  for k, v in by_step.items()},
        "events": {e: stats(x) for e, x in by_event.items()},
        "days": {d: {e: stats(x) for e, x in v.items()}
                 for d, v in sorted(by_day.items())},
        "runner_minutes": {k: round(v) for k, v in minutes.items()},
        "conclusions": {c: sum(1 for r in runs if r["conclusion"] == c)
                        for c in {r["conclusion"] for r in runs}},
        "queue_to_merge": stats(queue),
        "open_to_merge": stats(open_to_merge),
    }


SYDNEY = dt.timezone(dt.timedelta(hours=11))  # AEDT; days only need to be close


def sydney_day(s):
    return ts(s).astimezone(SYDNEY).strftime("%Y-%m-%d")


def mins(x):
    return "" if x is None else f"{x / 60:.1f}"


def write_csv(path, header, rows):
    import csv
    with open(path, "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(header)
        w.writerows(rows)


GATE = "proof benchmark (Linux)"
LINUX = "bazel test (Linux x86_64)"
# The macOS tests run in shards, "bazel test (macOS arm64, shard K/N)".
MACOS = "bazel test (macOS arm64"


def dashboard(out_dir, runs, prs, since_layout):
    """The dashboard's CSV files. `since_layout` is when the current job
    layout began, for the per-shard and per-step tables."""
    os.makedirs(out_dir, exist_ok=True)
    days = {}

    def day(d):
        return days.setdefault(d, {k: [] for k in (
            "gate", "checks", "build", "test", "shard", "mac_wait", "mac_run",
            "queue")} | {"merged": 0, "cancelled": 0, "runs": 0,
                         "linux_min": 0.0, "macos_min": 0.0})

    for r in runs:
        e = day(sydney_day(r["created"]))
        e["runs"] += 1
        if r["conclusion"] == "cancelled":
            e["cancelled"] += 1
        jobs = [j for j in r["jobs"] if j["started"] and j["completed"]]
        for j in jobs:
            run_s = secs(j["started"], j["completed"])
            mac = any("macos" in lab for lab in j["labels"])
            e["macos_min" if mac else "linux_min"] += run_s / 60
            if j["conclusion"] != "success":
                continue
            if j["name"] == LINUX:
                for s in j["steps"]:
                    if s["name"] == "Build":
                        e["build"].append(s["secs"])
                    if s["name"] == "Test":
                        e["test"].append(s["secs"])
            if j["name"].startswith(MACOS):
                e["mac_wait"].append(secs(j["created"], j["started"]))
                e["mac_run"].append(run_s)
        if r["event"] != "pull_request" or r["conclusion"] != "success":
            continue
        gate = [j for j in jobs if j["name"] == GATE]
        if not gate:
            continue
        e["gate"].append(secs(r["created"], gate[0]["completed"]))
        e["checks"].append(secs(r["created"], max(j["completed"] for j in jobs)))
        sh = [secs(j["started"], j["completed"]) for j in jobs
              if "shard" in j["name"] and "Linux" in j["name"]
              and j["conclusion"] == "success"]
        if sh and max(sh) >= 30:
            e["shard"].append(max(sh))
    for p in prs:
        e = day(sydney_day(p["merged"]))
        e["merged"] += 1
        if p["queued"]:
            e["queue"].append(secs(p["queued"], p["merged"]))
    rows = []
    for d in sorted(days):
        e = days[d]
        rows.append([d, e["runs"], e["cancelled"], len(e["gate"]),
                     mins(pct(e["gate"], .5)), mins(pct(e["gate"], .9)),
                     mins(pct(e["checks"], .5)),
                     mins(pct(e["build"], .5)), mins(pct(e["build"], .9)),
                     mins(pct(e["test"], .5)), mins(pct(e["shard"], .5)),
                     mins(pct(e["mac_wait"], .5)), mins(pct(e["mac_wait"], .9)),
                     mins(pct(e["mac_run"], .5)), mins(pct(e["queue"], .5)),
                     e["merged"], round(e["linux_min"]), round(e["macos_min"])])
    write_csv(os.path.join(out_dir, "daily.csv"),
              ["day", "runs", "cancelled", "pr_runs", "gate_p50", "gate_p90",
               "checks_p50", "build_p50", "build_p90", "test_p50",
               "slowest_shard_p50", "macos_wait_p50", "macos_wait_p90",
               "macos_run_p50", "queue_p50", "merged", "linux_minutes",
               "macos_minutes"], rows)

    # Jobs and steps, in the current layout only.
    recent = [r for r in runs if r["created"] >= since_layout]
    jobs, steps, shards = {}, {}, {}
    for r in recent:
        for j in r["jobs"]:
            if j["conclusion"] != "success" or not j["started"] \
                    or not j["completed"] or "${{" in j["name"]:
                continue
            run_s = secs(j["started"], j["completed"])
            if run_s < 5:
                continue
            k = job_key(j["name"])
            e = jobs.setdefault(k, {"run": [], "wait": []})
            e["run"].append(run_s)
            e["wait"].append(secs(j["created"], j["started"]))
            if "shard" in j["name"]:
                shards.setdefault(j["name"], []).append(run_s)
            for s in j["steps"]:
                if s["secs"] is not None:
                    steps.setdefault((k, s["name"]), []).append(s["secs"])
    write_csv(os.path.join(out_dir, "jobs.csv"),
              ["job", "runs", "run_p50", "run_p90", "wait_p50", "wait_p90",
               "wait_max", "gates"],
              sorted(([k, len(v["run"]), mins(pct(v["run"], .5)),
                       mins(pct(v["run"], .9)), mins(pct(v["wait"], .5)),
                       mins(pct(v["wait"], .9)), mins(max(v["wait"])),
                       "yes" if k in (LINUX, GATE, "proof benchmark (Linux shards)")
                       else "no"]
                      for k, v in jobs.items()), key=lambda x: -float(x[2])))
    write_csv(os.path.join(out_dir, "steps.csv"),
              ["job", "step", "runs", "p50", "p90"],
              sorted(([k, s, len(v), mins(pct(v, .5)), mins(pct(v, .9))]
                      for (k, s), v in steps.items()
                      if (pct(v, .5) or 0) >= 15),
                     key=lambda x: (x[0], -float(x[3]))))
    write_csv(os.path.join(out_dir, "shards.csv"),
              ["shard", "runs", "p50", "p90"],
              [[k.split("(")[1].rstrip(")"), len(v), mins(pct(v, .5)),
                mins(pct(v, .9))] for k, v in sorted(shards.items())])
    write_csv(os.path.join(out_dir, "queue.csv"),
              ["pr", "title", "queued", "merged", "minutes"],
              [[p["number"], p["title"], p["queued"], p["merged"],
                mins(secs(p["queued"], p["merged"]))]
               for p in sorted(prs, key=lambda p: p["merged"]) if p["queued"]])


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--days", type=int, default=14)
    ap.add_argument("--out", default="ci_times.json")
    ap.add_argument("--cache", default=None)
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--dashboard", default=None,
                    help="also write the dashboard's CSV files here")
    ap.add_argument("--layout-since", default="2026-12-02T12:00:00Z",
                    help="when the current CI job layout began")
    args = ap.parse_args()

    now = dt.datetime.now(dt.timezone.utc)
    since = (now - dt.timedelta(days=args.days)).strftime("%Y-%m-%dT%H:%M:%SZ")
    if args.cache:
        os.makedirs(args.cache, exist_ok=True)

    raw = list_runs(since[:10])
    print(f"ci_times: {len(raw)} CI runs since {since[:10]}", file=sys.stderr)
    # Runs that never started a job (waiting for approval, skipped) have
    # nothing to time.
    raw = [r for r in raw if r["conclusion"] not in ("action_required",
                                                     "skipped")]
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        jobs = list(pool.map(lambda r: jobs_of(r, args.cache), raw))
    runs = [{
        "id": r["id"],
        "event": r["event"],
        "branch": r["head_branch"],
        "pr": (r.get("pull_requests") or [{}])[0].get("number"),
        "conclusion": r["conclusion"],
        "status": r["status"],
        "created": r["created_at"],
        "updated": r["updated_at"],
        "attempt": r["run_attempt"],
        "jobs": j,
    } for r, j in zip(raw, jobs)]

    prs_raw = merged_prs(since)
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        prs = list(pool.map(queue_times, prs_raw))
    print(f"ci_times: {len(prs)} PRs merged", file=sys.stderr)

    out = {
        "generated": now.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "repo": REPO,
        "days": args.days,
        "summary": summarise(runs, prs),
        "runs": runs,
        "prs": prs,
    }
    with open(args.out, "w") as f:
        json.dump(out, f, separators=(",", ":"))
    print(f"ci_times: wrote {args.out}", file=sys.stderr)
    if args.dashboard:
        dashboard(args.dashboard, runs, prs, args.layout_since)
        print(f"ci_times: wrote the dashboard's CSV files to {args.dashboard}",
              file=sys.stderr)


if __name__ == "__main__":
    main()
