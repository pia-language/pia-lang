#!/usr/bin/env python3
"""Moves the checked-in baselines to what main measures now, so gains are
locked in (ADR 0099, section 4; Dean, 2026-12-02).

    python3 tools/bench/ratchet.py \\
        --proof bench-1.json --proof bench-2.json --proof bench-3.json \\
        --proof-macos bench-macos-1.json \\
        --codegen codegen-bench.json --compiler compiler-bench.json \\
        --confirm compiler=previous/compiler-bench.json \\
        --accepts accepts.txt --write --summary "$GITHUB_STEP_SUMMARY"

It reads one run of main, as tools/bench/gate.py does, and for each metric
whose tier is `gate`:

* **down**: when main is cheaper than the baseline by more than the metric's
  `ratchet` (in tools/bench/gates.toml; half its threshold by default), the
  baseline drops to main's value. A later PR is then held to what main does
  now, so a regression that only gives the gain back fails.
* **up**: when main is dearer than the baseline by more than its threshold,
  the baseline rises only if a merged PR accepted it with a `perf-accept:`
  line (--accepts: the descriptions of the PRs merged since the baselines
  last changed). Otherwise it stays, the regression is listed as unaccepted,
  and every PR keeps failing on it until it is fixed or accepted.
* **new**: a gated metric the baseline does not have yet for a name it
  does have, such as the clause count when ADR 0113 added it, or one whose
  baseline is zero, takes main's value, so it gates from then on.
* **adopted**: a proof corpus file the baseline lacks altogether, such as a
  library module that landed after the baseline was taken, joins it with
  every number main measured for it. Left out, the gate only ever reports
  it as new, and proof_bench.py's shards weigh it at a second (#1315).
* **reweighed**: a proof file whose parallel wall time main measured at
  more than 25% off the baseline's takes main's wall and phase times.
  They are trend metrics, never gated; proof_bench.py --shard balances the
  shards on them, and baseline times from another host left one shard with
  half again the others' work (#1315).
* **macOS**: --proof-macos takes the nightly macOS shards' reports and
  moves tools/bench/baseline-macos.json by the same rules and the same
  perf-accept lines. The arm64 target proves goals the x86_64 one does
  not (a box is a 128-byte cache line on Apple silicon, for one), so its
  costs differ for good and have a baseline of their own (#1646). Its
  rows are named `macos:proof/...` in the report.
* Anything else, including noise within the threshold, leaves the baseline
  as it is: the ratchet never drifts up on its own.

A metric whose rule says `confirm = true` (peak RSS) drops only when
another run agrees: --confirm names an earlier nightly's report, and the
baseline drops only when that run is also cheaper by more than the ratchet,
to the dearer of the two values. Without a confirming run, or when it
disagrees, the drop is listed as unconfirmed and the baseline stays. One
low reading must not become a baseline that every later run fails (#1098).

--write rewrites the baseline files in place, changing only those values;
without it, it prints what it would do. Each change is printed as a
`ratchet:` line. --body and --uncovered read a plan written by --out: the
first prints the pull request's description, the second an issue for the
raises that no open issue tracks. Exit status: 0, or 2 on a usage error.
"""
import argparse
import fnmatch
import json
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gate  # noqa: E402
import records as rec  # noqa: E402

COMPILER_COUNTS = set(rec.COUNTS)
# The arm64 target's proof costs, from the nightly macOS shards (#1646).
BASELINE_MACOS = os.path.join(rec.ROOT, "tools/bench/baseline-macos.json")


def ratchet_of(rule):
    """How much cheaper main must be before the baseline drops."""
    if "ratchet" in rule:
        return rule["ratchet"]
    return rule["threshold"] / 2 if rule.get("threshold") is not None else None


def plan(now, base, gates, accepts, confirm=None):
    """(downs, ups, unaccepted, held, news, unconfirmed): rows of {id, base,
    now, change_pct}. `confirm` is another run's records by id, which a
    drop of a `confirm = true` metric must agree with."""
    downs, ups, unaccepted, news, unconfirmed = [], [], [], [], []
    names = {(r["suite"], r["name"]) for r in base.values()}
    for ident, r in sorted(now.items()):
        b = base.get(ident)
        rule = rec.rule(gates, r["suite"], r["metric"])
        if r.get("tier", rule.get("tier")) != "gate":
            continue
        if b is None:
            row = {"id": ident, "base": 0, "now": r["value"], "change_pct": 0.0}
            if (r["suite"], r["name"]) not in names:
                # A proof corpus file the baseline lacks altogether: main()
                # adopts it whole (adopt), so it gates from now on.
                if r["suite"] != "proof":
                    continue
                row["adopted"] = True
            news.append(row)
            continue
        if not b["value"]:
            # A zero baseline is a name that proved nothing when it was
            # taken, such as lib/Pia/Test/Gen.pia (#910). The gate treats
            # it as new, so it takes main's value and gates from then on;
            # left at zero it would never gate, yet count in its suite's
            # total once drops elsewhere are locked in.
            if r["value"]:
                news.append({"id": ident, "base": 0, "now": r["value"],
                             "change_pct": 0.0})
            continue
        if b["value"] < rule.get("min_base", 0):
            continue
        row = {"id": ident, "base": b["value"], "now": r["value"],
               "change_pct": round(gate.pct(r["value"], b["value"]), 2)}
        down = ratchet_of(rule)
        if down is not None and r["value"] < b["value"] * (1 - down):
            if not rule.get("confirm"):
                downs.append(row)
                continue
            other = (confirm or {}).get(ident)
            if other is None or other["value"] >= b["value"] * (1 - down):
                if other is not None:
                    row["other"] = other["value"]
                unconfirmed.append(row)
                continue
            # Both runs are cheaper: lock in the dearer of the two, which
            # either run would pass.
            if other["value"] > r["value"]:
                row["now"] = other["value"]
                row["change_pct"] = round(gate.pct(other["value"], b["value"]), 2)
            downs.append(row)
        elif rule.get("threshold") is not None and r["value"] > b["value"] * (1 + rule["threshold"]):
            why = next((w for g, w in accepts.items() if fnmatch.fnmatch(ident, g)), None)
            if why:
                row["reason"] = why
                ups.append(row)
            else:
                unaccepted.append(row)
    held = reshuffled(now, base, gates, downs, ups + unaccepted)
    downs = [r for r in downs if r["id"] not in held]
    return downs, ups, unaccepted, list(held.values()), news, unconfirmed


def reshuffled(now, base, gates, downs, rises):
    """{id: row} of the drops to hold back: in a suite whose gated total
    moved under 1% while names moved past their threshold both ways, a drop
    is Z3's search order changing (#719), not a gain, and locking it in
    would fail the next PR that reshuffles back."""
    held = {}
    for (suite, metric) in {tuple(rec.split_id(r["id"])[::2]) for r in downs}:
        rule = rec.rule(gates, suite, metric)
        if "total_threshold" not in rule:
            continue
        mine = lambda rows: [r for r in rows if r["id"].startswith(suite + "/")
                             and r["id"].endswith("/" + metric)]
        if not mine(rises):
            continue
        n = b = 0
        for ident, r in now.items():
            if r["suite"] == suite and r["metric"] == metric and ident in base:
                n += r["value"]
                b += base[ident]["value"]
        if b and abs(gate.pct(n, b)) < 1.0:
            held.update({r["id"]: r for r in mine(downs)})
    return held


# The proof timings proof_bench.py --shard balances on, and how far main's
# may drift from the baseline's before they are taken.
SHARD_TIMES = ("wall_ms_n", "wall_ms_1", "encode_ms_n", "solve_ms_n")
REWEIGH = 0.25


def adopt(data, paths, names):
    """Copies every number the proof reports at `paths` measured for each of
    `names` into the baseline `data`, so a corpus file the baseline lacked
    gates from now on, and takes main's timings for any file whose wall time
    drifted more than REWEIGH, so the shards stay balanced. Returns (the
    names added, the names reweighed)."""
    measured = {}
    for path in paths:
        with open(path) as f:
            measured.update(json.load(f).get("files", {}))
    added, reweighed = [], []
    files = data.setdefault("files", {})
    for name in sorted(names):
        if name in files or name not in measured:
            continue
        files[name] = {m: v for m, v in measured[name].items() if m in rec.PROOF_METRICS}
        added.append(name)
    for name, row in sorted(files.items()):
        now = measured.get(name, {})
        if name in added or not now.get("wall_ms_n"):
            continue
        was = row.get("wall_ms_n") or 0
        if was and abs(now["wall_ms_n"] - was) <= REWEIGH * was:
            continue
        row.update({m: now[m] for m in SHARD_TIMES if m in now})
        reweighed.append(name)
    return added, reweighed


def set_value(data, suite, name, metric, value):
    """Writes one value into a baseline file's structure, in its own shape."""
    if suite == "proof":
        data["files"].setdefault(name, {})[metric] = value
    elif suite == "codegen":
        problem, program = name.split("/", 1)
        entry = data["problems"][problem]
        entry.get("programs", entry)[program][metric] = value
    elif suite == "micro":
        bench, key = name.split("/", 1)
        data.setdefault("benchmarks", {}).setdefault(bench, {}).setdefault(key, {})[metric] = value
    elif name == "piac":
        data["piac"][metric] = value
    elif metric in COMPILER_COUNTS:
        data["inputs"][name]["counts"][metric] = value
    elif metric.endswith("_instructions"):
        data["inputs"][name]["instructions"][metric[:-len("_instructions")]] = value
    else:
        data["inputs"][name][metric] = value


def table(rows):
    out = ["| metric | baseline | main | change |", "| --- | ---: | ---: | ---: |"]
    out += ["| `%s` | %s | %s | %+.1f%% |" % (r["id"], gate.human(r["base"]),
                                             gate.human(r["now"]), r["change_pct"])
            for r in rows]
    return out


def pr_body(report):
    """The ratchet PR's description."""
    lines = ["Moves the benchmark baselines to what main measured in the nightly run "
             "(ADR 0099, section 4), so a gain is locked in and a later PR that gives "
             "it back fails the quality gate. Written by `tools/bench/ratchet.py`; "
             "only these values change.", ""]
    for title, key, note in (
            ("Locked in", "down", "main got cheaper by more than the metric's ratchet"),
            ("Raised", "up", "accepted by a merged PR's perf-accept line"),
            ("Unaccepted regressions on main", "unaccepted",
             "the baseline stays; fix them, or a PR accepts them"),
            ("Held", "held", "the suite's total barely moved while names moved both "
             "ways, so these drops are Z3's search order (#719), not gains"),
            ("New", "new", "gated metrics the baseline did not have, set to main's value"),
            ("Unconfirmed", "unconfirmed", "drops of a noisy metric that the previous "
             "nightly run did not also measure, so the baseline stays (#1098)")):
        rows = report.get(key, [])
        if rows:
            lines += ["## %s (%d): %s" % (title, len(rows), note), ""] + table(rows) + [""]
    adopted = report.get("adopted", [])
    if adopted:
        lines += ["## Adopted (%d): proof corpus files the baseline lacked, with every "
                  "number main measured, so they gate from now on (#1315)" % len(adopted), ""]
        lines += ["- `%s`" % n for n in adopted] + [""]
    reweighed = report.get("reweighed", [])
    if reweighed:
        lines += ["## Reweighed (%d): proof files whose wall times moved more than "
                  "%d%%, taken from main so the shards stay balanced; trend metrics, "
                  "not gated (#1315)" % (len(reweighed), REWEIGH * 100), ""]
    lines += ["no-migration: baseline numbers only", "",
              "Opened by CI's `baseline ratchet` job."]
    return "\n".join(lines)


def uncovered(report, issues):
    """The raised rows whose program no open issue names. `issues` is a list
    of GitHub issues; the pull requests the same API lists are not trackers."""
    text = "\n".join("%s\n%s" % (i.get("title") or "", i.get("body") or "")
                     for i in issues if "pull_request" not in i)

    def named(row):
        suite, name, _ = rec.split_id(row["id"].removeprefix("macos:"))
        names = [name]
        if name.startswith("lib/Pia/"):
            # The issues also write a module as `Mem/Heap.pia` or Pia.Mem.Heap.
            short = name.removeprefix("lib/Pia/")
            names += [short, "Pia." + short.removesuffix(".pia").replace("/", ".")]
        return re.search(r"(?:^|[^\w./-]|\b%s/)(?:%s)(?!\.?[\w-])"
                         % (suite, "|".join(map(re.escape, names))), text, re.M)
    return [r for r in report.get("up", []) if not named(r)]


def issue_body(rows, sha):
    """The description of the issue that holds the raised budgets `rows`."""
    lines = ["The nightly ratchet at main %s raises these budgets, and no open "
             "`performance` issue names their programs. Every raised budget gets a P1 "
             "issue to reclaim it (Dean, 2026-12-19)." % sha, "",
             "| metric | baseline | main | change | accepted because |",
             "| --- | ---: | ---: | ---: | --- |"]
    lines += ["| `%s` | %s | %s | %+.1f%% | %s |"
              % (r["id"], gate.human(r["base"]), gate.human(r["now"]), r["change_pct"],
                 r.get("reason", "").replace("|", "\\|")) for r in rows]
    lines += ["", "To reclaim one, find what moved it (the `pia-perf` agent, or "
              "`piac --goal-stats` for a proof) and fix it; the next ratchet then "
              "locks the gain in. Close this when each row is reclaimed or explained.",
              "", "Filed by CI's `baseline ratchet` job."]
    return "\n".join(lines)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--proof", action="append", default=[])
    ap.add_argument("--proof-macos", action="append", default=[],
                    help="a nightly macOS shard's report, ratcheting "
                    "tools/bench/baseline-macos.json (repeatable)")
    ap.add_argument("--codegen", action="append", default=[])
    ap.add_argument("--compiler", action="append", default=[])
    ap.add_argument("--micro", action="append", default=[])
    ap.add_argument("--confirm", action="append", default=[], metavar="SUITE=PATH",
                    help="an earlier run's report that drops of `confirm = true` "
                    "metrics must agree with (repeatable)")
    ap.add_argument("--gates", default=rec.GATES)
    ap.add_argument("--accepts", help="a file of merged PR descriptions to read "
                    "perf-accept lines from")
    ap.add_argument("--write", action="store_true", help="rewrite the baselines")
    ap.add_argument("--summary", help="append a Markdown summary here")
    ap.add_argument("--out", help="write the plan as JSON here")
    ap.add_argument("--body", metavar="PLAN",
                    help="print the ratchet PR's description for an --out file, and exit")
    ap.add_argument("--uncovered", nargs=2, metavar=("PLAN", "ISSUES"),
                    help="print an issue for the raises in an --out file that no issue in "
                    "ISSUES (GitHub's JSON list of open ones) names, or nothing, and exit")
    ap.add_argument("--sha", default="", help="the main commit --uncovered names")
    args = ap.parse_args()
    if args.body:
        print(pr_body(json.load(open(args.body))))
        return 0
    if args.uncovered:
        plan_file, issues_file = args.uncovered
        rows = uncovered(json.load(open(plan_file)), json.load(open(issues_file)))
        if rows:
            print(issue_body(rows, args.sha))
        return 0
    if not (args.proof or args.proof_macos or args.codegen or args.compiler or args.micro):
        ap.error("nothing to ratchet: give --proof, --proof-macos, --codegen, "
                 "--compiler or --micro")

    gates = rec.load_gates(args.gates)
    accepts = gate.accepted_by(open(args.accepts).read() if args.accepts else "")
    confirms = {}
    for spec in args.confirm:
        suite, sep, path = spec.partition("=")
        if not sep or suite not in rec.READERS:
            ap.error("--confirm wants SUITE=PATH, not %r" % spec)
        if os.path.exists(path):
            confirms.setdefault(suite, []).append(path)
        else:
            print("ratchet: no confirming run at %s" % path)
    report = {"down": [], "up": [], "unaccepted": [], "held": [], "new": [],
              "unconfirmed": [], "adopted": [], "reweighed": [], "files": []}
    for suite, paths, path, label in (
            ("proof", args.proof, gate.BASELINES["proof"], ""),
            ("proof", args.proof_macos, BASELINE_MACOS, "macos:"),
            ("codegen", args.codegen, gate.BASELINES["codegen"], ""),
            ("compiler", args.compiler, gate.BASELINES["compiler"], ""),
            ("micro", args.micro, gate.BASELINES["micro"], "")):
        if not paths:
            continue
        data = json.load(open(path))
        base = rec.by_id(rec.READERS[suite](data, gates))
        now = rec.by_id(rec.read(suite, paths, gates))
        other = (rec.by_id(rec.read(suite, confirms[suite], gates))
                 if suite in confirms and not label else None)
        downs, ups, unaccepted, held, news, unconfirmed = plan(
            now, base, gates, accepts, other)
        adopted, reweighed = [], []
        if suite == "proof":
            adopted, reweighed = adopt(
                data, paths, {rec.split_id(r["id"])[1] for r in news if r.get("adopted")})
            news = [r for r in news if not r.get("adopted")]
        for row in downs + ups + news:
            s, name, metric = rec.split_id(row["id"])
            set_value(data, s, name, metric, row["now"])
        for row in downs + ups + unaccepted + held + news + unconfirmed:
            row["id"] = label + row["id"]
        adopted = [label + n for n in adopted]
        reweighed = [label + n for n in reweighed]
        report["down"] += downs
        report["up"] += ups
        report["unaccepted"] += unaccepted
        report["held"] += held
        report["new"] += news
        report["unconfirmed"] += unconfirmed
        report["adopted"] += adopted
        report["reweighed"] += reweighed
        if (downs or ups or news or adopted or reweighed) and args.write:
            with open(path, "w") as f:
                json.dump(data, f, indent=2, sort_keys=True)
                f.write("\n")
            report["files"].append(os.path.relpath(path, rec.ROOT))

    for kind, rows in (("down", report["down"]), ("up", report["up"]),
                       ("unaccepted", report["unaccepted"]), ("held", report["held"]),
                       ("new", report["new"]), ("unconfirmed", report["unconfirmed"])):
        for r in rows:
            why = (" accepted: " + r["reason"]) if r.get("reason") else ""
            print("ratchet: %s %s %s -> %s %+.1f%%%s"
                  % (kind, r["id"], gate.human(r["base"]), gate.human(r["now"]),
                     r["change_pct"], why))
    for name in report["adopted"]:
        print("ratchet: adopted proof/%s" % name)
    print("ratchet: %d down, %d up (accepted), %d unaccepted regressions, "
          "%d drops held as a reshuffle, %d new, %d unconfirmed, %d adopted, "
          "%d reweighed%s"
          % (len(report["down"]), len(report["up"]), len(report["unaccepted"]),
             len(report["held"]), len(report["new"]), len(report["unconfirmed"]),
             len(report["adopted"]), len(report["reweighed"]),
             "; wrote " + ", ".join(report["files"]) if report["files"] else ""))

    if args.out:
        with open(args.out, "w") as f:
            json.dump(report, f, indent=2)
            f.write("\n")
    if args.summary:
        lines = ["### Baseline ratchet (ADR 0099)", ""]
        for title, rows in (("Locked in (main got cheaper)", report["down"]),
                            ("Raised (accepted by a merged PR)", report["up"]),
                            ("Unaccepted regressions on main (the baseline stays)",
                             report["unaccepted"]),
                            ("Held: a reshuffle, not a gain (#719)", report["held"]),
                            ("New gated metrics, set to main's value", report["new"]),
                            ("Unconfirmed drops (the previous nightly disagrees or "
                             "is missing; the baseline stays)", report["unconfirmed"])):
            if not rows:
                continue
            lines += ["**%s**" % title, ""] + table(rows) + [""]
        if report["adopted"]:
            lines += ["**Corpus files adopted into the baseline**", ""]
            lines += ["- `%s`" % n for n in report["adopted"]] + [""]
        if report["reweighed"]:
            lines += ["%d proof files took main's wall times, which balance the "
                      "shards." % len(report["reweighed"]), ""]
        if len(lines) == 2:
            lines.append("Nothing moved past its ratchet.")
        with open(args.summary, "a") as f:
            f.write("\n".join(lines) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
