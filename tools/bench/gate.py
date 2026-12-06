#!/usr/bin/env python3
"""The quality gate (ADR 0099, sections 3 and 6): every benchmark's records
against their baselines and tools/bench/gates.toml, in one place.

    python3 tools/bench/gate.py \\
        --proof bench-1.json --proof bench-2.json --proof bench-3.json \\
        --codegen codegen-bench.json --compiler compiler-bench.json \\
        --out gate.json --summary "$GITHUB_STEP_SUMMARY"

The baselines default to the checked-in ones (tools/bench/baseline.json,
bench/codegen/baseline.json, bench/compiler/baseline.json,
bench/micro/baseline.json). For each metric whose tier is `gate`, a value
more than its threshold above the baseline fails, and so does a suite's
total past `total_threshold`. A failure is accepted, not fixed, by a line in
the PR description, read from $PR_BODY or --pr-body:

    perf-accept: proof/lib/Pia/Time.pia/cost <why>

The id may be a glob (`proof/lib/Pia/Json/*/cost`). The reason is required.
A proof run whose report differed between one thread and many is never
accepted.

It prints one `gate:` line per failure, accepted regression and large move,
which tools/ci/checks.py shows, and writes gate.json: the status, the
failures, what was accepted, and the ten largest moves of gated metrics.
When a suite's total moved less than 1% while names moved past their
threshold both ways, the summary calls it a reshuffle: Z3's search order
changed (#719), not the encoding.

Exit status: 0 when nothing unaccepted failed, 1 otherwise, 2 on a usage
error.
"""
import argparse
import fnmatch
import json
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import records as rec  # noqa: E402

ROOT = rec.ROOT
BASELINES = {"proof": os.path.join(ROOT, "tools/bench/baseline.json"),
             "codegen": os.path.join(ROOT, "bench/codegen/baseline.json"),
             "compiler": os.path.join(ROOT, "bench/compiler/baseline.json"),
             "micro": os.path.join(ROOT, "bench/micro/baseline.json")}
ACCEPT = re.compile(r"^\s*perf-accept:\s*(\S+)\s+(\S.*)$", re.M)


def accepted_by(body):
    """{glob: reason} from the PR description's perf-accept lines."""
    return {m.group(1): m.group(2).strip() for m in ACCEPT.finditer(body or "")}


def pct(new, old):
    return (new - old) / old * 100.0 if old else 0.0


def human(v):
    for div, unit in ((1e9, "G"), (1e6, "M"), (1e3, "k")):
        if abs(v) >= div:
            return "%.2f%s" % (v / div, unit)
    return "%g" % v


def compare(now, base, gates, accepts):
    """Rows for every metric in both runs, the failures, and the accepted
    regressions."""
    rows, failures, accepted = [], [], []
    base_ids = rec.by_id(base)
    for ident, r in sorted(rec.by_id(now).items()):
        b = base_ids.get(ident)
        rl = rec.rule(gates, r["suite"], r["metric"])
        # The record's own tier: a rule with `names` gates only those names.
        row = {"id": ident, "tier": r.get("tier", rl.get("tier", "report")), "now": r["value"],
               "base": b["value"] if b else None}
        if b is None or not b["value"]:
            row["status"] = "new"
            rows.append(row)
            continue
        row["change_pct"] = round(pct(r["value"], b["value"]), 2)
        thr = rl.get("threshold")
        row["threshold_pct"] = thr * 100 if thr is not None else None
        over = (thr is not None and b["value"] >= rl.get("min_base", 0)
                and r["value"] > b["value"] * (1 + thr))
        row["status"] = "over" if over else "ok"
        if over and row["tier"] == "gate":
            why = next((w for g, w in accepts.items() if fnmatch.fnmatch(ident, g)), None)
            if why:
                row["status"] = "accepted"
                row["reason"] = why
                accepted.append(row)
            else:
                row["status"] = "fail"
                failures.append(row)
        rows.append(row)
    return rows, failures, accepted


def totals(now, base, gates, accepts):
    """Per suite and metric with a total_threshold: the sum over names both
    runs have, and whether it failed."""
    out, failures = [], []
    base_ids = rec.by_id(base)
    groups = {}
    for ident, r in rec.by_id(now).items():
        rl = rec.rule(gates, r["suite"], r["metric"])
        # A name the baseline lacks or holds at zero is new, as compare()
        # has it, so it is left out of the total too: counted, it would
        # fail the total with no name to blame once drops are locked in.
        if "total_threshold" not in rl or not base_ids.get(ident, {}).get("value"):
            continue
        g = groups.setdefault((r["suite"], r["metric"]), [0, 0, 0, rl])
        g[0] += r["value"]
        g[1] += base_ids[ident]["value"]
        g[2] += 1
    for (suite, metric), (n, b, count, rl) in sorted(groups.items()):
        ident = "%s/*/%s" % (suite, metric)
        row = {"id": ident, "now": n, "base": b, "names": count,
               "change_pct": round(pct(n, b), 2),
               "threshold_pct": rl["total_threshold"] * 100, "status": "ok"}
        if b and n > b * (1 + rl["total_threshold"]):
            why = next((w for g, w in accepts.items() if fnmatch.fnmatch(ident, g)), None)
            row["status"] = "accepted" if why else "fail"
            if why:
                row["reason"] = why
            else:
                failures.append(row)
        out.append(row)
    return out, failures


def reshuffles(rows, total_rows):
    """Suites whose gated total moved under 1% while names moved past their
    threshold in both directions."""
    out = []
    for t in total_rows:
        suite, metric = t["id"].split("/")[0], t["id"].split("/")[-1]
        mine = [r for r in rows if r["id"].startswith(suite + "/")
                and r["id"].endswith("/" + metric) and r.get("threshold_pct")]
        up = any(r.get("change_pct", 0) > r["threshold_pct"] for r in mine)
        down = any(r.get("change_pct", 0) < -r["threshold_pct"] for r in mine)
        if up and down and abs(t["change_pct"]) < 1.0:
            out.append(t["id"])
    return out


def line(r):
    thr = (" (threshold +%g%%)" % r["threshold_pct"]) if r.get("threshold_pct") is not None else ""
    why = (" accepted: " + r["reason"]) if r.get("reason") else ""
    return "%s %s -> %s %+.1f%%%s%s" % (r["id"], human(r["base"]), human(r["now"]),
                                         r["change_pct"], thr, why)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--proof", action="append", default=[],
                    help="a proof_bench.py --out file (repeatable: one per shard)")
    ap.add_argument("--codegen", action="append", default=[],
                    help="a codegen_bench.py --out file")
    ap.add_argument("--compiler", action="append", default=[],
                    help="a compiler_bench.py --out file")
    ap.add_argument("--micro", action="append", default=[],
                    help="a micro_bench.py --out file")
    ap.add_argument("--proof-baseline", default=BASELINES["proof"])
    ap.add_argument("--micro-baseline", default=BASELINES["micro"])
    ap.add_argument("--compiler-baseline", default=BASELINES["compiler"])
    ap.add_argument("--codegen-baseline", default=BASELINES["codegen"])
    ap.add_argument("--gates", default=rec.GATES)
    ap.add_argument("--pr-body", help="the PR description (default: $PR_BODY)")
    ap.add_argument("--out", help="write gate.json here")
    ap.add_argument("--summary", help="append a Markdown summary here")
    args = ap.parse_args()
    if not args.proof and not args.codegen and not args.compiler and not args.micro:
        ap.error("nothing to gate: give --proof, --codegen, --compiler or --micro")

    gates = rec.load_gates(args.gates)
    accepts = accepted_by(args.pr_body if args.pr_body is not None
                          else os.environ.get("PR_BODY", ""))
    now, base, nondeterministic = [], [], []
    for suite, paths, base_path in (("proof", args.proof, args.proof_baseline),
                                    ("codegen", args.codegen, args.codegen_baseline),
                                    ("compiler", args.compiler, args.compiler_baseline),
                                    ("micro", args.micro, args.micro_baseline)):
        if not paths:
            continue
        for p in paths:
            with open(p) as f:
                data = json.load(f)
            now += rec.READERS[suite](data, gates)
            nondeterministic += data.get("nondeterministic", [])
        if os.path.exists(base_path):
            base += rec.read(suite, [base_path], gates)

    rows, failures, accepted = compare(now, base, gates, accepts)
    total_rows, total_failures = totals(now, base, gates, accepts)
    failures += total_failures
    accepted += [t for t in total_rows if t["status"] == "accepted"]
    shuffled = reshuffles(rows, total_rows)
    gated = [r for r in rows if r["tier"] == "gate" and "change_pct" in r]
    moved = sorted((r for r in gated if abs(r["change_pct"]) >= 0.5),
                   key=lambda r: -abs(r["change_pct"]))[:10]

    status = "fail" if failures or nondeterministic else "pass"
    report = {"status": status, "failures": failures, "accepted": accepted,
              "nondeterministic": nondeterministic, "totals": total_rows,
              "reshuffle": shuffled, "moved": moved,
              "unused_accepts": [g for g in accepts
                                 if not any(fnmatch.fnmatch(r["id"], g)
                                            for r in accepted)]}
    if args.out:
        with open(args.out, "w") as f:
            json.dump(report, f, indent=2, sort_keys=True)
            f.write("\n")

    for r in failures:
        print("gate: FAIL " + line(r))
    for rel in nondeterministic:
        print("gate: FAIL %s: the report, the cost or the clauses differ between one thread and many" % rel)
    for r in accepted:
        print("gate: ACCEPTED " + line(r))
    for t in total_rows:
        print("gate: total " + line(t))
    for ident in shuffled:
        print("gate: reshuffle %s: the total barely moved while files moved both ways "
              "past their threshold, so Z3's search order changed (#719)" % ident)
    for g in report["unused_accepts"]:
        print("gate: perf-accept %s matches no regression" % g)

    md = ["### Quality gate (ADR 0099): %s" % status.upper(), ""]
    if total_rows:
        md += ["| total | names | base | now | change | threshold | status |",
               "| --- | ---: | ---: | ---: | ---: | ---: | --- |"]
        md += ["| `%s` | %d | %s | %s | %+.1f%% | +%g%% | %s |"
               % (t["id"], t["names"], human(t["base"]), human(t["now"]),
                  t["change_pct"], t["threshold_pct"], t["status"]) for t in total_rows]
        md.append("")
    if shuffled:
        md += ["Reshuffle in %s: the total barely moved while files moved both ways, "
               "so Z3's search order changed (#719), not the encoding." % ", ".join(shuffled), ""]
    if moved:
        md += ["Largest moves of gated metrics:", "",
               "| metric | base | now | change | status |", "| --- | ---: | ---: | ---: | --- |"]
        md += ["| `%s` | %s | %s | %+.1f%% | %s |" % (r["id"], human(r["base"]), human(r["now"]),
                                                     r["change_pct"], r["status"]) for r in moved]
        md.append("")
    if accepted:
        md += ["Accepted in the PR description:", ""]
        md += ["- `%s`: %s" % (r["id"], r["reason"]) for r in accepted]
        md.append("")
    text = "\n".join(md) + "\n"
    if args.summary:
        with open(args.summary, "a") as f:
            f.write(text)
    return 1 if status == "fail" else 0


if __name__ == "__main__":
    sys.exit(main())
