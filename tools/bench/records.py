#!/usr/bin/env python3
"""Benchmark records (ADR 0099, section 3): one measurement per record.

A record is a dict with `suite`, `name`, `metric`, `value`, `unit`, `tier`,
`host` and `commit`. Its id is `suite/name/metric`, where the name may hold
slashes (`proof/lib/Pia/Time.pia/cost`, `codegen/nqueen/pia/instructions`).
The tier comes from tools/bench/gates.toml: `gate` (a deterministic counter
that can fail a PR), `trend` (a wall clock, recorded and watched), or
`report` (shown, never gated).

The benchmarks keep writing their own JSON reports; this module reads them,
and their checked-in baselines, as records, so tools/bench/gate.py and
tools/bench/goal.py treat every suite alike:

    python3 tools/bench/records.py proof bench-1.json [bench-2.json ...]
    python3 tools/bench/records.py codegen codegen-bench.json
    python3 tools/bench/records.py compiler compiler-bench.json
    python3 tools/bench/records.py micro micro-bench.json
    python3 tools/bench/records.py survey bench-1.json [bench-2.json ...]

prints the records as JSON Lines.
"""
import fnmatch
import json
import os
import subprocess
import sys

try:
    import tomllib
except ImportError:  # Python < 3.11
    tomllib = None

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
GATES = os.path.join(ROOT, "tools", "bench", "gates.toml")

UNITS = {"peak_rss_kib": "KiB", "bytes": "bytes", "object_bytes": "bytes",
         "startup_instructions": "instructions", "cost": "rlimit", "clauses": "clauses", "goals": "count", "solved": "count", "cached": "count",
         "wall_ms_1": "ms", "wall_ms_n": "ms", "solve_ms_n": "ms",
         "encode_ms_n": "ms", "instructions": "instructions", "wall_s": "s",
         "instructions_per_item": "instructions", "real_ns_per_item": "ns",
         "cpu_ns_per_item": "ns", "cv": "fraction"}


def load_gates(path=GATES):
    """gates.toml as {suite: {metric: {tier, threshold, ...}}}."""
    if tomllib is None:
        sys.exit("records: Python 3.11 or later is needed to read %s" % path)
    with open(path, "rb") as f:
        return tomllib.load(f)


def rule(gates, suite, metric):
    """The gates.toml entry for a metric, or report tier when it has none."""
    return gates.get(suite, {}).get(metric, {"tier": "report"})


def split_id(ident):
    """`suite/name/metric` into its three parts."""
    parts = ident.split("/")
    if len(parts) < 3:
        raise ValueError("a metric id is suite/name/metric, not %r" % ident)
    return parts[0], "/".join(parts[1:-1]), parts[-1]


def tier_of(gates, suite, name, metric):
    """A metric's tier for one name: a rule with `names` (a glob, such as
    `*/pia/*`) gives its tier only to the names that match, and the rest
    are report tier, so a suite can gate Pia's numbers and only report the
    other languages' (ADR 0117)."""
    r = rule(gates, suite, metric)
    if "names" in r and not fnmatch.fnmatch(name, r["names"]):
        return "report"
    return r.get("tier", "report")


def record(gates, suite, name, metric, value, host, commit):
    unit = UNITS.get(metric) or ("instructions" if metric.endswith("_instructions")
                                 else "ms" if metric.endswith("_ms") else "count")
    return {"suite": suite, "name": name, "metric": metric, "value": value,
            "unit": unit,
            "tier": tier_of(gates, suite, name, metric),
            "host": host, "commit": commit}


def head_commit():
    p = subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT,
                       capture_output=True, text=True, check=False)
    return p.stdout.strip() or None


PROOF_METRICS = ["cost", "clauses", "goals", "solved", "cached", "wall_ms_1",
                 "wall_ms_n", "solve_ms_n", "encode_ms_n"]


def from_proof(data, gates, commit=None):
    """Records from a proof_bench.py --out file, or from its baseline: both
    hold `files: {path: {cost, goals, ...}}`."""
    host = data.get("host")
    out = []
    for rel, row in sorted(data.get("files", {}).items()):
        for m in PROOF_METRICS:
            if m in row:
                out.append(record(gates, "proof", rel, m, row[m], host, commit))
    return out


def from_codegen(data, gates, commit=None):
    """Records from a codegen_bench.py --out report, or from its baseline
    (bench/codegen/baseline.json), whose problems map programs straight to
    their numbers."""
    host = data.get("host")
    out = []
    for problem, entry in sorted(data.get("problems", {}).items()):
        programs = entry.get("programs", entry)
        for program, row in sorted(programs.items()):
            if not isinstance(row, dict):
                continue
            for m in ("instructions", "wall_s"):
                if row.get(m) is not None:
                    out.append(record(gates, "codegen", "%s/%s" % (problem, program),
                                      m, row[m], host, commit))
    return out


PHASES = ["parse", "expand", "irgen", "verify", "lower", "llvm", "emit", "total"]
COUNTS = ["mlir_ops_irgen", "mlir_ops_core", "llvm_ir_instructions", "object_bytes",
          "goals"]


def from_compiler(data, gates, commit=None):
    """Records from a compiler_bench.py --out report or its baseline
    (bench/compiler/baseline.json): per input, each phase's instructions
    (`irgen_instructions`), the IR counts, peak RSS and each phase's wall
    time (`irgen_ms`); and piac's own size and startup, under the name
    `piac`."""
    host = data.get("host")
    out = []
    for name, row in sorted(data.get("inputs", {}).items()):
        for phase, n in sorted(row.get("instructions", {}).items()):
            out.append(record(gates, "compiler", name, phase + "_instructions", n,
                              host, commit))
        for m in COUNTS:
            if m in row.get("counts", {}):
                out.append(record(gates, "compiler", name, m, row["counts"][m],
                                  host, commit))
        if "peak_rss_kib" in row:
            out.append(record(gates, "compiler", name, "peak_rss_kib",
                              row["peak_rss_kib"], host, commit))
        for phase, ms in sorted(row.get("phases_ms", {}).items()):
            out.append(record(gates, "compiler", name, phase + "_ms", ms, host, commit))
    for m, v in sorted(data.get("piac", {}).items()):
        out.append(record(gates, "compiler", "piac", m, v, host, commit))
    return out


MICRO_METRICS = ["instructions_per_item", "real_ns_per_item", "cpu_ns_per_item", "cv"]


def from_micro(data, gates, commit=None):
    """Records from a micro_bench.py --out report (ADR 0117): one name per
    benchmark, case, language and size, `btree/insert/pia/1000`, with its
    instructions and time per operation."""
    host = data.get("host")
    out = []
    for bench, rows in sorted(data.get("benchmarks", {}).items()):
        for key, row in sorted(rows.items()):
            for m in MICRO_METRICS:
                if row.get(m) is not None:
                    out.append(record(gates, "micro", "%s/%s" % (bench, key), m, row[m],
                                      host, commit))
    return out


READERS = {"proof": from_proof, "codegen": from_codegen, "compiler": from_compiler,
           "micro": from_micro}


def from_survey(data, gates, commit=None):
    """Records from the goal survey (goal_survey.py --out, or the `survey`
    of each file in proof_bench.py --out files): the corpus's totals, as
    `survey/corpus/<count>`. All are reports."""
    total = {}
    for row in data.get("files", {}).values():
        for k, v in row.get("survey", row).items():
            if isinstance(v, int):
                total[k] = total.get(k, 0) + v
    return [record(gates, "survey", "corpus", m, v, data.get("host"), commit)
            for m, v in sorted(total.items())]


READERS["survey"] = from_survey


def read(suite, paths, gates, commit=None):
    out = []
    # The survey's records are sums over every shard's files.
    if suite == "survey":
        merged = {"files": {}}
        for path in paths:
            with open(path) as f:
                data = json.load(f)
            merged["host"] = data.get("host")
            merged["files"].update({rel: row for rel, row in
                                    data.get("files", {}).items()
                                    if "survey" in row or "stage_z3" in row})
        return from_survey(merged, gates, commit)
    for path in paths:
        with open(path) as f:
            out += READERS[suite](json.load(f), gates, commit)
    return out


def by_id(records):
    return {"%s/%s/%s" % (r["suite"], r["name"], r["metric"]): r for r in records}


def main():
    if len(sys.argv) < 3 or sys.argv[1] not in READERS:
        sys.exit("usage: records.py {%s} FILE..." % "|".join(READERS))
    for r in read(sys.argv[1], sys.argv[2:], load_gates(), head_commit()):
        print(json.dumps(r, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
