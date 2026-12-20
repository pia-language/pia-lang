#!/usr/bin/env python3
"""Splits the macOS CI job's work across runners (.github/workflows/ci.yml).

A macOS runner has 3 cores and runs every action itself (BuildBuddy has no
macOS executors), and proving the library is most of its work: about 96% of
the corpus's solver time is under lib/ (tools/bench/baseline.json). Each
module is proved in its own PiaCompile action, and importers need only its
interfaces, which are written without proving it, so the modules can be
proved on different runners at once. The proof shards upload what they
prove to the remote cache, and the test shards that follow find it there.

  macos_shards.py prove K/N    the pia_library targets of proof shard K
  macos_shards.py targets K/N  the targets of test shard K

Each prints one label per line, for `bazel build --target_pattern_file`.
Every shard computes the same split, so together the shards cover every
target once.

Proof shards are balanced by each module's serial proof time in the
baseline (`wall_ms_1`), slowest first onto the lightest shard, as
tools/bench/proof_bench.py balances its shards. A module the baseline does
not list (a test's input module, a new one) counts as UNKNOWN_MS.

Test shards take whole groups of targets: a test and the targets built only
for it (`foo_run`, `foo_run_main`, `foo_run_linked`, `foo_run_test`,
`foo_test`, `foo_edges_test`) share a stem, and go to one shard by a hash of
it, so a shard does not build another shard's inputs.
"""

import json
import os
import re
import subprocess
import sys
import zlib

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
BASELINE = os.path.join(ROOT, "tools", "bench", "baseline.json")
UNIVERSE = '//... except attr(tags, "manual", //...)'
UNKNOWN_MS = 10000.0

# The suffixes that targets built for one test add to its stem.
SUFFIX = re.compile(r"(_run)?(_linked|_main|_harness|_obj|_lib)?(_edges)?(_test|_cases)?$")


def parse_spec(spec):
    try:
        k, n = (int(x) for x in spec.split("/"))
    except ValueError:
        k = n = 0
    if not 1 <= k <= n:
        sys.exit("macos_shards: want K/N with 1 <= K <= N, not %r" % spec)
    return k, n


def query(expr, output="label"):
    out = subprocess.run(
        ["bazel", "query", "--output=" + output, expr],
        cwd=ROOT, check=True, stdout=subprocess.PIPE, text=True).stdout
    return out


def libraries():
    """(label, source path) for every pia_library outside `manual`; the
    path is None when `src` is a select."""
    import xml.etree.ElementTree as ET
    root = ET.fromstring(query("kind(pia_library, %s)" % UNIVERSE, output="xml"))
    found = []
    for rule in root.iter("rule"):
        src = None
        for attr in rule.iter("label"):
            value = attr.get("value", "")
            if attr.get("name") == "src" and value.startswith("//"):
                pkg, _, name = value[2:].partition(":")
                src = "%s/%s" % (pkg, name) if pkg else name
        found.append((rule.get("name"), src))
    return found


def balance(items, n):
    """items: (key, weight). Slowest first onto the lightest shard; ties
    keep the order given, so the split is the same on every runner."""
    shards = [[] for _ in range(n)]
    load = [0.0] * n
    for key, weight in sorted(items, key=lambda kw: (-kw[1], kw[0])):
        i = min(range(n), key=lambda j: (load[j], j))
        shards[i].append(key)
        load[i] += weight
    return shards, load


def prove(k, n, baseline_path=BASELINE):
    with open(baseline_path) as f:
        files = json.load(f)["files"]
    items = [(label, files.get(src, {}).get("wall_ms_1") or UNKNOWN_MS)
             for label, src in libraries()]
    shards, load = balance(items, n)
    print("proof shard %d/%d: %d modules, %.0f s of serial proof time in "
          "the baseline" % (k, n, len(shards[k - 1]), load[k - 1] / 1000),
          file=sys.stderr)
    return sorted(shards[k - 1])


def stem(label):
    pkg, _, name = label.partition(":")
    return pkg + ":" + SUFFIX.sub("", name)


def targets(k, n):
    labels = [l for l in query(UNIVERSE).split() if l.startswith("//")]
    mine = [l for l in labels
            if zlib.crc32(stem(l).encode()) % n == k - 1]
    print("test shard %d/%d: %d of %d targets" % (k, n, len(mine), len(labels)),
          file=sys.stderr)
    return sorted(mine)


def main(argv):
    if len(argv) != 3 or argv[1] not in ("prove", "targets"):
        sys.exit(__doc__)
    k, n = parse_spec(argv[2])
    chosen = prove(k, n) if argv[1] == "prove" else targets(k, n)
    sys.stdout.write("".join(l + "\n" for l in chosen))


if __name__ == "__main__":
    main(sys.argv)
