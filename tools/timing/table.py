#!/usr/bin/env python3
"""What the timing battery measured, and the table that piac has of it.

  table.py --add <run.json>...   keeps runs of battery.py in measured.json
  table.py --show <run.json>...  prints what runs of battery.py found
  table.py --write               writes src/codegen/MeasuredInstructions.inc
  table.py --check               says whether that is up to date

measured.json has one run of each CPU, or two on Arm's, with data-independent
timing on and off. An instruction is allowed to touch a secret when some CPU ran each
form of it with no difference and no CPU found one (ADR 0104, section 1).
"""

import argparse
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
MEASURED = os.path.join(HERE, "measured.json")
TABLE = os.path.join(ROOT, "src", "codegen", "MeasuredInstructions.inc")

# In the battery to be looked at, and on no vendor's list: that one CPU showed
# no difference does not nominate them.
NOT_NOMINATED = {"divl", "divq", "udiv.r"}

# What Arm calls the cores that Linux gives by number: bits 4 to 15 of the main
# ID register, for the implementer 0x41.
ARM_CORES = {0xd0c: "Neoverse N1", 0xd40: "Neoverse V1", 0xd49: "Neoverse N2",
             0xd4f: "Neoverse V2", 0xd84: "Neoverse V3"}


def name(cpu):
    """`cpu` as a person knows it: `Arm Neoverse V3 r0p1`."""
    if not cpu.startswith("0x"):
        return " ".join(cpu.split()).replace(" ,", ",")
    midr = int(cpu, 16)
    core = ARM_CORES.get(midr >> 4 & 0xfff)
    if midr >> 24 & 0xff != 0x41 or not core:
        return cpu
    return f"Arm {core} r{midr >> 20 & 15}p{midr & 15}"


def add(path):
    with open(path) as f:
        run = json.load(f)
    forms = run["forms"]
    for f in forms:
        if (f["key"] == "!differs") == f["same"] and f["key"][0] == "!":
            sys.exit(f"table.py: {path}: the control '{f['key']}' failed, so "
                     "nothing in this run counts")
    if not {"!differs", "!same"} <= {f["key"] for f in forms}:
        sys.exit(f"table.py: {path}: no controls, so nothing in it counts")
    same, differs = {}, {}
    for f in forms:
        key = f["key"]
        if key[0] == "!":
            continue
        if f["same"]:
            # The smallest difference that would have been seen, in ticks.
            same[key] = max(same.get(key, 0), f["seen"])
        else:
            differs.setdefault(key, []).append(
                {n: f[n] for n in ("form", "class", "ticks", "t")})
    for key in differs:
        same.pop(key, None)
    kept = {"arch": run["arch"], "cpu": name(run["cpu"]), "dit": run["dit"],
            "samples": run["samples"], "limit": run["limit"],
            "differs": dict(sorted(differs.items())),
            "same": dict(sorted(same.items()))}
    which = lambda r: (r["arch"], r["cpu"], r["dit"])
    runs = [r for r in measured() if which(r) != which(kept)] + [kept]
    with open(MEASURED, "w") as out:
        json.dump(sorted(runs, key=which), out, indent=1)
        out.write("\n")
    print(f"{kept['cpu']}: {len(same)} the same, {len(differs)} not"
          + (": " + ", ".join(sorted(differs)) if differs else ""))


def measured():
    if not os.path.exists(MEASURED):
        return []
    with open(MEASURED) as f:
        return json.load(f)


def show(path):
    if not os.path.getsize(path):
        print(f"{path}: nothing measured")
        return
    with open(path) as f:
        run = json.load(f)
    print(f"{path}: {run['cpu']}, DIT {'on' if run['dit'] else 'off'}, "
          f"{len(run['forms'])} forms")
    for f in run["forms"]:
        if not f["same"] or f["key"][0] == "!":
            print("  " + json.dumps(f))


def table():
    runs = measured()
    out = ["// Written by tools/timing/table.py --write from what the timing "
           "battery", "// measured, in tools/timing/measured.json. Not by hand.",
           "// clang-format off"]
    for arch in ["x86_64", "arm64"]:
        # A CPU that has DIT runs a secret's code with it on.
        with_dit = {r["cpu"] for r in runs if r["arch"] == arch and r["dit"]}
        mine = [r for r in runs if r["arch"] == arch
                and (r["dit"] or r["cpu"] not in with_dit)]
        name = {"x86_64": "X86", "arm64": "Arm"}[arch]
        out.append(f"static constexpr llvm::StringLiteral k{name}Cpus[] = {{")
        out += [f'    "{r["cpu"]}",' for r in mine] or ['    "",']
        out.append("};")
        differs = {}
        for r in mine:
            for key in r["differs"]:
                differs.setdefault(key, r["cpu"])
        same = {key for r in mine for key in r["same"]}
        same -= set(differs) | NOT_NOMINATED
        out.append(f"static constexpr llvm::StringLiteral k{name}Same[] = {{")
        line = "   "
        for key in sorted(same):
            if len(line) + len(key) + 4 > 80:
                out.append(line)
                line = "   "
            line += f' "{key}",'
        out += [line if same else '    "",', "};",
                "static constexpr std::pair<llvm::StringLiteral, "
                "llvm::StringLiteral>", f"    k{name}Differs[] = {{"]
        out += [f'    {{"{k}", "{c}"}},' for k, c in sorted(differs.items())] \
            or ['    {"", ""},']
        out.append("};")
    return "\n".join(out + ["// clang-format on", ""])


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument("--add", nargs="+", default=[])
    p.add_argument("--show", nargs="+", default=[])
    p.add_argument("--write", action="store_true")
    p.add_argument("--check", action="store_true")
    a = p.parse_args()
    for path in a.add:
        add(path)
    for path in a.show:
        show(path)
    if a.write:
        with open(TABLE, "w") as out:
            out.write(table())
    if a.check:
        with open(TABLE) as f:
            if f.read() != table():
                sys.exit("table.py: src/codegen/MeasuredInstructions.inc is "
                         "not what tools/timing/measured.json says; run "
                         "tools/timing/table.py --write")
    return 0


if __name__ == "__main__":
    sys.exit(main())
