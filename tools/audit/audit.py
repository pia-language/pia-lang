#!/usr/bin/env python3
"""Looks for contracts that piac proves and are false, for valid programs that
it refuses, and for wrong code (#1638).

    python3 tools/audit/audit.py --piac P                 # every pass, 10 minutes
    python3 tools/audit/audit.py --piac P --pass values --seconds 60
    python3 tools/audit/audit.py --piac P --pass values --seed 2064 --count 1 --show
    python3 tools/audit/audit.py --piac P --pass values --seed 2064 --reduce

Three passes write random programs and share the time:

* values: tools/audit/programs.py makes a program and knows, from an
  interpreter of its own, what it does on one input. piac then gets three
  questions. Is a lie about that input (`result <> 7` where it is 7) refused?
  Is the truth about it proved, where piac follows every value? Does the
  program, compiled at -O0 and -O2, give it? A program that overflows or so on
  that input has to be refused.
* modules: the same program with its types and helpers in a module of their
  own, behind an interface.
* memory: the seven generators in tools/audit/memory, which prove, compile and
  run programs about who may still hold a buffer (ADR 0141).

What counts is the seed: a finding is printed with the one that makes it
again, by the same commit of this directory. A lie that is proved beside
another goal that fails is a finding too, since every goal holds on the input.
--reduce drops statements while the finding stays.

tools/audit/known.json names what open issues refuse, `{"<what>": <issue>}`,
with the names that programs.py leaves out while they are open. Take a line out
when its issue is closed.

--summary FILE adds one JSON line for the run: the commit, seeds, programs,
time and findings. Exit status: 0 with no finding, 1 with one, 2 on a usage
error.
"""
import argparse
import collections
import concurrent.futures
import json
import os
import random
import re
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from programs import BITS, FEATURES, Program, Undefined, hi, lit, lo  # noqa: E402

MEMORY = ["states", "loans", "keeps", "marks", "read_blocks", "records", "writable"]
# What the seven generators print for a program that they find something in.
MEMORY_FINDS = re.compile(r"\d+ (FALSE.*|missed .*|crash -?\d+.*|CRASH.*)")
INTS = {"u8": "unsigned char", "u16": "unsigned short", "u32": "unsigned", "u64": "unsigned long",
        "i8": "signed char", "i16": "short", "i32": "int", "i64": "long"}
LIE = "(* LIE *)"


def assertion(a, op, v, t):
    return ("%s (%s %s %s)" % ("assert", a, op, lit(v, t)), False)


def pins(p, args, wide, r):
    """`requires` clauses that hold of the input, and say all of it unless `wide`."""
    out = []
    for n, t, v in [(n, t, v) for (n, t), v in zip(p.params, args)] + p.states:
        for s, u, x in p.leaves(n, t, v):
            k = r.random() if wide else 0
            if u == "bool" or k < .5:
                out.append("%s = %s" % (s, lit(x, u)))
            elif k < .8:
                out.append("%s <= %s && %s <= %s" % (lit(max(lo(u), x - r.randint(0, 9)), u), s, s,
                                                     lit(min(hi(u), x + r.randint(0, 9)), u)))
        if isinstance(t, tuple) and t[0] == "var":
            payload = dict(p.vars[t[1]])[v[0]]
            held = p.leaves("w", payload, v[1]) if payload else []
            out.append("(match %s with | %s%s -> %s | _ -> false)" % (
                n, v[0], " w" if payload else "", " && ".join("%s = %s" % (a, lit(x, u)) for a, u, x in held) or "true"))
    return "".join("\n  requires " + x for x in out)


def about(array, r, true):
    """A quantified claim about an array's elements, true or false."""
    n, t, v = array
    held = [v.get(i) for i in range(v.n)]
    k, u = r.choice(held), t[1]
    over = "(q in 0 .. %d). %s.[q]" % (v.n, n)
    if u == "bool" or r.random() < .5:
        return "((exists %s = %s) = %s)" % (over, lit(k, u), "true" if true else "false")
    return "(%s %s %s %s)" % ("forall" if true else "exists", over, "<=" if true else ">", lit(max(held), u))


def function(p, args, kind, r):
    """The function under test, as source, and what it gives: None where the
    default mode has to refuse it. `kind` is truth, lie or free, which says
    nothing."""
    try:
        result, env = p.run(args)
    except Undefined:
        result = None
    lines, promise = [(a, b) for a, b, _ in p.steps], ""
    if result is not None and kind != "free":
        scope = {n: t for n, (t, _) in p.scope.items() if n in env}
        seen = [x for n, t in scope.items() for x in p.leaves(n, t, env[n])]
        arrays = [(n, t, env[n]) for n, t in scope.items()
                  if isinstance(t, tuple) and t[0] in ("arr", "slice") and isinstance(t[1], str)]
        array = r.choice(arrays) if arrays else None
        k = r.random()
        if kind == "truth":
            promise = "\n  ensures result = " + lit(result, p.gives)
            lines += [assertion(a, "=", v, t) for a, t, v in seen[:12]]
            if array:
                lines.append(("assert " + about(array, r, True), False))
        elif array and k < .25:
            lines.append((LIE + " assert " + about(array, r, False), False))
        elif seen and k < .6:
            a, t, v = r.choice(seen)
            src, _ = assertion(a, "<>", v, t)
            lines.append((LIE + " " + src, False))
        else:
            promise = "\n  ensures %s result <> %s" % (LIE, lit(result, p.gives))
    return "let top %s : %s%s%s%s\n=\n  %s\n" % (
        " ".join("(%s : %s)" % (n, p.show(t)) for n, t in p.params), p.gives, p.says(),
        "" if kind == "free" else pins(p, args, kind == "lie", r), promise, p.join(lines, p.last)), result


def whole(p, f):
    return "\n".join(p.decls[:p.head] + p.prelude() + p.decls[p.head:]) + "\n" + f


def split(p, f):
    """The same as two modules: (library, its importer)."""
    types = p.decls[:p.head]
    pick = ["let pick : (t : type) -> (c : bool) -> (x : t) -> (y : t) -> t"] if p.needs_pick else []
    listed = "\n".join("  " + x for x in types + pick + [g["sig"] for g in p.fns])
    library = "module Audit.Lib : Lib\n\ninterface Lib = sig\n%s\nend\n\n%s\n" % (
        listed, "\n".join(types + p.prelude() + p.decls[p.head:]))
    names = [d.split()[1] for d in types + pick] + [g["name"] for g in p.fns]
    return library, "import Audit.Lib.Lib { %s }\n%s\n%s" % (
        ", ".join(names), "\n".join(p.prelude()[len(pick):]), f)


def main_of(p, result, args):
    """A `main` that calls it, with inputs that the optimiser does not see."""
    given = ["(%s)" % ("hide_%s %s" % (t, lit(v, t)) if t in INTS else p.literal(v, t))
             for (_, t), v in zip(p.params, args)]
    return "%s\nlet main () : i32 = if top %s = %s then 0 else 3\n" % (
        "\n".join('let hide_%s (x : %s) : %s\n  ensures result = x\n= extern "hide_%s"' % (t, t, t, t) for t in INTS),
        " ".join(given), lit(result, p.gives))


class Audit:
    def __init__(self, piac, out, known):
        self.piac, self.out, self.known = os.path.abspath(piac), out, known
        with open(os.path.join(out, "hide.c"), "w") as f:
            f.write("".join("%s hide_%s(%s x) { return x; }\n" % (c, t, c) for t, c in INTS.items()))
        subprocess.run(["cc", "-c", "hide.c", "-o", "hide.o"], cwd=out, check=True)

    def run_piac(self, path, *args):
        """(exit status, or "timeout", and what it printed)"""
        try:
            r = subprocess.run([self.piac, "--no-lint", "--jobs=1", *args, path], capture_output=True, text=True,
                               timeout=30)
            return r.returncode, r.stdout + r.stderr
        except subprocess.TimeoutExpired:
            return "timeout", ""

    @staticmethod
    def verdict(status, said):
        """proved, unproved, timeout, `error: ...` or `CRASH ...`"""
        error = re.search(r"error: (.*)", said)
        if status == 0 or status == "timeout":
            return "proved" if status == 0 else "timeout"
        if "internal error" in said.lower() or status < 0 or status > 2:
            return "CRASH %s" % status
        if error:
            return "REFUSED: " + re.sub(r"'.*?'|\d+", "_", error.group(1))[:100]
        return "unproved" if "failed:" in said else "CRASH %s" % status

    def file(self, where, name, text):
        os.makedirs(where, exist_ok=True)
        path = os.path.join(where, name)
        with open(path, "w") as f:
            f.write(text)
        return path

    def runs(self, where, sources, flags):
        """Compiles the files, a library first, and runs them: what came of it."""
        for level in ("-O0", "-O2"):
            objects = []
            for s in sources:
                objects.append(s[:-4] + ".o")
                got = self.verdict(*self.run_piac(s, "--emit=obj", level, "-o", objects[-1], *flags))
                if got != "proved":
                    return "not compiled: " + got if got in ("unproved", "timeout") else got
            exe = os.path.join(where, "a.out")
            subprocess.run(["cc", "-no-pie", *objects, os.path.join(self.out, "hide.o"), "-o", exe], check=True)
            try:
                status = subprocess.run([exe], timeout=5).returncode
            except subprocess.TimeoutExpired:
                status = "never"
            if status != 0:
                return "WRONG CODE at %s: exit %s" % (level, status)
        return "ran"

    def lie(self, path, flags):
        with open(path) as f:
            line = next(i for i, l in enumerate(f, 1) if LIE in l)
        status, said = self.run_piac(path, "--verify", *flags)
        got = self.verdict(status, said)
        if got == "proved":
            return "FALSE PROOF"
        if re.search(r":%d:\d+: proved: the (assertion|postcondition)" % line, said):
            return "FALSE PROOF beside a goal that fails"
        return "lie refused" if got == "unproved" else "lie: timeout" if got == "timeout" else got

    def ask(self, pass_, seed, drop=()):
        """What came of one program. `drop` has the numbers of statements to leave out."""
        r = random.Random(seed)
        two = pass_ == "modules"
        p = Program(seed, FEATURES - {"states"} if two else FEATURES, self.known)
        args = [p.value(t) for _, t in p.params]
        p.steps = [s for i, s in enumerate(p.steps) if i not in drop]
        if two and not p.fns:
            return []
        where = os.path.join(self.out, "%s-%d" % (pass_, seed))
        truth, result = function(p, args, "truth", r)
        if result is None:
            if two:
                return []
            got = self.verdict(*self.run_piac(self.file(where, "undefined.pia", whole(p, truth)), "--verify"))
            return ["UNDEFINED PROVED" if got == "proved" else "undefined: refused" if got == "unproved" else got]
        out, flags, sources = [], [], []
        free, _ = function(p, args, "free", r)
        lie, _ = function(p, args, "lie", r)
        if two:
            library, _ = split(p, "")
            sources, flags = [self.file(where, "lib.pia", library)], ["--iface-path=" + where]
            got = self.verdict(*self.run_piac(sources[0], "--emit=interface", "-o", where))
            if got != "proved":
                return [got if got not in ("unproved", "timeout") else "interface: " + got]
            code = truth if p.mode == "proof" else free
        else:
            path = self.file(where, "truth.pia", whole(p, truth))
            status, said = self.run_piac(path, "--verify")
            got = self.verdict(status, said)
            # A helper in the default mode may have to be refused, for other arguments than it gets.
            top = next(i for i, l in enumerate(whole(p, truth).split("\n"), 1) if l.startswith("let top"))
            if got == "unproved" and not any(int(m) >= top for m in re.findall(r":(\d+):\d+: failed", said)):
                got = "truth proved, not a helper"
            if got == "unproved":
                got = "TRUTH REFUSED" if p.exact else "truth: open"
            out.append(got if got != "proved" else "truth proved")
            if got.startswith(("REFUSED", "CRASH")):
                return out
            # `main` cannot show what a `requires` says of a module's state.
            code = truth if p.mode == "proof" and not p.states else free
        make = (lambda f: split(p, f)[1]) if two else (lambda f: whole(p, f))
        sources.append(self.file(where, "code.pia", make(code) + main_of(p, result, args)))
        out.append(self.runs(where, sources, flags))
        out.append(self.lie(self.file(where, "lie.pia", make(lie)), flags))
        return out

    def reduce(self, pass_, seed):
        """The statements that the program's first finding does without."""
        want = next((o for o in self.ask(pass_, seed) if finding(o)), None)
        drop = set()
        if want is None:
            return None, drop
        for i in reversed(range(len(Program(seed, FEATURES - {"states"} if pass_ == "modules" else FEATURES,
                                            self.known).steps))):
            try:
                if want in self.ask(pass_, seed, drop | {i}):
                    drop.add(i)
            except KeyError:    # a later statement uses its name
                pass
        self.ask(pass_, seed, drop)
        return want, drop

    def memory(self, seed, seconds, jobs):
        """Runs each generator once, sized to take its share of the time."""
        found, counts, programs = [], collections.Counter(), 0
        end = time.time() + seconds
        for i, name in enumerate(MEMORY):
            n, share = 50, (end - time.time()) / (len(MEMORY) - i)
            stop = time.time() + share
            while time.time() < stop:
                began = time.time()
                r = subprocess.run([sys.executable, os.path.join(HERE, "memory", name + ".py"), self.piac, str(seed),
                                    str(n)], capture_output=True, text=True,
                                   env=dict(os.environ, J=str(jobs), AUDIT_DIR=os.path.join(self.out, name)))
                if r.returncode:
                    found.append("memory/%s.py seed %d: %s" % (name, seed, r.stderr.strip()[-200:]))
                    break
                for line in r.stdout.splitlines():
                    counts["memory: " + re.sub(r"^\d+ ", "", line)[:70]] += int(line.split()[0])
                    if MEMORY_FINDS.match(line):
                        found.append("memory/%s.py seed %d, %d programs: %s" % (name, seed, n, line))
                programs, seed = programs + n, seed + 1
                n = max(10, min(2000, int(n * (stop - time.time()) / max(.1, time.time() - began))))
        return found, counts, programs


def finding(outcome):
    return outcome.startswith(("FALSE", "UNDEFINED", "TRUTH", "WRONG", "CRASH", "REFUSED"))


def main():
    a = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    a.add_argument("--piac", required=True)
    a.add_argument("--pass", dest="passes", action="append", choices=["values", "modules", "memory"])
    a.add_argument("--seconds", type=int, default=600, help="for all passes together")
    a.add_argument("--seed", type=int, help="the first one; default: from the clock")
    a.add_argument("--count", type=int, help="stop after this many programs of values or modules")
    a.add_argument("--jobs", type=int, default=os.cpu_count())
    a.add_argument("--out", help="keep the programs here; default: a directory that is removed")
    a.add_argument("--known", default=os.path.join(HERE, "known.json"))
    a.add_argument("--show", action="store_true", help="print the programs")
    a.add_argument("--reduce", action="store_true", help="make the program of --seed smaller")
    a.add_argument("--summary", help="add a line of JSON to this file")
    o = a.parse_args()
    passes = o.passes or ["values", "modules", "memory"]
    seed = o.seed if o.seed is not None else int(time.time())
    if (o.reduce or o.show) and (o.seed is None or passes not in (["values"], ["modules"])):
        a.error("--reduce and --show take a --seed and one --pass, values or modules")
    with open(o.known) as f:
        known = json.load(f)
    found, counts, programs, began = [], collections.Counter(), collections.Counter(), time.time()
    with tempfile.TemporaryDirectory() as tmp:
        out = os.path.abspath(o.out or tmp)
        os.makedirs(out, exist_ok=True)
        audit = Audit(o.piac, out, known)
        if o.reduce or o.show:
            outcomes, drop = audit.ask(passes[0], seed), set()
            if o.reduce:
                want, drop = audit.reduce(passes[0], seed)
                outcomes = [want or "no finding"]
            where = os.path.join(out, "%s-%d" % (passes[0], seed))
            for name in sorted(os.listdir(where)) if os.path.isdir(where) else []:
                if name.endswith(".pia"):
                    print("==", name)
                    print(open(os.path.join(where, name)).read())
            print("\n".join(outcomes))
            return 1 if any(map(finding, outcomes)) else 0
        for i, name in enumerate(passes):
            share = (o.seconds - (time.time() - began)) / (len(passes) - i)
            if name == "memory":
                more, c, programs[name] = audit.memory(seed, share, o.jobs)
                found += more
                counts.update(c)
                continue
            stop, todo = time.time() + share, iter(range(seed, seed + (o.count or 10 ** 9)))

            def work():
                for s in todo_next():
                    for x in audit.ask(name, s):
                        counts["%s: %s" % (name, x)] += 1
                        if finding(x):
                            found.append("%s seed %d: %s" % (name, s, x))
                    programs[name] += 1

            def todo_next():
                while time.time() < stop:
                    s = next(todo, None)
                    if s is None:
                        return
                    yield s
            with concurrent.futures.ThreadPoolExecutor(o.jobs) as pool:
                for f in [pool.submit(work) for _ in range(o.jobs)]:
                    f.result()
    for what, n in counts.most_common():
        print("%6d %s" % (n, what))
    print("%s in %.0f s from seed %d" % (", ".join("%d %s" % (programs[x], x) for x in passes), time.time() - began, seed))
    print("\n".join(found) if found else "no finding")
    if o.summary:
        version = subprocess.run([o.piac, "--version"], capture_output=True, text=True).stdout.split("\n")[0]
        with open(o.summary, "a") as f:
            f.write(json.dumps({"at": time.strftime("%Y-%m-%dT%H:%MZ", time.gmtime(began)), "piac": version, "seed": seed,
                                "seconds": round(time.time() - began), "programs": programs, "findings": found}) + "\n")
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main())
