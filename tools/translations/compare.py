#!/usr/bin/env python3
"""Compares the three meanings piac gives a spec function (ADR 0102, section 7).

A spec function is translated three times: into SMT-LIB, for Z3, by the
verifier; into code, by a test build's executable contracts (ADR 0101,
section 3); and into Lean, by `piac --emit=lean` (ADR 0061). Every proof trusts
the first, every property test the second and every Lean proof the third, and
nothing else says that they mean the same.

For each spec function of a Pia file this draws arguments, asks Z3 for the
function's value there, and checks that Z3 can prove it has no other. Then the
compiled function has to return that value, and so does Lean's. A value that
differs is a bug in one of the translations, found without anyone writing a
test. The arguments come from the function's name, so a run repeats.

Usage: compare.py write --piac=PIAC --out=PREFIX [--iface-path=DIR]...
                        [--rows=N] FILE.pia
       compare.py report --out=PREFIX --ran=FILE [--lean-said=FILE]
                         [--at-least=N]
       compare.py run --piac=PIAC [--lean=LEAN] [--cc=CC] [--link=FILE.o]...
                      [--at-least=N] [--rows=N] [--iface-path=DIR]... FILE.pia

`write` asks Z3 and writes PREFIX.c and PREFIX.o, a harness that runs the
compiled functions, PREFIX.lean, whose output has Lean's answers, and
PREFIX.json, the calls. `report` reads what those two printed, and exits 1 when
a translation disagrees or fewer than --at-least functions were compared. `run`
does all of it. translations_test in translations.bzl is the build rule.
"""

import argparse
import json
import os
import random
import re
import subprocess
import sys
import tempfile

WIDTHS = {"u8": (0, 255), "i8": (-128, 127), "u16": (0, 65535),
          "i16": (-32768, 32767), "u32": (0, 2**32 - 1),
          "i32": (-2**31, 2**31 - 1), "u64": (0, 2**64 - 1),
          "i64": (-2**63, 2**63 - 1), "usize": (0, 2**64 - 1),
          "isize": (-2**63, 2**63 - 1)}
# What a type parameter is compared at, and the concepts that type meets with
# nothing imported.
STAND_IN = "u8"
MEETS = {"Eq", "Ord", "Hash"}


class Skip(Exception):
    """Why a function is not compared."""


class Node:
    """A node of `piac --dump-ast`: (Kind "text" [attrs] kids...)."""

    def __init__(self, kind, text, attrs):
        self.kind, self.text, self.attrs, self.kids = kind, text, attrs, []

    def all(self, kind):
        return [k for k in self.kids if k.kind == kind]

    def first(self, kind):
        found = self.all(kind)
        return found[0] if found else None


def parse_ast(text):
    token = re.compile(r'\s*(?:\((\w+)((?: "(?:[^"\\]|\\.)*")?)((?: \[[^\]]*\])?)|(\)))')
    root, stack, at = None, [], 0
    text = text.rstrip()
    while at < len(text):
        m = token.match(text, at)
        if not m:
            raise ValueError("--dump-ast: cannot read %r" % text[at:at + 60])
        at = m.end()
        if m[4]:
            stack.pop()
            continue
        node = Node(m[1], m[2].strip()[1:-1], m[3].strip(" []").split())
        if stack:
            stack[-1].kids.append(node)
        else:
            root = node
        stack.append(node)
    return root


def refined(field):
    """Whether a record's field has a `where` its values must meet."""
    return any(k.kind != "None" for k in field.first("Annot").kids[2:])


class Types:
    """The types a value can be written of, and values of them."""

    def __init__(self, program):
        self.named, self.distinct = {}, set()
        for item in program.all("LetItem"):
            value = item.first("TypeValue")
            # Not a family of types, nor one with an invariant to meet.
            if value and not item.first("Params").kids and \
                    value.kids[-1].kind in ("None", "RecordType", "Variants",
                                            "TypeName", "RangeType"):
                self.named[item.text] = value.kids[0]
                if value.kids[0].kind in ("TypeName", "RangeType"):
                    self.distinct.add(item.text)

    def spell(self, t, given):
        """The type `t` as source, with type parameters replaced."""
        if t.kind == "TypeName":
            return given.get(t.text, t.text)
        if t.kind == "SliceType":
            return "[%s]" % self.spell(t.kids[0], given)
        if t.kind == "ArrayType" and t.kids[1].kind == "IntLit":
            return "[%s; %s]" % (self.spell(t.kids[0], given), t.kids[1].text)
        if t.kind == "RangeType":
            lo, hi = (self.bound(k) for k in t.kids[:2])
            return "int{%d..%d}" % (lo, hi)
        raise Skip("a type written as %s" % t.kind)

    def bound(self, n):
        if n.kind == "IntLit":
            return int(re.sub("[_']", "", n.text), 0)
        if n.kind == "Neg":
            return -self.bound(n.kids[0])
        raise Skip("a range with a bound that is not a number")

    def value(self, t, given, rng, lets, depth=0):
        """A value of `t`, as source. A buffer has to be a local of its own,
        which goes in `lets` as (name, type, source)."""
        if t.kind == "TypeName":
            name = given.get(t.text, t.text)
            if name == "bool":
                return rng.choice(["true", "false"])
            if name in WIDTHS or name == "int":
                return number(*WIDTHS.get(name, (-(2**70), 2**70)), rng)
            of = self.named.get(name)
            if name in self.distinct:
                return "(%s %s)" % (name, self.value(of, given, rng, lets,
                                                     depth))
            if of and of.kind == "Variants" and depth < 3:
                ctors = of.all("Ctor")
                # A constructor that holds the type itself is left out.
                flat = [c for c in ctors
                        if all(n.text != name for n in walk(c.kids[0]))]
                if flat:
                    c = rng.choice(flat)
                    if c.kids[0].kind == "None":
                        return c.text
                    return "%s (%s)" % (c.text, self.value(
                        c.kids[0], given, rng, lets, depth + 1))
            # An invariant is a kid of the record too, and is not drawn for.
            if of and of.kind == "RecordType" and depth < 3 and \
                    of.all("FieldDecl") and all(
                        k.kind in ("FieldDecl", "Attrs", "None") and
                        (k.kind != "FieldDecl" or refined(k) is False)
                        for k in of.kids):
                return "{ %s }" % "; ".join(
                    "%s = %s" % (f.text,
                                 self.value(f.first("Annot").kids[1], given,
                                            rng, lets, depth + 1))
                    for f in of.all("FieldDecl"))
            raise Skip("a parameter of type '%s'" % name)
        if t.kind == "RangeType":
            lo, hi = (self.bound(k) for k in t.kids[:2])
            return number(lo, hi, rng)
        if t.kind in ("SliceType", "ArrayType"):
            n = (rng.randint(1, 4) if t.kind == "SliceType"
                 else self.bound(t.kids[1]))
            if n > 64:
                raise Skip("an array of more than 64 elements")
            if t.kids[0].kind in ("SliceType", "ArrayType"):
                raise Skip("a parameter that holds buffers of buffers")
            v = "[%s]" % "; ".join(
                self.value(t.kids[0], given, rng, lets, depth + 1)
                for _ in range(n))
            name = "agree_%d" % len(lets)
            lets.append((name, "[%s; %d]" % (self.spell(t.kids[0], given), n),
                         v))
            return name
        raise Skip("a parameter whose type is written as %s" % t.kind)


def number(lo, hi, rng):
    """Mostly small, since a recursion is only unfolded so far."""
    kind = rng.random()
    if kind < 0.7:
        least = max(lo, -4 if kind < 0.2 else 0)
        v = rng.randint(least, max(least, 6))
    elif kind < 0.85:
        v = rng.choice([lo, hi, hi - 1, hi // 2 + 1])
    else:
        v = rng.randint(lo, hi)
    v = min(max(v, lo), hi)
    return "(%d)" % v if v < 0 else str(v)


class Case:
    """One call of a function, `call`, and the value Z3 gives it."""

    def __init__(self, function, call, result):
        self.function, self.call, self.result = function, call, result
        self.value = None

    def states(self):
        return "%s = %s" % (self.call, self.value)


def cases_of(item, types, rows):
    given, params = {}, []
    for p in item.first("Params").kids:
        annot = p.first("Annot")
        if p.kind != "Param" or not annot:
            raise Skip("a parameter that is a pattern")
        t = annot.kids[1]
        if t.kind == "TypeKind":
            for concept in concepts(annot.kids[2]):
                if concept.split(".")[-1] not in MEETS:
                    raise Skip("a type parameter that must meet '%s'" % concept)
            given[p.text] = STAND_IN
        elif t.kind == "TypeName" and t.text in ("region", "range", "shape") \
                and t.text not in types.named:
            raise Skip("a %s parameter" % t.text)
        else:
            params.append(p)
    ret = item.first("RetAnnot").first("Annot")
    if not ret:
        raise Skip("no result type")
    result = types.spell(ret.kids[1], given)
    if result not in WIDTHS and result not in ("bool", "int") and \
            not result.startswith("int{"):
        raise Skip("a result of type '%s'" % result)
    # A Python hash of a string differs from run to run; a seed of one does
    # not.
    rng = random.Random(item.text)
    seen, out = set(), []
    for _ in range(4 * rows if params else 1):
        lets, args = [], ""
        for p in params:
            t = p.first("Annot").kids[1]
            v = types.value(t, given, rng, lets)
            if t.kind not in ("SliceType", "ArrayType"):
                name = "agree_%d" % len(lets)
                lets.append((name, types.spell(t, given), v))
                v = name
            args += " " + v
        call = "(%s%s%s)" % ("".join("let %s : %s = %s in " % l for l in lets),
                             item.text, args)
        if call not in seen and len(out) < rows:
            seen.add(call)
            out.append(Case(item.text, call,
                            "bool" if result == "bool" else "int"))
    return out


def concepts(where):
    """The names of the concepts in the `where` of a type parameter."""
    if where.kind == "Binary":
        return [c for k in where.kids for c in concepts(k)]
    if where.kind == "Apply":
        return [where.kids[0].text]
    return [] if where.kind == "None" else [where.kind]


def walk(n):
    yield n
    for k in n.kids:
        yield from walk(k)


class Piac:
    """Runs piac on the file with lemmas added after it."""

    def __init__(self, args, source, tmp):
        self.args, self.source, self.tmp = args, source, tmp
        self.lines = source.count("\n") + 1

    def run(self, mode, items):
        """piac on the file with `items` after it, one to a line. Returns the
        exit code, the output, and the messages at each item's line."""
        path = os.path.join(self.tmp, os.path.basename(self.args.file))
        with open(path, "w") as f:
            f.write(self.source + "\n" + "\n".join(items) + "\n")
        got = subprocess.run(
            [self.args.piac] + mode +
            ["--iface-path=" + d for d in self.args.iface_path] +
            ["--iface-dep-path=" + d for d in self.args.iface_dep_path] +
            [path],
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        at, last = {}, None
        for line in got.stdout.split("\n"):
            m = re.match(re.escape(path) + r":(\d+):\d+: (.*)", line)
            if m:
                last = at.setdefault(int(m[1]) - self.lines - 1, [])
                last.append(m[2])
            elif last is not None and line.startswith("  "):
                last.append(line.strip())
        return got.returncode, got.stdout, at

    def prove(self, name, cases, item, left_out):
        """Proves one lemma for each case, and returns the cases with what
        piac says of each. One whose lemma piac does not compile is left
        out."""
        while cases:
            names = ["%s_%d" % (name, i) for i in range(len(cases))]
            _, out, at = self.run(
                ["--verify", "--no-lint", "--jobs=%d" % self.args.jobs,
                 "--solver-rlimit=%d" % self.args.rlimit] +
                ["--verify-only=" + n for n in names],
                ["let lemma %s %s" % (n, item(c))
                 for n, c in zip(names, cases)])
            bad = {i: m for i, ms in at.items() for m in ms
                   if m.startswith("error: ") and 0 <= i < len(cases)}
            if not bad:
                if "error: " in out:
                    sys.exit("compare.py: piac --verify fails:\n" + out)
                return [(c, at.get(i, [])) for i, c in enumerate(cases)]
            for i, m in bad.items():
                left_out.setdefault(m[len("error: "):], set()).add(
                    cases[i].function)
            cases = [c for i, c in enumerate(cases) if i not in bad]
        return []


def proved(said):
    return any(m.startswith("proved: the postcondition") for m in said)


def write(args):
    with open(args.file) as f:
        source = f.read()
    dump = subprocess.run([args.piac, "--dump-ast", args.file],
                          stdout=subprocess.PIPE, text=True, check=True)
    program = parse_ast(dump.stdout)
    types = Types(program)
    left_out, wrong, cases, total = {}, [], [], 0
    for item in program.all("LetItem"):
        if "spec" not in item.attrs or not item.first("RetAnnot"):
            continue
        total += 1
        try:
            cases += cases_of(item, types, args.rows)
        except Skip as why:
            left_out.setdefault(str(why), set()).add(item.text)

    with tempfile.TemporaryDirectory() as tmp:
        piac = Piac(args, source, tmp)

        # Z3's value: the counterexample to there being none.
        asked = []
        for c, said in piac.prove(
                "agree_ask", cases,
                lambda c: "(agree_r : %s) : unit @fuel(8) requires agree_r = "
                "%s ensures false = ()" % (c.result, c.call), left_out):
            if any(m.startswith("failed: the precondition") for m in said):
                continue  # outside its requires the function has no value
            value = next((m for m in (re.match(
                r"counterexample: agree_r = (-?\d+|true|false)(,|$)", l)
                for l in said) if m), None)
            if value:
                c.value = value[1]
                asked.append(c)
            elif proved(said):
                wrong.append([c.call, "Z3 proves that it has no value"])

        # Whether it is the only one, or one that Z3 made up where it stopped
        # unfolding a recursion.
        known = [c for c, said in piac.prove(
            "agree_only", asked,
            lambda c: ": unit @fuel(8) ensures %s = ()" % c.states(),
            left_out) if proved(said)]

        write_harness(args, piac, known)
        in_lean = write_lean(args, piac, program, known)

    with open(args.out + ".json", "w") as f:
        json.dump({"file": args.file, "total": total, "wrong": wrong,
                   "left_out": {w: sorted(fs)
                                for w, fs in sorted(left_out.items())},
                   "cases": [{"function": c.function, "call": c.call,
                              "value": c.value, "lean": c in in_lean}
                             for c in known]}, f, indent=1)


def write_harness(args, piac, cases):
    """The compiled functions' side, as run cases of a function that does
    nothing, whose ensures are what is checked (ADR 0101, section 3)."""
    # Their goals were proved above, so the only one asked is the probe's.
    code, out, _ = piac.run(
        ["--test", "--no-lint", "--verify-only=agree_probe",
         "--harness=" + args.out + ".c", "--test-object=" + args.out + ".o"],
        ["let agree_probe (agree_k : u8) : u8 requires agree_k < 1 ensures "
         "result < 1 = agree_k"] +
        ["let lemma agree_run_%d (agree_k : u8) (agree_r : u8) : unit "
         "@case(example, agree_probe, %d) requires agree_k = 0 ensures %s = ()"
         % (i, i, c.states()) for i, c in enumerate(cases)])
    if code != 0 or not os.path.exists(args.out + ".c"):
        sys.exit("compare.py: piac --test fails:\n" + out)


def write_lean(args, piac, program, cases):
    """Lean's side: the cases with a translation, each as a lemma for Lean to
    decide. Returns those cases."""
    uses = {}
    for item in program.all("LetItem"):
        uses.setdefault(item.text, set()).update(
            n.text for n in walk(item) if n.kind in ("Name", "TypeName"))

    def reaches(f, bad):
        seen, todo = set(), [f]
        while todo:
            g = todo.pop()
            if g in bad:
                return True
            if g not in seen:
                seen.add(g)
                todo += [h for h in uses.get(g, ()) if h in uses or h in bad]
        return False

    def emit(some):
        code, out, _ = piac.run(
            ["--emit=lean", "-o", args.out + ".lean"],
            ["let lemma agree_lean_%d : unit ensures %s = by lean Agree.t%d"
             % (cases.index(c), c.states(), i) for i, c in enumerate(some)])
        return code == 0, out

    # The function at each line of the file, by the line it starts on.
    starts = [(i, m[1]) for i, l in enumerate(piac.source.split("\n"), 1)
              for m in [re.match(r"let (?:rec |spec |lemma )*(\w+)", l)] if m]
    # Reals are Mathlib's, which are not computed with.
    some = [c for c in cases if not reaches(c.function, {"real", "to_real"})]
    while some:
        done, out = emit(some)
        if done:
            break
        lines = [int(n) for n in re.findall(r"(?m)^\S+?:(\d+):\d+: error: ",
                                            out)]
        bad = {name for n in lines if n <= piac.lines
               for name in [max((s for s in starts if s[0] <= n),
                                default=(0, None))[1]] if name}
        here = {n - piac.lines - 1 for n in lines if n > piac.lines}
        left = [c for i, c in enumerate(some)
                if i not in here and not reaches(c.function, bad)]
        if len(left) == len(some):
            # The error is at an import, and does not say who uses it.
            by = {}
            for c in some:
                by.setdefault(c.function, []).append(c)
            left = [c for cs in by.values() if emit(cs)[0] for c in cs]
            if len(left) == len(some):
                sys.exit("compare.py: piac --emit=lean fails:\n" + out)
        some = left
    text = ""
    if some:
        with open(args.out + ".lean") as f:
            text = f.read()
        end = text.rindex("\nend ")
        text = text[:end] + "\n" + "\n".join(
            '#eval s!"agree {%d} {decide agree_lean_%d}"' % (i, i)
            for i in map(cases.index, some)) + "\n" + text[end:]
    with open(args.out + ".lean", "w") as f:
        f.write(text)
    return some


def report(args):
    with open(args.out + ".json") as f:
        made = json.load(f)
    with open(args.ran) as f:
        ran = {m[2]: m[1] for m in re.finditer(
            r"(?m)^\d+ (\S+) .*agree_probe example (\d+)$", f.read())}
    said = {}
    if args.lean_said:
        with open(args.lean_said) as f:
            said = dict(re.findall(r"agree (\d+) (true|false)", f.read()))
    calls, in_lean, wrong, left_out = {}, set(), made["wrong"], made["left_out"]
    for i, c in enumerate(made["cases"]):
        verdict = ran.get(str(i), "not run")
        states = "Z3 says %s" % c["value"]
        if verdict == "fail":
            wrong.append([c["call"], states +
                          ", and the compiled function another value"])
        if verdict in ("pass", "fail"):
            calls[c["function"]] = calls.get(c["function"], 0) + 1
        else:
            left_out.setdefault("compiled, it is " + verdict, []).append(
                c["function"])
        lean = said.get(str(i))
        if lean == "false":
            wrong.append([c["call"], states + ", and Lean another value"])
        if lean:
            in_lean.add(c["function"])
        elif c["lean"] and args.lean_said:
            left_out.setdefault("Lean does not decide it", []).append(
                c["function"])
    print("%s: %d of %d spec functions compared, in %d calls, and %d of them "
          "in Lean" % (made["file"], len(calls), made["total"],
                       sum(calls.values()), len(in_lean)))
    for why, fs in left_out.items():
        fs = [f for f in fs if f not in calls]
        if fs:
            print("  left out: %s: %s" % (", ".join(sorted(set(fs))), why))
    for call, how in wrong:
        print("the translations disagree: %s: %s" % (call, how))
    if len(calls) < args.at_least:
        print("error: --at-least=%d functions were to be compared" %
              args.at_least)
    sys.exit(1 if wrong or len(calls) < args.at_least else 0)


def run(args):
    with tempfile.TemporaryDirectory() as tmp:
        args.out = os.path.join(tmp, "out")
        write(args)
        harness = args.out + ".run"
        subprocess.run([args.cc, args.out + ".c", args.out + ".o"] +
                       args.link + ["-o", harness, "-lm"], check=True)
        args.ran = args.out + ".ran"
        with open(args.ran, "w") as f:
            subprocess.run([harness], stdout=f)
        args.lean_said = None
        if args.lean:
            args.lean_said = args.out + ".said"
            with open(args.lean_said, "w") as f:
                subprocess.run([args.lean, args.out + ".lean"], stdout=f,
                               stderr=subprocess.STDOUT)
        report(args)


def main():
    ap = argparse.ArgumentParser()
    modes = ap.add_subparsers(dest="mode", required=True)
    for name in ("write", "report", "run"):
        p = modes.add_parser(name)
        if name != "run":
            p.add_argument("--out", required=True)
        if name != "report":
            p.add_argument("--piac", required=True)
            p.add_argument("--iface-path", action="append", default=[])
            p.add_argument("--iface-dep-path", action="append", default=[])
            p.add_argument("--rows", type=int, default=6)
            p.add_argument("--jobs", type=int, default=2)
            # Enough for a call's value; a goal that needs more is left out.
            p.add_argument("--rlimit", type=int, default=20000000)
            p.add_argument("file")
        if name != "write":
            p.add_argument("--at-least", type=int, default=1)
        if name == "report":
            p.add_argument("--ran", required=True)
            p.add_argument("--lean-said")
        if name == "run":
            p.add_argument("--lean")
            p.add_argument("--cc", default=os.environ.get("CC", "cc"))
            p.add_argument("--link", action="append", default=[])
    args = ap.parse_args()
    {"write": write, "report": report, "run": run}[args.mode](args)


if __name__ == "__main__":
    main()
