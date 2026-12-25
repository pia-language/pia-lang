#!/usr/bin/env python3
"""Turns the litmus battery into code that runs (ADR 0102, section 7).

  battery.py <out.pia> <out.h> <mp.pia> <sb.pia> ...

Reads each `litmus` of the files and writes a Pia module with one function
per thread, whose accesses are the thread's own, and a C table that
litmus_test.c runs. A test's verdict on each model, which is what the machine
is held to, comes from the report the file expects of piac
(`// CHECK: mp.pia:12:1: proved: no x86-TSO execution of 'mp_rel_acq' ...`),
so a new test in the battery runs here with nothing more to write.

A test of a data race (`"race"`) has no outcome to look for, and is left out.
"""

import os
import re
import sys

TOKEN = re.compile(r'"([^"]*)"|(\d+)|([A-Za-z_]+)|([\[\];])')
VERDICT = re.compile(
    r"(proved|failed): no (RC11|x86-TSO|Armv8) execution of '(\w+)'")


def fail(message):
    sys.exit("battery.py: " + message)


def without_comments(text):
    """`text` with its (nested) comments as spaces."""
    out, depth, i = [], 0, 0
    while i < len(text):
        two = text[i:i + 2]
        if two == "(*":
            depth, i = depth + 1, i + 2
        elif two == "*)" and depth:
            depth, i = depth - 1, i + 2
        else:
            out.append(" " if depth else text[i])
            i += 1
    return "".join(out)


class Reader:
    """The arguments of `litmus`: strings, numbers and lists of events."""

    def __init__(self, text, where):
        self.tokens = [m.groups() for m in TOKEN.finditer(text)]
        self.at = 0
        self.where = where

    def next(self):
        if self.at == len(self.tokens):
            fail("%s: the test ends early" % self.where)
        self.at += 1
        return self.tokens[self.at - 1]

    def string(self):
        s = self.next()[0]
        if s is None:
            fail("%s: expected a string" % self.where)
        return s

    def items(self):
        """`[ word arg ...; ... ]`, each as a tuple, or a list for `thread`."""
        if self.next()[3] != "[":
            fail("%s: expected a list" % self.where)
        out, item = [], []
        while True:
            string, number, word, mark = self.next()
            if mark == "[":
                self.at -= 1
                item.append(self.items())
            elif mark in ("]", ";"):
                if item:
                    out.append(tuple(item))
                item = []
                if mark == "]":
                    return out
            else:
                item.append(string if string is not None
                            else int(number) if number else word)


def read(path):
    text = open(path, encoding="utf-8").read()
    verdicts = {}
    for verdict, model, name in VERDICT.findall(text):
        verdicts.setdefault(name, {})[model] = verdict == "proved"
    tests = []
    parts = re.split(r"^litmus ", without_comments(text), flags=re.M)
    for part in parts[1:]:
        r = Reader(part, path)
        name = r.string()
        threads = [t[1] for t in r.items()]
        verdict = r.string()
        conds = r.items()
        if verdict == "race":
            continue
        expected = verdicts.get(name, {})
        if set(expected) != {"RC11", "x86-TSO", "Armv8"}:
            fail("%s: the report expected of '%s' has no verdict for each of "
                 "RC11, x86-TSO and Armv8" % (path, name))
        tests.append((name, threads, conds, expected))
    return tests


def statement(op):
    """One event as Pia, and the register it sets, or None."""
    kind, args = op[0], op[1:]
    if kind == "write":
        return "%s.[0] <- %d" % args, None
    if kind == "read":
        return "%s.[0]" % args[0], args[1]
    if kind == "store":
        return "atomic_store %s %s %d" % args, None
    if kind == "store_from":
        return "atomic_store %s %s %s" % args, None
    if kind == "load":
        return "atomic_load %s %s" % args[:2], args[2]
    if kind == "load_ordered":
        return "@ordered (atomic_load %s %s)" % args[:2], args[2]
    if kind == "swap":
        return "atomic_swap %s %s %d" % args[:3], args[3]
    if kind == "fetch_add":
        return "@wrap (atomic_add %s %s %d)" % args[:3], args[3]
    if kind == "barrier":
        return "fence %s" % args, None
    fail("no code for the event '%s'; add it to statement()" % kind)


def location(op):
    """The location an event is at, and whether it is a plain one."""
    if op[0] == "barrier":
        return None, False
    if op[0] in ("write", "read"):
        return op[1], True
    return op[2], False


def main():
    out_pia, out_h, paths = sys.argv[1], sys.argv[2], sys.argv[3:]
    sigs, lets, protos, rows = [], [], [], []
    for path in sorted(paths):
        for name, threads, conds, expected in read(path):
            plain, order = {}, []
            for op in (op for t in threads for op in t):
                loc, is_plain = location(op)
                if loc is None:
                    continue
                if loc not in order:
                    order.append(loc)
                if plain.setdefault(loc, is_plain) != is_plain:
                    fail("%s: '%s' is both plain and atomic in '%s'"
                         % (path, loc, name))
            registers = {}
            for t, ops in enumerate(threads):
                fn = "%s_%d" % (name, t)
                params = ["(%s : %s)" % (l, "inout mutable [u32; 1]"
                                         if plain[l] else "borrowed atomic u32")
                          for l in order]
                body, mine = [], []
                for op in ops:
                    code, reg = statement(op)
                    if reg:
                        registers[reg] = (t, len(mine))
                        mine.append(reg)
                        body.append("  let %s = %s in" % (reg, code))
                    else:
                        body.append("  %s;" % code)
                if len(mine) > 2:
                    fail("%s: thread %d of '%s' has more than two registers"
                         % (path, t, name))
                # The registers as one u64, the second in its high half.
                for i, reg in enumerate(mine):
                    body.append("  let wide%d : u64 = %s in" % (i, reg))
                result = ["0", "wide0", "wide0 + (wide1 << 32)"][len(mine)]
                sigs.append("  let %s : %s -> u64" % (fn, " -> ".join(params)))
                lets.append("let %s %s : u64\n=\n%s\n  %s\n" % (
                    fn, " ".join(params), "\n".join(body), result))
                protos.append("uint64_t %s(%s);" % (
                    fn, ", ".join(["uint32_t *"] * len(order))))
            checks = []
            for kind, what, value in conds:
                if kind == "is":
                    t, i = registers[what]
                    checks.append("(uint32_t)(r[%d] >> %d) == %d"
                                  % (t, 32 * i, value))
                else:
                    checks.append("m[%d] == %d" % (order.index(what), value))
            calls = "\n".join(
                "static uint64_t %s_run%d(uint32_t *const *m) { return "
                "%s_%d(%s); }" % (name, t, name, t, ", ".join(
                    "m[%d]" % i for i in range(len(order))))
                for t in range(len(threads)))
            protos.append(calls)
            protos.append(
                "static int %s_seen(const uint64_t *r, const uint32_t *m) {\n"
                "  (void)r, (void)m;\n  return %s;\n}" % (
                    name, " && ".join(checks)))
            rows.append('    {"%s", %d, %d, {%s}, %s_seen, %d, %d, %d},' % (
                name, len(threads), len(order),
                ", ".join("%s_run%d" % (name, t) for t in range(len(threads))),
                name, expected["RC11"], expected["x86-TSO"],
                expected["Armv8"]))
    if not rows:
        fail("no litmus test in " + " ".join(paths))
    with open(out_pia, "w", encoding="utf-8") as f:
        f.write("(* Written by tests/memory/hardware/battery.py. *)\n"
                "module Litmus : Battery\n\ninterface Battery @abi(c) = sig\n"
                + "\n".join(sigs) + "\nend\n\n" + "\n".join(lets))
    with open(out_h, "w", encoding="utf-8") as f:
        f.write("// Written by tests/memory/hardware/battery.py.\n"
                + "\n".join(protos)
                + "\n\nstatic const struct test battery[] = {\n"
                + "\n".join(rows) + "\n};\n")


main()
