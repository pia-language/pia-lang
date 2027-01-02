#!/usr/bin/env python3
"""tools/audit: that the audit of piac (#1638) can find something. A piac that
proves everything has to be caught, and so does one that refuses everything.

    python3 tests/ci/audit_test.py
"""
import json
import os
import stat
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "tools", "audit"))
import audit  # noqa: E402
import programs  # noqa: E402

SEEDS = range(40)


class Arithmetic(unittest.TestCase):
    def test_what_does_not_fit(self):
        self.assertEqual(programs.fit(128, "i8", "wrap"), -128)
        self.assertEqual(programs.fit(-1, "u16", "wrap"), 65535)
        self.assertEqual(programs.fit(300, "u8", "saturate"), 255)
        self.assertEqual(programs.fit(-129, "i8", "saturate"), -128)
        self.assertEqual(programs.fit(-128, "i8", "proof"), -128)
        with self.assertRaises(programs.Undefined):
            programs.fit(256, "u8", "proof")

    def test_a_view_writes_what_it_views(self):
        whole = programs.View([1, 2, 3])
        programs.View(whole.cells, 1, 2).set(0, 9)
        self.assertEqual(whole.cells, [1, 9, 3])
        self.assertEqual(programs.copy(whole).cells, [1, 9, 3])


class Programs(unittest.TestCase):
    def test_a_seed_gives_one_program(self):
        for seed in SEEDS:
            a, b = programs.Program(seed), programs.Program(seed)
            self.assertEqual((a.decls, a.last, [s[0] for s in a.steps]), (b.decls, b.last, [s[0] for s in b.steps]))

    def test_known_names_are_ones_that_programs_reads(self):
        with open(os.path.join(ROOT, "tools", "audit", "known.json")) as f:
            known = json.load(f)
        with open(programs.__file__) as f:
            source = f.read()
        for name in known:
            self.assertIn('"%s"' % name, source)


class Asks(unittest.TestCase):
    """What the audit says of a piac that always answers the same."""

    def outcomes(self, script):
        with tempfile.TemporaryDirectory() as tmp:
            piac = os.path.join(tmp, "piac")
            with open(piac, "w") as f:
                f.write("#!/bin/sh\n" + script)
            os.chmod(piac, os.stat(piac).st_mode | stat.S_IXUSR)
            a = audit.Audit(piac, tmp, {})
            a.runs = lambda *_: "ran"     # there is no object to link
            return {x for seed in SEEDS for x in a.ask("values", seed)}

    def test_one_that_proves_everything(self):
        found = self.outcomes("exit 0\n")
        self.assertIn("FALSE PROOF", found)
        self.assertIn("UNDEFINED PROVED", found)

    def test_one_that_proves_nothing(self):
        found = self.outcomes("echo 'a.pia:999:1: failed: the assertion holds'; exit 1\n")
        self.assertIn("TRUTH REFUSED", found)
        self.assertIn("lie refused", found)
        self.assertNotIn("FALSE PROOF", found)

    def test_one_that_stops(self):
        self.assertTrue(any(x.startswith("CRASH") for x in self.outcomes("kill -SEGV $$\n")))


if __name__ == "__main__":
    unittest.main()
