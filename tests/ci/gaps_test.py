#!/usr/bin/env python3
"""tools/pia-check/gaps.py: reading pia-check's report, and what counts as a
new gap. The report's lines are read from pia-check.pia itself, so a line that
is reworded there and not in gaps.py fails here and not one night later.

    python3 tests/ci/gaps_test.py
"""
import json
import os
import sys
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "tools", "pia-check"))
import gaps  # noqa: E402

NONE = dict.fromkeys(gaps.LINES, 0)


def report(**counts):
    return "".join("%d %s\n" % (counts.get(k, 0), words) for k, words in gaps.LINES.items())


class Read(unittest.TestCase):
    def test_counts(self):
        self.assertEqual(gaps.read("7 goals ask what the rules here say of the code\n"
                                   + report(goals=5, calls=2)), dict(NONE, goals=5, calls=2))

    def test_a_missing_line_is_no_report(self):
        self.assertIsNone(gaps.read(report().split("\n", 1)[1]))

    def test_the_lines_are_those_pia_check_writes(self):
        with open(os.path.join(ROOT, "tools", "pia-check", "pia-check.pia")) as f:
            source = f.read()
        for words in gaps.LINES.values():
            self.assertIn('" %s"' % words, source)


class Compare(unittest.TestCase):
    def test_same(self):
        self.assertEqual(gaps.compare({"a": {"goals": 2}, "b": {}}, {"a": dict(NONE, goals=2), "b": NONE}),
                         ([], [], []))

    def test_more_is_worse_and_less_is_better(self):
        worse, better, new = gaps.compare({"a": {"goals": 2, "facts": 1}}, {"a": dict(NONE, goals=3)})
        self.assertEqual(worse, ["a: goals 3, listed 2"])
        self.assertEqual(better, ["a: facts 0, listed 1"])
        self.assertEqual(new, [])

    def test_a_listed_file_that_is_refused_is_worse(self):
        self.assertEqual(len(gaps.compare({"a": {}}, {"a": None})[0]), 1)

    def test_a_file_that_is_gone_or_new_fails_nothing(self):
        worse, better, new = gaps.compare({"a": {}}, {"b": dict(NONE, calls=1), "c": None})
        self.assertEqual(worse, [])
        self.assertEqual(better, ["a: no longer in the corpus"])
        self.assertEqual(new, ["b: 1 calls"])


class List(unittest.TestCase):
    def test_it_names_known_counts(self):
        with open(os.path.join(ROOT, "tools", "pia-check", "gaps.json")) as f:
            listed = json.load(f)
        self.assertGreater(len(listed["files"]), 200)
        for counts in listed["files"].values():
            self.assertLessEqual(set(counts), set(gaps.LINES))
            self.assertTrue(all(n > 0 for n in counts.values()))


if __name__ == "__main__":
    unittest.main()
