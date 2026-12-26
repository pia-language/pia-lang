#!/usr/bin/env python3
"""tools/imac/macos_tests.py: which commit the iMac tests, and when it stops.

    python3 tests/ci/imac_tests_test.py
"""
import datetime
import os
import sys
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "tools", "imac"))
sys.path.insert(0, os.path.join(ROOT, "tools", "ci"))
import macos_main  # noqa: E402
import macos_tests  # noqa: E402

A, B = "a" * 40, "b" * 40


def at(hour, minute=0, day=5):
    return datetime.datetime(2026, 1, day, hour, minute)


def run(title, sha, status="completed", branch="main"):
    return {"display_title": title, "head_sha": sha, "status": status, "head_branch": branch}


def choose(runs, now, tested=(), last_night=None):
    return macos_tests.choose(runs, now, lambda sha: sha in tested, last_night)


class Choose(unittest.TestCase):
    MAIN = run(macos_main.MAIN_TITLE, A)

    def test_the_names_are_the_ones_ci_uses(self):
        self.assertEqual(macos_tests.MAIN_TITLE, macos_main.MAIN_TITLE)
        self.assertEqual(macos_tests.RELEASE_TITLE, macos_main.RELEASE_TITLE)

    def test_main_at_night_only(self):
        self.assertEqual(choose([self.MAIN], at(23, 30)), ("main", A))
        self.assertEqual(choose([self.MAIN], at(2)), ("main", A))
        self.assertIsNone(choose([self.MAIN], at(14)))
        self.assertIsNone(choose([self.MAIN], at(8)))

    def test_once_a_night(self):
        night = macos_tests.night_of(at(23, 30, day=5))
        self.assertEqual(night, macos_tests.night_of(at(3, day=6)))
        self.assertIsNone(choose([self.MAIN], at(3, day=6), last_night=night))
        self.assertEqual(choose([self.MAIN], at(23, 30, day=6), last_night=night), ("main", A))

    def test_a_tested_commit_is_left_alone(self):
        self.assertIsNone(choose([self.MAIN, run(macos_main.MAIN_TITLE, B)], at(2), tested=[A]))

    def test_a_release_at_any_hour_and_first(self):
        release = run("Release 0.3.0", B, status="in_progress")
        self.assertEqual(choose([self.MAIN, release], at(14)), ("release", B))
        self.assertIsNone(choose([self.MAIN, release], at(14), tested=[B]))
        self.assertIsNone(choose([run("Release 0.3.0", B)], at(14)))

    def test_other_runs_are_never_tested(self):
        self.assertIsNone(choose([run("CI", A), run(macos_main.MAIN_TITLE, B, branch="topic")], at(2)))


class Stop(unittest.TestCase):
    def test_stops_when_someone_comes_back(self):
        self.assertIsNotNone(macos_tests.must_stop("main", at(2), idle=5))
        self.assertIsNotNone(macos_tests.must_stop("release", at(14), idle=5))

    def test_main_stops_in_the_morning_and_a_release_does_not(self):
        self.assertIsNone(macos_tests.must_stop("main", at(9), idle=9999))
        self.assertIsNotNone(macos_tests.must_stop("main", at(9, 30), idle=9999))
        self.assertIsNone(macos_tests.must_stop("release", at(14), idle=9999))


class Read(unittest.TestCase):
    def test_idle_time_is_in_nanoseconds(self):
        self.assertEqual(macos_tests.parse_idle('  |   "HIDIdleTime" = 90000000000\n'), 90)

    def test_only_a_final_status_of_this_name_is_a_result(self):
        def status(state, context=macos_tests.CONTEXT):
            return {"state": state, "context": context}
        self.assertIsNone(macos_tests.result([status("pending"), status("error")]))
        self.assertIsNone(macos_tests.result([status("success", "other")]))
        self.assertEqual(macos_tests.result([status("pending"), status("failure")]), "failure")


if __name__ == "__main__":
    unittest.main()
