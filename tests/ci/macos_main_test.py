#!/usr/bin/env python3
"""tools/ci/macos_main.py: when main's macOS run is re-run, left alone, or
followed by one of a newer commit.

    python3 tests/ci/macos_main_test.py
"""
import os
import sys
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "tools", "ci"))
import macos_main  # noqa: E402

OLD, NEW = "a" * 40, "b" * 40
NO_MACHINE = "The job was not acquired by Runner of type hosted even after multiple attempts"


def run(ident, title=macos_main.MAIN_TITLE, sha=OLD, status="completed", attempt=1, branch="main"):
    return {"id": ident, "display_title": title, "head_sha": sha, "status": status,
            "run_attempt": attempt, "head_branch": branch}


def decide(runs, head=NEW, **verdicts):
    action, ident, _ = macos_main.decide(runs, head, lambda r: verdicts[f"r{r['id']}"])
    return action, ident


class Verdict(unittest.TestCase):
    def verdict(self, *jobs):
        jobs = [{"name": name[0] if name else "job", "conclusion": c, "says": says}
                for c, says, *name in jobs]
        return macos_main.verdict(jobs, lambda job: job["says"])

    def test_lost_only_when_machines_are_all_that_was_missing(self):
        ok, skipped = ("success", []), ("skipped", [])
        lost = ("cancelled", [NO_MACHINE, "Due to capacity constraints"])
        self.assertEqual(self.verdict(ok, skipped), "passed")
        self.assertEqual(self.verdict(ok, lost, skipped), "lost")
        self.assertEqual(self.verdict(lost, ("failure", [])), "failed")
        self.assertEqual(self.verdict(lost, ("timed_out", [])), "failed")
        # Cancelled by hand.
        self.assertEqual(self.verdict(lost, ("cancelled", ["The run was canceled by @someone."])), "failed")

    def test_a_published_release_is_done(self):
        lost = ("cancelled", [NO_MACHINE])
        self.assertEqual(self.verdict(lost, ("success", [], "publish release")), "passed")
        self.assertEqual(self.verdict(lost, ("skipped", [], "publish release")), "lost")


class Decide(unittest.TestCase):
    def test_first_run(self):
        self.assertEqual(decide([]), ("start", None))

    def test_a_going_run_is_left_to_finish(self):
        self.assertEqual(decide([run(1, status="in_progress")]), ("wait", None))

    def test_lost_jobs_are_rerun_before_a_newer_commit(self):
        self.assertEqual(decide([run(1)], r1="lost"), ("rerun", 1))

    def test_attempts_are_capped(self):
        last = run(1, attempt=macos_main.MAX_ATTEMPTS)
        self.assertEqual(decide([last], r1="lost"), ("start", None))
        self.assertEqual(decide([last], head=OLD, r1="lost"), ("wait", None))

    def test_a_failure_is_never_rerun(self):
        self.assertEqual(decide([run(1)], r1="failed"), ("start", None))
        self.assertEqual(decide([run(1)], head=OLD, r1="failed"), ("wait", None))

    def test_passed(self):
        self.assertEqual(decide([run(1)], r1="passed"), ("start", None))
        self.assertEqual(decide([run(1)], head=OLD, r1="passed"), ("wait", None))

    def test_a_release_goes_first(self):
        release = run(2, title="Release 0.3.0", branch="main")
        self.assertEqual(decide([release, run(1)], r2="lost", r1="lost"), ("rerun", 2))
        self.assertEqual(decide([release, run(1)], r2="passed", r1="lost"), ("rerun", 1))
        going = run(3, title="CI", branch="release/0.2", status="in_progress")
        self.assertEqual(decide([going, run(1)], r1="lost"), ("wait", None))

    def test_other_manual_runs_are_not_touched(self):
        other = run(2, title="CI", branch="release/0.2")
        branch = run(4, title="CI", branch="bench/ratchet", status="in_progress")
        self.assertEqual(decide([branch, other, run(1)], r1="lost"), ("rerun", 1))


if __name__ == "__main__":
    unittest.main()
