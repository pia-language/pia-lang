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


class Nightly(unittest.TestCase):
    LOST = ("cancelled", [NO_MACHINE])

    def job(self, jobs, **about):
        jobs = [{"name": name, "conclusion": c, "says": says} for name, (c, says) in jobs]
        found = macos_main.nightly_job([run(1, title="CI", **about)], lambda r: jobs, lambda j: j["says"])
        return found and found["name"]

    def test_only_the_lost_benchmark_job_is_rerun(self):
        # The night of 27 December: a Linux shard had failed as well.
        piac = "build piac for the benchmark (macOS arm64)"
        jobs = [("proof benchmark (Linux, shard 3/6)", ("failure", [])), (piac, self.LOST),
                ("proof benchmark (macOS, shard ${{ matrix.shard }}/3)", ("skipped", []))]
        self.assertEqual(self.job(jobs), piac)
        self.assertEqual(self.job(jobs, status="in_progress"), None)
        self.assertEqual(self.job(jobs, attempt=macos_main.MAX_ATTEMPTS), None)

    def test_a_lost_shard(self):
        shard = "proof benchmark (macOS, shard %d/3)"
        self.assertEqual(self.job([(shard % 1, ("success", [])), (shard % 2, self.LOST)]), shard % 2)

    def test_a_failure_is_not_rerun(self):
        self.assertEqual(self.job([("proof benchmark (macOS, shard 1/3)", ("failure", []))]), None)
        self.assertEqual(macos_main.nightly_job([], None, None), None)

    def test_a_release_holds_it_back(self):
        going = run(2, title="Release 0.3.0", status="queued")
        self.assertEqual(macos_main.release_going([run(1), going]), going)
        self.assertEqual(macos_main.release_going([run(1, status="queued")]), None)


class File(unittest.TestCase):
    def test_failed_macos_jobs(self):
        jobs = [{"name": "bazel test (macOS arm64, shard 3/3)", "conclusion": "failure"},
                {"name": "bazel test (macOS arm64, shard 1/3)", "conclusion": "cancelled"},
                {"name": "prove (macOS arm64, shard 1/4)", "conclusion": "success"},
                {"name": "bazel test (Linux x86_64)", "conclusion": "failure"}]
        self.assertEqual(macos_main.failed_macos(jobs), ["bazel test (macOS arm64, shard 3/3)"])

    def file(self, runs, failed=(), named=()):
        found = macos_main.to_file(runs, lambda r: r["id"] in failed, lambda r: r["id"] in named)
        return found and found["id"]

    def test_a_failed_run_no_issue_names_is_filed(self):
        # #2158: a failed shard beside one that lost its machine filed nothing.
        self.assertEqual(self.file([run(1, attempt=3)], failed=[1]), 1)

    def test_only_once(self):
        self.assertEqual(self.file([run(1)], failed=[1], named=[1]), None)

    def test_not_while_going_or_when_nothing_failed(self):
        self.assertEqual(self.file([run(1, status="in_progress")], failed=[1]), None)
        self.assertEqual(self.file([run(1)]), None)

    def test_only_main_s_newest_run(self):
        release = run(3, title="Release 0.3.0")
        self.assertEqual(self.file([run(2), run(1)], failed=[1]), None)
        self.assertEqual(self.file([release, run(1)], failed=[1, 3]), 1)


if __name__ == "__main__":
    unittest.main()
