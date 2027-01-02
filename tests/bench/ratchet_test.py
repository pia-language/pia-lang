#!/usr/bin/env python3
"""tools/bench/ratchet.py: which baselines move, and when a noisy metric's
drop waits for a second run to agree (#1098), and a proof corpus file the
baseline lacks joining it (#1315), and the macOS baseline moving on its
own (#1646), and which raised budgets no open issue names.

    python3 tests/bench/ratchet_test.py
"""
import json
import os
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "tools", "bench"))
import ratchet  # noqa: E402
import records as rec  # noqa: E402

GATES = rec.load_gates()
RSS = "compiler/lambda_captures/peak_rss_kib"
INSTR = "compiler/lambda_captures/total_instructions"


def records(**values):
    """{id: record} for compiler metrics of lambda_captures."""
    out = {}
    for metric, value in values.items():
        ident = "compiler/lambda_captures/" + metric
        out[ident] = {"suite": "compiler", "name": "lambda_captures",
                      "metric": metric, "value": value}
    return out


def plan(now, base, confirm=None):
    downs, ups, unaccepted, held, news, unconfirmed = ratchet.plan(
        now, base, GATES, {}, confirm)
    return ({r["id"]: r["now"] for r in downs},
            {r["id"]: r["now"] for r in unconfirmed})


class Confirm(unittest.TestCase):
    def test_peak_rss_is_confirmed(self):
        self.assertTrue(GATES["compiler"]["peak_rss_kib"].get("confirm"))

    def test_counter_drops_on_one_run(self):
        downs, unconfirmed = plan(records(total_instructions=90),
                                  records(total_instructions=100))
        self.assertEqual(downs, {INSTR: 90})
        self.assertEqual(unconfirmed, {})

    def test_one_low_reading_stays(self):
        # #1016: one nightly read 100.67k against a 404.32k baseline, and its
        # own CI run read 184.24k.
        downs, unconfirmed = plan(records(peak_rss_kib=100670),
                                  records(peak_rss_kib=404320))
        self.assertEqual(downs, {})
        self.assertEqual(unconfirmed, {RSS: 100670})

    def test_disagreeing_run_holds_the_drop(self):
        downs, unconfirmed = plan(records(peak_rss_kib=100670),
                                  records(peak_rss_kib=404320),
                                  records(peak_rss_kib=400000))
        self.assertEqual(downs, {})
        self.assertEqual(unconfirmed, {RSS: 100670})

    def test_agreeing_runs_lock_the_dearer(self):
        downs, unconfirmed = plan(records(peak_rss_kib=100670),
                                  records(peak_rss_kib=404320),
                                  records(peak_rss_kib=184240))
        self.assertEqual(downs, {RSS: 184240})
        self.assertEqual(unconfirmed, {})
        downs, _ = plan(records(peak_rss_kib=184240),
                        records(peak_rss_kib=404320),
                        records(peak_rss_kib=100670))
        self.assertEqual(downs, {RSS: 184240})

    def test_noise_moves_nothing(self):
        downs, unconfirmed = plan(records(peak_rss_kib=66000),
                                  records(peak_rss_kib=65000),
                                  records(peak_rss_kib=60000))
        self.assertEqual((downs, unconfirmed), ({}, {}))

    def test_body_lists_unconfirmed(self):
        row = {"id": RSS, "base": 404320, "now": 100670, "change_pct": -75.1}
        self.assertIn("Unconfirmed (1)", ratchet.pr_body({"unconfirmed": [row]}))


class Adopt(unittest.TestCase):
    """A corpus file the baseline lacks joins it whole (#1315): left out,
    the gate never fails on it, and proof_bench.py --shard weighs it at a
    second."""

    def setUp(self):
        self.row = {"cost": 5000, "clauses": 70, "goals": 9, "solved": 9,
                    "cached": 0, "wall_ms_n": 199000.0, "encode_ms_n": 114000.0}
        self.base = {"files": {"lib/Old.pia": {"cost": 10, "goals": 1}}}
        fd, self.path = tempfile.mkstemp(suffix=".json")
        with os.fdopen(fd, "w") as f:
            json.dump({"files": {"lib/Old.pia": {"cost": 10, "goals": 1},
                                 "lib/New.pia": self.row}}, f)

    def tearDown(self):
        os.unlink(self.path)

    def test_plan_marks_a_missing_proof_file(self):
        now = rec.by_id(rec.read("proof", [self.path], GATES))
        base = rec.by_id(rec.from_proof(self.base, GATES))
        news = ratchet.plan(now, base, GATES, {})[4]
        adopted = {rec.split_id(r["id"])[1] for r in news if r.get("adopted")}
        self.assertEqual(adopted, {"lib/New.pia"})

    def test_adopt_copies_every_number(self):
        added, _ = ratchet.adopt(self.base, [self.path], {"lib/New.pia"})
        self.assertEqual(added, ["lib/New.pia"])
        self.assertEqual(self.base["files"]["lib/New.pia"], self.row)
        self.assertEqual(self.base["files"]["lib/Old.pia"], {"cost": 10, "goals": 1})

    def test_adopt_keeps_what_the_baseline_has(self):
        self.assertEqual(ratchet.adopt(self.base, [self.path], {"lib/Old.pia"}), ([], []))
        self.assertEqual(self.base["files"]["lib/Old.pia"], {"cost": 10, "goals": 1})

    def test_drifted_wall_times_reweigh_the_shards(self):
        self.base["files"]["lib/Old.pia"]["wall_ms_n"] = 1000.0
        with open(self.path, "w") as f:
            json.dump({"files": {"lib/Old.pia": {"cost": 99, "wall_ms_n": 4000.0,
                                                 "encode_ms_n": 3000.0}}}, f)
        self.assertEqual(ratchet.adopt(self.base, [self.path], set()), ([], ["lib/Old.pia"]))
        # The times move; the gated cost does not.
        self.assertEqual(self.base["files"]["lib/Old.pia"],
                         {"cost": 10, "goals": 1, "wall_ms_n": 4000.0, "encode_ms_n": 3000.0})

    def test_noisy_wall_times_stay(self):
        self.base["files"]["lib/Old.pia"]["wall_ms_n"] = 1000.0
        with open(self.path, "w") as f:
            json.dump({"files": {"lib/Old.pia": {"cost": 10, "wall_ms_n": 1200.0}}}, f)
        self.assertEqual(ratchet.adopt(self.base, [self.path], set()), ([], []))
        self.assertEqual(self.base["files"]["lib/Old.pia"]["wall_ms_n"], 1000.0)

    def test_other_suites_adopt_nothing(self):
        news = ratchet.plan(records(peak_rss_kib=100), {}, GATES, {})[4]
        self.assertEqual(news, [])

    def test_body_lists_adopted(self):
        body = ratchet.pr_body({"adopted": ["lib/New.pia"]})
        self.assertIn("Adopted (1)", body)
        self.assertIn("`lib/New.pia`", body)


class Macos(unittest.TestCase):
    """--proof-macos moves tools/bench/baseline-macos.json, never the x86_64
    baseline, and names its rows macos:proof/... (#1646)."""

    def setUp(self):
        self.dir = tempfile.mkdtemp()
        self.macos = os.path.join(self.dir, "baseline-macos.json")
        self.linux = os.path.join(self.dir, "baseline.json")
        for path, cost in ((self.macos, 200), (self.linux, 100)):
            with open(path, "w") as f:
                json.dump({"files": {"lib/A.pia": {"cost": cost, "goals": 1}}}, f)
        self.run_path = os.path.join(self.dir, "bench-macos-1.json")
        with open(self.run_path, "w") as f:
            json.dump({"files": {"lib/A.pia": {"cost": 50, "goals": 1}}}, f)
        self.out = os.path.join(self.dir, "plan.json")
        self.saved = (ratchet.BASELINE_MACOS, dict(ratchet.gate.BASELINES), sys.argv)
        ratchet.BASELINE_MACOS = self.macos
        ratchet.gate.BASELINES["proof"] = self.linux

    def tearDown(self):
        ratchet.BASELINE_MACOS, baselines, sys.argv = self.saved
        ratchet.gate.BASELINES.update(baselines)

    def test_moves_only_the_macos_baseline(self):
        sys.argv = ["ratchet.py", "--proof-macos", self.run_path, "--write",
                    "--out", self.out]
        self.assertEqual(ratchet.main(), 0)
        with open(self.macos) as f:
            self.assertEqual(json.load(f)["files"]["lib/A.pia"]["cost"], 50)
        with open(self.linux) as f:
            self.assertEqual(json.load(f)["files"]["lib/A.pia"]["cost"], 100)
        with open(self.out) as f:
            plan = json.load(f)
        self.assertEqual([r["id"] for r in plan["down"]], ["macos:proof/lib/A.pia/cost"])


class Uncovered(unittest.TestCase):
    """The raises CI files an issue for: those whose program no issue names."""

    def rows(self, *issues):
        report = {"down": [{"id": "proof/lib/Pia/Chan.pia/cost"}], "up": [
            {"id": "proof/lib/Pia/Mem/Heap.pia/cost", "base": 10, "now": 20,
             "change_pct": 100.0, "reason": "#1 | a new goal"},
            {"id": "macos:proof/lib/Pia/Rope.pia/cost", "base": 10, "now": 12,
             "change_pct": 20.0}]}
        return ratchet.uncovered(report, list(issues))

    def test_an_issue_covers_the_program_it_names(self):
        rows = self.rows({"title": "Heap", "body": "| `lib/Pia/Mem/Heap.pia` cost |"},
                         {"title": "no description", "body": None})
        self.assertEqual([r["id"] for r in rows], ["macos:proof/lib/Pia/Rope.pia/cost"])

    def test_the_full_metric_name_covers_it(self):
        rows = self.rows({"title": "", "body": "`proof/lib/Pia/Mem/Heap.pia/cost`"},
                         {"title": "lib/Pia/Rope.pia is slow.", "body": ""})
        self.assertEqual(rows, [])

    def test_a_module_may_go_by_its_short_path_or_its_name(self):
        rows = self.rows({"title": "", "body": "| `Mem/Heap.pia` cost |\nPia.Rope."})
        self.assertEqual(rows, [])

    def test_neither_a_longer_path_nor_a_pull_request_covers_it(self):
        rows = self.rows({"title": "", "body": "lib/Pia/Mem/Heap.pia.md old/lib/Pia/Rope.pia "
                          "Pia.Mem.Heap.Heaps"},
                         {"title": "lib/Pia/Rope.pia", "body": "", "pull_request": {}})
        self.assertEqual(len(rows), 2)

    def test_the_issue_lists_each_raise(self):
        body = ratchet.issue_body(self.rows(), "0123abcd")
        self.assertIn("0123abcd", body)
        self.assertIn("| `macos:proof/lib/Pia/Rope.pia/cost` | 10 | 12 | +20.0% |", body)
        self.assertIn("#1 \\| a new goal", body)


if __name__ == "__main__":
    unittest.main()
