#!/usr/bin/env python3
"""tools/bench/ratchet.py: which baselines move, and when a noisy metric's
drop waits for a second run to agree (#1098).

    python3 tests/bench/ratchet_test.py
"""
import os
import sys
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


if __name__ == "__main__":
    unittest.main()
