"""What tools/ci/crash_reports.py prints of a macOS crash report (#2586)."""

import contextlib
import importlib.util
import io
import json
import pathlib
import tempfile
import unittest

PATH = pathlib.Path(__file__).resolve().parents[2] / "tools/ci/crash_reports.py"
SPEC = importlib.util.spec_from_file_location("crash_reports", PATH)
crash_reports = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(crash_reports)

REPORT = {
    "procName": "piac",
    "captureTime": "2027-01-01 22:40:05.9 +0000",
    "exception": {
        "type": "EXC_BAD_ACCESS",
        "signal": "SIGSEGV",
        "subtype": "KERN_INVALID_ADDRESS at 0x8",
    },
    "faultingThread": 1,
    "threads": [
        {"frames": [{"imageIndex": 0, "imageOffset": 16, "symbol": "main", "symbolLocation": 4}]},
        {
            "frames": [
                {"imageIndex": 0, "imageOffset": 4096, "symbol": "solveJob", "symbolLocation": 40,
                 "sourceFile": "Jobs.cpp", "sourceLine": 160},
                {"imageIndex": 1, "imageOffset": 255},
            ]
        },
    ],
    "usedImages": [{"name": "piac"}, {"name": "libsystem_pthread.dylib"}],
}


class CrashReports(unittest.TestCase):
    def run_on(self, files):
        with tempfile.TemporaryDirectory() as tmp:
            reports, out = pathlib.Path(tmp, "in"), pathlib.Path(tmp, "out")
            reports.mkdir()
            for name, text in files.items():
                (reports / name).write_text(text)
            said = io.StringIO()
            with contextlib.redirect_stdout(said):
                crash_reports.main(out, reports)
            kept = sorted(p.name for p in out.glob("*")) if out.exists() else []
            return said.getvalue(), kept

    def test_prints_the_thread_that_crashed(self):
        said, kept = self.run_on({"piac.ips": '{"app_name":"piac"}\n' + json.dumps(REPORT, indent=2)})
        self.assertIn("EXC_BAD_ACCESS SIGSEGV KERN_INVALID_ADDRESS at 0x8", said)
        self.assertIn("thread 1 of 2 crashed:", said)
        self.assertIn("piac  solveJob + 40 (Jobs.cpp:160)", said)
        self.assertIn("libsystem_pthread.dylib  +0xff", said)
        self.assertNotIn("main + 4", said)
        self.assertEqual(kept, ["piac.ips"])

    def test_keeps_a_report_it_cannot_read(self):
        said, kept = self.run_on({"odd.ips": "not JSON"})
        self.assertIn("not read", said)
        self.assertEqual(kept, ["odd.ips"])

    def test_says_when_nothing_crashed(self):
        said, kept = self.run_on({})
        self.assertEqual((said, kept), ("No crash reports.\n", []))


if __name__ == "__main__":
    unittest.main()
