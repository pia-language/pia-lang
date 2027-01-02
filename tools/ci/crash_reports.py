#!/usr/bin/env python3
"""Prints and keeps macOS's reports of the tools that crashed in a CI job.

    python3 tools/ci/crash_reports.py <dir>

Bazel says only that an action ended in a "Segmentation fault". macOS writes
what each thread was doing to ~/Library/Logs/DiagnosticReports, and the
machine is gone when the job ends, so a crash that does not come again
left nothing to look at (#2586). This copies each report into <dir> and
prints the stack of the thread that crashed, for the log. It always exits 0:
it runs in a job that has failed already.
"""

import json
import pathlib
import shutil
import sys

REPORTS = pathlib.Path.home() / "Library/Logs/DiagnosticReports"
FRAMES = 60


def frame_text(frame, images):
    """One frame: the image, and the symbol or the offset into the image."""
    at = frame.get("imageIndex", -1)
    image = images[at].get("name", "?") if 0 <= at < len(images) else "?"
    if "symbol" in frame:
        where = f"{frame['symbol']} + {frame.get('symbolLocation', 0)}"
    else:
        where = f"+{frame.get('imageOffset', 0):#x}"
    line = f" ({frame['sourceFile']}:{frame.get('sourceLine', 0)})" if "sourceFile" in frame else ""
    return f"{image}  {where}{line}"


def summary(text):
    """A report's lines for the log. An .ips file is a line of JSON about the
    report, then the report as JSON."""
    _, _, body = text.partition("\n")
    report = json.loads(body)
    exception = report.get("exception", {})
    lines = [
        f"{report.get('procName', '?')} at {report.get('captureTime', '?')}: "
        f"{exception.get('type', '?')} {exception.get('signal', '?')} "
        f"{exception.get('subtype', '')}".rstrip()
    ]
    images = report.get("usedImages", [])
    threads = report.get("threads", [])
    at = report.get("faultingThread", 0)
    if at < len(threads):
        frames = threads[at].get("frames", [])
        lines.append(f"thread {at} of {len(threads)} crashed:")
        for k, frame in enumerate(frames[:FRAMES]):
            lines.append(f"  {k:3} {frame_text(frame, images)}")
        if len(frames) > FRAMES:
            lines.append(f"  ... {len(frames) - FRAMES} more")
    return lines


def main(out, reports=REPORTS):
    found = sorted(reports.glob("*.ips")) if reports.is_dir() else []
    if not found:
        print("No crash reports.")
        return
    out.mkdir(parents=True, exist_ok=True)
    for path in found:
        print(f"== {path.name}")
        try:
            shutil.copy(path, out)
            print("\n".join(summary(path.read_text(errors="replace"))))
        except (OSError, ValueError, LookupError, TypeError, AttributeError) as error:
            print(f"not read: {error!r}")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    main(pathlib.Path(sys.argv[1]))
