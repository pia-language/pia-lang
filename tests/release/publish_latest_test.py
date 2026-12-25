#!/usr/bin/env python3
"""tools/release/publish_latest.py: each platform's build in the `latest`
prerelease moves on its own, and neither moves back.

    python3 tests/release/publish_latest_test.py
"""
import contextlib
import hashlib
import io
import json
import os
import pathlib
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "tools", "release"))
import publish_latest  # noqa: E402

# Commits on main, oldest first.
OLD, MIDDLE, NEW = "a" * 40, "b" * 40, "c" * 40
MAIN = [OLD, MIDDLE, NEW]
LEGACY = f"""Prebuilt `pia`, `piac` and `pia-lsp` binaries from `main` commit {OLD}.

- Workflow run: https://github.com/o/r/actions/runs/1
"""


class FakeGitHub:
    """The `latest` release and tag, changed by the gh commands the script runs."""

    def __init__(self, body=None, files=None):
        self.body, self.files = body, dict(files or {})
        self.tag = OLD if body is not None else None
        self.title = None

    def __call__(self, *args):
        option = lambda name: args[args.index(name) + 1]
        if args[0] == "api" and "/compare/" in args[1]:
            base, head = args[1].split("/compare/")[1].split("?")[0].split("...")
            order = MAIN.index(head) - MAIN.index(base)
            return "behind\n" if order < 0 else "ahead\n" if order else "identical\n"
        if args[0] == "api" and "/releases?" in args[1]:
            return json.dumps([] if self.body is None
                              else [{"body": self.body, "assets": list(self.files)}])
        if args[:3] == ("api", "--method", "PATCH"):
            self.tag = option("-f").removeprefix("sha=")
        elif args[:2] == ("release", "download"):
            name = option("--pattern")
            pathlib.Path(option("--dir"), name).write_text(self.files[name])
        elif args[:2] == ("release", "upload"):
            for path in map(pathlib.Path, args[5:-1]):
                self.files[path.name] = path.read_text()
        elif args[:2] in (("release", "create"), ("release", "edit")):
            if args[1] == "create":
                self.tag = option("--target")
            self.title = option("--title")
            self.body = pathlib.Path(option("--notes-file")).read_text()
        else:
            raise AssertionError(f"unexpected gh {args}")
        return ""


class PublishLatest(unittest.TestCase):
    def publish(self, github, platform, commit):
        env = {"GITHUB_REPOSITORY": "o/r", "GITHUB_SHA": commit,
               "GITHUB_SERVER_URL": "https://github.com", "GITHUB_RUN_ID": "7"}
        with tempfile.TemporaryDirectory() as dist, contextlib.redirect_stdout(io.StringIO()):
            for name in publish_latest.assets(platform):
                pathlib.Path(dist, name).write_text(f"{name} at {commit}")
            publish_latest.publish(platform, dist, env, gh=github)

    def commits(self, github):
        return {p: commit for p, (commit, _) in publish_latest.read_builds(github.body).items()}

    def check_sums(self, github, count):
        lines = github.files["SHA256SUMS.txt"].splitlines()
        self.assertEqual(len(lines), count)
        for line in lines:
            digest, name = line.split()
            self.assertEqual(digest, hashlib.sha256(github.files[name].encode()).hexdigest())

    def legacy(self):
        """The release as the job that published both platforms left it."""
        files = {n: f"{n} at {OLD}" for p in publish_latest.PLATFORMS for n in publish_latest.assets(p)}
        sums = "".join(f"{hashlib.sha256(t.encode()).hexdigest()}  {n}\n" for n, t in files.items())
        return FakeGitHub(LEGACY, {**files, "SHA256SUMS.txt": sums})

    def test_linux_moves_without_macos(self):
        github = self.legacy()
        self.publish(github, "linux-x86_64", NEW)
        self.assertEqual(self.commits(github), {"linux-x86_64": NEW, "macos-arm64": OLD})
        self.assertIn(OLD, github.files["pia-macos-arm64.tar.gz"])
        self.assertIn(NEW, github.files["pia-linux-x86_64.tar.gz"])
        self.check_sums(github, 4)
        self.assertEqual(github.tag, NEW)
        self.assertEqual(github.title, f"Latest build (Linux {NEW[:12]}, macOS {OLD[:12]})")

    def test_macos_follows_and_the_tag_stays_on_the_newer(self):
        github = self.legacy()
        self.publish(github, "linux-x86_64", NEW)
        self.publish(github, "macos-arm64", MIDDLE)
        self.assertEqual(self.commits(github), {"linux-x86_64": NEW, "macos-arm64": MIDDLE})
        self.assertEqual(github.tag, NEW)
        self.check_sums(github, 4)
        self.publish(github, "macos-arm64", NEW)
        self.assertEqual(github.title, f"Latest build ({NEW[:12]})")

    def test_an_old_run_does_not_move_a_platform_back(self):
        github = self.legacy()
        self.publish(github, "linux-x86_64", NEW)
        before = (github.body, dict(github.files), github.tag)
        self.publish(github, "linux-x86_64", MIDDLE)
        self.assertEqual((github.body, github.files, github.tag), before)

    def test_first_release_has_one_platform(self):
        github = FakeGitHub()
        self.publish(github, "linux-x86_64", MIDDLE)
        self.assertEqual(self.commits(github), {"linux-x86_64": MIDDLE})
        self.assertEqual(github.tag, MIDDLE)
        self.check_sums(github, 2)


if __name__ == "__main__":
    unittest.main()
