#!/usr/bin/env python3
"""Publishes one platform's prebuilt tools to the moving `latest` prerelease.

    publish_latest.py {linux-x86_64,macos-arm64} <dir with the tarballs>

CI's `publish-latest-linux` and `publish-latest-macos` jobs run it on main,
each once its own platform's checks pass, so a macOS run that GitHub has no
machines for does not hold back the Linux build. The two platforms' builds can
therefore come from different commits: the release notes give each one's commit
and run, and are where this script reads the other platform's from.

It replaces only its platform's assets. `SHA256SUMS.txt` covers both, since
tools/release/pia-update reads its checksum there, so the other platform's
lines are carried over. A platform never moves back: a re-run of an old
commit's jobs leaves a newer build alone. The jobs share a concurrency group,
because the notes and the checksums are read, changed and written back.

It needs `gh` with GH_TOKEN, and Actions' GITHUB_REPOSITORY, GITHUB_SHA,
GITHUB_SERVER_URL and GITHUB_RUN_ID.
"""

import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile

PLATFORMS = {"linux-x86_64": "Linux x86_64", "macos-arm64": "macOS arm64"}
SUMS = "SHA256SUMS.txt"


def gh(*args):
    done = subprocess.run(["gh", *args], text=True, capture_output=True)
    if done.returncode != 0:
        raise RuntimeError(f"gh {' '.join(args[:4])}: {done.stderr.strip()}")
    return done.stdout


def assets(platform):
    return [f"pia-{platform}.tar.gz", f"pia-{platform}-debug.tar.gz"]


def read_builds(notes):
    """{platform: (commit, run URL)} as the release notes record them."""
    builds = {}
    for platform, name in PLATFORMS.items():
        row = re.search(
            rf"^\| {name} \| `([0-9a-f]{{40}})` \| (\S+) \|", notes, re.M)
        if row:
            builds[platform] = row.groups()
    if not builds:
        # Notes from before the platforms were published separately name one
        # commit and run for both.
        commit = re.search(r"`main` commit ([0-9a-f]{40})", notes)
        run = re.search(r"Workflow run: (\S+)", notes)
        if commit and run:
            builds = {p: (commit[1], run[1]) for p in PLATFORMS}
    return builds


def write_notes(repo, builds):
    rows = "\n".join(f"| {name} | `{builds[p][0]}` | {builds[p][1]} |"
                     for p, name in PLATFORMS.items() if p in builds)
    files = "\n".join(f"gh release download latest -R {repo} --pattern '{assets(p)[0]}'  # {name}"
                      for p, name in PLATFORMS.items() if p in builds)
    return f"""Prebuilt `pia`, `piac`, `pia-lsp`, `pia-cert` and `coal` binaries, with the standard library proved, from `main`. Each platform is published when its own build, proofs and tests pass, so the two can come from different commits:

| Platform | Commit | Workflow run |
|---|---|---|
{rows}

`piac --version` ends in its commit too. `{SUMS}` covers every tarball. The `-debug` tarballs hold the debug info (`.debug` and `.dwp` files on Linux, `.dSYM` bundles on macOS): unpack one beside the binaries for gdb or lldb.

Download with GitHub CLI:
```sh
{files}
```
"""


def write_title(builds):
    commits = {commit for commit, _ in builds.values()}
    if len(commits) == 1:
        return f"Latest build ({commits.pop()[:12]})"
    return "Latest build (" + ", ".join(
        f"{PLATFORMS[p].split()[0]} {builds[p][0][:12]}" for p in PLATFORMS if p in builds) + ")"


def merge_sums(old, platform, new):
    """The checksum file `old` with `platform`'s lines replaced by `new`."""
    kept = [line for line in old.splitlines()
            if line.strip() and line.split()[-1].lstrip("*") not in assets(platform)]
    lines = kept + [f"{digest}  {name}" for name, digest in new.items()]
    return "\n".join(sorted(lines, key=lambda line: line.split()[-1])) + "\n"


def sha256(path):
    with open(path, "rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def publish(platform, dist, env, gh=gh):
    repo, commit = env["GITHUB_REPOSITORY"], env["GITHUB_SHA"]
    run = f"{env['GITHUB_SERVER_URL']}/{repo}/actions/runs/{env['GITHUB_RUN_ID']}"
    paths = [pathlib.Path(dist) / name for name in assets(platform)]
    digests = {path.name: sha256(path) for path in paths}

    def behind(other):
        """Whether this run's commit is an ancestor of `other`."""
        return gh("api", f"repos/{repo}/compare/{other}...{commit}?per_page=1",
                  "--jq", ".status").strip() == "behind"

    # A list, so that no release yet is an empty answer and any other
    # failure stops the job.
    release = json.loads(gh("api", f"repos/{repo}/releases?per_page=100", "--jq",
                            '[.[] | select(.tag_name == "latest") | {body, assets: [.assets[].name]}]'))
    builds = read_builds(release[0]["body"] or "") if release else {}
    if platform in builds and behind(builds[platform][0]):
        print(f"{PLATFORMS[platform]} already has a newer build, {builds[platform][0]}; nothing to do")
        return
    newest = not any(behind(other) for p, (other, _) in builds.items() if p != platform)
    builds[platform] = (commit, run)

    with tempfile.TemporaryDirectory() as tmp:
        sums = pathlib.Path(tmp) / SUMS
        old = ""
        if release and SUMS in release[0]["assets"]:
            gh("release", "download", "latest", "-R", repo, "--pattern", SUMS, "--dir", tmp)
            old = sums.read_text()
        sums.write_text(merge_sums(old, platform, digests))
        notes = pathlib.Path(tmp) / "notes.md"
        notes.write_text(write_notes(repo, builds))
        if not release:
            # A prerelease, so it never displaces a versioned release.
            gh("release", "create", "latest", "-R", repo, "--prerelease", "--target", commit,
               "--title", write_title(builds), "--notes-file", str(notes))
        gh("release", "upload", "latest", "-R", repo, *map(str, paths), str(sums), "--clobber")
        # The tag follows the newer of the two builds. `gh release edit
        # --target` does not move a tag that exists.
        if release and newest:
            gh("api", "--method", "PATCH", f"repos/{repo}/git/refs/tags/latest",
               "-f", f"sha={commit}", "-F", "force=true")
        # Last, so that notes never name a build that was not uploaded.
        gh("release", "edit", "latest", "-R", repo, "--prerelease",
           "--title", write_title(builds), "--notes-file", str(notes))
    print(f"Published {PLATFORMS[platform]} from {commit}")
    print("\n".join(f"{d}  {n}" for n, d in digests.items()))


if __name__ == "__main__":
    if len(sys.argv) != 3 or sys.argv[1] not in PLATFORMS:
        sys.exit(__doc__)
    publish(sys.argv[1], sys.argv[2], os.environ)
