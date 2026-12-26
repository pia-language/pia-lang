#!/bin/sh
# Files the P0 bug "macOS tests fail on main", or adds to the open one:
#
#     GH_TOKEN=... GH_REPO=owner/name tools/ci/file_macos_regression.sh SHA WHERE URL
#
# WHERE says what ran the tests, for example "CI, schedule" or "the iMac".
set -eu
sha=$1 where=$2 url=$3
title="macOS tests fail on main"
number=$(gh issue list --state open --label bug --search "\"$title\" in:title" --json number,title \
  --jq "map(select(.title == \"$title\")) | .[0].number // empty")
if [ -n "$number" ]; then
  gh issue comment "$number" --body "Still failing at $sha ($where): $url"
  echo "Updated #$number"
  exit 0
fi
url=$(gh issue create --title "$title" --label bug --label P0 --body "The macOS proofs, tests or package failed on main at $sha ($where): $url

macOS is tested after commits land, so this is the first run that saw it. The \`//target FAILED\` and \`ERROR:\` lines name the failing tests and proofs. Triage: add one \`area: …\` label, find the commit that broke it (the previous green macOS run on main is the last good one), and replace this text with a minimal reproduction, per CLAUDE.md.")
echo "Filed $url"
