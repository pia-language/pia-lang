#!/bin/sh
# Files the issue "The contract checker settles less on main", or adds to the
# open one:
#
#     GH_TOKEN=... GH_REPO=owner/name tools/ci/file_checker_gaps.sh SHA URL REPORT
#
# REPORT is the file tools/pia-check/gaps.py --summary wrote.
set -eu
sha=$1 url=$2 report=$3
title="The contract checker settles less on main"
number=$(gh issue list --state open --label bug --search "\"$title\" in:title" --json number,title \
  --jq "map(select(.title == \"$title\")) | .[0].number // empty")
if [ -n "$number" ]; then
  gh issue comment "$number" --body "Still so at $sha: $url

$(cat "$report")"
  echo "Updated #$number"
  exit 0
fi
filed=$(gh issue create --title "$title" --label bug --label P1 --label "area: verifier" --body "\`pia-check\` leaves more open on main at $sha than tools/pia-check/gaps.json lists: $url

$(cat "$report")

The last green nightly run says which commits can have done it. Mend the rule or the core file, or, where the gap is meant (a test that grew), write the list again with \`python3 tools/pia-check/gaps.py --piac <piac> --check <pia-check> --write\`.")
echo "Filed $filed"
