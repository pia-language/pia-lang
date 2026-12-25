#!/bin/sh
# Fetches a prebuilt piac (and pia) so a session can prove Pia in seconds
# without building LLVM, MLIR and Z3.
#
#   tools/cloud/fetch-piac.sh                 # the `latest` release: main, green on this platform
#   tools/cloud/fetch-piac.sh --branch <b>    # the piac CI built for branch <b>
#
# Prints the directory holding the binaries as its last line, so
#
#   PIAC=$(tools/cloud/fetch-piac.sh)/piac
#
# Binaries are cached under ${PIA_CACHE:-~/.cache/pia}, keyed by the release
# asset or artifact id, so a second run is instant and a newer main is picked
# up when there is one. It uses `gh api` (REST), because `gh release download`
# needs GraphQL, which cloud sessions are refused.
#
# A branch's piac is CI's `bench-piac-linux` artifact (kept a day, uploaded
# when the build and tests pass) or `debug-piac-linux` (kept three days,
# uploaded when the build passes and a test fails); either is the piac the
# branch's failing proofs ran with. Neither has `pia`.
set -eu

repo=pia-language/pia-lang
branch=
while [ $# -gt 0 ]; do
  case "$1" in
  --branch) branch=$2; shift 2 ;;
  -h | --help) sed -n '2,20p' "$0" | sed 's/^# \{0,1\}//'; exit 0 ;;
  *) echo "fetch-piac: unknown argument $1" >&2; exit 2 ;;
  esac
done

case "$(uname -s)-$(uname -m)" in
Linux-x86_64) asset=pia-linux-x86_64.tar.gz; ci=linux ;;
Darwin-arm64) asset=pia-macos-arm64.tar.gz; ci=macos ;;
*) echo "fetch-piac: no prebuilt piac for $(uname -s) $(uname -m)" >&2; exit 1 ;;
esac

cache=${PIA_CACHE:-$HOME/.cache/pia}

if [ -z "$branch" ]; then
  id=$(gh api "repos/$repo/releases/tags/latest" \
    --jq ".assets[] | select(.name == \"$asset\") | .id")
  dir=$cache/release-$id
  if [ ! -x "$dir/piac" ]; then
    echo "fetch-piac: downloading $asset (release asset $id)" >&2
    mkdir -p "$dir"
    gh api -H "Accept: application/octet-stream" \
      "repos/$repo/releases/assets/$id" | tar -xzf - -C "$dir"
  fi
else
  # The newest artifact of either name for the branch.
  line=$(gh api "repos/$repo/actions/artifacts?per_page=100" --jq "
    [.artifacts[]
     | select(.expired == false and .workflow_run.head_branch == \"$branch\"
              and (.name == \"bench-piac-$ci\" or .name == \"debug-piac-$ci\"))]
    | sort_by(.created_at) | last | select(. != null)
    | \"\(.id) \(.name)\"")
  if [ -z "$line" ]; then
    echo "fetch-piac: no bench-piac-$ci or debug-piac-$ci artifact for $branch;" \
      "CI uploads one after the build passes, kept 1 to 3 days" >&2
    exit 1
  fi
  id=${line%% *}
  dir=$cache/artifact-$id
  if [ ! -x "$dir/piac" ]; then
    echo "fetch-piac: downloading ${line#* } (artifact $id) for $branch" >&2
    mkdir -p "$dir"
    tmp=$(mktemp)
    gh api "repos/$repo/actions/artifacts/$id/zip" >"$tmp"
    python3 -c 'import sys, zipfile; zipfile.ZipFile(sys.argv[1]).extractall(sys.argv[2])' "$tmp" "$dir"
    rm -f "$tmp"
    for t in "$dir"/*.tar.gz; do tar -xzf "$t" -C "$dir" && rm -f "$t"; done
  fi
fi

"$dir/piac" --version >&2
echo "$dir"
