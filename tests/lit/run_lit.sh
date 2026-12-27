#!/usr/bin/env bash
# A minimal lit: runs every `// RUN:` line of a test file.
#
#   %s     the test file
#   %S     the directory that holds it, for its inputs
#   %t     a fresh, empty directory of its own
#   %host  the triple of this machine, for a test that runs what piac
#          compiled: `piac --target=%host`
#   <tool> each tool passed on the command line, by its file name
#          (pia-opt, piac, FileCheck)
#   not    inverts the exit status of the command after it
#
# piac compiles for Apple silicon here, whatever the host, so a test's
# expected IR and assembly are the same on every machine. A RUN line that
# passes its own --target gets neither pin: piac then uses that target's
# default CPU unless the line names one with --cpu (#882).
#
# Usage: run_lit.sh <test file> <tool>...
#
# A .pia test keeps its RUN and CHECK lines inside a `(* ... *)` comment.
set -euo pipefail
TEST="$1"
shift

not() { if "$@"; then return 1; else return 0; fi; }
for tool in "$@"; do
  name="$(basename "$tool")"
  path="$(cd "$(dirname "$tool")" && pwd)/$name"
  if [ "$name" = piac ]; then
    eval "$name() {
      case \" \$* \" in
        *' --target='*) \"$path\" \"\$@\" ;;
        *) \"$path\" --target=arm64-apple-macosx14.0.0 --cpu=apple-m1 \"\$@\" ;;
      esac
    }"
  else
    eval "$name() { \"$path\" \"\$@\"; }"
  fi
done

# On a mismatch FileCheck shows only the input lines near its error, which
# for a goal report's summary line leaves out the goal that failed. The whole
# input is shown instead, so a CI log names it.
export FILECHECK_OPTS="${FILECHECK_OPTS:---dump-input-filter=all}"

case "$(uname -s)" in
Darwin) HOST=arm64-apple-macosx14.0.0 ;;
*) HOST=x86_64-unknown-linux-gnu ;;
esac

DIR="$(dirname "$TEST")"
TMP="$(mktemp -d "${TEST_TMPDIR:-${TMPDIR:-/tmp}}/lit.XXXXXX")"
trap 'rm -rf "$TMP"' EXIT

ran=0
while IFS= read -r line; do
  cmd="${line#*RUN:}"
  cmd="${cmd//%s/$TEST}"
  cmd="${cmd//%S/$DIR}"
  cmd="${cmd//%t/$TMP}"
  cmd="${cmd//%host/$HOST}"
  echo "RUN: $cmd"
  if ! eval "set -o pipefail; $cmd"; then
    echo "FAILED: $cmd" >&2
    exit 1
  fi
  ran=$((ran + 1))
done < <(grep -E '^// RUN:' "$TEST")

if [ "$ran" -eq 0 ]; then
  echo "no RUN lines in $TEST" >&2
  exit 1
fi
