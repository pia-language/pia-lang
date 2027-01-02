#!/bin/sh
# Refuses to publish tools that trust a key whose secret anyone can read, or
# that do not trust exactly the Pia roots (ADR 0111, step 3).
#
#   check_trust.sh <dir>
#
# Run from the repository's root, on a release laid out as its tarball
# unpacks. Bazel already refuses to build a released tool with a test's keys
# (their libraries are testonly); this looks at the files themselves, so a
# release does not rest on a build rule that someone could edit. Every key in
# security/*/test is a throwaway, and a tool that trusts one holds its
# public key's hex digits.
set -eu
[ $# = 1 ] || { sed -n '2,13p' "$0" >&2; exit 2; }
dir=$1
bad=0
found=0
for key in security/*/test/*.pub; do
  hex=$(sed -n 's/^key //p' "$key")
  [ -n "$hex" ] || { echo "check_trust: $key has no key" >&2; exit 2; }
  found=$((found + 1))
  for file in $(grep -rlaF -e "$hex" "$dir" || true); do
    echo "check_trust: $file holds the throwaway key $key" >&2
    bad=1
  done
done
[ "$found" -ge 2 ] || { echo "check_trust: run it from the repository's root" >&2; exit 2; }
[ "$bad" = 0 ] || exit 1

want=$(cat security/roots/*.pub 2>/dev/null | sed -n 's/^id //p' | sort)
have=$("$dir/pia-cert" root list | cut -d' ' -f1 | sort)
if [ -z "$want" ]; then
  echo "check_trust: security/roots has no root yet, so nobody can check a release (docs/release-signing.md)" >&2
  exit 1
fi
if [ "$want" != "$have" ]; then
  echo "check_trust: pia-cert trusts roots '$have', and security/roots has '$want'" >&2
  exit 1
fi
echo "ok: the tools in $dir trust the Pia roots and no throwaway key"
