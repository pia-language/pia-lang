#!/bin/sh
# A Pia root certifies a release key for one minor series (ADR 0111, step 3;
# docs/release-signing.md).
#
#   certify.sh <pia-cert> <series> <root.pub> <release.pub> <certificate>
#
# PIA_TOKEN is what signs as the root: tools/release/token.sh, which asks the
# YubiKey, unless it is set. Tests set it to a throwaway root's stand-in.
set -eu
[ $# = 5 ] || { sed -n '2,8p' "$0" >&2; exit 2; }
cert=$1 series=$2 root=$3 key=$4 out=$5
token=${PIA_TOKEN:-"$(dirname "$0")/token.sh"}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
echo "The root is asked to sign this:"
"$cert" root message --series="$series" -o "$work/message" "$key"
$token "$work/message" "$work/signature"
# Checks the signature against the root before it writes the certificate.
"$cert" root certify --series="$series" --root="$root" \
  --signature="$work/signature" -o "$out" "$key"
