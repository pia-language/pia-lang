#!/bin/sh
# piac --solver-signature must be the SHA-256 of the pia-solve built beside
# it (ADR 0115, decision 2), and pia-solve --signature must measure the same.
set -eu
piac=$1
solve=$2
if command -v sha256sum >/dev/null 2>&1; then
  want=$(sha256sum "$solve" | cut -d' ' -f1)
else
  want=$(shasum -a 256 "$solve" | cut -d' ' -f1)
fi
got=$("$piac" --solver-signature)
measured=$("$solve" --signature)
if [ "$got" != "$want" ] || [ "$measured" != "$want" ]; then
  echo "pia-solve's SHA-256:          $want"
  echo "piac --solver-signature:      $got"
  echo "pia-solve --signature:        $measured"
  exit 1
fi
echo "ok: solver signature $got"
