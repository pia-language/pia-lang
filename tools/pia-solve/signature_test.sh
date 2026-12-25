#!/bin/sh
# piac --solver-signature must be the SHA-256 of the pia-solve built beside
# it (ADR 0115, decision 2), and pia-solve --signature must measure the same.
# piac --signature must be the SHA-256 of piac.
set -eu
piac=$1
solve=$2
hash_of() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | cut -d' ' -f1
  else
    shasum -a 256 "$1" | cut -d' ' -f1
  fi
}
want=$(hash_of "$solve")
got=$("$piac" --solver-signature)
measured=$("$solve" --signature)
if [ "$got" != "$want" ] || [ "$measured" != "$want" ]; then
  echo "pia-solve's SHA-256:          $want"
  echo "piac --solver-signature:      $got"
  echo "pia-solve --signature:        $measured"
  exit 1
fi
if [ "$("$piac" --signature)" != "$(hash_of "$piac")" ]; then
  echo "piac --signature is not piac's SHA-256"
  exit 1
fi
echo "ok: solver signature $got"
