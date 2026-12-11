#!/bin/sh
# pia-cert keygen writes a secret key readable by its owner only and the
# matching public key, prints the key id they both name, and never
# overwrites a key file.
set -eu
cert="$1"
dir="${TEST_TMPDIR:-$(mktemp -d)}/keygen"
mkdir -p "$dir"
out=$("$cert" keygen --name=builder-test "$dir/k.secret" "$dir/k.pub")
id=${out#key }
[ ${#id} -eq 64 ] || { echo "bad id line: $out"; exit 1; }
grep -qx "id $id" "$dir/k.secret" || { echo "secret key names another id"; exit 1; }
grep -qx "id $id" "$dir/k.pub" || { echo "public key names another id"; exit 1; }
grep -qx "name builder-test" "$dir/k.pub" || { echo "no name"; exit 1; }
if grep -q '^seed' "$dir/k.pub"; then echo "seed in public key"; exit 1; fi
mode=$(stat -c %a "$dir/k.secret" 2>/dev/null || stat -f %Lp "$dir/k.secret")
[ "$mode" = 600 ] || { echo "secret key mode $mode"; exit 1; }
if "$cert" keygen "$dir/k.secret" "$dir/k2.pub" 2>/dev/null; then
  echo "overwrote a secret key"; exit 1
fi
echo PASS
