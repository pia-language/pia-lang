#!/bin/sh
# Signed releases end to end with throwaway keys (ADR 0111, step 3): a root
# certifies a release key, the key signs a release that two builders made,
# and pia-cert and piac check it. Then each way it must be refused, and that
# the tools a release ships take nothing a throwaway key made.
set -eu
cert="$1" test_cert="$2" piac="$3" test_piac="$4" token="$5" secret="$6"
root="$7" check_trust="$8" certify="$9"
shift 9
pixels="$1"
dir="${TEST_TMPDIR:-$(mktemp -d)}/release"
rm -rf "$dir" && mkdir -p "$dir/pia/lib/pia" "$dir/pia/include"
fail() { echo "FAIL: $*"; exit 1; }
refuses() { # refuses <message> <command...>: it must fail and say why
  why="$1"; shift
  if "$@" >"$dir/out" 2>&1; then cat "$dir/out"; fail "accepted: $*"; fi
  grep -qF -- "$why" "$dir/out" || { cat "$dir/out"; fail "did not say '$why': $*"; }
}
sha256() {
  if command -v sha256sum >/dev/null 2>&1; then sha256sum "$1" | cut -c1-64
  else shasum -a 256 "$1" | cut -c1-64; fi
}
export PIA_TOKEN="$token $secret"

# The root certifies a release key for one series, and it is never
# overwritten.
"$test_cert" keygen --name=release-0.3 "$dir/key.secret" "$dir/key.pub" >/dev/null
"$certify" "$test_cert" 0.3 "$root" "$dir/key.pub" "$dir/0.3.cert" >"$dir/out"
grep -qx "series 0.3" "$dir/out" || fail "certify does not show what is signed"
refuses "cannot create" \
  "$certify" "$test_cert" 0.3 "$root" "$dir/key.pub" "$dir/0.3.cert"
refuses "pia-cert root message --series=<x.y>" "$test_cert" root message --series=0.3.1 -o "$dir/m" "$dir/key.pub"
# A signature by another root, or for another series, makes no certificate.
"$test_cert" root message --series=0.4 -o "$dir/m" "$dir/key.pub" >/dev/null
"$token" "$secret" "$dir/m" "$dir/s"
refuses "did not sign" "$test_cert" root certify --series=0.3 --root="$root" \
  --signature="$dir/s" -o "$dir/bad.cert" "$dir/key.pub"
[ ! -e "$dir/bad.cert" ] || fail "wrote a certificate that does not verify"

# ykman writes a token's public key in PEM.
{ echo "-----BEGIN PUBLIC KEY-----"
  echo "MCowBQYDK2VwAyEA11qYAYKxCrfVS/7TyWQHOg7hcvPapiMlrwIaaPcHURo="
  echo "-----END PUBLIC KEY-----"; } >"$dir/root.pem"
"$cert" root key --name="token A" -o "$dir/a.pub" "$dir/root.pem" >/dev/null
# RFC 8032's first test key.
grep -qx "key d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a" \
  "$dir/a.pub" || fail "the key in a PEM file is misread"
echo "-----BEGIN PUBLIC KEY-----" >"$dir/cut.pem"
refuses "not an Ed25519 public key" \
  "$cert" root key --name=x -o "$dir/x.pub" "$dir/cut.pem"

# The release: two builds with the same files, one statement.
cp -L "$test_piac" "$dir/pia/piac"
echo header >"$dir/pia/include/pia.h"
echo signed-apart >"$dir/pia/lib/pia/library.signed"
echo lock >"$dir/lock"
hex=$(sha256 "$dir/lock")
statement() { # statement <version> <file>
  "$test_cert" release statement --version="$1" \
    --commit=9f3c2e1a7b04d1e0c8a5b6f2e3d4c5b6a7f8e9d0 --source="$hex" \
    --lock="$dir/lock" --toolchain="clang 19.1.7" --compiler="$dir/lock" \
    --target=x86_64-unknown-linux-gnu --solver="z3 5.4.1" -o "$2" "$dir/pia"
}
statement 0.3.0 "$dir/one"
statement 0.3.0 "$dir/two"
grep -qx "file piac $(sha256 "$dir/pia/piac")" "$dir/one" || fail "no piac line"
! grep -q "lib/pia" "$dir/one" || fail "lists the library, which has a list of its own"
export PIA_RELEASE_KEY="$(cat "$dir/key.secret")"
sign() { "$test_cert" release sign --certificate="$dir/0.3.cert" -o "$2" "$1"; }
refuses "only 1 builder" sign "$dir/one" "$dir/piac.release"
"$test_cert" release reproduce -o "$dir/both" "$dir/one" "$dir/two" >/dev/null
grep -qx "reproduced 2" "$dir/both" || fail "two builders are not counted"
refuses "not of one build" \
  "$test_cert" release reproduce -o "$dir/x" "$dir/both" "$dir/one"
echo changed >"$dir/pia/include/pia.h"
statement 0.3.0 "$dir/other"
refuses "include/pia.h differs" \
  "$test_cert" release reproduce -o "$dir/x" "$dir/one" "$dir/other"
echo header >"$dir/pia/include/pia.h"
sign "$dir/both" "$dir/piac.release" >/dev/null
cp "$dir/piac.release" "$dir/pia/"
"$test_cert" release check --files="$dir/pia" "$dir/pia/piac.release" >"$dir/out" \
  || { cat "$dir/out"; fail "a good release is refused"; }
grep -q "^reproduced by 2 builders" "$dir/out" || fail "check says too little"
"$test_cert" release show "$dir/piac.release" | grep -qx "version 0.3.0" \
  || fail "show has no statement"

# A key signs its own series only, and only the key its certificate names.
statement 0.4.0 "$dir/four"
sed 's/^reproduced 1$/reproduced 2/' "$dir/four" >"$dir/four2"
refuses "may sign 0.3 releases, not version 0.4.0" sign "$dir/four2" "$dir/x"
[ ! -e "$dir/x" ] || fail "wrote a release that does not verify"
"$test_cert" keygen "$dir/else.secret" "$dir/else.pub" >/dev/null
refuses "does not hold the secret key" env \
  PIA_RELEASE_KEY="$(cat "$dir/else.secret")" "$test_cert" release sign \
  --certificate="$dir/0.3.cert" -o "$dir/x" "$dir/both"

# Changed files, and a changed byte of each signed part.
echo changed >"$dir/pia/include/pia.h"
refuses "include/pia.h is not the file" \
  "$test_cert" release check --files="$dir/pia" "$dir/piac.release"
rm "$dir/pia/include/pia.h"
refuses "include/pia.h is missing" \
  "$test_cert" release check --files="$dir/pia" "$dir/piac.release"
echo header >"$dir/pia/include/pia.h"
echo more >"$dir/pia/extra"
refuses "extra is not in the release" \
  "$test_cert" release check --files="$dir/pia" "$dir/piac.release"
rm "$dir/pia/extra"
LC_ALL=C sed 's/^version 0.3.0$/version 0.3.1/' "$dir/piac.release" >"$dir/edited"
refuses "did not sign it" "$test_cert" release check "$dir/edited"
LC_ALL=C sed 's/^series 0.3$/series 0.4/' "$dir/piac.release" >"$dir/edited"
refuses "did not sign its release key's certificate" \
  "$test_cert" release check "$dir/edited"
size=$(wc -c <"$dir/piac.release")
head -c $((size - 1)) "$dir/piac.release" >"$dir/edited"
refuses "not a signed release" "$test_cert" release check "$dir/edited"

# piac knows which release it is, by measuring itself.
"$dir/pia/piac" --version >"$dir/out"
grep -q "^release 0.3.0, signed by key " "$dir/out" \
  || { cat "$dir/out"; fail "piac does not know its release"; }
"$dir/pia/piac" --require-released --emit=obj -o "$dir/pixels.o" "$pixels" \
  >/dev/null || fail "--require-released refuses a released piac"
mkdir "$dir/changed"
cp "$dir/pia/piac" "$dir/piac.release" "$dir/changed/"
printf x >>"$dir/changed/piac"
refuses "does not name its measurement" \
  "$dir/changed/piac" --require-released --version
"$dir/changed/piac" --version | grep -q "^not a released piac: release 0.3.0 does" \
  || fail "a changed piac says it is released"
refuses "no piac.release beside it" "$piac" --require-released --version

# A module's statement names the release of the piac that built it.
st() {
  "$test_cert" statement --builder=test --source="$pixels" \
    --release="$dir/piac.release" "$@" "$dir/pixels.o"
}
st --compiler="$dir/pia/piac" -o "$dir/pixels.st"
"$test_cert" release show "$dir/piac.release" | sed '/^release-key /,$d' >"$dir/text"
grep -qx "release $(sha256 "$dir/text")" "$dir/pixels.st" \
  || fail "the statement does not name the release"
refuses "has no piac whose SHA-256 is" st --compiler="$dir/changed/piac"
"$test_cert" sign --key="$dir/else.secret" --role=builder \
  --statement="$dir/pixels.st" "$dir/pixels.o" >/dev/null
"$test_cert" verify --key="$dir/else.pub" --release="$dir/piac.release" \
  "$dir/pixels.o" | grep -q "^built by piac 0.3.0" || fail "verify shows no release"

# The same release means nothing to the tools a release ships, and those
# that trust a throwaway key are never published.
refuses "which this tool does not trust" \
  "$cert" release check "$dir/piac.release"
refuses "not signed: its release key is certified by root" "$cert" release sign \
  --certificate="$dir/0.3.cert" -o "$dir/x" "$dir/both"
mkdir "$dir/real"
cp -L "$piac" "$dir/real/piac"
cp "$dir/piac.release" "$dir/real/"
refuses "which this tool does not trust" "$dir/real/piac" --require-released --version
rm "$dir/real/piac.release"
cp -L "$cert" "$dir/real/pia-cert"
if cat security/roots/*.pub >/dev/null 2>&1; then
  "$check_trust" "$dir/real" || fail "the real tools are refused"
else
  refuses "has no root yet" "$check_trust" "$dir/real"
fi
cp -L "$test_cert" "$dir/real/tool"
refuses "tool holds the throwaway key" "$check_trust" "$dir/real"
rm "$dir/real/tool"
cp -L "$test_piac" "$dir/real/tool"
refuses "tool holds the throwaway key" "$check_trust" "$dir/real"
echo PASS
