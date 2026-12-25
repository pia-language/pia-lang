#!/bin/sh
# pia-cert library lists a folder's files and the piac they are for, sealed
# with the builder's key, and says no to a wrong key, an empty folder and a
# folder that is not flat.
set -eu
cert=$1
secret=$2
id=$(sed -n 's/^id //p' "$3")
dir=$(mktemp -d "${TEST_TMPDIR:-/tmp}/library.XXXXXX")
fail() {
  echo "FAIL: $*"
  exit 1
}
hash_of() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | cut -d' ' -f1
  else
    shasum -a 256 "$1" | cut -d' ' -f1
  fi
}
seal() { PIA_BUILDER_KEY=$(cat "$secret") "$cert" library --signer="$id" --compiler="$dir/piac" "$dir/lib"; }
refuses() {
  want=$1
  shift
  if "$@" >"$dir/log" 2>&1; then fail "it took what it must refuse: $want"; fi
  grep -q "$want" "$dir/log" || fail "it does not say: $want"
}

mkdir "$dir/lib"
echo compiler >"$dir/piac"
refuses "there are no files" seal
echo b >"$dir/lib/B.bc"
echo a >"$dir/lib/A.bc"
refuses "does not hold the secret key" \
  env -u PIA_BUILDER_KEY "$cert" library --signer="$id" --compiler="$dir/piac" "$dir/lib"
[ ! -e "$dir/lib/library.signed" ] || fail "it wrote a list with no key"
[ "$(seal)" = "2 files" ] || fail "it does not count two files"
# Again: the list does not list itself.
[ "$(seal)" = "2 files" ] || fail "it lists its own list"

"$cert" library --show "$dir/lib/library.signed" >"$dir/shown"
{
  echo "signed-by $id"
  echo "compiler $(hash_of "$dir/piac")"
  echo "$(hash_of "$dir/lib/A.bc")  A.bc"
  echo "$(hash_of "$dir/lib/B.bc")  B.bc"
} >"$dir/want"
cmp "$dir/want" "$dir/shown" || fail "$(cat "$dir/shown")"

head -c 100 "$dir/lib/library.signed" >"$dir/cut"
refuses "is not a library's signed list" "$cert" library --show "$dir/cut"
mkdir "$dir/lib/folder"
refuses "is not a file" seal
echo "ok"
