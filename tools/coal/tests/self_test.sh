#!/bin/sh
# coal builds coal (ADR 0138, decision 8). Its sources, as a package beside a
# toolchain's proved library, are built by the coal that Bazel built. The coal
# that comes out checks every signature again and links the same bytes, and
# refuses a changed module that piac refuses too.
set -eu
here=$(pwd)
coal=$here/$1
piac=$here/$2
cert=$here/$3
library=$here/$4
secret=$here/$5
key=$here/$6
shift 6
work=${TEST_TMPDIR:-$(mktemp -d)}
fail() {
  echo "FAIL: $*"
  [ ! -e "$work/log" ] || tail -n 60 "$work/log"
  exit 1
}

# A toolchain as its download has it.
tools=$work/tools
mkdir -p "$tools/lib"
cp -L "$piac" "$tools/piac"
cp -L "$cert" "$tools/pia-cert"
chmod 755 "$tools/piac" "$tools/pia-cert"
export PATH="$tools:$PATH" COAL_HOME="$work/home"
cp -RL "$library" "$tools/lib/pia"
chmod -R u+w "$tools/lib/pia"
id=$(sed -n 's/^id //p' "$secret")
PIA_BUILDER_KEY=$(cat "$secret") pia-cert library --signer="$id" --compiler="$tools/piac" "$tools/lib/pia" >/dev/null

package=$work/coal
mkdir -p "$package/src/Coal"
for f in "$@"; do cp -L "$here/$f" "$package/src/Coal/"; done
cp -L "$key" "$package/src/Coal/ci-builder.pub"
chmod -R u+w "$package"
cat >"$package/coal.toml" <<'EOP'
[package]
name = "coal"
version = "0.1.0"
modules = "Coal"
main = "Coal.Main"
EOP
cd "$package"

"$coal" build >"$work/log" 2>&1 || fail "Bazel's coal does not build coal"
if grep -q "not proved, trusted" "$work/log"; then fail "coal has code that is not proved"; fi
grep "modules," "$work/log"
cp build/bin/coal "$work/first"

# The new coal finds every module proved, and links the coal it is.
rm build/bin/coal
"$work/first" build >"$work/log" 2>&1 || fail "the coal that coal built does not build coal"
grep -q " 0 compiled" "$work/log" || fail "it does not take the proofs that the first one stored"
cmp build/bin/coal "$work/first" || fail "the two coals differ"

# What piac refuses, both refuse.
cp src/Coal/Hex.pia "$work/kept"
printf '\nlet wrong (x : u8) : u8 = x + 1\n' >>src/Coal/Hex.pia
if piac --verify --no-lint --iface-path="$tools/lib/pia" src/Coal/Hex.pia >"$work/log" 2>&1; then
  fail "piac takes the changed module"
fi
for c in "$coal" "$work/first"; do
  if "$c" build >"$work/log" 2>&1; then fail "$c links a module that is not proved"; fi
  grep -q "wrong" "$work/log" || fail "$c does not say what is not proved"
done
cp "$work/kept" src/Coal/Hex.pia
"$work/first" build >"$work/log" 2>&1 || fail "it does not build what it built before"
cmp build/bin/coal "$work/first" || fail "a refused build left its mark"
echo "ok"
