#!/bin/sh
# coal on packages that depend on others: in folders, by way of one another,
# and in git repositories, at the commits and with the source that coal.lock
# has for them. What a package does not ask for it cannot import.
set -eu
here=$(pwd)
coal=$here/$1
piac=$here/$2
cert=$here/$3
work=${TEST_TMPDIR:-$(mktemp -d)}
work=$(cd "$work" && pwd -P)
fail() {
  echo "FAIL: $*"
  [ ! -e "$work/log" ] || cat "$work/log"
  exit 1
}
mkdir -p "$work/bin" "$work/user"
ln -sf "$piac" "$work/bin/piac"
ln -sf "$cert" "$work/bin/pia-cert"
export PATH="$work/bin:$PATH" COAL_HOME="$work/home" HOME="$work/user"
export GIT_CONFIG_NOSYSTEM=1

run() {
  want=$1
  shift
  got=0
  "$coal" "$@" >"$work/log" 2>&1 || got=$?
  [ "$got" = "$want" ] || fail "coal $* exits $got, not $want"
}
says() { grep -qF -- "$1" "$work/log" || fail "it does not say: $1"; }

# package <folder> <name> <prefix>: a coal.toml with no main.
package() {
  mkdir -p "$1/src/$3"
  printf '[package]\nname = "%s"\nversion = "0.1.0"\nmodules = "%s"\n' "$2" "$3" >"$1/coal.toml"
}
# module <folder> <prefix> <function> <body> [<import>]
module() {
  {
    printf 'module %s.Core : Core\n' "$2"
    [ -z "${5:-}" ] || printf 'import %s\n' "$5"
    printf 'interface Core = sig\n  let %s : (x : u8) -> u8\nend\nlet %s (x : u8) : u8 = %s\n' "$3" "$3" "$4"
  } >"$1/src/$2/Core.pia"
}
main() {
  {
    printf 'module App.Main\n'
    for i in "$@"; do printf 'import %s.Core.Core\n' "$i"; done
    printf 'let main () : u8 = %s\n' "$body"
  } >app/src/App/Main.pia
}

cd "$work"
# app depends on codec, which depends on bits, all in folders.
package bits bits Bits
module bits Bits low 'x & 15'
package codec codec Codec
module codec Codec code 'Bits.Core.low x' Bits.Core.Core
printf '[dependencies]\nbits = { path = "../bits" }\n' >>codec/coal.toml
package app app App
printf 'main = "App.Main"\n[dependencies]\ncodec = { path = ".././codec/" }\n' >>app/coal.toml
body='Codec.Core.code 23' main Codec
cd app
run 7 run
says "3 modules, 3 compiled"
[ ! -e coal.lock ] || fail "a coal.lock with nothing to pin"
run 7 run
says "3 modules, 0 compiled"

# bits is codec's, not app's, until app asks for it, however it writes the
# way there.
cd ..
body='Bits.Core.low 23' main Bits
cd app
run 1 build
says "App.Main imports Bits.Core, which is in neither its package, what that depends on, nor the library"
printf 'bits = { path = "../codec/../bits" }\n' >>coal.toml
run 7 run
cp -R ../bits ../bits2
sed 's,codec/../bits,bits2,' coal.toml >m && mv m coal.toml
run 1 build
says "coal: bits is asked for in two places, or at two versions"
sed 's,^bits = .*,twin = { path = "../bits2" },' coal.toml >m && mv m coal.toml
run 1 build
says "coal: twin calls itself another name in ../bits2/coal.toml"
sed 's,"bits","twin",' ../bits2/coal.toml >m && mv m ../bits2/coal.toml
run 1 build
says " has modules under a name that another package or the library has: Bits"
sed 's,bits2,none,' coal.toml >m && mv m coal.toml
run 1 build
says "coal: there is no coal.toml in ../none/"

# A mistake in a dependency's coal.toml is named with its file.
sed '/^twin/d' coal.toml >m && mv m coal.toml
echo 'nme = "x"' >>../bits/coal.toml
run 1 build
says "../bits/coal.toml:5: there is no such key in this table"
sed '/^nme/d' ../bits/coal.toml >m && mv m ../bits/coal.toml

# The same from git, at a tag.
cd ..
repo=$work/bits.git.src
cp -R bits "$repo"
cd "$repo"
git init -q .
git config user.name test
git config user.email test@example.org
git add .
git commit -qm one
git tag v1
one=$(git rev-parse HEAD)
cd "$work/app"
sed '/^codec/d' coal.toml >m && mv m coal.toml
cp coal.toml none.toml
printf 'bits = { git = "%s", tag = "v1" }\n' "$repo" >>coal.toml
run 7 run
says "coal: pinned bits at $one"
grep -qxF "commit = \"$one\"" coal.lock || fail "$(cat coal.lock)"
grep -qE '^sha256 = "[0-9a-f]{64}"$' coal.lock || fail "$(cat coal.lock)"
grep -qE '^piac = "[^"]+"$' coal.lock || fail "$(cat coal.lock)"
cp coal.lock first.lock

# The tag moves; a build stays where it is, and needs no repository. An
# update moves the pin.
cd "$repo"
sed 's/x & 15/x \& 31/' src/Bits/Core.pia >m && mv m src/Bits/Core.pia
git commit -qam two
git tag -f v1 >/dev/null
two=$(git rev-parse HEAD)
cd "$work/app"
mv "$repo" "$repo.away"
run 7 run
rm -rf build
run 7 run
cmp -s coal.lock first.lock || fail "a build changed coal.lock"
rm -rf "$COAL_HOME/git"
run 1 build
says "coal: cannot fetch $repo"
mv "$repo.away" "$repo"
run 7 run
run 0 update
says "coal: pinned bits at $two"
run 23 run
run 0 update
says "every git dependency is at the commit that coal.lock says"
cp coal.lock second.lock

# Source that is not what coal.lock says is fetched again, and if it still
# is not, the build stops.
for f in "$COAL_HOME"/git/*/"$two"/src/Bits/Core.pia; do echo '(* x *)' >>"$f"; done
run 23 run
for d in "$COAL_HOME"/git/*/"$two"/src/Bits; do echo 'module Bits.More' >"$d/More.pia"; done
run 23 run
for f in "$COAL_HOME"/git/*/"$two"/src/Bits/*.pia; do
  case $f in *More*) fail "the added file is still there" ;; esac
done
sed 's/^sha256 = "../sha256 = "zz/' second.lock >coal.lock
run 1 build
says "coal.lock is not as coal wrote it"
sed 's/^sha256 = ".*/sha256 = "'"$(printf '0%.0s' 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32 33 34 35 36 37 38 39 40 41 42 43 44 45 46 47 48 49 50 51 52 53 54 55 56 57 58 59 60 61 62 63 64)"'"/' second.lock >coal.lock
run 1 build
says "coal: bits is not what coal.lock says it was"
cp second.lock coal.lock

# A commit pins itself.
cp none.toml coal.toml
printf 'bits = { git = "%s", commit = "%s" }\n' "$repo" "$one" >>coal.toml
run 7 run
grep -qxF "commit = \"$one\"" coal.lock || fail "$(cat coal.lock)"
! grep -q "^tag" coal.lock || fail "$(cat coal.lock)"
cp none.toml coal.toml
printf 'bits = { git = "%s", commit = "abc123" }\n' "$repo" >>coal.toml
run 1 build
says "coal: bits has an address, a tag or a commit that is not one"

# git takes no option from a coal.toml, and none of its other ways to run a
# program.
for x in "git = \"--upload-pack=touch $work/ran\", tag = \"v1\"" \
  "git = \"ext::touch\", tag = \"v1\"" \
  "git = \"$repo\", tag = \"--output=$work/ran\"" \
  "git = \"$repo\", tag = \"v1:refs/heads/x\""; do
  cp none.toml coal.toml
  printf 'bits = { %s }\n' "$x" >>coal.toml
  run 1 build
done
[ ! -e "$work/ran" ] || fail "git ran a program"

# A package from git cannot name a folder, which would be on this machine.
cd "$repo"
printf '[dependencies]\nother = { path = "/etc" }\n' >>coal.toml
git commit -qam three
three=$(git rev-parse HEAD)
cd "$work/app"
cp none.toml coal.toml
printf 'bits = { git = "%s", commit = "%s" }\n' "$repo" "$three" >>coal.toml
run 1 build
says "coal: bits comes from git, so it cannot depend on the folder /etc"
echo "ok"
