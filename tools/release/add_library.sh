#!/bin/sh
# Adds coal and the proved library to a release that is laid out as its
# tarball unpacks, and tries them (ADR 0138, decision 7).
#
#   PIA_BUILDER_KEY=<secret key> tools/release/add_library.sh <dir> <library> <coal>
#
# <dir> has lib/libpia (add_embed.sh), and piac and pia-cert as they are
# shipped: the list that the key signs, lib/pia/library.signed, is for that
# very piac, so nothing may strip or sign piac afterwards. <library> is what //lib:library builds, and <coal>
# is //tools/coal, which must trust the key.
set -eu
[ $# = 3 ] || { sed -n '2,12p' "$0" >&2; exit 2; }
dir=$(cd "$1" && pwd -P)
library=$2
coal=$3
id=$(printf '%s\n' "${PIA_BUILDER_KEY:-}" | sed -n 's/^id //p')
[ -n "$id" ] || { echo "add_library: PIA_BUILDER_KEY holds no secret key" >&2; exit 1; }

rm -rf "$dir/lib/pia"
mkdir -p "$dir/lib/pia"
cp -L "$library"/* "$dir/lib/pia/"
chmod 644 "$dir/lib/pia"/*
"$dir/pia-cert" library --signer="$id" --compiler="$dir/piac" "$dir/lib/pia"
rm -f "$dir/coal"
cp -L "$coal" "$dir/coal"
chmod 755 "$dir/coal"
# What signed the list is of no use to the programs below.
unset PIA_BUILDER_KEY

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
export PATH="$dir:$PATH" COAL_HOME="$work/home"
coal new hello
cd hello
cat >src/Hello/Main.pia <<'EOP'
module Hello.Main

import Pia.Core.Ascii.Ascii

let main (args : [[u8]]) : u8
= if len args = 2 && len args.[1] > 0 && Pia.Core.Ascii.is_digit args.[1].[0] then 0 else 1
EOP
coal run 7
if coal run x; then
  echo "add_library: a program that uses the library gives a wrong answer" >&2
  exit 1
fi
cat >src/Hello/Main.pia <<'EOP'
module Hello.Main

let main () : u8 =
  let xs : mutable [u32; 64] = zeros in
  (spread i in 0 .. 64 do xs.[i] <- 7 done);
  if xs.[63] = 7 then 0 else 1
EOP
coal run
# lib/libpia, which Pia.Repl calls (tools/release/add_embed.sh).
cat >src/Hello/Main.pia <<'EOP'
module Hello.Main

import Pia.Repl.Repl as R
import Pia.Core.Option.Optional

R.submits "add_half" "let half (x : u8) : u8 ensures result <= x = x / 2"

let main () : u8
= match R.options_new with
  | None -> 1
  | Some options ->
    (let made = R.start options in
     R.options_free options;
     match made with
     | None -> 2
     | Some s ->
       (let ready = R.installed (add_half s) in
        R.finish s;
        if ready then 0 else 3))
EOP
coal run
# lib/libpia_tls, which Pia.Tls calls.
cat >src/Hello/Main.pia <<'EOP'
module Hello.Main

import Pia.Tls.Session.Sessions as S

(* These are no authorities, which BoringSSL says. *)
let main () : u8
= match S.for_client "none" Http2 with
  | Ok c -> (S.forget c; 1)
  | Err f -> (match f with | Bad_certificates _ -> 0 | _ -> 2)
EOP
coal run
echo "ok: coal builds a program with the library in $dir"
