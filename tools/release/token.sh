#!/bin/sh
# Signs a file with the Ed25519 root key in a YubiKey (docs/release-signing.md).
# The only step of a release that touches a hardware token.
#
#   token.sh <message> <signature>
#
# The key is in the PIV application's slot 9c, made there by ykman. The token
# signs the message's own bytes, not a hash of them, as Ed25519 does, and the
# signature is the raw 64 bytes. It asks for the PIN, then for a touch.
# yubico-piv-tool 2.6 or later knows Ed25519, and the YubiKey needs firmware
# 5.7.4 or later. tools/release/certify.sh runs this, or PIA_TOKEN in its
# place, which takes the same two arguments.
set -eu
[ $# = 2 ] || { sed -n '2,13p' "$0" >&2; exit 2; }
echo "Enter the PIN, then touch the YubiKey when it blinks." >&2
exec yubico-piv-tool -a verify-pin --sign -s 9c -A ED25519 -i "$1" -o "$2"
