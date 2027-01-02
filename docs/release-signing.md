# The release keys

How the Pia root keys are made, how they certify a release key, and what to do when one is lost. [Signed provenance](provenance.md#signed-releases-as-built) says what the signatures mean, and [Cutting a release](releasing.md) how a release is made.

There are two kinds of key:

- **Two roots**, one in each of two YubiKeys. Each is an Ed25519 key that the token makes for itself and never gives out, so neither is a copy of the other, and no computer ever holds one. Either can certify a release key alone: the second is there for the day the first is lost. Their public halves are in `security/roots/`, compiled into every tool that checks a release.
- **One release key for each minor series**, such as 0.3. It is post-quantum, as the working keys all are, and lives in a GitHub environment that only the release job can use. A root certifies it, for that series only, and the certificate is logged in `security/roots/certificates/`.

Only the steps on this page need a token, which is a few times a year. Cutting a release needs none.

## What you need

- Two YubiKeys from the YubiKey 5 series with firmware 5.7.4 or later, which is where [their PIV application gained Ed25519](https://docs.yubico.com/hardware/yubikey/yk-tech-manual/yk5-apps-piv.html). Firmware cannot be updated, so check before you open the packet if you can. The Security Key series has no PIV application.
- `ykman` and `yubico-piv-tool` 2.6 or later: `brew install ykman yubico-piv-tool`.
- This repository on `main`, and `pia-cert` from `tools/release/pia-update`.

Work in a new folder outside the repository, and turn the network off for steps 1 to 3:

```sh
mkdir ~/pia-keys && cd ~/pia-keys
repo=~/pia-lang          # where your checkout is
```

## 1. Make a root in each YubiKey

Do this once with each token, with only that one plugged in: first with `name=root-a`, then with `name=root-b`.

```sh
name=root-a
ykman info                              # firmware 5.7.4 or later
ykman piv reset                         # a new token has nothing to lose: this empties its PIV application
ykman piv access change-pin             # the PIN is 123456 until you change it
ykman piv access change-puk             # the PUK is 12345678 until you change it
ykman piv access change-management-key --generate --protect
ykman piv keys generate --algorithm ED25519 --pin-policy ALWAYS --touch-policy ALWAYS 9c $name.pem
ykman piv keys attest 9c $name-attestation.pem
pia-cert root key --name=$name -o $name.pub $name.pem
```

`attest` succeeds only for a key that was made inside the token, so if it fails, start that token again. Write each PIN and PUK down and keep them away from the tokens. Three wrong PINs lock a token until you give its PUK, and three wrong PUKs lock the PIV application for good.

## 2. Make the release key

```sh
pia-cert keygen --name=release-0.3 release-0.3.secret release-0.3.pub
```

## 3. Certify it

With the first YubiKey plugged in:

```sh
$repo/tools/release/certify.sh pia-cert 0.3 root-a.pub release-0.3.pub release-0.3.cert
```

It prints what the root is asked to sign: the series, and the release key's id, which must be the one `keygen` printed. It asks for the PIN, then for a touch. It checks the signature before it writes `release-0.3.cert`.

Try the second YubiKey now as well, so that you know it works before you put it away. Nothing keeps this certificate:

```sh
$repo/tools/release/certify.sh pia-cert 0.3 root-b.pub release-0.3.pub spare.cert && rm spare.cert
```

## 4. Hand over the release key

Turn the network on again. In the repository's settings on GitHub, under **Environments**, make one called `release`. Under **Deployment branches and tags**, allow `main` and `release/*` only, and add yourself as a required reviewer, so that no release is signed until you say so. Then give it the key and delete your copy:

```sh
gh secret set PIA_RELEASE_KEY --env release --repo pia-language/pia-lang < release-0.3.secret
rm -P release-0.3.secret
```

## 5. Publish the public halves

```sh
cp root-a.pub root-b.pub $repo/security/roots/
cp release-0.3.cert $repo/security/roots/certificates/
```

Open a pull request with those three files. `//security/roots:roots_test` checks that both roots are compiled in and that one of them made the certificate. Nothing in them is secret.

Keep one YubiKey at home and the other somewhere else.

## Each new minor series

Do steps 2 to 5 again with the new series' number and either token. Leave the old certificate where it is: releases it vouches for are still checked with it.

## When something is lost

- **A YubiKey is lost or broken.** The other root goes on working. Make a third root in a new token, and add its `.pub` file beside the others. A lost token needs its PIN to sign, and locks after three wrong ones. Take its `.pub` file out of `security/roots/` once no release anyone uses rests on a certificate it made: certify the current release key again with the other root first.
- **A release key leaks.** Make a new one and certify it. What the old one signed has to stop counting too, which is revocation ([ADR 0111](adr/0111-signed-provenance-for-modules.md), step 5), and is not built yet. Until it is, take the old certificate's root out as above, or ship an [advisory](advisories.md).
- **Both roots are lost.** Nothing already released stops working. New roots go in the next release, and tools from before it cannot check releases after it.

## How a token is asked to sign

`tools/release/token.sh` is the only part that talks to the YubiKey. It hands it one file of under 200 bytes and gets back a raw 64-byte signature:

```sh
yubico-piv-tool -a verify-pin --sign -s 9c -A ED25519 -i <message> -o <signature>
```

Ed25519 signs the message itself and not a hash of it, so the message has to fit in the token. That is why a root signs the release key's id and not the key, which is 4 KB of text. Another token, or PKCS#11, is another script with the same two arguments, named in `PIA_TOKEN`.

The tests use `//security/roots:throwaway_token` there, with a root whose secret is in this repository. No released tool trusts it: see [Signed provenance](provenance.md#signed-releases-as-built).
