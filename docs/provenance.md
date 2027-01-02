# Signed provenance: deciding whether to trust the compiler that built a module

Status: design, accepted in [ADR 0111](adr/0111-signed-provenance-for-modules.md). The signatures themselves are built: composite ML-DSA-65 + Ed25519 signing and checking on proved code, and `pia-cert keygen`, which makes a key pair (step 2, crypto half; see [Composite signatures](#composite-signatures-as-built)). Module statements and their envelopes are built too: `pia-cert statement`, `sign`, `verify` and `dump` (step 2; see [Statements and envelopes, as built](#statements-and-envelopes-as-built)). Signed releases are built (step 3; see [Signed releases, as built](#signed-releases-as-built)), and the first one waits for the root keys. Policy and the rest of this page are not built yet.

A Pia module ships its interfaces and a certificate that says its goals were proved ([abi.md](abi.md), [ADR 0024](adr/0024-published-proof-certificates.md)), who proved them and with which engines ([ADR 0073](adr/0073-prover-identity-abi-version-and-advisories.md)), and, once [ADR 0079](adr/0079-pia-module-format.md) lands, the hashes of its Pia IR and proof table. All of that is a claim made by whatever wrote the bytes. A certificate makes honest-but-buggy builds safe to combine. It does nothing against a tampered compiler, a tampered build machine, or someone who edits a `.piai` and its certificate together, because anyone can write a `prover piac 0.2.0` line.

The goal (Dean, 2026-12-03) is to **ship trustworthy prebuilt library modules**, and to have **future compilers explicitly check whether a module's proof certificate has been tampered with**. This page designs the missing piece: **signed provenance**. An importing piac, the link check and `pia-cert` can then answer three questions about every module before they use it:

1. **Who vouches for it?** A signature by a key the importer trusts.
2. **Which compiler built it, and is that compiler genuine?** A measurement of the exact piac, Z3 and Lean that ran, and a signed release statement from the Pia project saying that measurement is a piac it built, from a named commit, reproducibly.
3. **Has anyone independent checked?** Signatures from rebuilders who built the same source with the same compiler and got the same bytes.

## Why signatures and not an HMAC

The request that started this asked for "a compiler's HMAC" and a key to sign interfaces and proofs, so that another compiler can check whether the module was built with an untampered compiler. The goal is public verification: someone who did not build the module checks it. That needs asymmetric signatures.

An HMAC is a symmetric MAC. Whoever can check an HMAC holds the same key as whoever made it, and so can make one too. If the key ships inside piac, as "the compiler's HMAC" suggests, then every copy of piac, and everyone who can read a binary, has it. An attacker extracts the key from any piac and MACs whatever they like, so a valid MAC proves only that the maker had a piac, which everyone has. The same is true of an asymmetric private key embedded in piac: **no secret inside a binary you hand to people can identify that binary**. A compiler cannot vouch for itself.

So the design separates two things that the request bundles:

- **Measurement**: what compiler ran, as a hash of its bytes. This is public data, not a secret, and anyone can recompute it from a copy.
- **Attestation**: someone with a private key that is *not* in the compiler (the Pia project's release key, a company's CI key, a developer's hardware token) signs a statement naming the measurement. Trust comes from who holds the key and how they built, never from the compiler holding a secret.

Signatures are post-quantum (Dean, 2026-12-05; [ADR 0111](adr/0111-signed-provenance-for-modules.md) section 10). Working keys (release, library, producer, builder, rebuilder) sign with **ML-DSA-65** (FIPS 204) paired with **Ed25519**: 1,984-byte public keys, 3,373-byte signatures, about 0.1 ms to check. The offline root stays **Ed25519** on two hardware tokens until post-quantum tokens ship (Dean, 2026-12-05), and then rotates to **SLH-DSA-SHA2-256s** (FIPS 205), which rests only on the hash function, paired with **ML-DSA-87**: 2,656-byte public key, 34,419-byte signatures, used a few times a year. Until then the root is the one key a quantum adversary could break; every certificate it signs is logged in `security/roots/`, and the rotation closes that list (ADR 0111 section 10.5). A paired signature verifies only when both parts do, so a forger must break both schemes (Dean chose pairing, 2026-12-05). Signatures need not be byte-reproducible; the statements they cover are.

An HMAC still fits where the checker and the maker are the same party and the key never leaves it:

- **Caches inside one organisation.** The proof cache ([ADR 0032](adr/0032-parallel-sliced-cached-proving.md)) and a remote build cache hold results that piac reads back without re-proving. When the cache is shared across machines, an HMAC-SHA-256 with a key held by that organisation's builders lets piac refuse an entry someone wrote into the cache without the key. It is cheaper than a signature and nobody outside needs to check it.
- **A build's own intermediate files**, such as objects passed between `pia_library` actions on one executor.

Neither of those answers "was this built by an untampered compiler?" for an outsider. They are listed so the HMAC idea has a home, and are steps after the signature work.

## The compiler as its own attesting tool

A second proposal (Dean, 2026-12-03): embed the SHA-256 of the compiler as a symbol in the compiler, use it as key material, a seed, when signing an interface, so that the compiler binary itself is the attesting tool, and protect it with whatever tamper-resistance we can.

The intent is right and the design keeps it: the module's signature should be tied to the exact compiler binary, and a changed binary should not be able to produce a signature that passes as the genuine one. The mechanism as stated does not achieve it, for three reasons:

1. **The seed is public.** The SHA-256 of a released binary is, by design, something anyone can compute: it is how a user checks their download. A private key derived from it (Ed25519 and ML-DSA both take a 32-byte seed) is therefore a private key everyone has. Anyone can run `sha256sum piac`, derive the same key, and sign any interface they like, without running piac at all. The verifier cannot tell those signatures from genuine ones.
2. **A tampered compiler keeps the seed.** A modified piac does not have to use its own hash: it can carry the genuine binary's hash as a constant and derive the genuine key. The symbol says what the binary claims to be, not what it is.
3. **A binary cannot contain its own hash.** Writing the hash into the file changes the file, so the embedded value is always the hash of some other bytes (the binary before the symbol was patched in). That can be defined, but it makes point 2 easier, not harder: the value is a constant like any other.

Tamper-resistance (obfuscation, white-box cryptography, anti-debugging) only raises the cost of reading a secret out of a binary that an attacker holds and can run under a debugger. It has never held against a determined attacker, and here there is no secret to protect: the hash is public before any obfuscation is applied.

What makes "the compiler attests to itself" sound is to keep each part of the idea in a place where it holds:

| Part of the idea | Where it goes | Why it holds |
| --- | --- | --- |
| The compiler's hash identifies it | The `compiler` line of the signed module statement, and the `file` lines of the signed release statement | The hash is an *identity claim inside the signed bytes*, not key material. Anyone can recompute it from their copy and compare |
| The binary is genuine | The release statement, signed by a release key that is *not* in the binary, and reproduced by independent builders | A tamperer would need the release key, or every rebuilder |
| The binary checks itself | piac's **self-check** at start (below) | Catches corruption and casual tampering, and makes piac refuse to sign for a measurement no release names |
| Tamper-resistance where it is real | **Attested builders**: a signing key generated inside a hardware enclave whose attestation report names the hash of the code that runs there (below) | The hardware, not the binary, vouches that only that code can use the key |

### Self-check at start

piac computes its own measurement when it starts (reading `/proc/self/exe` on Linux, `_NSGetExecutablePath` on macOS), and looks it up in the release statements compiled into it or shipped beside it. It then:

- writes `compiler piac <version> <measurement>` with the measurement it computed, never a constant;
- when the measurement matches no signed release, says so (`piac: this binary is not a released piac (measurement ...)`), records `release -`, and `--require-released` makes that an error;
- refuses to sign a module statement for a release it cannot find, when it is asked to sign.

The self-check is integrity, not security: a tamperer can patch it out. Its job is to make an honest piac's statements accurate, to catch a damaged or modified binary early, and to make sure the hash in a statement is the hash of the bytes that ran. The verifier never relies on it: the verifier checks the release statement's signature itself.

### Attested builders: hardware that vouches for the binary

There is one setting in which "only this exact binary can produce this signature" is true, and that is a **trusted execution environment** with remote attestation: AWS Nitro Enclaves, AMD SEV-SNP and Intel TDX on Linux servers. The enclave generates a signing key inside itself, and the CPU (or hypervisor) signs an **attestation report** that names the hash of the code loaded into the enclave and binds the key's public half to it. The private key cannot leave the enclave, and a different binary gets a different measurement and so a different report.

An attested builder runs piac inside such an enclave, signs module statements with the enclave's key, and attaches the attestation report. A verifier checks the vendor's certificate chain on the report, checks that the measured code is a released piac image, and then trusts the key. That is Dean's design with the seed moved into hardware: the binary's hash decides which key it can use, and nobody, including whoever runs the machine, can derive the key from the hash.

Its costs are real: it runs only on server CPUs and cloud enclaves (not on a laptop or on Apple silicon, where the Secure Enclave has no remote attestation for arbitrary programs), the measured image must include piac's whole environment, and the verifier must trust the hardware vendor's attestation keys. So it is an optional, stronger signer role (`builder attested <vendor>`), which a policy can require for some modules, not the baseline. A TPM 2.0 quote over a measured-boot and IMA log is a weaker form of the same idea for ordinary Linux machines.

## What is measured

A **measurement** is the SHA-256 of a file's bytes, as published.

- **piac's measurement** is the SHA-256 of the `piac` binary in the release tarball, and likewise for `pia-cert` and the runtime library. Z3 is linked into piac, so its version is part of piac's measurement; the `solver` line of the certificate still names it for advisories. A Lean toolchain used for receipts is measured by its release archive hash and the Mathlib commit, which the receipt already names (ADR 0061).
- On macOS, an ad-hoc or Developer ID code signature changes the file. The measurement is taken over the file as shipped, signature included, and the release statement records it that way. A user who re-signs piac changes its measurement, and a policy that requires a released piac then refuses it, which is the point.
- **piac cannot measure itself honestly.** A tampered piac would report the genuine hash. The measurement in a module's statement is computed by the signing step, `pia-cert sign` or the Bazel rule, from the piac binary the build actually ran, and it is only as trustworthy as the machine that ran it. That is why rebuilders (below) matter: they recompute the module's bytes with a piac they measured themselves.

## The statements

Two kinds of statement are signed. Both are Pia-owned canonical text: one fact per line, fixed order, no timestamps, no paths, so that equal builds give equal bytes, as the certificate and Pia IR already do. A statement never contains its own signature.

### The release statement (one per piac release)

```text
pia-release 1
version 0.2.0
commit 9f3c2e1a7b04d1e0c8a5b6f2e3d4c5b6a7f8e9d0
source <SHA-256 of the source archive at that commit>
lock <SHA-256 of MODULE.bazel.lock>
toolchain clang 19.1.7 <measurement of the host compiler archive>
target arm64-apple-macos
file piac <measurement>
file pia <measurement>
file pia-cert <measurement>
file libpia_rt.a <measurement>
solver z3 4.15.4
abi 1
ir 1
reproduced 2
```

`reproduced` is the number of independent builders whose builds of this commit gave the same `file` lines. It is filled in after the rebuilds, so the statement is signed last.

### The module statement (one per module build)

```text
pia-module 1
module Image.Pixels
certificate <SHA-256 of the certificate body>
iface Image.Pixels.Ops <interface hash>
ir <module hash> <artifact hash> <proof table hash>
object arm64-apple-macos <SHA-256 of the object's code and data sections>
compiler piac 0.2.0 <measurement>
release <SHA-256 of the release statement that names that measurement, or - for dev>
source <tree hash of the module's sources>
import Pia.Mem.Pool.Pool <SHA-256 of that module's statement>
builder ci github.com/pia-language/pia-lang/.github/workflows/ci.yml
```

- `certificate` binds everything the certificate already says: provides, requires, trusted items, prover, solver, engines, Lean receipts. The statement does not repeat them.
- `iface` lines are the interface hashes, so an importer that has only the `.piai` can check it without the object.
- `ir` is ADR 0079's module, artifact and proof table hashes, when the module was written as Pia IR.
- `object` hashes the sections that hold code and data, not the whole file, so the section that holds the signatures, and the platform's own code signature, are not part of it. Which sections are hashed is fixed per target in the spec.
- `import` lines chain modules: each names the statement of a module this one was proved against. A verifier walks the chain the way `--trust-report` walks certificates.
- `builder` names what ran the build: a CI workflow, a rebuilder's name, or `local`. It is a claim, checked only by the policy that trusts the key that signed it.

### The envelope

A signature is over the statement's bytes framed with their kind, so a signature on a module statement can never be replayed as a release statement (the pre-authentication encoding of in-toto's DSSE, Apache 2.0):

```text
signed bytes = "PIASIG2" || len(alg) || alg || len(kind) || kind || len(statement) || statement
alg          = "mldsa65+ed25519" | "ed25519" (the root until rotation) | "slhdsa-sha2-256s+mldsa87" (the root after)
signature    = ML-DSA-65.Sign(sk1, signed bytes, ctx = "pia") || Ed25519.Sign(sk2, signed bytes)
```

`len` is a little-endian 64-bit length. The algorithm id is inside the signed bytes and a public key names its algorithm, so nobody can strip one half of a paired signature and pass the rest off as a weaker one. An **envelope** holds the statement and one or more signatures, each with its algorithm, its key id (the SHA-256 of the algorithm id and the public key) and the signer's role (`producer`, `builder`, `rebuilder`, `release`). Several parties sign the same statement independently, and adding a signature never changes the statement. Each signature adds about 3.4 KB.

The **chain** that ties a module to a released piac (the release statement, its release signature, and the root's certificate of the release key: about 5.5 KB with the Ed25519 root, about 40 KB after rotation) is the same for every module one release built, so an envelope names it by hash instead of carrying it. It ships once: in `piac.release`, once per library package as `<package>.piachain`, and once per linked image in the signature section.

## Where signatures live

- **Objects and images**: a section that is not part of the hashed sections, `__PIA_SIG,__sig` on Mach-O and `.pia_sig` on ELF. Adding a signature rewrites only that section. The platform code signature, applied last, still covers the whole file.
- **Interfaces and Pia IR**: a detached `<name>.piasig` file next to the `.piai` or the IR artifact. The interface text stays canonical Pia source.
- **Releases**: `piac.release` and its signatures in the release tarball, listed in `SHA256SUMS.txt`, and checked into `security/releases/` in this repository, so the repository's history is a public, append-only log of every release statement the project has signed.

## Keys and who holds them

| Key | Holder | Signs | Custody |
| --- | --- | --- | --- |
| **Pia root** | Dean | Release keys, and revocations of release keys | Offline. Ed25519 on two hardware tokens (YubiKey or similar), one kept away from the other, until post-quantum tokens ship; then rotated to SLH-DSA-SHA2-256s with ML-DSA-87 on two new tokens (ADR 0111 section 10.5, Dean 2026-12-05). Used a few times a year. Its public key is compiled into piac, pia-cert and the runtime, and published on the site |
| **Pia release key** | CI, in a protected GitHub environment that only the release workflow on a `v*` tag can use | Release statements | One per minor series (0.2.x), certified by the root for that series only, so a leak is bounded to one series and the root revokes it |
| **Library key** | The release workflow of a library repository, when libraries release on their own | Module statements for that library's releases | Certified by the root for one module prefix (`Pia.Http.*`), so it cannot vouch for any other library |
| **Producer key** | Whoever publishes a library: a developer's hardware token or a company's CI | Module statements for what they publish | Theirs. Pia only names the formats: a key file, a PKCS#11 URI where the token offers ML-DSA, or the macOS keychain |
| **Rebuilder key** | An independent party that rebuilds and compares | Module and release statements they reproduced | Theirs |
| **Cache MAC key** | An organisation's builders | HMACs over its proof and build cache entries | Theirs, never shipped |

The private key that signs is never in piac. piac computes statements; `pia-cert sign` (or a Bazel action given a key reference) signs them, so a team can sign on a separate, locked-down machine.

## Verification policy

What an importer requires is a **trust policy**, `pia-trust.toml`, passed with `--trust-policy` to piac, `pia-cert check` and the link step, and compiled into a program for its launch check:

```toml
[compiler]
releases = "pia"            # piac releases signed by a key the Pia root certified
min_reproduced = 1          # the release statement says at least this many rebuilds matched
allow_dev = false           # refuse modules built by an unreleased piac

[[signer]]
name = "Acme CI"
key_file = "keys/acme-ci.piapub"   # mldsa65+ed25519 public key, 1,984 bytes
key_id = "3b6a27bcceb6a42d62a3a8d02a6f0d73653215771de243a63ac048a18b59da29"
modules = ["Acme.*"]        # this key may vouch only for these modules

[[rebuilder]]
name = "Independent rebuild"
key_file = "keys/rebuilder.piapub"
key_id = "..."

[rebuilds]
quorum = 0                  # how many rebuilder signatures each module needs
```

A module **passes** when:

1. its statement is signed by a `[[signer]]` whose `modules` pattern covers it, or it was built in this same build;
2. the statement's `certificate`, `iface`, `ir` and `object` hashes match the bytes in hand;
3. its `compiler` measurement is named by a release statement signed by a release key the root certified, and that release meets `[compiler]`;
4. no advisory (ADR 0073) and no key revocation matches the compiler, the release key or the signer;
5. at least `quorum` rebuilders signed the same statement;
6. every `import` it names passes, recursively, or was accepted.

**Order matters for safety:** piac checks the envelope and the hashes *before* it parses the `.piai`, IR or certificate the statement covers, so untrusted bytes reach the parser only after they are known to be the bytes someone trusted signed.

**Defaults.** Following [ADR 0004](adr/0004-strongest-guarantee-by-default.md), the strongest guarantee is the default. Because a module ships its Pia IR and its proof obligations ([ADR 0079](adr/0079-pia-module-format.md)), the strongest guarantee does not need the producer at all: the importer can prove the module again itself.

- **Trusted modules are used as shipped.** Modules built in the same build (the same Bazel invocation, or the same `piac` run) were built by the compiler that is checking them. Modules that ship with piac are covered by its release statement. Libraries released from their own repositories are covered by their root-certified library keys, within their module prefix. Any other module passes when it meets the six conditions above.
- **Untrusted modules are reproved and rebuilt, with a warning.** A module that is unsigned, signed by an unknown or revoked key, built by a piac no trusted release names, or whose bytes do not match its signature, is not refused. piac discards its proof table and object, reproves every goal from its Pia IR, generates code from that IR itself, and warns:

  ```text
  warning: Acme.Codec is not signed by a trusted key; reproved 412 goals from its Pia IR and rebuilt it (3.1 s) [reproved_prebuild]
  ```

  The result is as sound as building the module from source with the importing piac. It is cached by module hash, so each version is reproved once. So **soundness never rests on a signature**: a signature saves this time, records provenance, and vouches for machine code the importer does not rebuild.
- **Trusted items are not proofs**, so they are never reproved: `extern` contracts, `@assume`s, lowerings and `--allow-unproved` goals stay in `--trust-report`, signed or not.
- **`[reprove] mode`** in the policy is `untrusted` (default), `always` (reprove everything, for audits and CI) or `never` (refuse untrusted modules rather than spend proof time).

**When a module cannot be reproved**, piac refuses it and says why. `--trust-unsigned=<Module>` lets one through by name: it accepts the shipped certificate and object as they are and makes the module a trusted item in `--trust-report`, exactly as `--accept-advisory` does in ADR 0073. It is needed only when:

- the module shipped **no Pia IR**, only an object and a `.piai`;
- a goal **fails or runs out of rlimit** under the importer's piac, Z3 or rlimit (raise `--rlimit` first);
- a **Lean-proved item** needs a Lean toolchain and Mathlib the importer does not have;
- the program **loads the shipped machine code** (a shared library at run time) instead of linking the importer's rebuild. Reproving the IR says nothing about the producer's binary.

**Prebuilds ship their Pia IR.** Reproving needs the IR, so every module the Pia project signs (piac's release and every library key) must ship its Pia IR and proof obligations, and the release workflow refuses to sign a statement without an `ir` line. Publishing with `pia_library` writes it by default. An untrusted module with no IR is refused, unless named with `--trust-unsigned`.

## Revocation

- **A compiler** that was faulty is revoked by an advisory, as today (ADR 0073). An advisory can also name a measurement: `measurement = ["<sha256>"]`, for a binary that was tampered with or mis-built, without revoking the version.
- **A key** is revoked by a statement `pia-revoke 1`, naming the key id and the reason, signed by the key that certified it (the root for release keys) or by the key itself for producers. Revocations are checked in under `security/revocations/`, compiled into the tools like advisories, and added at run time with `--advisories=<dir>`. Nothing is fetched over the network, so checks stay offline and reproducible.
- **When a key is revoked, every signature it made stops counting.** Without a trusted timestamp, a thief can sign with a stolen key and claim any date, so "signed before the leak" cannot be told apart from "signed after it, backdated". A module that was also signed by a rebuilder, or a release listed in this repository's history before the revocation, still passes on those other signatures. That is the practical remedy, and the reason multiple signatures are part of the format.
- **Release keys are bounded to their series.** A 0.2 key's signature on a 0.3 release statement is refused. Library keys are bounded to their module prefix in the same way.

## Libraries released on their own, and version skew

The libraries may later move to their own repositories and release independently. Nothing here assumes one release for the compiler and every library:

- Each library repository gets a **library key** certified by the root for its module prefix, so the default policy trusts it within that prefix and nowhere else.
- A module's envelope carries the release statement of the piac that built it and the release key's certificate, so it is self-contained: a newer piac checks a library built by an older one, and an older piac checks one built by a newer one, with no shared release list.
- A library built by one piac and imported by another is accepted when their Pia ABI and IR versions match (ADR 0073, ADR 0079), the building piac's release is signed and not revoked, and the policy's `[compiler]` rules hold. Otherwise the refusal names the version that built it.
- Each library repository logs its own signed releases; the root revokes library keys.

## Reproducible builds

Rebuilders, revocation by measurement and the release statement's `reproduced` count all depend on builds being bit-for-bit reproducible.

- **Modules already are, nearly.** Proofs are deterministic under an rlimit (ADR 0032), the engines line must stay deterministic (ADR 0073), Pia IR is canonical (ADR 0079), and the certificate has no timestamps. What is left is the object file: no paths (`-ffile-prefix-map` equivalents in codegen), no timestamps, a fixed section order. A CI check builds every `tests/verify` module twice, in two directories, and compares the bytes.
- **piac is the harder one.** Bazel is hermetic, but piac is linked from LLVM, MLIR and Z3 built from source with the host clang. A release is reproduced when two builders with different infrastructure (GitHub's runners and BuildBuddy's executors) build the tag and get the same `file` measurements. `tools/repro/` holds the scripts, and the release workflow refuses to sign a statement whose `reproduced` is below the policy's minimum.
- **What reproducibility buys**: anyone can rebuild a module or a piac from source and compare, which is the only way to stop trusting a particular signer. A rebuilder's signature records that someone did.

## The limit: trusting trust

Ken Thompson's "Reflections on Trusting Trust" (1984) is the boundary of what this can promise. A compiler can be modified to insert a backdoor into the programs it compiles, including into new copies of itself, with nothing in any source code. Every hash, signature and reproducible build above is consistent with such a compiler: if every rebuilder uses the same subverted toolchain, they all reproduce the same subverted bytes.

So the signatures answer "is this the compiler the Pia project built from this commit, and did independent builders get the same?". They do not answer "is that compiler, or the C++ compiler that built it, free of a hidden backdoor?". The design narrows that gap where it can:

- **Diverse builds of piac.** piac is not self-hosting: it is C++ compiled by clang. The trusting-trust risk sits in the host compiler that builds piac, LLVM and Z3. A **diverse output check** builds piac with two unrelated host toolchains (upstream LLVM's release clang and Apple's clang, or a clang bootstrapped from a different compiler), and checks that both piacs produce bit-identical certificates, Pia IR and objects on the whole `tests/verify` corpus. The two piac binaries differ, but their outputs must not. A backdoor would have to be planted identically in both host compilers to pass. This is the spirit of David A. Wheeler's diverse double-compiling (2009), which applies directly once the front end is self-hosted (1.0, ADR 0085). GCC is not used, since nothing in Pia may depend on GPL software.
- **Proofs that are re-checked, not trusted.** `pia-cert audit` already replays the proof table against an independent Z3 (abi.md, Layer 3). Checkable proof objects (Alethe proofs from cvc5, checked by Carcara, both permissively licensed) would remove trust in the solver as well.
- **What stays trusted.** Codegen: nothing checks that the machine code implements the verified IR. That needs translation validation, which no step here provides. The trust report says so.

## What the signatures do not do

- They do not make a module correct. A signed module is exactly as proved as its certificate says, with the trusted items it lists.
- They do not replace platform code signing. macOS still requires it to run code, and library validation still decides what can load. Pia's signatures add *which compiler* and *who vouched*, which code signing does not carry.
- They do not need a network. Every check runs offline from compiled-in keys, revocations and advisories, plus any newer set the user passes.

## Cryptography

- **ML-DSA-65 with Ed25519** for working keys, **SLH-DSA-SHA2-256s with ML-DSA-87** for the root, **SHA-256** for hashes and **HMAC-SHA-256** for the cache MACs. SHA-256 stays: its collision resistance is NIST's category 2, and quantum search gives no practical speed-up on collisions.
- **ML-DSA**: [mldsa-native](https://github.com/pq-code-package/mldsa-native) (Apache 2.0, ISC or MIT; in AWS-LC and liboqs). CBMC proves its C free of undefined behaviour, and HOL Light proves its AArch64 and x86-64 assembly correct and free of secret-dependent timing. HACL\* has no post-quantum signatures.
- **SLH-DSA**: [slhdsa-c](https://github.com/pq-code-package/slhdsa-c) (same licences), needed from the root rotation on, pinned, used only to verify the root, and checked against NIST's ACVP vectors. It is not proved, so it is a trusted dependency in `--trust-report` until `Pia.Crypto.SlhDsa`, written and proved in Pia, replaces it. With paired signatures a bug in it alone cannot admit a forged root signature.
- **Ed25519, SHA-2, HMAC**: HACL\* (`hacl-packages`, Apache 2.0 or MIT), whose C code is generated from proofs in F\* of memory safety, functional correctness against the RFC, and secret-independent timing. It matches Pia's stance that a trusted component should be proved where possible. Nothing GPL. HACL\* lives in the compiler and its tools; BoringSSL stays a library dependency, used only where networking needs it and only on platforms that support it (Dean, 2026-12-03).
- **Later**: `Pia.Crypto`, starting with SLH-DSA verification, then Ed25519, ML-DSA and SHA-2, written and proved in Pia against their specifications, as the GIF and inflate codecs are (ADR 0054), with HACL\* as the reference it is tested against. Once it proves equal on the RFC test vectors and property tests, the runtime's check can use it.

## Prior art

- **Sigstore** (cosign, Fulcio, Rekor) signs artifacts with short-lived certificates tied to an OIDC identity, logged in a public transparency log. **SLSA** provenance and **in-toto** attestations describe how an artifact was built, in DSSE envelopes. GitHub's artifact attestations put the two together for Actions. Pia borrows the envelope's pre-authentication encoding and the idea of a builder statement, and keeps its own canonical statement text so that verification needs no JSON parser, no network and no external trust root.
- **Reproducible Builds** (Debian, Arch, Guix, NixOS) compare independent rebuilds; Guix's `guix challenge` and Debian's rebuilders are the model for the rebuilder role.
- **Go's checksum database** and **Certificate Transparency** make a signed history public, which this repository's `security/releases/` plays for releases.
- **Apple notarization and code signing**, **Authenticode**: platform signatures over the whole binary, which say who shipped it but not which compiler built it.
- **Thompson (1984)**, **Wheeler (2009)**: the limit, and the diverse-compilation answer to it.

## Composite signatures, as built

`src/sign` signs with ML-DSA-65 (FIPS 204, from mldsa-native, whose C code CBMC proves free of undefined behaviour) and Ed25519 (RFC 8032, from HACL\*, proved correct and constant-time in F\*) over the same bytes, and a signature verifies only when both halves do (ADR 0111, section 10.2). The bytes signed are `PIASIG2`, then the algorithm id `mldsa65+ed25519`, the kind of statement (such as `pia-verdicts`) and the statement, each after its length as four big-endian bytes, so a signature over one kind never passes as another. ML-DSA signs hedged, in its pure mode with the context `pia`. A key id is the SHA-256 of the algorithm id and the 1,984-byte public key; a signature is 3,373 bytes.

### Verdicts, manifests and seals

The files a build trusts instead of solving a goal again ([ADR 0115](adr/0115-proofs-keyed-by-their-queries.md), decision 8 and amendment 2) are binary. Each value has one encoding, and a reader refuses anything else: a cut or longer file, a flag that is not 0 or 1, or keys out of order. A tool other than piac can therefore read them with a small parser. In the table a *field* is its length as four big-endian bytes, then that many bytes; a *list* is its number of items as four big-endian bytes, then each item as a field; a *hash* is a SHA-256's 32 bytes; and a *flag* is one byte, 0 or 1.

| File | Bytes, in order |
|------|-----------------|
| Seal, around a signed verdict or manifest | `PIASEL` 0 1; the verdict or manifest, a field; the algorithm id, a field; the key id, a hash; the signature, a field. It signs the first field, as the kind `pia-verdict` or `pia-manifest` |
| Verdict, `<goal file's hash>.verdict` | `PIAVRD` 0 1; the goal file's hash; the solver signature, a hash; proved, a flag; the method, a field; the cost and the clauses, eight big-endian bytes each; the axioms used, a list; decided with every axiom, a flag; which query answered, one byte (0 the goal, 1 the fallback, 2 the witness); undecided, a flag; the counterexample was only held to the axioms the goal uses, a flag; it was found without the theory axioms, a flag; the counterexample's values, a list |
| Manifest, `<module>.manifest` | `PIAMAN` 0 1; the hash of the piac that wrote it; the solver signature, a hash; the options, a field; the number of goals, four big-endian bytes; then each goal, in ascending byte order of its key: the key, a field; its goal file's hash; its axioms, a list; its premises, a list; a flag, and if it is 1 the axioms of its query with every axiom, a list |
| Library list, `library.signed` | `PIALIB` 0 1; the hash of the piac the library is for; the number of files, four big-endian bytes; then each file, in ascending byte order of its name: the name, a field; its hash. Its seal signs it as the kind `pia-library` |

`pia-solve --show <file>...` (or `piac --solve --show`) prints a verdict or manifest as text, with the key id a sealed file claims, and `pia-cert library --show <file>` does the same for a library list. Neither checks a signature: `--proofs` and `piac --check-proofs` do, and coal does for a library. `src/verify/GoalFile.cpp`, `src/sign/Sign.cpp` and `src/cert/LibraryList.cpp` write and read them. `tools/coal/src/Coal/Evidence.pia` is a second reader, in Pia, for coal ([ADR 0138](adr/0138-coal-builds-proved-packages.md)): it is proved to take exactly the files this layout allows, to stay in bounds and to end on any input, and a test compares the two readers on real files and damaged ones.

### Keys

`pia-cert keygen` makes a key pair and writes it as two text files. The secret one holds the two 32-byte seeds the key is derived from, is created readable by its owner only, and is never overwritten:

```sh
pia-cert keygen --name=builder-2026-12 builder.secret builder.pub
```

It prints `key ` and the new key's id, 64 hex digits.

Both files name the key id, and reading either one checks that the id matches the key. The CI checks run RFC 8032's Ed25519 vectors and NIST's ACVP ML-DSA-65 key generation and signature verification cases against the libraries as built, which `MODULE.bazel` fetches at pinned commits (`//src/sign:sign_test`).

### A fork with its own keys

No authority hands out keys: anyone can mint a pair and build a Pia that trusts it. The builders whose signatures `piac`, `pia-cert` and [coal](coal.md) accept are the public keys in `security/builders`, compiled in, and nothing in a build needs this project's secret key. In a fork:

1. Mint the builder's key: `pia-cert keygen --name=acme-ci acme.secret acme.pub`.
2. Commit `acme.pub` as `security/builders/ci-builder.pub`, in place of the one there. That name is the key coal takes the toolchain's library from. A second `.pub` file beside it is one more builder for `piac` and `pia-cert`, not for coal.
3. Give the contents of `acme.secret` to your CI as the secret `PIA_BUILDER_KEY`, and commit it nowhere.
4. Build and release as this repository's CI does. `tools/release/pia-update` installs from your repository when `PIA_REPO` names it.

The fork's tools take only proofs that your builder signed. They refuse this project's, whose tools refuse yours, and `pia-cert check --require-released` asks for your builder. `//tools/coal:library_test` checks the two sides for coal: a coal built with another key links the library that key signed, and the coal that ships refuses it.

To trust another builder without a build of your own is the trust policy's job, which is not built yet ([#1552](https://github.com/pia-language/pia-lang/issues/1552)).

## Statements and envelopes, as built

`src/cert/Provenance.h` writes and reads module statements and envelopes, and `pia-cert` drives them (ADR 0111, step 2). A build makes a statement from a checked object, then each party that vouches for it adds a signature:

```sh
pia-cert statement --compiler=$(which piac) --builder=ci \
  --source=lib/Image/Pixels.pia --import=pool.o -o pixels.st pixels.o
pia-cert sign --key=builder.secret --role=builder --statement=pixels.st pixels.o
pia-cert sign --key=rebuilder.secret --role=rebuilder pixels.o   # adds a second signature
pia-cert sign --key=builder.secret --role=builder --statement=pixels.st Image.Pixels.Ops.piai
pia-cert verify --key=builder.pub pixels.o
pia-cert dump pixels.o                 # the certificate, then the statement and its signatures
```

The statement has the lines of [the module statement](#the-module-statement-one-per-module-build) except `ir`, which joins with Pia IR (ADR 0079), and its `release` is `-` unless `--release=<piac.release>` names the signed release its piac is from:

- `certificate` is the SHA-256 of the object's certificate section, written after `piac --check-proofs`, which `pia-cert statement` requires of an object compiled before its proofs (ADR 0115).
- `object` is the SHA-256 of what the object means to a linker: every section but the signature section, by name, size, alignment and bytes, its relocations by symbol name, and its symbols, sorted. Tables that rewriting an object renumbers (ELF's symbol, string and relocation sections and its address-significance table) count through what they describe, so adding a signature never changes the hash, on ELF or Mach-O.
- `compiler` is the measurement of the piac given to `--compiler`, which must be the binary the build ran, with the version its certificate records.
- `source` is the SHA-256 of a `<SHA-256> <name>` line per `--source` file, sorted by name. Give names relative to the repository, so every checkout gets the same hash.
- An `import` line names each module the object was proved against by the SHA-256 of its statement, read from a statement file, a signed object or a `.piasig`. Every interface in the certificate's `requires` lines must be one of those statements' `iface` lines, with the same hash, or `pia-cert statement` refuses: the chain has no gaps.

Three things differ from the design above. An **envelope** is binary: the 8 bytes `PIAENV`, 0, 1; the statement after its length; the number of signatures; then each one's algorithm id, role, 32-byte key id and 3,373-byte signature, every length four big-endian bytes, as in the signed bytes. The **role is signed**: a signature in role `builder` is over the kind `pia-module:builder`, so it cannot be passed off as a `rebuilder`'s, and one key signs once per role. An interface's envelope is `<file>.piasig` beside it, the interface's own name with `.piasig` added. And **the certificate has no `statement` line** (ADR 0111's consequences planned one in certificate format 5): the statement holds the certificate's hash, so the certificate cannot hold the statement's. The statement in the signature section binds the two instead.

`pia-cert sign` checks that the statement names the bytes it signs before it signs, adds to an existing envelope only when the statement is the same, and rewrites the object's `.pia_sig` (ELF, not loaded) or `__PIA_SIG,__sig` (Mach-O) section with LLVM's objcopy library. `pia-cert verify` checks the statement against the bytes first, then each signature by a key it is given: it passes when one verifies and none fails, and reports signatures by other keys as not checked. Which keys to trust for which modules is the policy's (step 4).

## Signed releases, as built

`src/cert/Release.h` writes and reads what is signed, and `pia-cert root` and `pia-cert release` make and check it (ADR 0111, step 3). Two signatures lead from a root to the files of a release:

| | Signs | Over | Kept in |
| --- | --- | --- | --- |
| A root, in a hardware token, Ed25519 | its certificate of a release key, for one minor series | the kind `pia-release-key`, the series and the key's id | `security/roots/certificates/release-<series>.cert` |
| The release key, ML-DSA-65 and Ed25519 | a release's statement for one target | the kind `pia-release` and the statement | `piac.release` in the download, and `security/releases/` |

**The roots** are the files `security/roots/*.pub`, compiled into piac and `pia-cert`. No flag, file or variable adds one. `pia-cert root list` prints the ones a `pia-cert` trusts. There are two, one in each token, each made there, so that no root ever exists outside a token and losing one leaves the other. Either certifies alone. [The release keys](release-signing.md) says how they are made and used.

**A release statement** is [the one above](#the-release-statement-one-per-piac-release) without its `ir` line, which joins with Pia IR. `source` is the SHA-256 of `git archive --format=tar <commit>`, and `toolchain` ends in the SHA-256 of the clang that compiled it. There is a `file` line for every file in the download but two: `piac.release` itself, and the proved library in `lib/pia`, whose own list is sealed by a builder key for that very piac ([ADR 0138](adr/0138-coal-builds-proved-packages.md)).

**`piac.release`** is the statement, the release key's certificate and the signature, so nothing but a root is needed to check it. It is binary: `PIAREL` 0 1, then those three as fields, each after its length as four big-endian bytes. The same file is the chain that a library package ships once beside its signed modules.

To sign one, two builders each make a statement of what they built, `release reproduce` refuses unless they are the same and counts them, and `release sign` refuses a statement that fewer than two builders agree on:

```sh
pia-cert release statement --version=0.3.0 --commit=$sha --source=$archive_sha256 \
  --lock=MODULE.bazel.lock --toolchain="clang 19.1.7" --compiler=$clang \
  --target=x86_64-unknown-linux-gnu --solver="z3 5.4.1" -o a.statement pia/
pia-cert release reproduce -o agreed.statement a.statement b.statement
PIA_RELEASE_KEY=$(cat release-0.3.secret) pia-cert release sign \
  --certificate=security/roots/certificates/release-0.3.cert -o piac.release agreed.statement
```

Anyone with a download checks it with a `pia-cert` they already trust:

```sh
pia-cert release check --files=pia/ pia/piac.release   # the roots vouch for it, and pia/ has its files and no others
pia-cert release show pia/piac.release                 # its statement, with nothing checked
pia-cert verify --key=builder.pub --release=pia/piac.release pixels.o   # and the piac that built this module is that release's
```

**piac's self-check.** `piac --version` says which signed release it is, from the `piac.release` beside it and its own measurement, or why it is none. `--require-released`, with any command, makes piac do nothing and fail unless it is one. piac does not measure itself on every start, as the design above has it: hashing a file that size takes about a second and proving a small file takes a twentieth of one, and a tampered piac would skip the check anyway. It measures itself when something depends on the answer.

**A throwaway key signs nothing that counts.** Tests need a root whose secret is at hand, and `security/roots/test` has one. Three things keep it out of a release:

- Released tools are built from `//security/roots`, which is made from `security/roots/*.pub` alone. The throwaway root is in `//security/roots:test`, which is `testonly`, so Bazel refuses to build a released tool with it.
- `tools/release/check_trust.sh` reads the files that are about to be published. It refuses any that holds a throwaway key, and a `pia-cert` whose roots are not exactly those in `security/roots`.
- `pia-cert release sign` checks what it signed against the roots compiled into it before it writes it, so a release key that a throwaway root certified gives no `piac.release`.

`//tools/pia-cert:release_test` takes a throwaway root through all of it, from the certificate to a piac that knows its release, and then shows that the real tools refuse every part. Keep a fork's roots in `security/roots` as you keep its builder keys in `security/builders`.
