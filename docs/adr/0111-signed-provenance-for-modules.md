# 111. Modules carry signed provenance: who vouches for them, which measured compiler built them, and who rebuilt them

Date: 2026-12-03

Status: Accepted (Dean, 2026-12-03). Amended for post-quantum signatures (section 10): Accepted (Dean, 2026-12-06).

## Context

Dean (2026-12-03): "I need a way to bundle a compiler's HMAC and use a key to sign the interfaces and proofs so that another compiler can check whether it was built with an untampered compiler. More like cryptographic signatures so that we can trust or not trust the compiler that built a module."

Today a module's trust rests on claims nobody signs:

- The certificate ([ADR 0024](0024-published-proof-certificates.md)) lists the interfaces a module provides and requires and its trusted items. Format 3 ([ADR 0073](0073-prover-identity-abi-version-and-advisories.md)) adds `prover`, `solver` and `engines`, which advisories match. ADR 0073 says plainly that this "does nothing against a malicious producer, who can write any `prover` line".
- [ADR 0079](0079-pia-module-format.md) (Proposed) gives Pia IR frames a CRC and a hash chain, and the certificate a module hash, an artifact hash and a proof table hash. It leaves signing to "ADR 0024's concern".
- [abi.md](../abi.md) puts integrity on the platform code signature. That says who shipped an image, not which compiler built it, and a `.piai` or a Pia IR file has no code signature at all.

The request bundles two things that have to be separated. "A compiler's HMAC" checked by "another compiler" cannot work: an HMAC's checker holds the maker's key, and a key inside piac is a key inside every copy of piac. The same is true of any secret embedded in a binary we hand out, so a compiler cannot vouch for itself. What can work is a public **measurement** of the compiler (a hash of its bytes) plus **signatures by keys that live outside the compiler** on statements that name that measurement.

Dean's follow-up (2026-12-03): "We can use the SHA256 of the compiler and have that hash embedded as a symbol. That can then be used as key material, a seed, when signing an interface. This way the compiler binary itself is the attesting tool, and tamper-proof mechanisms should be employed if we can for this purpose." Section 2 keeps that intent and says why the seed itself has to move out of the binary.

**The goal** (Dean, 2026-12-03, open on the mechanism): "we need this to be able to ship trustworthy pre builds of the library, and have future compilers explicitly check whether a modules proof certificate has been tampered with." So the design is judged by two tests:

- **G1. Trustworthy prebuilt libraries.** The Pia project (and anyone else) can ship prebuilt `lib/Pia` modules, and a user can tell they were built from the published source by a genuine piac release.
- **G2. Tamper checks in every future compiler.** A piac importing a prebuilt module refuses it, before parsing it, if its certificate, interfaces, Pia IR or object differ from what was signed, and says which.

The full design, with the statement formats, key custody, the policy file and prior art, is in [docs/provenance.md](../provenance.md).

## Decision

### 1. Signatures, not HMACs, for anything checked by someone else

Post-quantum signatures over Pia-owned canonical statements: ML-DSA (FIPS 204) for working keys, paired with Ed25519, every part required to verify (section 10). The root stays Ed25519 on two hardware tokens until post-quantum tokens ship, and then rotates to SLH-DSA (FIPS 205) with ML-DSA-87 (section 10.5). The 2026-12-03 text said Ed25519 (RFC 8032); Dean replaced it on 2026-12-05. HMAC-SHA-256 is kept for the one place where maker and checker are the same party: an organisation's shared proof cache and build cache, so piac refuses cache entries written without that organisation's key. That is a later step and does not answer the provenance question.

### 2. Compilers are measured and their releases are signed

A measurement is the SHA-256 of a released file as shipped. Each piac release has a **release statement**: version, commit, source and lockfile hashes, host toolchain, target, the measurement of each shipped binary, Z3, ABI and IR versions, and how many independent builders reproduced the binaries. It is signed by the release key for that minor series, and checked into `security/releases/` so the repository history is a public log of every release the project signed.

**The compiler's hash is an identity claim, not key material.** Deriving the signing key from the compiler's SHA-256, as proposed, would make the key public: the hash of a released binary is what every user computes to check a download, so anyone could derive the key and sign without running piac, and a tampered piac could carry the genuine hash as a constant. Obfuscation cannot protect a value that is public to begin with. So the design keeps each part of the idea where it holds (provenance.md, "The compiler as its own attesting tool"):

- The hash goes **inside** every signed statement (`compiler` and `file` lines), where anyone can recompute and compare it.
- **piac self-checks at start**: it measures its own executable, writes that measurement (never a constant), looks it up in the signed release statements, reports a binary that is not a released piac, and refuses to sign for one. This is integrity, not security; the verifier checks the release signature itself.
- Where hardware can make "only this binary can use this key" true, an **attested builder** runs piac in a TEE with remote attestation (Nitro Enclaves, SEV-SNP, TDX): the enclave's key is bound by the CPU's report to the measurement of the code inside. That is the proposal with the seed moved into hardware. It is an optional signer role a policy can require, not the baseline, since laptops and Apple silicon cannot do it.

### 3. Each module build has a signed statement

A **module statement** names the module, the hashes of its certificate, interfaces, Pia IR and object sections, the measurement of the piac that built it and the release statement that names that measurement, its source tree hash, the statements of the modules it imports, and the builder. No timestamps or paths, so a reproducible build gives a byte-equal statement. Signatures are over the statement framed by its kind (DSSE's pre-authentication encoding), held in `__PIA_SIG,__sig` / `.pia_sig` for objects and a detached `.piasig` next to `.piai` and Pia IR files. Several parties (producer, builder, rebuilders) sign the same statement independently.

piac computes statements and never holds a private key. `pia-cert sign` or a Bazel action signs, so signing can happen on a separate machine.

### 4. Keys

An offline **Pia root** key (Ed25519 on two hardware tokens held by Dean, rotating to a post-quantum root when post-quantum tokens ship; section 10.5) certifies one **release key per minor series**, bounded to that series, held by CI in a protected environment that only the tagged release workflow can use. The root's public key is compiled into piac, pia-cert and the runtime. **Producers** and **rebuilders** use their own keys (a key file, PKCS#11 or the macOS keychain). Nothing is fetched over the network.

**Libraries that release on their own.** Dean may later split the libraries into repositories that release independently (2026-12-03). The design does not assume one monorepo release:

- The root also certifies **library keys**: one per library repository, held by that repository's release workflow, each **scoped to a module prefix** (`Pia.Http.*`) and listing which module names it may sign. A key certified for `Pia.Http.*` cannot vouch for `Pia.Mem.*`, and the default policy trusts root-certified library keys within their scope, so users configure nothing per library. Third-party organisations use their own producer keys, trusted by policy.
- **Version skew is expected.** A library's module statement names the piac that built it and carries that piac's release statement and the release key's certificate with it (by hash in the envelope, shipped once per package: section 10.4), so any piac can check it, older or newer, without a shared release. The importer accepts it when the ABI and Pia IR versions match its own (ADR 0073, ADR 0079), the building piac's release is signed and not revoked, and its policy's `[compiler]` rules hold. A mismatched ABI or IR version is refused with the version that built it, so the fix (rebuild with a compatible piac, or upgrade) is named.
- Each library repository keeps its own `security/releases/` log of what it signed; revocations of library keys are signed by the root and published in this repository's `security/revocations/`.

How to split the libraries is not designed here.

### 5. Verification policy: trusted prebuilds are used, untrusted ones are reproved

piac, `pia-cert check`, the link step and (later) the launch check read a **trust policy**, `pia-trust.toml`: which signers may vouch for which module prefixes, whether the compiler must be a released, reproduced piac, and how many rebuilder signatures each module needs. Envelopes and hashes are checked before any covered bytes are parsed.

**Untrusted prebuilds are rebuilt and reproved, not refused** (Dean, 2026-12-03: "because the modules can ship the bytecode too, an untrusted proof or prebuild just means the compiler can rebuild and reprove with a warning"). A module ships its Pia IR and proof obligations ([ADR 0079](0079-pia-module-format.md)), so an importer never has to take a stranger's word for a proof: it can redo it.

- **Trusted** (built in the same build; shipped with piac and covered by its release statement; signed by a root-certified library key within its prefix; or signed by a policy signer, built by a trusted piac release and not revoked): used as shipped, with no reproof.
- **Untrusted** (unsigned, an unknown key, a piac no trusted release names, a revoked key or compiler, or hashes that do not match the signature): piac discards the shipped proof table and object, **reproves every goal from the shipped Pia IR with its own verifier, and generates code from that IR itself**, then warns: `warning: Acme.Codec is not signed by a trusted key; reproved 412 goals from its Pia IR and rebuilt it (3.1 s) [reproved_prebuild]`. The result is exactly as sound as a module built from source by the importing piac. The reproved module is cached under its module hash, so the cost is paid once.
- **Soundness never rests on a signature.** A signature saves the reproof and rebuild time and records provenance, and it is the only check available for code the importer does not rebuild (below). It never makes an unproved goal count as proved.
- **Trusted items are not reproved**, because they are not proofs: a module's `extern` contracts, `@assume`s, lowerings and `--allow-unproved` goals stay trusted items in `--trust-report`, signed or not.
- `[reprove] mode` in the policy is `untrusted` (the default), `always` (reprove even signed modules, for audits and CI), or `never` (refuse what is untrusted instead of reproving it, for deployments that must not spend proof time at build).

**When reproving is not possible**, the strongest default is to refuse, naming the module and the reason, and `--trust-unsigned=<Module>` is the explicit, narrow way past it. It accepts that module's shipped certificate and object as they are, and makes the module a trusted item in `--trust-report` (as `--accept-advisory` does). It is needed only when:

- **No Pia IR was shipped**: only an object and a `.piai`. There is nothing to reprove from.
- **A goal fails or runs out of rlimit** under the importer's piac (a different piac, Z3 or rlimit can disagree with the producer's). The error lists the goals; raising `--rlimit` and trying again is the first remedy.
- **A Lean-proved item** needs the Lean toolchain and Mathlib its receipt names, and the importer does not have them.
- **The machine code is loaded, not rebuilt**: a shared library that the program loads at run time is the producer's code, whatever the importer reproved. The importer can link its own rebuild instead; if it loads the shipped library, only a signature or `--trust-unsigned` vouches for it.

**Prebuilds ship their Pia IR** (Dean, 2026-12-03: the fallback "only works if we have the bytecode too"). So:

- Every module the Pia project signs (piac's release and every root-certified library key) **must** ship its Pia IR and proof obligations. The release workflow refuses to sign a module statement without an `ir` line, so anyone can audit a signed release with `[reprove] mode = "always"`, and a revoked key or compiler never strands a library.
- `pia_library` and `piac --emit=ir` write the IR by default for anything published; third parties are encouraged but not required to ship it.
- An **untrusted module with no IR is refused**, naming the module and that it shipped no IR. The only way past is `--trust-unsigned=<Module>`, which shows in `--trust-report`.

### 6. Revocation

- Compilers: ADR 0073 advisories, extended with `measurement = [...]` to revoke a specific binary.
- Keys: `pia-revoke` statements in `security/revocations/`, signed by the certifying key (the root, for release keys) or the key itself, compiled into the tools and extendable with `--advisories=<dir>`. A revoked key's signatures all stop counting, since without a trusted timestamp a backdated signature cannot be told apart. A module or release that another key also signed still passes on that signature.
- Release keys are bounded to their series: a 0.2 key's signature on a 0.3 release statement is refused. Library keys are bounded to their module prefix.

### 7. Reproducible builds, and diverse builds of piac

- CI builds every `tests/verify` module twice in different directories and compares objects, certificates and Pia IR byte for byte.
- A release is signed only after two builders on different infrastructure (GitHub runners and BuildBuddy executors) produce the same piac measurements.
- A **diverse output check** builds piac with two unrelated host clangs and requires bit-identical outputs on the `tests/verify` corpus. No GCC, since nothing may depend on GPL software.

### 8. Stated limits

The signatures say which compiler built a module and who vouches for it. They do not defeat Thompson's trusting-trust attack when every builder uses the same subverted host compiler; the diverse output check narrows that, and true diverse double-compiling becomes possible with the self-hosted front end (1.0). Codegen stays trusted: nothing checks that machine code implements the verified IR. The trust report says both. Against a quantum adversary the signatures are post-quantum (section 10), and the hashes they cover are SHA-256, whose collision resistance is NIST's category 2: the weaker of the two bounds the whole scheme.

### 9. Cryptography is proved code

HACL\* (`hacl-packages`, Apache 2.0 or MIT; generated from F\* proofs of correctness, memory safety and constant time) for Ed25519, SHA-2 and HMAC. HACL\* has no post-quantum signatures, so ML-DSA comes from mldsa-native and SLH-DSA from slhdsa-c (section 10). Later, `Pia.Crypto`, proved in Pia and tested against HACL\* and the RFC vectors, replaces it in the runtime check.

Decided (Dean, 2026-12-03): HACL\* goes in the compiler and its tools (piac, pia-cert, the runtime check). It is not BoringSSL, which stays a library dependency only where it is needed (networking and TLS) and only on platforms that support it.

### 10. Post-quantum signatures (amendment, 2026-12-05)

Dean (2026-12-05): "Use post-quantum cryptography for the signing keys." Ed25519 falls to Shor's algorithm on a large enough quantum computer, and these keys sign things meant to be checked for years: the root's certificates live as long as the root, and a release statement is checked by every future piac that imports a module built by that release. A forger with a quantum computer could sign a release statement for a tampered piac, or certify a release key of their own, and every check in this ADR would pass it. Since the 0.2.0 keys do not exist yet, the cheapest moment to switch is before the first one is made. Every key below the root is post-quantum from the start; the root waits for hardware that can hold a post-quantum key (Dean, 2026-12-05; 10.5).

#### 10.1 Schemes

| Key | Scheme | Why |
| --- | --- | --- |
| **Pia root, until post-quantum tokens ship** | Ed25519 on two hardware tokens, as before | Dean chose to keep the root on hardware tokens rather than move it to an air-gapped machine or an HSM (2026-12-05). It is the one key a quantum adversary could break; 10.5 bounds what that buys them and how the rotation ends it |
| **Pia root, after rotation** | SLH-DSA-SHA2-256s (FIPS 205) **and** ML-DSA-87 (FIPS 204), on two post-quantum tokens | Signs a handful of certificates a year and must outlive every series it certifies. SLH-DSA rests only on the hash function, the most conservative assumption on offer; ML-DSA-87 guards against a flaw in the young SLH-DSA implementations (10.3). Size does not matter at this rate. If the tokens offer only ML-DSA, the root is ML-DSA-87 with Ed25519, and the rotation ceremony records why |
| **Release, library, producer, rebuilder keys** | ML-DSA-65 **and** Ed25519 | ML-DSA-65 is NIST's category 3 and the common default; it verifies in about 0.1 ms. Ed25519 keeps today's classical strength as a floor if ML-DSA or its implementation breaks |
| **Builder keys** ([ADR 0115](0115-proofs-keyed-by-their-queries.md)) | ML-DSA-65 **and** Ed25519, as above | Same reasoning; verdicts are checked on every build |
| **Cache MACs** | HMAC-SHA-256, unchanged | Symmetric. Grover's algorithm only halves a 256-bit key's strength, which leaves 128 bits |

SHA-256 stays the hash for measurements, interface hashes and ADR 0079's chain. Its collision resistance is NIST's category 2 benchmark, and quantum collision search gives no practical speed-up over classical search, so it is not the weak link; moving every hash to SHA-384 would change every witness symbol for no gain we can show. The stated limits (section 8) say so: the system's strength is the weaker of category 2 (SHA-256 collisions) and the signature schemes'.

#### 10.2 Composite signatures: every part must verify

A composite signature is a list of component signatures over the same signed bytes, and it verifies only if **every** component verifies. A forger then has to break both schemes, or both implementations. This is the strongest default (ADR 0004); the cost is 64 bytes per working signature and 4.6 KB per root signature. Decided (Dean, 2026-12-05): pair, with every part required to verify.

To stop an attacker stripping one component and passing the rest off as a weaker signature, the algorithm id is inside the signed bytes, and a public key names its algorithm, so a key can verify only signatures of its own composite:

```text
signed bytes = "PIASIG2" || len(alg) || alg || len(kind) || kind || len(statement) || statement
alg          = "mldsa65+ed25519" | "ed25519" (the root until rotation) | "slhdsa-sha2-256s+mldsa87" (the root after)
signature    = ML-DSA-65.Sign(sk1, signed bytes, ctx = "pia") || Ed25519.Sign(sk2, signed bytes)
```

ML-DSA and SLH-DSA sign in their pure mode with the context string `pia`, not pre-hashed: statements are a few hundred bytes. ML-DSA signs hedged (the FIPS 204 default), so signatures are not byte-reproducible; that is fine, because the statement is what must be reproducible, and the signature is never inside it (section 3). A key id is the SHA-256 of the algorithm id and the composite public key.

#### 10.3 Implementations: proved where a proof exists, never GPL

| Scheme | Implementation | Licence | What is proved |
| --- | --- | --- | --- |
| ML-DSA-65, ML-DSA-87 | [mldsa-native](https://github.com/pq-code-package/mldsa-native) (Post-Quantum Cryptography Alliance; used by AWS-LC, liboqs, Mbed TLS) | Apache 2.0, ISC or MIT | CBMC proves the C free of undefined behaviour (bounds, overflow); HOL Light proves the AArch64 and x86-64 assembly functionally correct, memory safe and free of secret-dependent timing |
| SLH-DSA-SHA2-256s | [slhdsa-c](https://github.com/pq-code-package/slhdsa-c) (same alliance) | Apache 2.0, ISC or MIT | Nothing yet. Passes all 1,248 NIST ACVP vectors; its README still calls it work in progress |
| Ed25519, SHA-2, HMAC | HACL\* (`hacl-packages`), unchanged | Apache 2.0 or MIT | F\* proofs of memory safety, functional correctness and constant time |

HACL\* has no post-quantum signature. Cryspen's libcrux has a verified ML-DSA, but in Rust (hax and F\*), which would bring a Rust toolchain into the compiler build, and a February 2026 review reported a dead norm check and an unsound multiplication spec in it; mldsa-native is C, proved with tools whose assumptions it documents, and already in AWS-LC. Nothing on the list is GPL.

slhdsa-c is the one unproved piece, and it is needed only from the root rotation on (10.5), not in 0.2.0. It is used only to **verify** the root's signatures in piac, pia-cert and the runtime (signing happens on the root's tokens), and under 10.2 a verification bug in it alone cannot admit a forged root signature, because ML-DSA-87 must verify too. It is pinned to a reviewed commit, run against the ACVP vectors in CI, and listed by `--trust-report` as a trusted dependency. **`Pia.Crypto.SlhDsa`** replaces it: SLH-DSA verification is only SHA-2 calls and index arithmetic, which makes it the first `Pia.Crypto` module to write and prove in Pia (step 8), with slhdsa-c and the ACVP vectors as its test oracle.

#### 10.4 Sizes, and where they go

| | Public key | Signature |
| --- | --- | --- |
| Ed25519 (before) | 32 B | 64 B |
| ML-DSA-65 + Ed25519 (working keys) | 1,984 B | 3,373 B |
| Ed25519 (root, until rotation) | 32 B | 64 B |
| SLH-DSA-SHA2-256s + ML-DSA-87 (root, after rotation) | 2,656 B | 34,419 B |

- **Module statements** are unchanged: they hold hashes, not keys or signatures. Certificate format 5's `statement` line is unchanged.
- **ADR 0079's Pia IR frames** are unchanged: signatures never sit in the IR; they are in the detached `.piasig` and in the object's signature section, which the hashed sections exclude. The chain digest stays SHA-256.
- **A module's envelope** holds about 3.4 KB per signer (producer, builder, each rebuilder) instead of 64 B.
- **The chain** (a release statement, its release signature, and the root's certificate of the release key: about 5.5 KB with the Ed25519 root, about 40 KB after rotation) is the same for every module one piac release built. It is not copied into each envelope, as section 4 had it. An envelope names it by hash, and it ships **once**: in `piac.release`, once per library package as `<package>.piachain`, and once per linked image in the signature section, deduplicated by hash. A library of 30 modules therefore carries about 100 KB of signatures for one signer, not 1.2 MB.
- **The root's public key** compiled into piac, pia-cert and the runtime stays 32 B until rotation, then grows to 2.6 KB.
- **Checking** costs about 0.1 ms per ML-DSA-65 signature, and a few milliseconds per root signature; piac checks each chain once per run and caches the result by its hash.
- **Policy files** cannot inline a 2 KB key, so `[[signer]]` names a key file and pins its key id (`key_file`, `key_id`); docs/provenance.md shows the form.

#### 10.5 Key custody

No hardware token on sale today holds an ML-DSA or SLH-DSA key (Yubico's post-quantum PIV is a beta on new hardware). Decided (Dean, 2026-12-05), over an air-gapped machine with a split seed or a post-quantum HSM: **the root stays Ed25519 on two hardware tokens until post-quantum tokens ship, then rotates.** This is an explicit relaxation (ADR 0004), and the trust report and docs/provenance.md say so.

**What the interim costs.** Every signature on a module, release statement or verdict is post-quantum, so a quantum adversary cannot forge one directly. What they could do, while the Ed25519 root is trusted, is forge the root's signature on a certificate for a release or library key of their own, and sign with that. Two things bound it:

- Every certificate the root signs is checked into `security/roots/`, so the repository history is a public log of them, and a certificate that is not in the log is evidence of a forgery.
- The rotation closes the list. After it, piac trusts the Ed25519 root only for the certificates it signed before the rotation, named by hash in the compiled-in list, so a forged certificate made later is refused by every piac from that release on. Older piacs cannot be fixed this way; an advisory (ADR 0073) tells their users to upgrade.

**The rotation**, when post-quantum tokens ship (step 10):

1. Generate the post-quantum root on two new tokens, in a ceremony scripted and recorded in `security/ceremonies/`.
2. The Ed25519 root signs a `root-rotate` statement naming the new root's key id; the new root counter-signs it. Both go in `security/roots/`.
3. The next minor release compiles in the new root and the closed list of the Ed25519 root's certificates, and the new root re-certifies the current release and library keys.
4. The Ed25519 root's tokens are retired; it signs nothing more except, if needed, its own revocation.

 Release, library and builder keys stay in CI's protected environments; producers and rebuilders use a key file, or a PKCS#11 URI where their token's PKCS#11 3.2 module offers ML-DSA.

#### 10.6 Release

Nothing in this ADR is built yet, so the switch breaks nothing and needs no migration. Steps 2 and 3 ship it in **0.2.0** as planned; no key below the root is ever Ed25519-only. The root rotation (step 10) goes in the first minor release after post-quantum tokens ship, since it changes the root compiled into piac.

## Options considered

| | Signed statements with measured compilers (chosen) | Key seeded from piac's hash, or an HMAC key in piac | Platform code signing only | Sigstore keyless signing |
| --- | --- | --- | --- | --- |
| **G1**: trustworthy prebuilt libraries | Yes: release-signed, reproduced, rebuildable | No: anyone can produce a "trusted" prebuild | Partly: says who shipped it, not from what source or compiler | Yes, for whoever ran the workflow |
| **G2**: a future piac detects a tampered certificate | Yes, before parsing, naming the part that changed | No: a tamperer re-signs with the public seed | Only for Mach-O images, not `.piai` or Pia IR, and piac does not check it | Yes, with a network or a bundled trust root |
| Checkable by a third party | Yes | No: the seed is public, so anyone can forge | Yes | Yes |
| Says which compiler built the module | Yes, by measurement and a signed release | Claims to, but forgeable | No | Only as an unchecked claim in the attestation |
| Covers `.piai` and Pia IR files | Yes, detached `.piasig` | Yes | No | Yes |
| Offline, reproducible checks | Yes | Yes | Yes | Needs a TUF trust root and log inclusion proofs |
| New dependencies | HACL\* | None | None | JSON, X.509, the Sigstore trust root |

Attested builders (section 2) are not an alternative to the chosen design but a stronger signer within it.

Sigstore is a sound choice for the project's own release artifacts and can be added beside the release statement (GitHub artifact attestations), but piac's checks should not depend on it.

## Consequences

- An importer never relies on a stranger's proof: an untrusted prebuilt module is reproved and rebuilt from its Pia IR, with a warning naming why it was untrusted.
- Signing is an optimisation and a provenance record for whole-IR modules, and a requirement only for shipped machine code the importer loads without rebuilding. Producers who ship Pia IR need not sign for their users to be safe.
- Reproving depends on ADR 0079: Pia IR, its proof obligations and reading them back (its steps 1, 3 and 6). Until those land, an untrusted prebuild can only be refused or admitted with `--trust-unsigned`.
- Reproducibility becomes a tested property of piac and of every module, not a hope. Changes that add a path or a timestamp to output fail CI.
- The project takes on key custody: an offline root, a release key per series, and the release workflow's protected environment.
- ~~Certificate format 5 adds a `statement` line (the hash the signatures cover).~~ Dropped when step 2 was built (2026-12-18): the statement names the certificate's hash, so the certificate cannot name the statement's; the envelope in the object's signature section ties the two (docs/provenance.md, "Statements and envelopes, as built"). The interface hash does not change, so signing never changes a witness symbol.
- New trusted dependencies, HACL\* and mldsa-native (both proved), and from the root rotation slhdsa-c (tested, not yet proved), until `Pia.Crypto` replaces them.
- Until post-quantum tokens ship, the root is Ed25519, the one key a quantum adversary could break (section 10.5, Dean's choice).
- Signatures are post-quantum from the first key made (section 10): envelopes grow from 64 B to about 3.4 KB per signer, and each release's chain (about 40 KB) ships once per package.

## Release

This changes what piac and pia-cert accept, so it goes to a minor release, never a patch. Decided (Dean, 2026-12-03): steps 1 to 4 in **0.2.0**, steps 5 to 9 in **0.3.0**. Revised (Dean, 2026-12-18): steps 1 and 2 in 0.2.0; signed releases (step 3, #1551) and the trust policy (step 4, #1552) in the next minor release, since signing is opt-in and reproving untrusted prebuilds waits on ADR 0079's Pia IR reader.

## Steps

1. **Reproducible modules.** Objects without paths or timestamps; the twice-built comparison over `tests/verify` in CI.
2. **Statements and envelopes.** HACL\* and mldsa-native as Bazel modules, with the ACVP vectors in CI; composite signatures (section 10.2); the module statement, the envelope, `__PIA_SIG,__sig` / `.pia_sig` / `.piasig`; `pia-cert sign`, `pia-cert verify`, `pia-cert dump` showing signatures; certificate format 5's `statement` line. Skills: `piac-build`. Docs: this page and abi.md's trust model.
3. **Releases.** The Pia root (Ed25519 on two tokens until step 10), `security/roots/` and the 0.2 release key; the shared chain file; the release statement; `security/releases/`; two-builder reproduction in the release workflow, which refuses to sign otherwise.
4. **Policy.** `pia-trust.toml`, `--trust-policy`, `--trust-unsigned`, reproving untrusted prebuilds from Pia IR with the `reproved_prebuild` warning and `[reprove] mode` (needs ADR 0079's reader), checks in piac's import path, `pia-cert check` and the Bazel rules; signers and compilers in `--trust-report`.
5. **Revocation.** `pia-revoke`, `security/revocations/`, advisories by measurement.
6. **Rebuilders.** Rebuilder signatures and the quorum; a `pia-cert rebuild` that rebuilds a module from its statement and signs if the bytes match.
7. **Diverse output check** for piac in a nightly job.
8. **Launch check** in the runtime, when abi.md's Layer 2 lands; **cache MACs**; then `Pia.Crypto`, starting with `Pia.Crypto.SlhDsa` verification to replace slhdsa-c.
9. **Attested builders**: a CI builder in a Nitro Enclave or SEV-SNP guest, its attestation report beside its signature, and `builder attested` in the policy.
10. **Post-quantum root rotation** (section 10.5), when post-quantum hardware tokens ship: slhdsa-c (or `Pia.Crypto.SlhDsa`) as a Bazel module, the ceremony, `root-rotate`, the closed list, re-certified keys, in the next minor release.

The self-check of section 2 is part of step 3.

## Questions for Dean

1. **The compiler as attesting tool.** Decided (Dean, 2026-12-03): the compiler's hash is a signed identity claim, keys stay outside the binary, piac self-checks at start, and attested builders come later (step 9).
2. **Release key custody.** Decided (Dean, 2026-12-03): our own offline Ed25519 root on two hardware tokens, certifying a release key per minor series. Amended (Dean, 2026-12-05): unchanged until post-quantum tokens ship, then rotated to a post-quantum root on new tokens (question 5). Sigstore may be added for the release tarballs, but piac's checks do not depend on it.
3. **Default for unsigned prebuilt modules.** Decided (Dean, 2026-12-03), first as "refuse unless named with `--trust-unsigned`", then revised the same day: since modules ship their Pia IR, an untrusted prebuild is rebuilt and reproved from it with a warning. Refusal, and `--trust-unsigned`, remain only for modules that cannot be reproved (section 5).
4. **Release split.** Decided (Dean, 2026-12-03): steps 1 to 4 in 0.2.0, steps 5 to 9 in 0.3.0. Revised (Dean, 2026-12-18): steps 3 and 4 move to the next minor release.
5. **Post-quantum signatures.** Decided (Dean, 2026-12-05): "Use post-quantum cryptography for the signing keys." Decided (Dean, 2026-12-05): each post-quantum signature is paired with a second scheme and every part must verify (section 10.2). Decided (Dean, 2026-12-05): the root stays Ed25519 on two hardware tokens until post-quantum tokens ship, then rotates (section 10.5), rather than moving to an air-gapped machine or an HSM now.

## Amendment: step 3 as built (2027-01-02)

Built before the hardware tokens arrived, with throwaway keys, so that only making the real ones is left ([release-signing.md](../release-signing.md)). Four points settle or change what sections 2 and 4 say:

1. **Two roots, one per token.** Section 4 has one root key on two tokens. A key made inside a YubiKey cannot be copied to another, so one key on both would have to be made on a computer first and could leak from there. Each token makes its own instead, both are compiled in, and either certifies alone. Losing one token leaves the other, as the copy was meant to.
2. **A root signs a key's id.** The certificate's statement names the release key by its SHA-256. A YubiKey signs an Ed25519 message whole, in less than 3 KB, and the composite key does not fit.
3. **The self-check runs when its answer is used**, not at every start: for `piac --version`, for `--require-released` with any command, and when `pia-cert statement --release` names a module's compiler. Hashing piac takes about a second, and proving a small file takes 50 ms. Section 2 already says the check is integrity and not security, since a tampered piac skips it, and the verifier never relies on it.
4. **A release's statement leaves out the proved library** in `lib/pia`. Its list is sealed by a builder key for the SHA-256 of the piac beside it (ADR 0138), which the statement does name.
