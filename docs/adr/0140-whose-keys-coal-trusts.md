# 140. coal trusts the keys a person put on the package's list, and losing trust costs time, never the build

Date: 2026-12-26

Status: Accepted (Dean, 2026-12-25 and 2026-12-26, on the design doc's three questions). Not built: it is for a later release, tracked by [#1552](https://github.com/pia-language/pia-lang/issues/1552) (the trust policy) and [#1874](https://github.com/pia-language/pia-lang/issues/1874) (the rest). Builds on [ADR 0111](0111-signed-provenance-for-modules.md) (keys, signed statements, `pia-trust.toml`) and [ADR 0138](0138-coal-builds-proved-packages.md) (coal). The design doc with the diagrams is "Whose keys coal trusts".

## Context

coal proves every dependency from source on the machine that builds, apart from the library that comes with the toolchain. That needs no trust in a publisher, and it takes time. A publisher could ship modules already proved and compiled, and then a build has to decide whose word to take.

Dean set the terms (2026-12-25):

- People mint their own keys, and no central authority stands above them. Pia does not mint certificates.
- There is no central package store such as npm, crates.io, PyPI or RubyGems, which concentrates risk with little reward.
- coal has an allowlist of keys, added to over time by checking a fingerprint and an identification on a publicly signed declaration.
- Nobody can attack a build by attacking trust, so trust is a distributed web.

ADR 0111 has the file for such a list, `pia-trust.toml`, and says what a trusted signature is worth. It does not say how a key gets on the list, how people learn that a key was revoked, or how an organisation keeps one list for many packages.

## Decision

1. **Proving from source is the default, and what coal falls back to.** coal takes a publisher's prebuilt modules only when `coal.toml` asks for them, one dependency at a time, and the publisher's key is on the list for those module names. When the key is unknown, revoked, expired or out of reach, coal says so and proves the pinned source instead. A signature only ever saves time.

2. **A publisher signs a declaration.** It is a small TOML file in the publisher's repository, signed by the key it describes:

   ```toml
   [declaration]
   publisher = "Acme Pty Ltd"
   key = "3b6a27bcceb6a42d62a3a8d02a6f0d73653215771de243a63ac048a18b59da29"
   modules = ["Acme.*"]
   repositories = ["https://github.com/acme/codec"]
   domains = ["acme.example"]
   contact = "security@acme.example"
   made = 2026-12-25
   expires = 2028-12-25
   replaces = ""            # an older key, which then signs this too
   ```

   The signature shows that the key's holder wrote it. It does not show that the name in it is true.

3. **A person puts a key on the list.** `coal trust <address>` fetches the declaration, checks its signature, and checks that each repository and domain it names serves the same declaration. It prints what it found, and asks for the start of a fingerprint that the person got some other way. Only then does it add a `[[signer]]` entry to `pia-trust.toml`, for the module names the declaration gives or fewer.
   - The list starts empty. It is a file in the package, so trusting a key is a change that people review.
   - Only the list of the package being built counts. A dependency's own list is never read.
   - CI reads the list and never adds to it.
   - A key that replaces another is offered to the person. It is not added by itself.

4. **A vouch informs, and adds nothing** (Dean, 2026-12-26). Any key can vouch for another, for named modules, in a signed statement that the voucher keeps in its own repository. `coal trust` shows the vouches made by keys already on the list, and the person still decides. Vouches by other keys are not shown, there is no score that everyone shares, and no chain of vouches makes a key trusted.

5. **An organisation's list is a git repository that each package names and pins** (Dean, 2026-12-26). `pia-trust.toml` names the repository, and `coal.lock` records the commit and the SHA-256 of what is there, as for any dependency. A build reads the keys on both lists. The organisation's list can also disallow a key, and that wins over an entry in the package's own list. A change to the organisation's list reaches a package when `coal update` moves the pin, so it is reviewed there too.

6. **`coal update` fetches revocations, and builds stay offline** (Dean, 2026-12-25). A revocation counts when it is signed by the key it revokes, or by a key that the list names for that. Nobody else's has any effect. Taking a key off the list always works, and needs nobody.

7. **Trust runs out by itself** (Dean, 2026-12-25). Two checks at every build need no network, and are on by default:
   - **Expiry.** After its declaration's end date a key counts for nothing, until its publisher signs a new declaration and a person accepts it. The accepted declaration is kept beside the key in the package, so the check has it at hand.
   - **Maximum age.** `pia-trust.toml` says how old the fetched revocations may be, 30 days unless it is changed. A publisher counts as asked only when one of the places its declaration names has answered. A mirror or an index does not count, since either could leave a revocation out.

8. **An index finds packages, and no build needs one.** Anyone can run one that scrapes public repositories. What it lists is signed, or named by its hash, so an index can leave things out and cannot forge them.

## What an attack costs

| Attack | What happens |
| --- | --- |
| Someone takes over a publisher's repository and swaps the key | The new key is not on the list, so nothing it signs is used, and the pinned commit does not move |
| Strangers flood the web with vouches or false revocations | Nothing: none is signed by a key that the list names |
| An index disappears or hides a package | Builds go on |
| A thief revokes the key they stole | The dependency is proved from source until a person accepts a new key |
| Someone blocks or hides a revocation | The key counts until the revocations are too old or the declaration expires |
| A stolen key signs a bad prebuilt module | **It can reach a program that asked for prebuilt modules from that key**, until the key is revoked or off the list |
| The source is gone from every mirror | A machine that does not have it cannot build, so an organisation should mirror what it depends on |

The sixth row is the price of the prebuilt route: the build takes the publisher's word that the goals were proved, and that the machine code came from them. `[reprove] mode = "always"` (ADR 0111) is the audit that takes nobody's word.

## Implementation steps

1. The list and declarations: `pia-trust.toml` in coal, `coal trust`, an organisation's list, revocations, expiry and maximum age. The reader is proved to stay in bounds and to end on any input, as coal's others are, and the decision is proved: a key is accepted only when a list names it for that module and it is not disallowed, revoked, expired or past the maximum age.
2. Prebuilt modules from a publisher, through coal's gate.
3. Vouches.
4. An index.

Settled when each step is designed in detail: where a publisher puts its prebuilt files and how `coal.lock` pins them (step 2), and what an index holds and how someone checks it (step 4).

The fallback is the source that `coal.lock` already pins, so none of this waits for the Pia IR reader ([ADR 0079](0079-pia-module-format.md)) that `piac` needs to prove a module again when it comes without source.

## How this holds against the ADR checklist

- **Strongest guarantee by default.** Everything is proved from source unless the package both lists the key and asks for the prebuilt modules. Both are written in files that people review.
- **Deferred steps.** All of it is for a later release (Dean, 2026-12-25). Until then every dependency is proved from source, which is the stronger form. Between the steps the same holds: a list with no prebuilt modules saves nothing and weakens nothing.
- **No workarounds in public APIs.** `coal.toml` says what to use and `pia-trust.toml` says whom to trust. Neither repeats the other.
- **Like-for-like benchmarks.** A build time with prebuilt modules says so, and is not set beside another tool's build from source.

## Consequences

- Losing trust in a key makes builds slower, and never stops one that has its source.
- The checks of expiry and age read the machine's clock. The same commit can take the prebuilt route today and the source route next year. The goals are proved either way, by the publisher or here, but the program's bytes may differ if the publisher built with another `piac`.
- Someone has to run `coal update` at least every 30 days to keep the prebuilt route.
- ADR 0111's rule that nothing is fetched during a check still holds. `coal trust` and `coal update` fetch, and a person runs them.

## Alternatives

- **A vouch that adds a key by itself.** Less work for a person, but one stolen key could then bring in others.
- **An organisation's list as a file on each machine.** Nobody reviews it, and CI may not have it.
- **Asking for revocations at every build.** A network outage would then change what gets built.
- **Stopping the build on a revoked or unknown key.** Anyone able to cast doubt on a key could then stop its users' builds.
- **Signing with a domain's TLS key.** Those keys live on web servers, and their certificates last [at most 200 days, falling to 47 in 2029](https://www.digicert.com/campaigns/tls-ssl-certificate-validity). A domain is used to serve the declaration instead.
- **PGP as the base.** PyPI [dropped it](https://blog.pypi.org/posts/2023-05-23-removing-pgp/) after finding that only 36% of the keys in use could be meaningfully verified, and keyservers let strangers attach signatures to a key until it was unusable. A publisher may still sign its declaration with PGP as well, for people who check it by hand.
