# Signature checks, proved and as fast as C

[coal](coal.md) links a module only when its proofs carry a good signature, so a mistake in the signature check would let anything through. The check is written in Pia, in [`Pia.Crypto`](../library.md), and proved against the published standards: [RFC 8032](https://www.rfc-editor.org/rfc/rfc8032) for Ed25519 and [FIPS 204](https://doi.org/10.6028/NIST.FIPS.204) for ML-DSA-65, which is meant to hold up against quantum computers. It has no `unsafe` code, no `extern` and no `assume`.

This page shows two mistakes that `piac` finds in code like this, what the proof says, and what the proof costs in speed.

## A check that is easy to leave out

An Ed25519 signature ends in a number, S. The check multiplies a point on a curve by S, and multiples of that point repeat after a certain number of steps, L. So S and S + L give the same point. The RFC asks for S to be below L, and says what happens otherwise ([section 8.4](https://www.rfc-editor.org/rfc/rfc8032#section-8.4)):

> Without this check, one can add a multiple of l into a scalar part and still pass signature verification, resulting in malleable signatures.

Anyone could then turn one good signature into another, without the key. Here it is in small, with 13 for L. `good` is the one number that should be accepted:

<!-- example: accepts.pia -->
<!-- expect: fail -->
```ocaml
let accepts (s : u32) (good : int{0..12}) : bool
  ensures result <==> s = good
= s % 13 = good
```

```console
$ piac --verify accepts.pia
accepts.pia:3:5: proved: the divisor is not zero [intervals]
accepts.pia:2:3: failed: the postcondition holds
  counterexample: s = 1073741824, good = 12
1 proved, 1 failed, 0 skipped
```

1073741824 is 12 more than a multiple of 13, so it passes for 12. With the check, it proves:

<!-- example: accepts_fixed.pia -->
```ocaml
let accepts (s : u32) (good : int{0..12}) : bool
  ensures result <==> s = good
= s < 13 && s % 13 = good
```

For the real check, [a test](https://github.com/pia-language/pia-lang/blob/main/tests/std/crypto_edges.pia) proves the same from the outside: whatever the key and the message are, a signature whose S is L or more is refused.

## A sum that is reduced too late

ML-DSA works with numbers modulo 8380417. Taking a remainder is slow, so fast code adds up several products first and takes one remainder at the end. That is right only while the sum still fits, and with random tests an overflow at the very top of the range may never come up. `piac` looks for exactly that case:

<!-- example: gain.pia -->
<!-- expect: fail -->
```ocaml
let zq = int{0..8380416}

let gain (x : u64) (a : zq) (b : zq) : u64
= let a' : u64 = a in x + a' * b
```

```console
$ piac --verify gain.pia
gain.pia:4:30: proved: '*' does not overflow usize [intervals]
gain.pia:4:25: failed: '+' does not overflow usize
  counterexample: x = 18446726392506519124, a = 6287053, b = 8380324, result = 18446779080047664296
1 proved, 1 failed, 0 skipped
```

The fix is to say how large the sum may be. In ML-DSA-65 a row has five products, so the sum before the last of them is at most four, which is 280925489332224:

<!-- example: gain_fixed.pia -->
```ocaml
let zq = int{0..8380416}

let gain (x : int{0..280925489332224}) (a : zq) (b : zq) : u64
  ensures result <= x + 70231372333056
= let a' : u64 = a in x + a' * b
```

Every caller now has to show that its sum is within the bound. The library's `gain` has the same bounds, and also proves that the sum is right modulo 8380417.

## What is proved

The contract of the Ed25519 check has one `ensures`:

<!-- untested: part of an interface, which the library's own build proves -->
```ocaml
let verify : (t : type where Message.Message t) -> (key : [u8; 32]) -> (spec x : t) -> (p : [u8]) -> (m : [u8]) -> (sign : [u8; 64]) -> bool
  requires Message.split<t> x p m && len p <= 1024 && len m <= 1152921504606845000
  ensures result = verifies<t> (Message.whole key) x (Message.whole sign)
```

`verifies` is the RFC written as a specification: decode both points, check that S is below L, hash, and compare two points. It uses plain integers modulo 2^255 - 19 and doubles and adds one bit at a time, as the RFC's own program does. It is easy to compare with the RFC, and far too slow to run.

The code that runs does something else. It keeps a number in five pieces of 51 bits, and works out two multiples in one pass, with a table. That gives the same answer only because points on the curve can be added in any order, which is a theorem about elliptic curves and not something a solver finds. It is proved in Lean, against Mathlib, together with the fact that 2^255 - 19 is prime. The rest of the proof uses it through a [theory](../theories.md) called `Edwards`.

A proof says that the code matches the specification. That the specification matches the standard is checked with the RFC's own test vectors and NIST's for ML-DSA, and by comparing answers with the C libraries on good signatures and on altered ones.

## Speed

The first proved version was slow, and coal paid for it in every build. [Ed25519 took 5.6 times as long as the C, and ML-DSA-65 more than 8 times](https://github.com/pia-language/pia-lang/issues/1819). Now:

| | Pia | C | Pia against C |
| --- | --- | --- | --- |
| Ed25519 check, 100-byte message | 57.0 µs | 65.6 µs | 0.87x |
| ML-DSA-65 check, 100-byte message | 68.4 µs | 66.4 µs | 1.03x |

The contracts did not change on the way. Each faster version had to prove the same answer as the slow one, so the work was free to try things: a mistake would show up as a failed goal, and not as a signature wrongly accepted.

| Build | Prove, clean | Prove, cached | Front end | Code generation | The C, compiled |
| --- | --- | --- | --- | --- | --- |
| Ed25519, 2,576 goals | 43.3 s | 0.6 s | 0.2 s | 0.4 s | 1.2 s |
| ML-DSA-65, 1,939 goals | 70.5 s | 0.4 s | 0.2 s | 0.8 s | 2.5 s |

The C is HACL\* for Ed25519, itself generated from proved F\* code, and mldsa-native's portable C, without its assembly, for ML-DSA-65. Both are built with clang 18.1.3 `-O3 -march=x86-64-v3`. All of it ran on a cloud machine with 4 x86_64 cores: the checks on one thread, the proofs with 4 jobs, while the machine was also driving another build. Proving times leave out the Lean proof, and none include the link. The numbers and how they were taken are in [PR 2286](https://github.com/pia-language/pia-lang/pull/2286).

## Where the proof stops

- **Only checking is in Pia.** Signing, which needs the secret key, is still done by the C libraries, in `piac` and `pia-cert`.
- **Nothing here hides a secret.** A signature check has none: the key, the message and the signature are all public. So the code takes different times for different inputs, and must not be copied for work on secret data.
- **That signatures cannot be forged** is an assumption of cryptography. What is proved is that the check gives the answer the standard says.
- **The tools underneath**: `piac`, the solver, Lean and LLVM are trusted, as for [any Pia program](../threat-model.md).
