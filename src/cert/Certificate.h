// Proof certificates in Pia objects (docs/abi.md, ADR 0024 and ADR 0039
// step 6).
//
// Every object piac writes carries one certificate, in the section
// `__TEXT,__pia_cert` on Mach-O and `.pia_cert` on ELF. It says which
// module the object holds, the hash of each interface the module provides,
// and the hash of each interface it imports, as proved against. piac writes
// an object only when every goal is proved, so a certificate stands for
// those proofs. `pia-cert check` reads the certificates of the objects of a
// program and refuses one that was proved against an interface no object
// provides, or provides differently.
//
// Format 1 is a header, the four bytes "PIAC", the format version and the
// body's length as little-endian 32-bit integers, then a body of lines:
//
//   module Image.Pixels
//   provides Image.Pixels.Ops <SHA-256 of the .piai text, hex>
//   requires Image.Pixels.Ops <hash>
//
// A program without a module header writes `module` with no name.
//
// Format 2 adds the module's own trusted items, one line each (ADR 0024,
// ADR 0065). The first kind is a lowering, a function whose
// MLIR form replaced its proved body, with the SHA-256 of that MLIR and the
// ops it uses, or `-` for none:
//
//   trusted lowering matmul <hash> linalg.matmul,memref.expand_shape
//
// Format 3 adds who proved the module and for which ABI (ADR 0073), after
// the `module` line:
//
//   abi 1 arm64-apple-macos
//   prover piac 0.0.0+512.9f3c2e1a7b04
//   solver z3 5.4.1
//   engines intervals,z3
//
// `abi` is the Pia ABI version and the target triple, which the link check
// requires to be the same in every object. `prover` is piac's version, or
// `dev` in a build without stamping. `solver` names each SMT solver that
// may have decided a goal, with its version. `engines` is the set of proof
// engines that discharged at least one goal (piac's `proofEngines`); a
// certificate without the line does not say, so an advisory naming engines
// matches it (ADR 0073). piac writes format 3; formats 1 and 2 are still read,
// as objects with no ABI version, which the link check refuses.
//
// A second kind, `native_decide`, is a lemma whose Lean proof trusts Lean's
// compiler, with its statement hash and the compiler's axioms (ADR 0061):
//
//   trusted native_decide six <hash> six._native.native_decide.ax_1_1
//
// Format 3 also holds the lemmas proved in Lean (ADR 0061, section 4), as
// `proved lean` lines, the spelling ADR 0073 gives them. They are
// not trusted, since Lean's kernel checked them, but a third status: the
// lemma, the SHA-256 of its Lean statement and the definitions it uses, the
// theorem that proves it, the Lean toolchain and the axioms the proof uses,
// or `-` for none:
//
//   proved lean sum_nonneg <hash> Proofs.sum_nonneg <toolchain> propext
//
// Format 4 adds what the optimiser was allowed to believe (ADR 0098,
// section 5), after the other lines: the `--optimise-from` policy, `proved`
// or `trusted`,
//
//   optimise-from trusted
//
// and, with `trusted`, each fact codegen used whose goal rests on a trusted
// item: its kind, the line and column in the module's source it is about,
// the parameter it names or `-`, the function, the ids of the goals it
// rests on (ADR 0079's obligation ids), and the trusted items, each in the
// trust report's words. Goals and items are separated by `; `, or `-` for
// none, since a generic instance's name, and so its goals', has spaces:
//
//   trusted fact nowrap 26:36 - in next by next/0 rests on the contract of
//   the extern 'small'
//
// A binary built with the opt-in says so in its own certificate, so whoever
// links it can see what it trusts beyond its proofs. Formats 1 to 3 do not
// say, and read with no policy.
//
// Format 5 adds the obligations accepted unproved with `--allow-unproved`
// (docs/abi.md, "Trusted items"; #1150), which are trusted items like an
// `assume`. The module is flagged, after the `engines` line, and each
// obligation has a line with its line and column in the module's source,
// its function and its claim, in the goal report's words. The function
// runs up to the first `: `, since a claim may hold one:
//
//   flags allowed_unproved
//   trusted unproved 3:3 in spin: the loop terminates
//
// The flag is there when and only when such a line is, so a reader that
// wants only "does this module have unproved goals" need not read further.
// Formats 1 to 4 have neither: piac then accepted unproved goals without
// recording them, so an older certificate does not say.
//
// Format 8 adds what a theory's Lean model pins (ADR 0102, section 4),
// after its `proved lean` line: the model, a sort or function of the theory
// and the Lean term it is, to the end of the line:
//
//   pinned reals rsin Real.sin
//
// Format 9 adds what implements a theory (ADR 0102, section 5): for each type
// marked `@refines` and each function of the theory over the sort, the type,
// the sort, the theory's function, the function that implements it or `-`,
// and what that rests on. `goal` is a goal of this module, proved unless a
// `trusted unproved` line lists it, `trusted` a foreign function's contract,
// and `spec-only` a function the theory marks as one no code implements:
//
//   refines tally Stack.stack Stack.push put goal
//   refines tally Stack.stack Stack.peak - spec-only
//
// Format 10 says how what is trusted there was tested (ADR 0102, sections 6
// and 8), from the evidence `piac --test --evidence=FILE` wrote: a function
// that walks beside the theory's reference model called, with how many held
// and their seed; an axiom checked at instances over a foreign model; then
// the piac and target that ran them and each C file or object they ran, by
// its SHA-256. A test is never a proof, so the `trusted` lines stand:
//
//   tested walk Stack.push c_push 100 120098574296745962
//   tested law Stack.push_size 12
//   tested by 0.3.0 x86_64-unknown-linux-gnu
//   tested with <hash> stack.c
//
// Format 11 adds the stack each exported function with a `costs stack` bound
// uses in this object (ADR 0119, section 3): the bytes read from the frames
// as laid out for the target on the `abi` line, and the limit it states. One
// whose bound is over its arguments has its own frame's bytes instead, which
// are what the bound's `frame f` stands for:
//
//   stack 96 of 512 in blend
//   stack frame 48 in walk
//
// Format 12 adds the marks that piac worked out (ADR 0141, section 4), which
// are not in an interface's hash: for each argument that a call of an exported
// function may keep in a module state or does not, `kept` or `lent`, its
// position from 0 and its name; and each argument that this module was accepted
// by another function's not keeping, which the link check looks for among the
// `lent` ones of the object that provides the function:
//
//   derived Image.Pool.give 0 page kept
//   derived Image.Pool.clear 0 page lent
//   relies Image.Pool.clear 0 page

#ifndef PIA_CERT_CERTIFICATE_H
#define PIA_CERT_CERTIFICATE_H

#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace pia::cert {

// The newest format this code reads and writes.
inline constexpr unsigned kFormat = 12;

// The Pia ABI version (docs/abi.md, ADR 0073): the calling convention, the
// canonical interface serialisation and what a certificate means. Bump it
// rarely and on purpose: the link check refuses objects built for another.
// 2: slices cross Pia calls as two words, their pointer and length (#1160).
inline constexpr unsigned kAbiVersion = 2;

// The section a certificate is in, for the target `triple`.
std::string sectionFor(std::string_view triple);

struct Interface {
  std::string name; // `Image.Pixels.Ops`
  std::string hash; // SHA-256 of its canonical artifact, lowercase hex
};

// A trusted item of the module (docs/abi.md, "Trusted items").
struct Trusted {
  std::string kind;                // `lowering`, `native_decide`
  std::string name;                // the function
  std::string hash;                // SHA-256 of what is trusted, hex
  std::vector<std::string> detail; // for a lowering, the ops it uses
};

// A solver that may have decided one of the module's goals.
struct Solver {
  std::string name;    // `z3`
  std::string version; // `5.4.1`
};

// A lemma proved in Lean (ADR 0061, section 4).
struct LeanFact {
  std::string name;                // the lemma
  std::string statement;           // SHA-256 of its Lean closure, hex
  std::string theorem;             // the Lean theorem that proves it
  std::string toolchain;           // `leanprover/lean4:v4.36.0`
  std::vector<std::string> axioms; // what `#print axioms` reports
  // For a theory's model, each sort or function it pins and the Lean term.
  std::vector<std::pair<std::string, std::string>> pins;
};

// One function of a theory, for a type that refines a sort of it (ADR 0102,
// section 5).
struct Refines {
  std::string type;      // `tally`
  std::string sort;      // `Stack.stack`
  std::string operation; // `Stack.push`
  std::string function;  // what implements it, or empty
  std::string by;        // `goal`, `trusted` or `spec-only`
};

// What tested the module's foreign code (ADR 0102, section 8), or nothing.
struct Tested {
  struct Walk {
    std::string operation, function; // `Stack.push`, `c_push`
    unsigned long long runs = 0, seed = 0;
  };
  std::vector<Walk> walks;
  std::vector<std::pair<std::string, unsigned long long>> laws;
  std::string prover, target;
  std::vector<Interface> linked; // each file run, by name and hash
};

// A fact the optimiser used that rests on a trusted item (ADR 0098,
// section 5), kept only under `--optimise-from=trusted`.
struct TrustedFact {
  std::string kind;     // `nowrap`, `apart`, `ensures`, ...
  std::string function; // the function it is in or about
  unsigned line = 0, column = 0;
  std::string subject;            // the parameter it names, or empty
  std::vector<std::string> goals; // the goal ids it rests on, `f/0`
  std::vector<std::string> items; // the trusted items its goals used
};

// An obligation accepted unproved by `--allow-unproved` (format 5).
struct Unproved {
  unsigned line = 0, column = 0;
  std::string function; // the function it is in
  std::string claim;    // what was not proved, as the goal report says it
};

// The stack an exported function uses in the object (format 11, ADR 0119).
struct StackUse {
  std::string function;
  uint64_t bytes = 0; // all it needs, or its own frame when `limit` is none
  std::optional<uint64_t> limit; // the bytes its bound states
};

// Whether a call of a function may keep an argument, as piac worked it out
// (format 12, ADR 0141).
struct Derived {
  std::string function;
  unsigned param = 0;
  std::string name;
  bool kept = false;
};

// The module's init (format 6, ADR 0033): the modules whose inits must run
// before it, and the error type its `@init` may fail with, empty for none.
// From these lines alone the program's init order is computed.
struct InitDeps {
  std::vector<std::string> after;
  std::string error;
};

struct Certificate {
  std::string module; // empty for a program without a header
  unsigned abi = 0;   // the Pia ABI version; 0 in formats 1 and 2
  std::string target; // the target triple, with `abi`
  std::string prover; // piac's version, `dev` unstamped; empty before 3
  std::vector<Solver> solvers;
  // The proof engines used, or nothing when the certificate does not say.
  std::optional<std::vector<std::string>> engines;
  std::vector<Interface> provides, requires_;
  std::vector<Trusted> trusted;
  std::vector<LeanFact> lean;
  std::vector<Refines> refines;
  std::optional<Tested> tested;
  // The `--optimise-from` policy, `proved` or `trusted`, or empty when the
  // certificate does not say (formats 1 to 3).
  std::string optimiseFrom;
  std::vector<TrustedFact> trustedFacts;
  std::vector<Unproved> unproved;
  std::vector<StackUse> stacks;
  std::vector<Derived> derived; // of the functions it provides
  std::vector<Derived> relies;  // of others, none of them kept
  std::optional<InitDeps> init; // none when the module has no init
  // Format 7 (ADR 0115, amendment 1): an object compiled before its SMT
  // goals were solved records the SHA-256 of the signed manifest that lists
  // them, `manifest pending <hash>`, the SHA-256 of its text without the seal
  // (a hedged seal differs from run to run, #1525). `piac --check-proofs` finds
  // a signed proof of every goal in it and only then rewrites the line in place
  // as `manifest checked <hash>` (the two words are the same length, so the
  // object keeps its size). The link check refuses a pending object.
  std::string manifest;
  bool manifestChecked = false;
  // Format 8 (ADR 0138, section 5): the id of the key that sealed the
  // manifest, `signer <64 hex digits>`, empty when nothing did. `piac
  // --check-proofs` takes only evidence sealed by this key, so an object
  // whose proofs a machine's own key signed says so for good.
  std::string signer;

  // The `allowed_unproved` flag (docs/abi.md): some obligation of the
  // module was accepted unproved.
  bool allowedUnproved() const { return !unproved.empty(); }
};

// The line that records `manifest` as pending or checked (format 7),
// newline included: what `piac --check-proofs` finds and rewrites.
std::string manifestLine(std::string_view manifest, bool checked);

// The SHA-256 of an interface artifact's text, in lowercase hex.
std::string interfaceHash(std::string_view text);

std::string encode(const Certificate &c);

// The certificate in `bytes`, or nothing, with `error` set, when they are
// not one.
std::optional<Certificate> decode(std::string_view bytes, std::string &error);

// The certificate in the object file at `path`, nothing when it has none,
// or an error.
struct Read {
  std::optional<Certificate> cert;
  std::string error;
};
Read readObject(const std::string &path);

// What is wrong with linking `objects` (path and certificate) together:
// an interface required but not provided, or provided with another hash
// than the one required, or provided twice with different hashes, or an
// object with no ABI version, or objects for different ABI versions or
// targets. Empty when nothing is.
std::vector<std::string>
checkLink(const std::vector<std::pair<std::string, Certificate>> &objects);

} // namespace pia::cert

#endif // PIA_CERT_CERTIFICATE_H
