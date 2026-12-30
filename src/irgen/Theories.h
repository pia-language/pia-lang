#ifndef PIA_IRGEN_THEORIES_H
#define PIA_IRGEN_THEORIES_H

#include <map>
#include <set>
#include <string>
#include <utility>
#include <vector>

#include "syntax/Diagnostics.h"
#include "syntax/Syntax.h"

namespace pia::irgen {

// Whether `program` declares a theory or marks the file (ADR 0036), so
// that flattenTheories has something to do.
bool hasTheories(const syntax::Node &program);

// Whether a theory of `program` has a model marked `@reference`.
bool hasReferenceModel(const syntax::Node &program);

// Whether the file is marked `@trusted`, on a line of its own or in its
// module header, `module M @trusted : I` (ADR 0023, ADR 0039). Only such a
// file may declare a theory without a model or use `assume`.
bool isTrustedFile(const syntax::Node &program);

// Replaces each `let theory T = sig ... end` with its items, named `T.x`:
// a sort becomes a type item, an abstract spec function a bodyless spec
// item ("spec abstract"), and axioms, spec functions and lemmas keep their
// flags. Inside the theory, members are used unqualified; everywhere,
// `T.x` names them. Also checks the theory rules of step 2: no shadowing
// (ADR 0022), axioms only in a file marked `@trusted`, and `import T` of a
// theory in the same program, which is a no-op.
//
// A model `let model m : T = struct ... end` (step 3) becomes items named
// `m.x`, and each axiom of T a lemma `m.a`, the axiom with the model's
// sorts and functions in place of T's: the model check. A theory with a
// model needs no @trusted. Clients still see only T's abstract functions
// and axioms, so the model is sealed.
// The lemma that makes the axioms of a theory over types for the search for
// a one-point model, `T.one_point'`: no program can name it, and it is no
// goal.
inline constexpr std::string_view kSearched = "one_point'";

struct TheoryInfo {
  // `m.a` -> {model m, axiom T.a}: the lemmas of the model check.
  std::map<std::string, std::pair<std::string, std::string>> obligations;
  // `m.carrier.s` -> {model m, sort T.s}: the model check's proof that the
  // sort's type has a value (ADR 0102, section 1). With `@witness(e)` it is
  // the spec function `e` with the type as its result, whose invariant is
  // its postcondition (`named` holds it); without, a lemma over a value of
  // the type, whose hypotheses the verifier shows satisfiable.
  std::map<std::string, std::pair<std::string, std::string>> carriers;
  std::set<std::string> named;
  // `m.applies.a` -> the model check's proof that the axiom T.a can apply
  // in m: a lemma over its parameters and `requires`, whose hypotheses the
  // verifier shows satisfiable (ADR 0102, section 2). `T.applies.a`, with
  // no model, asks the same of a theory with no model in Pia, over its
  // other axioms.
  struct Applies {
    std::string model, axiom, requirement;
  };
  std::map<std::string, Applies> applies;
  // `T.guards.a` -> the check that the axiom T.a applies each guarded step
  // only where its guard holds (ADR 0144, section 1): a lemma with T.a's
  // contract, of which only the preconditions are goals, proved without
  // `later`, T.a and the axioms after it.
  struct Guards {
    std::string axiom;
    std::vector<std::string> later;
  };
  std::map<std::string, Guards> guards;
  // The theories this program declares, which the verifier searches for a
  // one-point model (ADR 0102, section 3) -> where, and whether
  // `@allow(trivial_model)` accepts one.
  struct Declared {
    syntax::SourceLoc loc;
    bool oneValue = false;
  };
  std::map<std::string, Declared> declared;
  std::map<std::string, std::string> modelOf;   // a model's item -> model
  std::map<std::string, std::string> modelled;  // theory -> its model
  // A theory whose model is foreign (its spec functions are `extern`) ->
  // that model. Its axioms stay trusted, and its laws are run rather than
  // proved (ADR 0093, section 2; ADR 0102, section 6).
  std::map<std::string, std::string> foreignModelled;
  // A theory modelled in Lean (ADR 0061, section 2) -> its model, whose
  // proof is the Lean lemma of that name: there is nothing of it in Pia.
  std::map<std::string, std::string> leanModelled;
  // The models marked `@reference` (ADR 0102, section 4): theory, model and
  // where, in the program's order.
  struct Reference {
    std::string theory, model;
    syntax::SourceLoc loc;
  };
  std::vector<Reference> references;
  // Set by the caller for a module that is run and never proved: every item
  // outside a theory with a `@reference` model uses the model's sorts and
  // functions in place of the theory's.
  bool runsModels = false;
  // Whether clients get those copies; a `@refutable` lemma always does.
  bool copies = true;
  // `m.witness.f` -> `f`: a client with the model's definitions in place
  // of the theory's, where a failed goal looks for a counterexample.
  std::map<std::string, std::string> witnesses;
  // The functions that implement a theory's (ADR 0102, section 5) -> the
  // theory: code that gets such a copy too.
  std::map<std::string, std::string> implementing;
  // `import T trusting`: each theory a module trusts, and where.
  std::vector<std::pair<std::string, syntax::SourceLoc>> trusting;
  // `@target(m)` functions -> m (ADR 0049): their proofs see the model's
  // values of `Target`'s functions, not only its axioms.
  std::map<std::string, std::string> targetOf;
  // A box's theory over the box itself (ADR 0046), whose consistency
  // follows from its one-byte shape's: its axioms speak of one box at a
  // time and never of its words. The shape's is checked instead, since the
  // check grows with every word of the box (#563).
  std::set<std::string> boxModelled;
  // Imported theories whose exporter proved a model (ADR 0088): their
  // axioms are not trusted here either.
  std::set<std::string> importModelled;
  // A theory over types (#1404), `let theory T = let (k : type) => sig ...
  // end`: each of its spec functions, axioms and lemmas -> T, and T -> its
  // axioms. Every member is generic in T's parameters, so an instance of
  // one, `T.f<u32>`, brings T's axioms at the same arguments with it.
  std::map<std::string, std::string> genericMemberOf;
  std::map<std::string, std::vector<std::string>> genericAxioms;
};
void flattenTheories(syntax::Node &program, syntax::Diagnostics &diags,
                     TheoryInfo *info = nullptr);

}  // namespace pia::irgen

#endif  // PIA_IRGEN_THEORIES_H
