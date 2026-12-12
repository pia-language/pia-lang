#ifndef PIA_IRGEN_TARGET_H
#define PIA_IRGEN_TARGET_H

#include <map>
#include <optional>
#include <string>
#include <string_view>

#include "syntax/Diagnostics.h"
#include "syntax/Syntax.h"

namespace pia::irgen {

// The source of the built-in theory `Target` and its models, one per
// target (ADR 0049, section 3), as written in src/irgen/Target.pia.
std::string_view targetTheorySource();

// The model of `Target` for `triple`, such as "x86_64_linux" for
// x86_64-unknown-linux-gnu, or "" if Pia has no model for it. An empty
// triple means the host's.
std::string targetModelFor(std::string_view triple);

// The integer the model of `Target` for `triple` gives the spec `name`,
// as 128 for `vector_bits` on arm64-apple-macosx, or nothing when Pia has
// no model for `triple` or the model gives `name` no integer literal. This
// is what the metaprogram builtin `target_value` reads (ADR 0087). A
// value in `set` stands in for the model's own, as `piac --heap-bytes`
// sets `heap_bytes`.
std::optional<int64_t>
targetModelValue(std::string_view triple, const std::string &name,
                 const std::map<std::string, int64_t> &set = {});

// Whether `program` names `Target`, as `Target.x` or a type `Target.t`, or
// marks an item `@target(m)`, and does not define an item `Target` itself.
bool usesTargetTheory(const syntax::Node &program);

// Puts the theory `Target` and the model for `triple` in front of
// `program`'s items, both marked "builtin": flattenTheories neither checks
// their names against the program's nor proves the model again, since
// tests/verify/target_theory.pia proves every model once, when the
// compiler is tested.
//
// It also handles `@target(m)` on a function (ADR 0049): the function is
// compiled only for the target whose model is `m`, and is removed from the
// program for any other. Only a function that is `@target(m)` itself may
// use it, on every target, so code that compiles for one target does not
// fail to compile for another. Each kept `@target(m)` function goes in
// `targetOf`, function -> m, so that its proofs see m's values.
//
// Each entry of `values` replaces the model's literal for that spec, as
// `piac --heap-bytes` sets `heap_bytes` (#1375). A model so changed is no
// longer the one tests/verify/target_theory.pia proved, so it is not
// marked built-in, and this program proves that it meets the axioms.
//
// Returns false, with an error, if Pia has no model for `triple`, an
// `@target` is wrong, or `values` names a spec the model does not give a
// number.
bool addTargetTheory(syntax::Node &program, std::string_view triple,
                     syntax::Diagnostics &diags,
                     std::map<std::string, std::string> *targetOf = nullptr,
                     const std::map<std::string, int64_t> &values = {});

} // namespace pia::irgen

#endif // PIA_IRGEN_TARGET_H
