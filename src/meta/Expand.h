// Metaprogram expansion (milestone M7, ADR 0007 and ADR 0008).
//
// Runs a program's metaprograms to a fixed point: `@derive(...)` on types,
// top-level calls of `let meta` functions, and the operator declarations of
// the prelude and the program, which turn each binary operator into a call
// of a core builtin. Then removes the metaprograms, so Sema sees ordinary
// code. docs/meta.md describes the language and the loop.

#ifndef PIA_META_EXPAND_H
#define PIA_META_EXPAND_H

#include <cstdint>
#include <functional>
#include <optional>
#include <string>
#include <vector>

#include "meta/Interpreter.h"
#include "meta/Stats.h"
#include "syntax/Diagnostics.h"
#include "syntax/Embeds.h"
#include "syntax/Syntax.h"

namespace pia::meta {

struct Options {
  // The most passes that may still produce code (`--meta-cycles=N`).
  unsigned maxCycles = 32;
  // Whether the REPL-only builtins of Pia.Live are available, such as
  // `redefine` (ADR 0031). Only `pia repl` sets it; compiled programs
  // never have them.
  bool live = false;
  // Hermetic lookup options for `@embed` byte access in `let meta` (ADR 0070).
  syntax::EmbedOptions embeds;
  // Set when re-running expansion on an already-expanded program to build
  // theories synthesized for generic types' `with` clauses (ADR 0088).
  bool reexpand = false;
  // What `target_value s` gives a metaprogram that runs during expansion:
  // the value the model of the target being compiled for gives the
  // `Target` spec `s` (ADR 0087). Unset where no target is known, as in
  // the language server, and `target_value` is then an error there.
  std::function<std::optional<int64_t>(const std::string &)> target;
  // Where `piac --meta-stats` counts each metaprogram's runs, steps and
  // time (ADR 0097, section 7); null counts nothing.
  MetaStats *stats = nullptr;
  // Where `note at s` in a metaprogram puts its notes, such as the
  // comparisons a generator's cases never decide (ADR 0093); null drops
  // them.
  std::vector<syntax::Diagnostic> *notes = nullptr;
  // Where each `let` a metaprogram writes goes as it was written, before its
  // operators expand, for the interface that exports its definition
  // (syntax::needsGenerated); null keeps none.
  std::vector<syntax::NodePtr> *generated = nullptr;
  // What `test_seed ()` gives a metaprogram: `piac --seed=N`, which the
  // test generators mix into every sampling seed (ADR 0093, section 4).
  uint64_t testSeed = 0;
  // Runs the ordinary functions metaprograms call, compiled (ADR 0097).
  // piac sets it when built with MLIR; unset, such a call is an error.
  ComptimeHost comptime;
};

// Whether a metaprogram may write `name` with no definition of it: a builtin
// such as `concat`, or a type of its values, such as `string`.
bool isBuiltinName(const std::string &name);

// Expands `program` in place. Reports each failure to `diags` and returns
// false if there was one.
bool expand(syntax::Node &program, syntax::Diagnostics &diags,
            const Options &options = {});

}  // namespace pia::meta

#endif  // PIA_META_EXPAND_H
