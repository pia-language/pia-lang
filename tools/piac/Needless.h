// The lints that lead back up the ladder of ADR 0141, section 3.
// `needless_assert`: an assertion of `writable x` or `readable x` that IRGen
// sees to hold by itself. `needless_loan`: an `unsafe loan b` where `b` itself
// does, as the function without it proves.

#ifndef PIA_TOOLS_PIAC_NEEDLESS_H
#define PIA_TOOLS_PIAC_NEEDLESS_H

#include <cstdint>
#include <map>
#include <string>
#include <string_view>

#include "mlir/IR/MLIRContext.h"

#include "irgen/IRGen.h"
#include "syntax/Syntax.h"
#include "verify/Verifier.h"

namespace pia::piac {

using Asserted = std::map<uint32_t, irgen::Options::Asserted>;

// The function of `tree`, but no imported one, that holds the offset `at`;
// null if none does.
const syntax::Node *functionAt(const syntax::Node &tree, uint32_t at);

void warnNeedlessAsserts(const Asserted &asserted, const syntax::Node &tree,
                         const std::string &file, std::string_view source);

// Makes the program again with each `unsafe loan b` as `assert writable b; b`,
// and proves the functions that this makes valid. It costs nothing where there
// is none, and proves nothing where what is lent may be someone else's.
void warnNeedlessLoans(const syntax::Node &tree, const std::string &file,
                       std::string_view source, mlir::MLIRContext &ctx,
                       const irgen::Options &irgenOptions,
                       const verify::Options &verifyOptions);

// The unsafe_hazard lint (ADR 0148, section 3): an `unsafe view` of an address
// that no buffer and no contract gives, so that nothing says what is there.
void warnHazards(mlir::ModuleOp module, const std::string &file,
                 std::string_view source);

} // namespace pia::piac

#endif // PIA_TOOLS_PIAC_NEEDLESS_H
