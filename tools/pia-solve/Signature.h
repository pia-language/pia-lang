// The solver signature (ADR 0115, decision 2): the SHA-256 of the pia-solve
// binary built from this commit, compiled into piac. It names exactly the
// solving code, Z3 and Presburger library that decide piac's goals, so a
// proof cache entry or verdict made by any other solving code is not
// taken as made by this one.

#ifndef PIA_SOLVE_SIGNATURE_H
#define PIA_SOLVE_SIGNATURE_H

#include <string_view>

namespace pia::solver {

// 64 lowercase hex digits.
std::string_view signature();

} // namespace pia::solver

#endif // PIA_SOLVE_SIGNATURE_H
