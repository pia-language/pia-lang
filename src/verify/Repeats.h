// Assertions a query repeats: encoded, exported and searched once.
//
// The encoder states a callee's facts at every call, so a query over a
// recursive spec holds the same assertion hundreds of times (#1320: 87% of
// RbCases' query bytes). Z3 is still sent every one, since its search
// changes both ways without them, but only the first is built, exported and
// read by the linear search. The rest are put back in the script as text.
#pragma once

#include <cstdint>
#include <string>
#include <vector>

#include "mlir/Dialect/SMT/IR/SMTOps.h"
#include "mlir/IR/Block.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/Hashing.h"
#include "llvm/ADT/SmallVector.h"

namespace pia::verify {

// What the export would print for a list of terms, as numbers: equal keys
// have equal text, but for the numbers of its `let` names, down to which
// parts of the terms are shared.
class TermKey {
public:
  using Words = llvm::SmallVector<uintptr_t, 64>;
  struct Hash {
    size_t operator()(const Words &w) const {
      return llvm::hash_combine_range(w.begin(), w.end());
    }
  };

  // Forgets every term.
  void clear();
  // Adds a term. False, and the key is of no use, for a term with a
  // quantifier, whose variables the export numbers by their own names.
  bool add(mlir::Value term);
  // Adds something else the text depends on.
  void add(uintptr_t word) { words_.push_back(word); }
  void add(const void *p) { add(reinterpret_cast<uintptr_t>(p)); }
  const Words &words() const { return words_; }

private:
  void addOperand(mlir::Value v);

  Words words_;
  // Each operation added, by its place in the key.
  llvm::DenseMap<mlir::Operation *, uintptr_t> place_;
  llvm::SmallVector<mlir::Value> work_;
};

// For each assertion of a query, counted from 0 in order, the earlier one it
// repeats, or itself. Empty when none repeats.
using Repeats = std::vector<unsigned>;

// Makes each top-level assertion of `block` that would be exported as an
// earlier one is, but for the numbers of its `let` names, assert `true`, and
// says which it repeated. `goal`, an axiom, a tracked premise, an
// assertion with a quantifier and one inside a quantifier always stay.
Repeats foldRepeats(mlir::Block &block, mlir::smt::AssertOp goal);

// The script `text`, exported after foldRepeats gave `repeats`, as it would
// have been exported without it: byte for byte.
std::string expandRepeats(std::string text, const Repeats &repeats);

} // namespace pia::verify
