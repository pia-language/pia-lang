// Runs a compiled program in every order its threads could take (#81).
//
// The program is the LLVM module that `piac --link` makes of its modules,
// before the optimiser. Each access to memory that another thread could
// reach becomes a call of the search (Orders.h), and so do the foreign
// functions that start and join threads or give memory. Its `main` is
// right in an order if it returns 0.
#ifndef PIA_ORDERS_PROGRAM_H
#define PIA_ORDERS_PROGRAM_H

#include "llvm/IR/Module.h"

#include <memory>
#include <optional>
#include <set>
#include <string>
#include <vector>

namespace pia::orders {

struct Step {
  int thread = 0;
  std::string what;  // `reads 1`, `writes 0 (relaxed)`
  std::string where; // `lib/Pia/Sync.pia:91`, empty without debug info
};

struct Verdict {
  std::string name; // the `@anyorder` function, or empty for `main`
  bool holds = false;
  bool failed = false; // in some order, which `steps` gives
  uint64_t runs = 0;
  std::string why;         // what went wrong, or why nothing is known
  std::vector<Step> steps; // the order that goes wrong
  // With this seed, Pia.Task's `run_deterministic` takes that order.
  std::optional<uint64_t> seed;
};

// What the calls of some functions do to memory. Such a function takes buffers
// of atomic words, whose words are numbered through all of them. Or it is
// generic, and its first argument is the address of a cell that starts with 32
// bytes of words for threads to change, and holds data after those.
struct Calls {
  std::set<std::string> functions; // their full names
  // One for each different call in any order: a tuple in Lean of its name, the
  // other numbers it is given, a buffer being its length, those that it
  // returns, and its steps.
  std::set<std::string> seen;
};

// Takes `module` apart to run it: each of its `@anyorder` functions, or its
// `main` if it has none. With `piac --test`, `main` runs the function that
// `pia_orders_case` numbers, through one named `pia_anyorder_<number>_<name>`.
// `error` says why nothing could be run.
std::vector<Verdict> checkProgram(std::unique_ptr<llvm::LLVMContext> context,
                                  std::unique_ptr<llvm::Module> module,
                                  uint64_t maxRuns, std::string &error,
                                  Calls *calls = nullptr);

// How `v` reads: one line, or the order that goes wrong.
std::string report(const Verdict &v);

} // namespace pia::orders

#endif // PIA_ORDERS_PROGRAM_H
