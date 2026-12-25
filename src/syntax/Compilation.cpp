#include "syntax/Compilation.h"

namespace pia::syntax {
namespace {
thread_local Compilation *innermost = nullptr;
} // namespace

Compilation &Compilation::current() {
  // Not per thread: piac's passes may hand work to other threads, and all
  // of them compile its one program.
  static Compilation process;
  return innermost ? *innermost : process;
}

CompilationScope::CompilationScope(Compilation &c) : outer_(innermost) {
  innermost = &c;
}

CompilationScope::~CompilationScope() { innermost = outer_; }

} // namespace pia::syntax
