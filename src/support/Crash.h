#ifndef PIA_SUPPORT_CRASH_H
#define PIA_SUPPORT_CRASH_H

// pia::crash: what a tool prints when it crashes. A crash that does not come
// again can only be found from what the one run left behind, and piac left
// nothing but "Segmentation fault" (#2586). Tools only: a library that a host
// loads (src/embed) must not take the host's signals.

#include <cstddef>
#include <memory>

// Forward-declared: src/embed builds with warnings that LLVM headers fail.
namespace llvm {
class PrettyStackTraceProgram;
}

namespace pia::crash {

// Made first in a tool's `main`, and kept until it returns: a fatal signal
// then prints the crashing thread's stack, with what it was working on (each
// llvm::PrettyStackTraceEntry alive on it), and ends the process as it would
// have without this.
class Reporter {
public:
  Reporter(int argc, const char *const *argv);
  ~Reporter();

private:
  std::unique_ptr<llvm::PrettyStackTraceProgram> program_;
};

// Made first on a thread, and kept until it ends: somewhere for the handler
// to run when the thread's own stack overflowed. The system gives a thread
// none, and then kills the process without calling the handler.
class SignalStack {
public:
  SignalStack();
  ~SignalStack();
  SignalStack(const SignalStack &) = delete;
  SignalStack &operator=(const SignalStack &) = delete;

private:
  std::unique_ptr<std::byte[]> stack_; // null where the thread had one
};

} // namespace pia::crash

#endif // PIA_SUPPORT_CRASH_H
