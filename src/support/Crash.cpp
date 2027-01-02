#include "support/Crash.h"

#include <csignal>

#include "llvm/ADT/StringRef.h"
#include "llvm/Support/PrettyStackTrace.h"
#include "llvm/Support/Signals.h"

namespace pia::crash {

Reporter::Reporter(int argc, const char *const *argv)
    : program_(std::make_unique<llvm::PrettyStackTraceProgram>(argc, argv)) {
  llvm::setBugReportMsg(
      "This is a bug in Pia's tools. Please report it, with this text, at "
      "https://github.com/pia-language/pia-lang/issues\n");
  llvm::sys::PrintStackTraceOnErrorSignal(argv[0]);
}

Reporter::~Reporter() = default;

// What LLVM gives the main thread, and as much again: printing a stack
// looks up each frame's symbol.
constexpr size_t kSignalStackBytes = size_t(256) << 10;

SignalStack::SignalStack() {
  stack_t had = {};
  // A sanitizer gives each thread one of its own.
  if (sigaltstack(nullptr, &had) != 0 || !(had.ss_flags & SS_DISABLE))
    return;
  stack_ = std::make_unique_for_overwrite<std::byte[]>(kSignalStackBytes);
  stack_t ours = {};
  ours.ss_sp = stack_.get();
  ours.ss_size = kSignalStackBytes;
  if (sigaltstack(&ours, nullptr) != 0)
    stack_.reset();
}

SignalStack::~SignalStack() {
  if (!stack_)
    return;
  stack_t none = {};
  none.ss_flags = SS_DISABLE;
  none.ss_size = kSignalStackBytes; // macOS checks it even here
  sigaltstack(&none, nullptr);
}

} // namespace pia::crash
