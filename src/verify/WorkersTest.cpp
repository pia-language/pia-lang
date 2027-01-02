// What a crash leaves behind (#2586): a fatal signal, on the main thread or
// on a worker whose stack overflowed, prints that thread's stack and what it
// was working on, and still ends the process.

#include <atomic>
#include <csignal>

#include <gtest/gtest.h>
#include <sys/wait.h>

#include "support/Crash.h"
#include "verify/Workers.h"
#include "llvm/Support/PrettyStackTrace.h"

namespace {

// macOS reports a stack overflow as either.
bool crashed(int status) {
  return WIFSIGNALED(status) &&
         (WTERMSIG(status) == SIGSEGV || WTERMSIG(status) == SIGBUS);
}

// Calls itself through a pointer the compiler cannot see through: it drops
// the trace entries around a call that it knows never reads them.
int overflow(int depth);
int (*volatile again)(int) = overflow;
// Each call's frame is used after the next returns, so none is reused.
int overflow(int depth) {
  volatile char frame[4096];
  frame[depth % sizeof frame] = static_cast<char>(depth);
  return depth < 0 ? 0 : again(depth + 1) + frame[depth % sizeof frame];
}

const char *const kArgs[] = {"piac", "--verify", "deep.pia"};

void crashHere() {
  pia::crash::Reporter crashes(3, kArgs);
  raise(SIGSEGV);
}

void overflowWorker() {
  pia::crash::Reporter crashes(3, kArgs);
  // One of them only: the signal of a second thread that crashes before the
  // first has printed ends the process.
  std::atomic<bool> taken{false};
  pia::verify::runWorkers(2, /*here=*/false, [&] {
    if (taken.exchange(true))
      return;
    const llvm::PrettyStackTraceString trace("solving the deep goal");
    overflow(0);
  });
}

TEST(WorkersTest, CrashOnTheMainThreadSaysWhatRan) {
  EXPECT_EXIT(crashHere(), crashed, "deep\\.pia");
}

TEST(WorkersTest, CrashIsReportedAsPias) {
  EXPECT_EXIT(crashHere(), crashed, "pia-language/pia-lang/issues");
}

TEST(WorkersTest, OverflowedWorkerSaysWhatItWasAt) {
  EXPECT_EXIT(overflowWorker(), crashed, "solving the deep goal");
}

TEST(WorkersTest, WorkersFinishWithTheirSignalStacks) {
  std::atomic<int> ran{0};
  for (int round = 0; round < 3; ++round)
    pia::verify::runWorkers(4, /*here=*/false, [&] { ++ran; });
  EXPECT_EQ(ran, 12);
}

} // namespace
