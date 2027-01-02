#ifndef PIA_VERIFY_WORKERS_H
#define PIA_VERIFY_WORKERS_H

#include <optional>
#include <utility>
#include <vector>

#include "support/Crash.h"
#include "llvm/Support/thread.h"

namespace pia::verify {

// The stack each verifier thread gets. Encoding a goal recurses over its
// terms (Encoder::witnessed, for one, once per nested term), and a long
// chain of them needs more than the 512 KiB macOS gives a thread by
// default: proving lib/Pia/Mem/RbRotate.pia overflowed it within seconds
// on macOS, which Bazel reported as "User defined signal 1", its Linux
// name for signal 10, SIGBUS there (#1421). Linux threads take the 8 MiB
// of `ulimit -s`, so the same proof passed. Reserving a fixed size makes
// both alike; it is address space, and only what a thread touches is
// memory.
constexpr unsigned kWorkerStackBytes = 64u << 20;

// Runs `worker` on `threads` threads (at least one), each with a stack of
// kWorkerStackBytes, and waits for them. The calling thread only waits, so
// no work runs on a stack whose size depends on how piac was started. With
// `here`, one worker runs on the calling thread instead, which has such a
// stack already, for a host that lets its libraries start no threads (ADR
// 0139, section 2). A thread whose stack does overflow still gets to print it
// (crash::SignalStack).
template <typename Worker>
void runWorkers(unsigned threads, bool here, Worker &&worker) {
  if (here && threads <= 1) {
    worker();
    return;
  }
  auto run = [&worker] {
    crash::SignalStack signals;
    worker();
  };
  std::vector<llvm::thread> pool;
  pool.reserve(threads ? threads : 1);
  for (unsigned t = 0; t < (threads ? threads : 1); ++t)
    pool.emplace_back(std::optional<unsigned>(kWorkerStackBytes), run);
  for (llvm::thread &t : pool)
    t.join();
}

} // namespace pia::verify

#endif // PIA_VERIFY_WORKERS_H
