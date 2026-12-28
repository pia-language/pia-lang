#include "comptime/SpreadRuntime.h"

#include <algorithm>
#include <atomic>
#include <condition_variable>
#include <cstdint>
#include <memory>
#include <mutex>

#include "llvm/Support/ThreadPool.h"
#include "llvm/Support/Threading.h"

namespace pia::comptime {

namespace {

using Part = void (*)(uint64_t env, uint64_t lo, uint64_t hi);

llvm::ThreadPoolInterface &pool() {
  static llvm::DefaultThreadPool threads(llvm::hardware_concurrency());
  return threads;
}

// One spread: its parts, which whoever is free takes, and who is at it.
class Job {
public:
  Job(Part part, uint64_t env, uint64_t n, uint64_t grain)
      : part_(part), env_(env), n_(n), grain_(grain) {}

  // Takes parts until none is left.
  void work() {
    for (;;) {
      uint64_t lo = next_.fetch_add(grain_, std::memory_order_relaxed);
      if (lo >= n_)
        return;
      part_(env_, lo, std::min(n_, lo + grain_));
    }
  }

  // A thread of the pool, which may come when the spread is over.
  void help() {
    {
      std::lock_guard<std::mutex> lock(mutex_);
      if (over_)
        return;
      ++inside_;
    }
    work();
    std::lock_guard<std::mutex> lock(mutex_);
    if (--inside_ == 0)
      left_.notify_all();
  }

  // Waits for those that are at it. No thread is in the spread's code, or
  // reads what it captured, afterwards.
  void end() {
    std::unique_lock<std::mutex> lock(mutex_);
    over_ = true;
    left_.wait(lock, [&] { return inside_ == 0; });
  }

private:
  const Part part_;
  const uint64_t env_, n_, grain_;
  std::atomic<uint64_t> next_{0};
  std::mutex mutex_;
  std::condition_variable left_;
  unsigned inside_ = 0;
  bool over_ = false;
};

// How many threads were asked to help and have not come yet. A cell that
// spreads little and often would ask faster than they come.
std::atomic<unsigned> asked{0};

void spread(uint64_t body, uint64_t env, uint64_t n) {
  // The code of the loop's body, whose address compiled code passes as a word.
  // NOLINTNEXTLINE(performance-no-int-to-ptr)
  auto part = reinterpret_cast<Part>(body);
  unsigned threads = pool().getMaxConcurrency();
  if (n < 2 || threads < 2) {
    if (n > 0)
      part(env, 0, n);
    return;
  }
  auto job = std::make_shared<Job>(
      part, env, n, std::max<uint64_t>(1, n / (uint64_t(threads) * 8)));
  uint64_t helpers = std::min<uint64_t>(threads - 1, n - 1);
  for (uint64_t i = 0; i < helpers && asked.load() < 4 * threads; ++i) {
    ++asked;
    pool().async([job] {
      --asked;
      job->help();
    });
  }
  job->work();
  job->end();
}

} // namespace

llvm::orc::SymbolMap spreadRuntime(llvm::orc::MangleAndInterner interner) {
  llvm::orc::SymbolMap map;
  map[interner("__pia_spread")] = {llvm::orc::ExecutorAddr::fromPtr(spread),
                                   llvm::JITSymbolFlags::Exported |
                                       llvm::JITSymbolFlags::Callable};
  return map;
}

} // namespace pia::comptime
