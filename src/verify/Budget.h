#ifndef PIA_VERIFY_BUDGET_H
#define PIA_VERIFY_BUDGET_H

// What one cell of an embedded session may spend on its proofs, whichever
// threads they run on, and how another thread stops them (ADR 0139, section
// 3). The work is Z3's resource count, summed over every query. The memory is
// what one thread's Z3 terms take at a time. Both, and stopping, reach a
// query in progress through the thread guard that
// third_party/z3/thread_guard.patch adds to Z3.

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <optional>

namespace pia::verify {

class Budget {
public:
  enum class Stop { No, Cancelled, Work, Memory, Deadline };

  struct Limits {
    unsigned long long work = 0;        // Z3's resource count; 0 for no limit
    unsigned long long memoryBytes = 0; // 0 for no limit
    unsigned deadlineMs = 0;            // from the start; 0 for none
  };

  explicit Budget(const Limits &limits) : limits_(limits) {
    if (limits.deadlineMs)
      deadline_ = std::chrono::steady_clock::now() +
                  std::chrono::milliseconds(limits.deadlineMs);
  }
  Budget(const Budget &) = delete;
  Budget &operator=(const Budget &) = delete;

  // Ends the cell, for the first reason given. Any thread may call it.
  void stop(Stop why) {
    Stop none = Stop::No;
    why_.compare_exchange_strong(none, why);
    stopped_.store(true, std::memory_order_release);
  }

  // Why the cell must end, or No. Looks at the clock.
  Stop check() {
    if (!stopped_.load(std::memory_order_acquire)) {
      if (!deadline_ || std::chrono::steady_clock::now() < *deadline_)
        return Stop::No;
      stop(Stop::Deadline);
    }
    return why_.load();
  }
  bool stopped() { return check() != Stop::No; }

  // Counts what a query spent.
  void charge(unsigned long long work) {
    if (used_.fetch_add(work) + work >= limits_.work && limits_.work)
      stop(Stop::Work);
  }
  unsigned long long used() const { return used_.load(); }

  // The resource limit of a query that may take `own`, 0 for no limit.
  unsigned rlimit(unsigned own) const {
    if (!limits_.work)
      return own;
    unsigned long long used = used_.load();
    unsigned long long left = used < limits_.work ? limits_.work - used : 1;
    left = std::min<unsigned long long>(left, 0xffffffffu);
    return own ? std::min<unsigned long long>(own, left) : left;
  }

  // Bounds what the calling thread asks Z3, while it lives.
  class Guard {
  public:
    explicit Guard(Budget *budget);
    ~Guard();
    Guard(const Guard &) = delete;
    Guard &operator=(const Guard &) = delete;

  private:
    Budget *budget_;
  };

private:
  Limits limits_;
  std::optional<std::chrono::steady_clock::time_point> deadline_;
  std::atomic<bool> stopped_{false}; // Z3 polls it
  std::atomic<Stop> why_{Stop::No};
  std::atomic<unsigned long long> used_{0};
};

} // namespace pia::verify

#endif // PIA_VERIFY_BUDGET_H
