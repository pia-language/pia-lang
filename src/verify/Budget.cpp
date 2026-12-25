#include "verify/Budget.h"

// From third_party/z3/thread_guard.patch, with C names, as Z3's own are.
// NOLINTBEGIN(readability-identifier-naming)
extern "C" void pia_z3_thread_guard(void const *stop, uint64_t maxBytes,
                                    unsigned ms);
extern "C" int pia_z3_thread_stopped();
// NOLINTEND(readability-identifier-naming)

namespace pia::verify {

Budget::Guard::Guard(Budget *budget) : budget_(budget) {
  if (!budget)
    return;
  unsigned ms = 0;
  if (budget->deadline_) {
    auto left = std::chrono::duration_cast<std::chrono::milliseconds>(
                    *budget->deadline_ - std::chrono::steady_clock::now())
                    .count();
    ms = static_cast<unsigned>(std::max<long long>(left, 1));
  }
  pia_z3_thread_guard(&budget->stopped_, budget->limits_.memoryBytes, ms);
}

Budget::Guard::~Guard() {
  if (!budget_)
    return;
  switch (pia_z3_thread_stopped()) {
  case 2:
    budget_->stop(Stop::Memory);
    break;
  case 3:
    budget_->stop(Stop::Deadline);
    break;
  default: // running, or stopped by the budget itself, which knows why
    break;
  }
  pia_z3_thread_guard(nullptr, 0, 0);
}

} // namespace pia::verify
