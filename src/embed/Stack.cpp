// macOS declares ucontext only for X/Open programs.
#ifdef __APPLE__
#define _XOPEN_SOURCE 700
#define _DARWIN_C_SOURCE
#endif

#include "Stack.h"

#include <algorithm>
#include <cstdint>

#include <sys/mman.h>
#include <ucontext.h>
#include <unistd.h>

#ifdef __APPLE__
#pragma clang diagnostic ignored "-Wdeprecated-declarations"
#endif

namespace pia::embed {

namespace {

struct Call {
  llvm::function_ref<void()> work;
  ucontext_t from, to;
};

// makecontext passes ints, so the pointer comes in two halves.
void enter(unsigned high, unsigned low) {
  // NOLINTNEXTLINE(performance-no-int-to-ptr): it was one before the call.
  auto *call = reinterpret_cast<Call *>(
      static_cast<uintptr_t>((static_cast<uint64_t>(high) << 32) | low));
  call->work();
  // Returning continues at uc_link.
}

} // namespace

Stack::Stack(size_t bytes) {
  size_t page = static_cast<size_t>(sysconf(_SC_PAGESIZE));
  bytes_ = (bytes + page - 1) / page * page + page;
  int flags = MAP_PRIVATE | MAP_ANON;
#ifdef MAP_NORESERVE
  flags |= MAP_NORESERVE;
#endif
  void *p = mmap(nullptr, bytes_, PROT_READ | PROT_WRITE, flags, -1, 0);
  if (p == MAP_FAILED)
    return;
  // Running off the end faults instead of writing over something else.
  if (mprotect(p, page, PROT_NONE) != 0) {
    munmap(p, bytes_);
    return;
  }
  base_ = static_cast<char *>(p);
}

Stack::~Stack() {
  if (base_)
    munmap(base_, bytes_);
}

void Stack::run(llvm::function_ref<void()> work) {
  Call call{work, {}, {}};
  getcontext(&call.to);
  // macOS's makecontext zeroes all the stack it is given, which would touch
  // every page of it, the guard's first. It gets the top, and what runs grows
  // down past that: nothing else reads the size.
#ifdef __APPLE__
  size_t given = std::min(bytes_ / 2, size_t(64) << 10);
#else
  size_t given = bytes_;
#endif
  call.to.uc_stack.ss_sp = base_ + (bytes_ - given);
  call.to.uc_stack.ss_size = given;
  call.to.uc_link = &call.from;
  uint64_t p = reinterpret_cast<uintptr_t>(&call);
  makecontext(&call.to, reinterpret_cast<void (*)()>(enter), 2,
              static_cast<unsigned>(p >> 32), static_cast<unsigned>(p));
  swapcontext(&call.from, &call.to);
}

} // namespace pia::embed
