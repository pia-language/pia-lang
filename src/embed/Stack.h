#ifndef PIA_EMBED_STACK_H
#define PIA_EMBED_STACK_H

#include <cstddef>

#include "llvm/ADT/STLFunctionalExtras.h"

namespace pia::embed {

// A large stack for work on a thread whose own may be small. The compiler
// recurses over programs and terms, and a host's thread may have 512 KiB.
class Stack {
public:
  // Reserves the address space. Only what is touched takes memory.
  explicit Stack(size_t bytes);
  ~Stack();
  Stack(const Stack &) = delete;
  Stack &operator=(const Stack &) = delete;

  bool valid() const { return base_ != nullptr; }

  // Runs `work` on this stack, on the calling thread, and returns when it
  // has. `work` must not throw, and one thread at a time may be in here.
  void run(llvm::function_ref<void()> work);

private:
  char *base_ = nullptr;
  size_t bytes_ = 0;
};

} // namespace pia::embed

#endif // PIA_EMBED_STACK_H
