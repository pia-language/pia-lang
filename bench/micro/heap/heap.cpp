// The cases of heap.pia on malloc and free: each times its operations
// between micro_resume and micro_pause, which bench/micro/driver.cc
// defines, and returns a value made from them.

#include <cstdint>
#include <cstdlib>
#include <new>

extern "C" int32_t micro_resume(int32_t);
extern "C" int32_t micro_pause(int32_t);
extern "C" int32_t micro_fail(int32_t);

namespace {

// Keeps the compiler from pairing a malloc with its free and removing
// both, which clang does for a block nothing escapes from.
inline void escape(void *p) { asm volatile("" : : "r"(p) : "memory"); }

// One block of z bytes taken, written and given back, n times an
// iteration.
uint64_t pair(int32_t z, int32_t n, int32_t iters) {
  uint64_t total = 0;
  micro_resume(0);
  for (int32_t k = 0; k < iters; k++)
    for (int32_t it = 0; it < n; it++) {
      auto *p = static_cast<uint8_t *>(std::malloc(z));
      if (!p) {
        micro_fail(1);
        break;
      }
      p[0] = static_cast<uint8_t>(it);
      escape(p);
      total += p[0];
      std::free(p);
    }
  micro_pause(0);
  return total;
}

// Two blocks of z bytes, the first given back before the second, so the
// next pair's first block reuses the second's place, n pairs an
// iteration.
uint64_t swap(int32_t z, int32_t n, int32_t iters) {
  uint64_t total = 0;
  micro_resume(0);
  for (int32_t k = 0; k < iters; k++)
    for (int32_t it = 0; it < n; it++) {
      auto *a = static_cast<uint8_t *>(std::malloc(z));
      auto *b = static_cast<uint8_t *>(std::malloc(z));
      if (!a || !b) {
        micro_fail(1);
        break;
      }
      a[0] = static_cast<uint8_t>(it);
      b[0] = static_cast<uint8_t>(it + 1);
      escape(a);
      escape(b);
      total += a[0] + b[0];
      std::free(a);
      std::free(b);
    }
  micro_pause(0);
  return total;
}

// A u64 on the heap, made, read back and dropped, n times an iteration.
uint64_t box(int32_t n, int32_t iters) {
  uint64_t total = 0;
  micro_resume(0);
  for (int32_t k = 0; k < iters; k++)
    for (int32_t it = 0; it < n; it++) {
      auto *p = new (std::nothrow) uint64_t(it);
      if (!p) {
        micro_fail(1);
        break;
      }
      escape(p);
      total += *p;
      delete p;
    }
  micro_pause(0);
  return total;
}

} // namespace

extern "C" uint64_t mb_default_64(int32_t n, int32_t iters) {
  return pair(64, n, iters);
}
extern "C" uint64_t mb_box(int32_t n, int32_t iters) { return box(n, iters); }
extern "C" uint64_t mb_pair_64(int32_t n, int32_t iters) {
  return pair(64, n, iters);
}
extern "C" uint64_t mb_pair_4k(int32_t n, int32_t iters) {
  return pair(4096, n, iters);
}
extern "C" uint64_t mb_pair_64k(int32_t n, int32_t iters) {
  return pair(65536, n, iters);
}
extern "C" uint64_t mb_pair_1m(int32_t n, int32_t iters) {
  return pair(1048576, n, iters);
}
extern "C" uint64_t mb_swap_64(int32_t n, int32_t iters) {
  return swap(64, n, iters);
}
extern "C" uint64_t mb_swap_4k(int32_t n, int32_t iters) {
  return swap(4096, n, iters);
}
extern "C" uint64_t mb_swap_64k(int32_t n, int32_t iters) {
  return swap(65536, n, iters);
}
extern "C" uint64_t mb_swap_1m(int32_t n, int32_t iters) {
  return swap(1048576, n, iters);
}
