// What leak_erase_run.pia searches memory with.
#include <stddef.h>
#include <stdint.h>

static uint64_t key;

uint64_t leak_erase_key(void) {
  // No constant that the code around it would hold.
  if (key == 0)
    for (int i = 0; i < 16; ++i)
      key = key * 16 + (uint64_t)(i * 7 + 3) % 16;
  return key;
}

static const volatile uint64_t *watched;
static size_t length;

static uint32_t holds(const volatile uint64_t *p, size_t n) {
  uint32_t found = 0;
  for (size_t i = 0; i < n; ++i)
    found += p[i] == key;
  return found;
}

uint32_t leak_erase_watch(const uint8_t *b, size_t n) {
  watched = (const volatile uint64_t *)b;
  length = n / 8;
  return holds(watched, length);
}

uint32_t leak_erase_found(void) {
  return holds(watched, length);
}

// From a little below its own frame.
__attribute__((noinline)) uint32_t leak_erase_below(void) {
  const volatile uint64_t *here =
      (const volatile uint64_t *)((uintptr_t)__builtin_frame_address(0) & ~7ul);
  const uint64_t turned = key << 13 | key >> 51;
  uint32_t found = 0;
  for (int i = 64; i < 1500; ++i) {
    uint64_t v = here[-i];
    found += v == key || v == turned || v == key + key;
  }
  return found;
}
