#include <stdint.h>

uint32_t c_echo(uint32_t x) { return x >= 1000 ? 0 : x; }

uint64_t c_wide(const uint8_t *xs, uint64_t n) {
  uint64_t wide = 0;
  for (uint64_t i = 0; i < n; ++i)
    wide += xs[i] > 127;
  return wide > 4 ? n + 1 : wide;
}
