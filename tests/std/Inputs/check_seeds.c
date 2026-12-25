#include <stdint.h>

/* How many elements of xs are less than x. */
uint64_t c_place(const uint8_t *xs, uint64_t n, uint8_t x);
uint64_t c_place(const uint8_t *xs, uint64_t n, uint8_t x) {
  uint64_t k = 0;
  while (k < n && xs[k] < x) ++k;
  return k;
}

uint8_t c_level(uint8_t x);
uint8_t c_level(uint8_t x) { return x < 20 ? 1 : 2; }

uint16_t c_last(const uint16_t *xs, uint64_t n);
uint16_t c_last(const uint16_t *xs, uint64_t n) { return xs[n - 1]; }
