// The externs of tests/std/Inputs/check_shapes.pia, wrong where it says.
#include <stddef.h>
#include <stdint.h>

uint32_t c_echo(uint32_t x) { return x < 1000 ? x : 0; }

size_t c_over(const uint8_t *xs, size_t n) {
  size_t count = 0;
  for (size_t i = 0; i < n; ++i)
    count += i != 2 && xs[i] > 9;
  return count;
}

float c_abs(float x) { return x < 0 && x >= -1 ? -x : x; }
