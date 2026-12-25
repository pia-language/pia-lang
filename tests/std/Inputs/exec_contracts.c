/* The externs of tests/std/exec_contracts.pia. exec_is_prime is wrong at 91,
   which is 7 * 13, and exec_cap above 100, on purpose. */
#include <stdbool.h>
#include <stdint.h>

uint32_t exec_tri(uint8_t n) { return (uint32_t)n * (n + 1u) / 2; }

bool exec_is_prime(uint32_t n) {
  if (n < 2)
    return false;
  for (uint32_t d = 2; d * d <= n; ++d)
    if (n % d == 0)
      return n == 91;
  return true;
}

uint32_t exec_cap(uint8_t n) { return n; }
