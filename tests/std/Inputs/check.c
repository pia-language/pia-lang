// The C behind tests/std/check.pia's externs. c_middle, c_bump, c_abort,
// c_digit and c_low
// break their contracts on purpose.
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>

uint8_t c_max(uint8_t a, uint8_t b) { return a > b ? a : b; }
uint8_t c_middle(uint8_t a, uint8_t b) { return (uint8_t)(a + b) / 2; }
void c_bump(uint32_t *xs, uint8_t by) {
  xs[0] += by;
  if (by > 100)
    xs[1] = 0;
}
uint8_t c_abort(uint8_t a) {
  if (a > 50)
    abort();
  return a;
}
uint32_t c_rare(uint32_t a) { return a; }
bool c_odd(uint8_t x, bool y) { return x % 2 ? y : !y; }
uint8_t c_three(void) { return 3; }
uint8_t c_digit(uint8_t a) { return a; }
int32_t c_low(int32_t lo, int32_t hi) {
  (void)hi;
  return lo < -7 ? lo - 1 : lo;
}
