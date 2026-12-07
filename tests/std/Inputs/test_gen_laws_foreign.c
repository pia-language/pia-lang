/* The foreign model of test_gen_laws_foreign.pia's Stack: a stack is a
   handle with its depth in the low byte and its top in the next. Its push
   forgets to count a push of 255, which the law push_depth catches. */
#include <stdint.h>

uint64_t stack_empty(void) { return 0; }

uint64_t stack_push(uint64_t s, uint8_t x) {
  uint64_t n = s & 0xff;
  if (x != 255 && n < 255)
    n += 1;
  return ((uint64_t)x << 8) | n;
}

uint8_t stack_depth(uint64_t s) { return (uint8_t)(s & 0xff); }
