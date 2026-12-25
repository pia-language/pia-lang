// Runs fn_param_generic.pia, function parameters passed on to a generic
// higher-order function (#1694), against the same tests in C.
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

bool big(uint8_t n);
bool small(uint8_t n);
bool digit(uint8_t n);
bool not_digit(uint8_t n);
bool not_big(uint8_t n);

int main(void) {
  int failures = 0;
  for (int n = 0; n < 256; ++n) {
    uint8_t c = (uint8_t)n;
    if (big(c) != (n > 100) || small(c) != (n < 10) ||
        digit(c) != (n >= '0' && n <= '9') || not_digit(c) == digit(c) ||
        not_big(c) == big(c)) {
      fprintf(stderr,
              "wrong at %d: big %d, small %d, digit %d, not_digit %d, "
              "not_big %d\n",
              n, big(c), small(c), digit(c), not_digit(c), not_big(c));
      ++failures;
    }
  }
  if (failures) return 1;
  printf("all function parameter checks passed\n");
  return 0;
}
