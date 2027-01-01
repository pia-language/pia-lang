// Links with extern_ranges_run.pia, compiled by piac --emit=obj: defines the
// C functions it declares with `extern`, each of which breaks the contract
// it was declared with, and checks that the program notices (#2532).

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

bool by_ensures(void);
bool by_type(void);
bool by_wrapper(void);
bool by_sum(void);
bool by_argument(void);
bool by_requires(void);
bool by_state(void);
bool by_out(void);
bool by_buffer(uint16_t *xs, size_t n);

static int32_t level = 5000;
int32_t c_level(void) { return level; }
uint16_t c_sensor(void) { return 5000; }
void c_read_to(uint16_t *x) { *x = 5000; }
void c_fill(uint16_t *xs, size_t n) {
  for (size_t i = 0; i < n; ++i)
    xs[i] = 5000;
}

static int failures = 0;
static void check(const char *name, bool saw) {
  if (saw)
    return;
  printf("%s: the check was deleted\n", name);
  ++failures;
}

int main(void) {
  uint16_t xs[4] = {0};
  check("by_ensures", by_ensures());
  check("by_type", by_type());
  check("by_wrapper", by_wrapper());
  check("by_sum", by_sum());
  check("by_argument", by_argument());
  check("by_state", by_state());
  check("by_out", by_out());
  check("by_buffer", by_buffer(xs, 4));
  // INT32_MAX + 1 wraps, as no proof holds of it.
  level = INT32_MAX;
  check("by_requires", by_requires());
  return failures != 0;
}
