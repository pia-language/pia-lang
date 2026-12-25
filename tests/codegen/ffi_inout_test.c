// Links with ffi_inout_run.pia, compiled by piac --emit=obj: defines the C
// functions it declares with `extern`, which write through pointers, and
// checks what its functions return.

#include <stdarg.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

uint32_t go(uint32_t x);
uint32_t go_raw(uint32_t x);
uint32_t loop(uint32_t n);
int32_t split(int32_t x);
int64_t first(int64_t x);
bool flip(bool b);
double halve(double x);
int32_t scan(int32_t x);
int32_t next(int32_t x);
uint8_t swap_call(uint8_t k);
uint8_t maybe(bool on);
uint64_t memory(uint64_t n);
int32_t listed(int32_t x);

typedef uint8_t (*step)(uint8_t);

void c_bump(uint32_t *x, uint8_t by) { *x += by; }
int32_t c_parts(int32_t x, uint8_t *lo, int16_t *hi) {
  *lo = (uint8_t)(x & 255);
  *hi = (int16_t)(x >> 8);
  return 7;
}
void c_store(int64_t *x, int64_t v) { *x = v; }
void c_negate(bool *b) { *b = !*b; }
void c_half(double *x) { *x /= 2; }
int32_t c_scan(int32_t n, ...) {
  va_list ap;
  va_start(ap, n);
  int32_t a = va_arg(ap, int32_t);
  *va_arg(ap, int16_t *) = (int16_t)(a - 1);
  va_end(ap);
  return n;
}
int32_t *c_cursor(int32_t *x) {
  static int32_t five = 5;
  *x += 10;
  return &five;
}
static uint8_t twice(uint8_t x) { return (uint8_t)(2 * x); }
void c_choose(step *f) { *f = twice; }
void c_toggle(step *f) { *f = *f ? NULL : twice; }
uint8_t *c_grab(uint64_t n, uint64_t *got) {
  static uint8_t bytes[64];
  *got = n + 1;
  return bytes;
}
// The bytes of the strings, by way of `pid`.
int32_t c_spawn(char *const *args, int32_t *pid, uint8_t last) {
  int32_t n = 0;
  for (; *args; ++args)
    for (const char *c = *args; *c; ++c)
      ++n;
  *pid = n;
  return last;
}

static int failures = 0;
#define EXPECT(got, want)                                                      \
  do {                                                                         \
    double g = (double)(got), w = (double)(want);                              \
    if (g != w) {                                                              \
      fprintf(stderr, "%s = %g, want %g\n", #got, g, w);                       \
      ++failures;                                                              \
    }                                                                          \
  } while (0)

int main(void) {
  EXPECT(go(3), 4);
  EXPECT(go_raw(3), 4);
  EXPECT(loop(1000), 1000);
  EXPECT(split(-2 * 256 + 17), -1983);
  EXPECT(first(-(1LL << 40)), -(1LL << 40));
  EXPECT(flip(true), 0);
  EXPECT(flip(false), 1);
  EXPECT(halve(3.0), 1.5);
  EXPECT(scan(-7), -8);
  EXPECT(next(4), 14);
  EXPECT(swap_call(21), 42);
  EXPECT(maybe(true), 0);
  EXPECT(maybe(false), 18);
  EXPECT(memory(8), 9);
  EXPECT(listed(50), 3);
  if (failures == 0)
    printf("ffi_inout: all passed\n");
  return failures != 0;
}
