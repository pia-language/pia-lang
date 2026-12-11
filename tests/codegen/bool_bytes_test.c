// Runs bool_bytes.pia against C (#1263) at every length up to 300, so each
// function's whole vectors, remainder and empty case all run. A [bool] is
// one byte per element, as C's bool is: every element must be written and
// read, and the guard bytes past the end left alone.

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

void reset(bool *xs, size_t n);
void fill_true(bool *xs, size_t n);
void negate(const bool *xs, size_t n, bool *dst, size_t m);
void above(const int32_t *xs, size_t n, int32_t k, bool *dst, size_t m);
void pick(const bool *flags, size_t n, const int32_t *a, size_t na,
          const int32_t *b, size_t nb, int32_t *dst, size_t m);
size_t count(const bool *xs, size_t n);
bool flag(size_t i);

enum { Max = 300, Guard = 16 };

static int failures;

static void fail(const char *what, size_t n, size_t i) {
  if (failures++ < 20)
    fprintf(stderr, "%s at length %zu: element %zu is wrong\n", what, n, i);
}

// Guard bytes past the end hold 0x5a, which no bool store writes.
static void guard(void *p, size_t bytes) {
  unsigned char *b = p;
  for (size_t i = 0; i < Guard; ++i)
    b[bytes + i] = 0x5a;
}

static void checkGuard(const char *what, const void *p, size_t bytes,
                       size_t n) {
  const unsigned char *b = p;
  for (size_t i = 0; i < Guard; ++i)
    if (b[bytes + i] != 0x5a)
      fail(what, n, bytes + i);
}

int main(void) {
  static bool xs[Max + Guard], dst[Max + Guard];
  static int32_t is[Max + Guard], a[Max + Guard], b[Max + Guard],
      out[Max + Guard];
  srand(1263);
  for (size_t n = 0; n <= Max; ++n) {
    for (size_t i = 0; i < n; ++i)
      xs[i] = true;
    guard(xs, n);
    reset(xs, n);
    for (size_t i = 0; i < n; ++i)
      if (xs[i])
        fail("reset", n, i);
    checkGuard("reset", xs, n, n);

    fill_true(xs, n);
    for (size_t i = 0; i < n; ++i)
      if (!xs[i])
        fail("fill_true", n, i);
    checkGuard("fill_true", xs, n, n);

    size_t trues = 0;
    for (size_t i = 0; i < n; ++i) {
      xs[i] = rand() % 3 == 0;
      trues += xs[i];
      is[i] = rand() % 200 - 100;
      a[i] = rand();
      b[i] = -rand();
    }
    guard(dst, n);
    negate(xs, n, dst, n);
    for (size_t i = 0; i < n; ++i)
      if (dst[i] != !xs[i])
        fail("negate", n, i);
    checkGuard("negate", dst, n, n);

    guard(dst, n);
    above(is, n, 7, dst, n);
    for (size_t i = 0; i < n; ++i)
      if (dst[i] != (is[i] > 7))
        fail("above", n, i);
    checkGuard("above", dst, n, n);

    guard(out, n * sizeof(int32_t));
    pick(xs, n, a, n, b, n, out, n);
    for (size_t i = 0; i < n; ++i)
      if (out[i] != (xs[i] ? a[i] : b[i]))
        fail("pick", n, i);
    checkGuard("pick", out, n * sizeof(int32_t), n);

    if (count(xs, n) != trues)
      fail("count", n, 0);
  }
  // A constant array of bools, as a global of bytes.
  static const bool flags[4] = {true, false, true, true};
  for (size_t i = 0; i < 4; ++i)
    if (flag(i) != flags[i])
      fail("flag", 4, i);
  if (failures) {
    fprintf(stderr, "%d failures\n", failures);
    return 1;
  }
  printf("bool_bytes: every length up to %d matches C\n", Max);
  return 0;
}
