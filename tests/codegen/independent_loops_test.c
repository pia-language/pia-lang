// Runs independent_loops.pia against C (#806), bit for bit: scale_col at
// every width up to 40 and every column, strided at every count and
// stride that fit 200 elements, and shift at every length up to 70.
// Buffers have guard values past their end.

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void scale_col(float *a, size_t na, size_t n, size_t c, float f);
void strided(float *a, size_t na, size_t m, size_t s, float f);
void shift(float *a, size_t na, size_t m);

enum { MaxRow = 40, Max = MaxRow * MaxRow, Guard = 16 };

static int failures;
static float got[Max + Guard], want[Max + Guard];

static float randomFloat(void) {
  float m = (float)rand() / (float)RAND_MAX - 0.5f;
  return m * (float)(1 << (rand() % 12));
}

static void fill(size_t n) {
  for (size_t i = 0; i < n + Guard; ++i)
    got[i] = want[i] = randomFloat();
}

static void compare(const char *what, size_t n, size_t k) {
  if (memcmp(got, want, (n + Guard) * sizeof(float)) == 0)
    return;
  if (failures++ < 10)
    fprintf(stderr, "%s at %zu, %zu differs\n", what, n, k);
}

int main(void) {
  srand(806);
  for (size_t n = 1; n <= MaxRow; ++n)
    for (size_t c = 0; c < n; ++c) {
      float f = randomFloat();
      fill(n * n);
      scale_col(got, n * n, n, c, f);
      for (size_t j = 0; j < n; ++j)
        want[j * n + c] = want[j * n + c] * f;
      compare("scale_col", n, c);
    }
  for (size_t s = 1; s <= 20; ++s)
    for (size_t m = 0; m * s <= 200; ++m) {
      float f = randomFloat();
      fill(200);
      strided(got, 200, m, s, f);
      for (size_t i = 0; i < m; ++i)
        want[i * s] = want[i * s] * f;
      compare("strided", m, s);
    }
  for (size_t m = 0; m < 70; ++m) {
    fill(70);
    shift(got, 70, m);
    for (size_t i = 0; i < m; ++i)
      want[i] = want[i + 1];
    compare("shift", m, 0);
  }
  if (failures)
    fprintf(stderr, "%d failures\n", failures);
  return failures != 0;
}
