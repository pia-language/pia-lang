// Runs disjoint_accesses.pia against C (#807), bit for bit: eliminate and
// blend at every row width up to 40 and every pair of rows, blend with
// k = i too, fold at every split up to 70, and sweep, whose calls of
// eliminate read rows earlier calls wrote, at every width up to 40.
// Buffers have guard values past their end.

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void eliminate(float *a, size_t na, size_t n, size_t k, size_t i, float f);
void blend(float *a, size_t na, size_t n, size_t k, size_t i, float f);
void fold(float *a, size_t na, size_t n, size_t m);
void sweep(float *a, size_t na, size_t n);

enum { MaxRow = 40, Max = MaxRow * MaxRow, Guard = 16 };

static int failures;

static float randomFloat(void) {
  float m = (float)rand() / (float)RAND_MAX - 0.5f;
  return m * (float)(1 << (rand() % 12));
}

static void fill(float *a, float *b, size_t n) {
  for (size_t i = 0; i < n + Guard; ++i)
    a[i] = b[i] = randomFloat();
}

static void compare(const char *what, const float *got, const float *want,
                    size_t n, size_t width) {
  if (memcmp(got, want, (n + Guard) * sizeof(float)) == 0)
    return;
  for (size_t i = 0; i < n + Guard; ++i)
    if (memcmp(&got[i], &want[i], sizeof(float)) != 0) {
      if (failures++ < 10)
        fprintf(stderr, "%s at width %zu: element %zu differs\n", what, width,
                i);
      return;
    }
}

static float got[Max + Guard], want[Max + Guard];

int main(void) {
  srand(807);
  for (size_t n = 1; n <= MaxRow; ++n)
    for (size_t i = 0; i < n; ++i)
      for (size_t k = 0; k <= i; ++k) {
        float f = randomFloat();
        if (k < i) {
          fill(got, want, n * n);
          eliminate(got, n * n, n, k, i, f);
          for (size_t j = 0; j < n; ++j)
            want[i * n + j] = want[i * n + j] - f * want[k * n + j];
          compare("eliminate", got, want, n * n, n);
        }
        fill(got, want, n * n);
        blend(got, n * n, n, k, i, f);
        for (size_t j = 0; j < n; ++j)
          want[i * n + j] = want[i * n + j] + f * want[k * n + j];
        compare("blend", got, want, n * n, n);
      }
  for (size_t n = 0; n <= 70; ++n)
    for (size_t m = 0; m <= n; ++m) {
      fill(got, want, n + m);
      fold(got, n + m, n, m);
      for (size_t j = 0; j < m; ++j)
        want[j] = want[j] + want[n + j];
      compare("fold", got, want, n + m, n);
    }
  for (size_t n = 1; n <= MaxRow; ++n) {
    fill(got, want, n * n);
    sweep(got, n * n, n);
    for (size_t k = 0; k < n; ++k)
      for (size_t i = k + 1; i < n; ++i)
        for (size_t j = 0; j < n; ++j)
          want[i * n + j] = want[i * n + j] - 0.5f * want[k * n + j];
    compare("sweep", got, want, n * n, n);
  }
  if (failures)
    fprintf(stderr, "%d failures\n", failures);
  return failures != 0;
}
