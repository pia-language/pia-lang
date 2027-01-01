// Runs negative_bounds.pia (#888) against C over bounds on both sides of
// zero, at the edges of i16, and empty ranges.

#include <stdint.h>
#include <stdio.h>

int32_t span(int16_t lo, int16_t hi);
int32_t sum_from(int16_t lo, int16_t hi);
int32_t window(void);

static int failures;

static void check(int16_t lo, int16_t hi) {
  int32_t n = 0, s = 0;
  for (int32_t i = lo; i < hi; ++i) {
    ++n;
    s += i;
  }
  if (span(lo, hi) != n && failures++ < 10)
    fprintf(stderr, "span %d %d: %d, not %d\n", lo, hi, span(lo, hi), n);
  if (sum_from(lo, hi) != s && failures++ < 10)
    fprintf(stderr, "sum_from %d %d: %d, not %d\n", lo, hi, sum_from(lo, hi),
            s);
}

int main(void) {
  static const int16_t edges[] = {-32768, -32767, -300, -5,    -1,   0,
                                  1,      5,      300,  32766, 32767};
  enum { N = sizeof edges / sizeof edges[0] };
  for (int a = 0; a < N; ++a)
    for (int b = a; b < N; ++b)
      check(edges[a], edges[b]);
  // The sum of -200 to 2.
  if (window() != -20097 && failures++ < 10)
    fprintf(stderr, "window: %d, not -20097\n", window());
  if (failures)
    return 1;
  puts("ok");
  return 0;
}
