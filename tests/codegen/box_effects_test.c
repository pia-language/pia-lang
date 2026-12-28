// Runs box_effects.pia, compiled by piac --emit=obj: two filters in a
// slice of boxes narrow the rows of a block, one after the other, through
// their descriptors, and one filter whose type is known does through its
// entry by name. The buffers the filters write are the caller's. `last`
// calls a requirement that takes the box after its other argument.

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

uint32_t run(uint32_t *lo, uint64_t lo_len, bool *od, uint64_t od_len,
             uint32_t *xs, uint64_t xs_len, bool *sel, uint64_t sel_len);
uint32_t known(uint32_t *lo, uint64_t lo_len, uint32_t *xs, uint64_t xs_len,
               bool *sel, uint64_t sel_len);
uint64_t last(uint32_t *lo, uint64_t lo_len, uint64_t a);

enum { N = 9 };

static int check(const char *what, const bool *got, const bool *want) {
  int failures = 0;
  for (int i = 0; i < N; ++i)
    if (got[i] != want[i]) {
      fprintf(stderr, "%s: row %d is %d\n", what, i, got[i]);
      ++failures;
    }
  return failures;
}

int main(void) {
  uint32_t xs[N] = {1, 2, 3, 40, 41, 5, 6, 7, 99};
  uint32_t lo[1] = {40};
  bool od[1] = {false};
  // One row past the block, which no filter may write.
  bool sel[N + 1] = {0};
  bool both[N] = {1, 0, 1, 0, 0, 1, 0, 1, 0};
  bool below[N] = {1, 1, 1, 0, 0, 1, 1, 1, 0};
  int failures = 0;
  uint32_t stages = run(lo, 1, od, 1, xs, N, sel, N);
  if (stages != 2) {
    fprintf(stderr, "run: expected 2 stages, got %u\n", stages);
    ++failures;
  }
  failures += check("run", sel, both);
  uint32_t one = known(lo, 1, xs, N, sel, N);
  if (one != 1) {
    fprintf(stderr, "known: expected 1, got %u\n", one);
    ++failures;
  }
  failures += check("known", sel, below);
  uint64_t twice = last(lo, 1, 21);
  if (twice != 42) {
    fprintf(stderr, "last: expected 42, got %llu\n", (unsigned long long)twice);
    ++failures;
  }
  if (sel[N]) {
    fprintf(stderr, "a filter wrote past the block\n");
    ++failures;
  }
  return failures;
}
