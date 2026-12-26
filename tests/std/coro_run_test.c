// Runs Inputs/coro_run.pia (ADR 0119): coroutines on stacks of their own, each
// checked against the same values made by a loop, and cancelled at every point.

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>

uint64_t counted(uint64_t n, uint64_t most);
uint64_t tree(uint32_t n, uint64_t most);
uint64_t lending(uint64_t n);
uint64_t summing(uint64_t n);
uint64_t looped(uint64_t a);

static int failed;

static void check(const char *what, uint64_t at, uint64_t got, uint64_t want) {
  if (got == want)
    return;
  printf("%s %" PRIu64 ": got %" PRIu64 ", want %" PRIu64 "\n", what, at, got,
         want);
  failed = 1;
}

// What `drain` makes of `most` resumes of a coroutine that yields the n values
// from `first` up and ends with 7.
static uint64_t mixed(uint64_t first, uint64_t n, uint64_t most) {
  uint64_t t = 0;
  for (uint64_t i = 0; i < n && i < most; ++i)
    t = t * 31 + first + i;
  return most > n ? 7 * 1000000 + t : t;
}

int main(void) {
  for (uint64_t most = 0; most < 40; ++most) {
    check("counted", most, counted(30, most), mixed(0, 30, most));
    check("tree", most, tree(30, most), mixed(1, 30, most));
  }
  check("tree of", 0, tree(0, 10), mixed(1, 0, 10));
  check("tree of", 1023, tree(1023, 5000), mixed(1, 1023, 5000));

  for (uint64_t n = 0; n < 20; ++n) {
    uint64_t t = 0;
    for (uint64_t i = 0; i < n; ++i)
      for (int j = 0; j < 4; ++j)
        t = t * 31 + i;
    check("lending", n, lending(n), n * 1000000 + t);
  }

  // The i-th resume sends i: the sums 0, 1, 3, 6, ... are yielded.
  for (uint64_t n = 0; n < 20; ++n) {
    uint64_t t = 0, sum = 0;
    for (uint64_t i = 0; i < n; ++i) {
      t = t * 31 + sum;
      sum += i + 1;
    }
    check("summing", n, summing(n), sum * 1000000 + t);
  }
  for (uint64_t a = 0; a < 5; ++a)
    check("looped", a, looped(a),
          7 * UINT64_C(1000000) + (((a * 31 + 2) * 31 + 3) * 31 + 4) + 1);

  // Stacks and slots are given back: more coroutines than memory could hold.
  uint64_t sum = 0;
  for (int i = 0; i < 200000; ++i)
    sum += counted(10, 3);
  check("reused", 0, sum, 200000 * mixed(0, 10, 3));

  if (!failed)
    printf("ok\n");
  return failed;
}
