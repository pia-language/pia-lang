// Runs Inputs/coro_run.pia (ADR 0119): coroutines on stacks of their own, each
// checked against the same values made by a loop, and cancelled at every point.
// One calls back into this file, which must then be on the thread's own stack.

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>

uint64_t counted(uint64_t n, uint64_t most);
uint64_t tree(uint32_t n, uint64_t most);
uint64_t lending(uint64_t n);
uint64_t summing(uint64_t n);
uint64_t looped(uint64_t a);
uint64_t calling(uint64_t n, uint64_t most);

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

// Where the thread's own stack is, by a local of main.
static uintptr_t home;

// Uses a megabyte of stack, and runs coroutines of its own.
uint64_t hungry(uint64_t a, double x, uint64_t b, uint64_t c, uint64_t d,
                uint64_t e, uint64_t f, uint64_t g) {
  volatile uint8_t big[1 << 20];
  for (size_t i = 0; i < sizeof big; i += 512)
    big[i] = 1;
  uintptr_t here = (uintptr_t)big;
  check("on the thread's stack", a, here < home && home - here < (4u << 20), 1);
  check("called back", a, counted(5, 3), mixed(0, 5, 3));
  check("arguments", a, x == 0.5 && (uintptr_t)&x % sizeof x == 0, 1);
  return a + b + 2 * c + 3 * d + 4 * e + 5 * f + 6 * g + big[512] - 1;
}

int main(void) {
  volatile uint8_t mark = 0;
  home = (uintptr_t)&mark;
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

  // Each adds 1 + 4 + 9 + 16 + 25 + 36 = 91, the inner coroutine's and the
  // outer one's.
  for (uint64_t n = 0; n < 8; ++n)
    for (uint64_t most = 0; most < 10; ++most) {
      uint64_t t = 0;
      for (uint64_t i = 0; i < n && i < most; ++i)
        t = t * 31 + i + 182;
      check("calling", n * 100 + most, calling(n, most),
            most > n ? 291 * UINT64_C(1000000) + t : t);
    }

  // Stacks and slots are given back: more coroutines than memory could hold.
  uint64_t sum = 0;
  for (int i = 0; i < 200000; ++i)
    sum += counted(10, 3);
  check("reused", 0, sum, 200000 * mixed(0, 10, 3));

  if (!failed)
    printf("ok\n");
  return failed;
}
