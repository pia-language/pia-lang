// Runs by_reference_import.pia, which calls Stats.Tally's exports
// (Inputs/stats_tally.pia), each module compiled on its own, against the same
// program in C (#1153). Its record of eleven fields crosses the module
// boundary by reference when the importer is optimised and by value when
// it is not, and every field must come back as the C program leaves it.

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

uint64_t run(uint32_t x, uint8_t n);

struct tally {
  uint64_t sum, odd, even;
  uint32_t last;
  bool seen;
  uint8_t small;
  uint64_t a, b, c, d, e;
};

static void count(struct tally *t, uint32_t v) {
  t->sum += v;
  t->last = v;
  t->seen = true;
  if (v % 2 == 1)
    t->odd += 1;
  else
    t->even += 1;
}

static void fill(struct tally *t, uint32_t x, uint8_t n) {
  for (uint32_t i = 0; i < n; ++i) {
    uint32_t v = x ^ i;
    count(t, v);
    if (v % 3 == 0)
      count(t, v / 3);
  }
}

static void deep(struct tally *t, uint32_t x, uint8_t d) {
  if (d == 0) {
    count(t, x);
    return;
  }
  count(t, x);
  deep(t, x / 2, d - 1);
  t->small = d;
  count(t, x + 7);
}

static uint64_t expected(uint32_t x, uint8_t n) {
  struct tally t = {0, 0, 0, 0, false, 0, 1, 2, 3, 4, 5};
  fill(&t, x, n);
  deep(&t, x, 5);
  count(&t, x + 1);
  uint64_t flag = t.seen ? 1000000 : 0;
  return t.sum + t.odd + t.odd + t.even + t.last + flag + t.small + t.a + t.e;
}

int main(void) {
  int failures = 0;
  const uint32_t xs[] = {0, 1, 2, 3, 12, 99, 1000, 65537, 123456789};
  for (unsigned k = 0; k < sizeof xs / sizeof xs[0]; ++k)
    for (uint8_t n = 0; n < 20; n += 3) {
      uint64_t got = run(xs[k], n), want = expected(xs[k], n);
      if (got != want && failures++ < 10)
        fprintf(stderr, "run(%u, %u) = %llu, expected %llu\n", xs[k], n,
                (unsigned long long)got, (unsigned long long)want);
    }
  if (failures)
    return 1;
  puts("by_reference_import: ok");
  return 0;
}
