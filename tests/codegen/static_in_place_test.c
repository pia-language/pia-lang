// Runs static_in_place.pia, compiled by piac --emit=obj, against the same
// program in C. Its record static goes to `bump` in place, at the
// static's own address (#1376), and every field must come back as the C
// program leaves it, from one call of `run` to the next.

#include <stdint.h>
#include <stdio.h>

uint64_t run(uint64_t x, uint8_t d);

struct acc {
  uint64_t w[10];
  uint64_t seen;
};

static struct acc bank = {{1, 2, 3, 4, 5, 6, 7, 8, 9, 10}, 0};

static uint64_t sat(uint64_t x, uint64_t y) {
  uint64_t r = x + y;
  return r < x ? UINT64_MAX : r;
}

static void bump(struct acc *q, uint64_t x, uint8_t d) {
  q->w[0] = sat(q->w[0], x);
  q->w[9] ^= x;
  q->w[4] = sat(q->w[4], q->w[0]);
  if (d == 0)
    q->seen = 3;
  else
    bump(q, x / 2, d - 1);
}

static uint64_t model(uint64_t x, uint8_t d) {
  bump(&bank, x, d);
  bump(&bank, x, d);
  bump(&bank, sat(x, 1), d);
  bump(&bank, sat(x, 3), d);
  uint64_t t = sat(bank.w[0], bank.w[4]);
  t = sat(t, bank.w[9]);
  t = sat(t, bank.w[1]);
  t = sat(t, bank.w[8]);
  return bank.seen == 3 ? sat(t, 100) : t;
}

int main(void) {
  const uint64_t xs[] = {0, 1, 7, 1000, 123456789, UINT64_MAX - 5, 42};
  const uint8_t ds[] = {0, 3, 1, 5, 2, 4, 0};
  for (int i = 0; i < 7; ++i) {
    uint64_t want = model(xs[i], ds[i]);
    uint64_t got = run(xs[i], ds[i]);
    if (got != want) {
      printf("run(%llu, %u) = %llu, want %llu\n", (unsigned long long)xs[i],
             ds[i], (unsigned long long)got, (unsigned long long)want);
      return 1;
    }
  }
  return 0;
}
