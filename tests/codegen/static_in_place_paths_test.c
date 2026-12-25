// Runs static_in_place_paths.pia, compiled by piac --emit=obj, against the
// same program in C. Its record static goes to `bump` in place where every
// path stores it back (#1862), in `run`, and as a copy where one does not,
// in `copied`: either way every field must be what the C program leaves.

#include <stdint.h>
#include <stdio.h>

uint64_t run(uint64_t x, uint8_t d);
uint64_t copied(uint64_t x, uint8_t d);

struct acc {
  uint64_t w[10];
  uint64_t seen;
};

static struct acc bank = {{1, 2, 3, 4, 5, 6, 7, 8, 9, 10}, 0};

static uint64_t sat(uint64_t x, uint64_t y) {
  uint64_t r = x + y;
  return r < x ? UINT64_MAX : r;
}

static int bump(struct acc *q, uint64_t x, uint8_t d) {
  q->w[0] = sat(q->w[0], x);
  q->w[9] ^= x;
  q->w[4] = sat(q->w[4], q->w[0]);
  if (d > 0)
    return bump(q, x / 2, d - 1);
  q->seen = 3;
  return q->w[9] % 2 == 0;
}

static uint64_t spend(uint64_t x, uint8_t d) {
  if (bump(&bank, x, d))
    return 1;
  if (x > 1000)
    return 2;
  return bump(&bank, sat(x, 1), d) ? 3 : 4;
}

static uint64_t either(uint64_t x, uint8_t d) {
  if (bump(&bank, x, d))
    return 6;
  return bump(&bank, sat(x, 7), d) ? 7 : 5;
}

static uint64_t total(void) {
  uint64_t t = sat(bank.w[0], bank.w[4]);
  t = sat(t, bank.w[9]);
  t = sat(t, bank.w[1]);
  t = sat(t, bank.w[8]);
  return bank.seen == 3 ? sat(t, 100) : t;
}

static uint64_t model_run(uint64_t x, uint8_t d) {
  uint64_t a = spend(x, d);
  uint64_t b = either(sat(x, 3), d);
  uint64_t c = spend(sat(x, a), d);
  return (a + 10 * b + 100 * c) ^ total();
}

static uint64_t model_copied(uint64_t x, uint8_t d) {
  struct acc q = bank;
  if (bump(&q, x, d))
    bank = q;
  uint64_t before = bank.w[0];
  bump(&bank, sat(x, 2), d);
  return before ^ total();
}

static int check(const char *name, uint64_t x, uint8_t d, uint64_t got,
                 uint64_t want) {
  if (got == want)
    return 0;
  printf("%s(%llu, %u) = %llu, want %llu\n", name, (unsigned long long)x, d,
         (unsigned long long)got, (unsigned long long)want);
  return 1;
}

int main(void) {
  int bad = 0;
  // Small values, so that no count saturates and hides a lost write.
  for (uint64_t i = 0; i < 400; ++i) {
    uint64_t x = i * 2654435761u % 3000;
    uint8_t d = i % 7;
    uint64_t want = model_run(x, d);
    bad |= check("run", x, d, run(x, d), want);
    want = model_copied(x + 1, d);
    bad |= check("copied", x + 1, d, copied(x + 1, d), want);
  }
  return bad;
}
