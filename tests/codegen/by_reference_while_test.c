// Runs by_reference_while.pia, compiled by piac --emit=obj, against the same
// program in C. Its record of twelve words goes by reference to `settle`,
// whose `while` loop calls `pop`, and to `scan`, which reads it through a
// `borrowed` accessor (#1119), and to `churn`, whose nested loops read it
// from its block (#1153), and every field must come back as the C
// program leaves it.

#include <stdint.h>
#include <stdio.h>

uint64_t run(uint64_t x, uint8_t n);

struct book {
  uint64_t n, top, sum, a, b, c, d, e, f, g, h, i;
};

static uint64_t sat(uint64_t x, uint64_t y) {
  uint64_t r = x + y;
  return r < x ? UINT64_MAX : r;
}

static uint64_t peek(const struct book *k) { return k->top % 7; }

static void pop(struct book *k, uint8_t d) {
  if (d == 0) {
    k->n -= 1;
    k->top /= 2;
    return;
  }
  k->sum = sat(k->sum, 1);
  pop(k, d - 1);
}

static void push(struct book *k, uint64_t v, uint8_t d) {
  if (d == 0) {
    k->n = sat(k->n, 1);
    k->top = v;
    k->a = sat(k->a, v);
    return;
  }
  k->i = sat(k->i, 1);
  push(k, v, d - 1);
}

static uint64_t settle(struct book *k, uint64_t v, uint8_t d) {
  while (k->n > 0 && peek(k) != 3)
    pop(k, 1);
  push(k, v, 1);
  if (d == 0)
    return k->top;
  uint64_t r = settle(k, v / 3, d - 1);
  return sat(r, k->sum);
}

static uint64_t scan(struct book *k, uint8_t m, uint8_t d) {
  uint64_t t = 0;
  for (uint8_t j = 0; j < m; ++j) {
    t = sat(t, peek(k));
    if (k->n > 0)
      pop(k, 1);
  }
  if (d == 0)
    return t;
  uint64_t r = scan(k, m, d - 1);
  return sat(sat(r, t), k->n);
}

static uint64_t churn(struct book *k, uint8_t m, uint8_t d) {
  for (uint8_t p = 0; p < m; ++p)
    for (uint8_t j = 0; j < m; ++j) {
      if (k->n > 2) {
        pop(k, m % 2);
        pop(k, m % 3);
      } else if (k->top % 2 == 0) {
        push(k, sat(k->top, 5), m % 2);
      } else {
        push(k, sat(k->sum, 3), m % 3);
      }
    }
  if (d == 0)
    return sat(k->a, k->top);
  uint64_t r = churn(k, m, d - 1);
  return sat(r, k->sum);
}
static uint64_t expected(uint64_t x, uint8_t n) {
  struct book k = {x % 4,     sat(x, 2),  sat(x, 3),  sat(x, 4),
                   sat(x, 5), sat(x, 6),  sat(x, 7),  sat(x, 8),
                   sat(x, 9), sat(x, 10), sat(x, 11), sat(x, 12)};
  uint64_t acc = 0;
  for (uint8_t j = 0; j < n; ++j) {
    acc = sat(acc, settle(&k, sat(x, j), 2));
    acc = sat(acc, scan(&k, 3, n));
    acc = sat(acc, churn(&k, n % 5, n % 3));
  }
  uint64_t fields[] = {k.n, k.top, k.sum, k.a, k.b, k.i};
  for (unsigned f = 0; f < sizeof fields / sizeof fields[0]; ++f)
    acc = sat(acc, fields[f]);
  return acc;
}

int main(void) {
  int failures = 0;
  const uint64_t xs[] = {0,  1,    2,     3,         12,
                         99, 1000, 65537, 123456789, UINT64_MAX - 3};
  for (unsigned k = 0; k < sizeof xs / sizeof xs[0]; ++k)
    for (uint8_t n = 0; n < 40; n += 3) {
      uint64_t got = run(xs[k], n), want = expected(xs[k], n);
      if (got != want && failures++ < 10)
        fprintf(stderr, "run(%llu, %u) = %llu, expected %llu\n",
                (unsigned long long)xs[k], n, (unsigned long long)got,
                (unsigned long long)want);
    }
  if (failures)
    return 1;
  puts("by_reference_while: ok");
  return 0;
}
