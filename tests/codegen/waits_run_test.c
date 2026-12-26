// waits_run.pia against the same sums, and the stops counted by hand.
#include <stdint.h>
#include <stdio.h>

uint32_t ran(uint32_t n);
uint32_t summed(uint32_t n);
uint64_t stops(uint32_t n);
uint64_t branch(uint32_t n);
uint64_t table(uint32_t n, uint32_t m);
uint64_t climb(uint32_t n);
uint64_t told(uint32_t n);
uint64_t turns(uint32_t n, uint32_t m);
uint32_t filled(uint32_t n);
uint32_t swapped(uint32_t n);

// What `say` tells: how often, and each number in order.
static uint64_t tells, heard;
void tell(uint32_t k) {
  ++tells;
  heard = heard * 31 + k;
}

static int bad;
static void check(const char *what, uint64_t got, uint64_t want) {
  if (got == want)
    return;
  if (++bad < 10)
    printf("%s: got %llu, want %llu\n", what, (unsigned long long)got,
           (unsigned long long)want);
}

// How often some_wait(n) stops, and what it ends with.
static uint64_t some_wait(uint32_t n, uint64_t *stopped) {
  if (n % 2 == 0)
    return n;
  *stopped += 2;
  if ((n + 1) % 4 == 0)
    return n + 1;
  *stopped += 2;
  return n + 2;
}

// What `two` in waits_run.pia ends with.
static uint32_t two(uint32_t n) {
  uint32_t a[4] = {n, 2, 3, 4}, b[4] = {n + 1, 6, 7, 8};
  for (uint32_t i = 0; i < n; ++i) {
    uint32_t t = b[1];
    b[1] = a[1] / 2 + 3;
    a[1] = t;
  }
  return 9 + b[1] + b[0] + 4 + 8;
}

int main(void) {
  // A task that stops k times is resumed k + 1 times: making it runs nothing.
  for (uint32_t n = 0; n < 100; ++n)
    check("ran", ran(n), n + 1);
  for (uint32_t n = 0; n < 100; ++n) {
    check("filled", filled(n), n / 2 + 10 + (n + 1) / 2 + 10 + 10);
    check("swapped", swapped(n), two(n));
  }
  for (uint32_t n = 0; n <= 50; ++n) {
    uint64_t sum = n * (n + 1) / 2;
    check("summed", summed(n), sum);
    check("stops", stops(n), sum * 1000 + 2 * n + 1);
    uint64_t stopped = 0;
    uint64_t v = some_wait(n, &stopped);
    check("branch", branch(n), v * 1000 + stopped + 1);
    tells = heard = 0;
    check("told", told(n), n + n / 2 + 1);
    uint64_t got = heard;
    check("tells", tells, n + n / 2 + 2);
    heard = 0;
    for (uint32_t i = 0; i < n; ++i)
      tell(i);
    tell(1000);
    for (uint32_t i = 0; i < n / 2; ++i)
      tell(i);
    tell(1000);
    check("heard", got, heard);
    uint64_t k = n == 0 ? 0 : n - 1;
    check("climb", climb(n), k * 1000 + 2 * (k + 1) + 1);
    for (uint32_t m = 0; m <= 50; ++m) {
      uint64_t most = n > m ? n : m;
      check("turns", turns(n, m), 2 * most + 1 + sum + m * (m + 1) / 2);
    }
  }
  for (uint32_t n = 0; n <= 20; ++n)
    for (uint32_t m = 0; m <= 20; ++m) {
      uint64_t stopped = 0, sum = 0;
      for (uint32_t i = 0; i < n; ++i)
        for (uint32_t j = 0; j < m; ++j)
          sum += some_wait(j, &stopped);
      check("table", table(n, m), sum * 1000 + stopped + 1);
    }
  return bad != 0;
}
