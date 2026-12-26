// generators_run.pia against the same sequences made by plain loops.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

uint64_t h_nested(uint32_t n, uint32_t m);
uint64_t h_mixed(uint32_t n, double start);
uint64_t h_evens(const uint32_t *xs, size_t len);
uint64_t h_collatz(uint32_t n, uint32_t fuel);
uint64_t walked(uint32_t n, uint32_t m);
uint64_t halted(const uint32_t *xs, size_t len, uint32_t limit);
uint64_t how_many(const uint32_t *xs, size_t len);
uint64_t kinds(uint8_t n);
uint64_t h_rows(const uint8_t *img, uint64_t len, uint64_t w, uint64_t h);
uint32_t generic_sum(const uint32_t *xs, size_t nx, uint32_t n);
uint64_t row_bytes(const uint8_t *xs, size_t nx);
uint32_t from_arrays(uint32_t n);
uint32_t arrays_twice(uint32_t n);
uint64_t thirds(uint32_t n);
uint32_t spec_field(uint32_t n);
uint32_t zip_sum(const uint32_t *xs, size_t nx, const uint32_t *ys, size_t ny);
uint64_t suffixes(const uint8_t *img, uint64_t len);

static uint64_t h;
static void put(uint64_t v) { h = (h % 1000000007) * 31 + v; }

static int bad;
static void check(const char *what, uint64_t got, uint64_t want) {
  if (got == want)
    return;
  if (++bad < 10)
    printf("%s: got %llu, want %llu\n", what, (unsigned long long)got,
           (unsigned long long)want);
}

// The stages of `walked`, one value at a time.
static uint32_t kept, given;
static void stage(uint32_t v) {
  if (v % 3 == 0)
    return;
  if (kept++ < 1 || given >= 40)
    return;
  put(v / 2 + given % 1000);
  ++given;
}

int main(void) {
  for (uint32_t n = 0; n <= 50; ++n)
    for (uint32_t m = 0; m <= 50; m += 7) {
      h = 17;
      for (uint32_t i = 0; i < n; ++i) {
        put(1000 + i);
        for (uint32_t j = 0; j < m; j += 2)
          put(i * 100 + j);
      }
      put(7);
      check("nested", h_nested(n, m), h);
      h = 17;
      kept = given = 0;
      for (uint32_t i = 0; i < n; ++i) {
        stage(1000 + i);
        for (uint32_t j = 0; j < m; j += 2)
          stage(i * 100 + j);
      }
      stage(7);
      check("walked", walked(n, m), h);
    }

  for (uint32_t n = 0; n <= 50; ++n)
    for (double start = -3; start < 4; start += 0.75) {
      h = 17;
      double w = start;
      for (uint32_t i = 0; i < n; ++i, w += 0.5)
        put(i + (i % 2 ? 1000 : 0) + (w > 3.0 ? 70 : 0));
      check("mixed", h_mixed(n, start), h);
    }

  uint32_t xs[200];
  for (int t = 0; t < 300; ++t) {
    size_t n = (size_t)rand() % 200;
    uint64_t count = 0;
    h = 17;
    for (size_t i = 0; i < n; ++i) {
      xs[i] = (uint32_t)rand() % 1000;
      if (xs[i] % 2 == 0) {
        put(xs[i]);
        ++count;
      }
    }
    check("evens", h_evens(xs, n), h);
    check("how_many", how_many(xs, n), count);
    h = 17;
    for (size_t i = 0; i < n; ++i)
      if (xs[i] % 2 == 0) {
        if (xs[i] >= 900)
          break;
        put(xs[i]);
      }
    check("halted", halted(xs, n, 900), h);
  }

  for (uint32_t n = 0; n < 3000; ++n)
    for (uint32_t fuel = 0; fuel <= 1000; fuel += 333) {
      h = 17;
      uint32_t k = n;
      for (uint32_t f = fuel; f > 0 && k > 1; --f) {
        put(k);
        k = k % 2 == 0 ? k / 2 : k < 1000000 ? 3 * k + 1 : 1;
      }
      check("collatz", h_collatz(n, fuel), h);
    }

  for (uint32_t n = 0; n < 256; ++n)
    check("kinds", kinds((uint8_t)n), n + 10 * n + 5);

  static uint8_t img[64 * 64];
  for (size_t i = 0; i < sizeof img; ++i)
    img[i] = (uint8_t)(i * 31 + 7);
  for (uint64_t w = 0; w <= 64; w += 8)
    for (uint64_t rows = 0; rows <= 64; rows += 16) {
      uint64_t t = 0, sum = 0;
      for (size_t i = 0; i < w * rows; ++i) {
        t = (t % 1000) * 3 + img[i];
        sum += (uint64_t)img[i] * (i % 1000);
      }
      check("rows", h_rows(img, w * rows, w, rows), t);
      if (w * rows > 0)
        check("suffixes", suffixes(img, w * rows), sum);
    }

  static uint32_t a[64], b[64];
  for (uint32_t i = 0; i < 64; ++i) {
    a[i] = i * 7919;
    b[i] = i * 104729 + 1;
  }
  for (size_t n = 0; n <= 64; ++n) {
    uint32_t t = 0;
    for (size_t i = 0; i < n; ++i) {
      t = (t % 1000) * 3 + a[i] % 1000;
      t = (t % 1000) * 3 + b[i] % 1000;
    }
    check("zip_sum", zip_sum(a, n, b, n), t);
  }

  for (size_t n = 0; n <= 64; ++n) {
    uint32_t t = 0, m = (uint32_t)n;
    for (size_t i = 0; i < 2 * n; ++i)
      t = (t % 1000) * 3 + a[i / 2] % 1000;
    t = (t % 1000) * 3 + m % 1000;
    uint32_t p[5] = {m + 11, m + 11, m + 1, m + 1, 7 + 11};
    for (size_t i = 0; i < 5; ++i)
      t = (t % 1000) * 3 + p[i];
    check("generic_sum", generic_sum(a, n, m), t);
  }
  {
    size_t from[5] = {0, 1, 8, 8, 0}, to[5] = {1, 8, 8, 64, 64};
    uint64_t t = 0;
    for (size_t k = 0; k < 9; ++k)
      for (size_t i = from[k / 2]; i < to[k / 2]; ++i)
        t = (t % 1000) * 3 + img[i];
    check("row_bytes", row_bytes(img, 64), t);
  }
  for (uint32_t n = 0; n <= 99; ++n) {
    uint64_t t = 0, b = 1;
    for (uint32_t i = 0; i < n; ++i) {
      if (i % 3 == 0)
        t = (t % 1000) * 3 + b;
      b += i + 1;
    }
    check("thirds", thirds(n), t);
  }

  for (uint32_t n = 0; n < 5000; ++n) {
    uint32_t x = n % 1000, y = (n / 2 + 2) % 1000, t = x * 3 + y;
    check("from_arrays", from_arrays(n), t);
    t = (t % 1000) * 3 + x;
    if (n > 0)
      check("spec_field", spec_field(n), x * 3 + (n - 1) % 1000);
    check("arrays_twice", arrays_twice(n), (t % 1000) * 3 + y);
  }
  return bad != 0;
}
