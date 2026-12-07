// Runs backedge_steps.pia against C (#1091): find over every array up to
// 12 elements for every key it holds and one it lacks, and probe from
// every start with every tag, over tables with empty slots, matching tags
// with other keys, and no empty slot at all.

#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

size_t find(const uint32_t *xs, size_t n, uint32_t x);
size_t probe(const uint8_t *tags, size_t nt, const uint32_t *ks, size_t nk,
             size_t b, uint8_t t, uint32_t x);

static size_t findC(const uint32_t *xs, size_t n, uint32_t x) {
  size_t i = 0;
  while (i < n && xs[i] != x)
    ++i;
  return i;
}

static size_t probeC(const uint8_t *tags, const uint32_t *ks, size_t n,
                     size_t b, uint8_t t, uint32_t x) {
  size_t i = b;
  while (i < n && tags[i] != 0 && !(tags[i] == t && ks[i] == x))
    ++i;
  return i;
}

enum { Max = 12 };

int main(void) {
  int failures = 0;
  uint32_t xs[Max];
  for (size_t n = 0; n <= Max; ++n) {
    for (size_t i = 0; i < n; ++i)
      xs[i] = (uint32_t)(i * 7 % 5);
    for (uint32_t x = 0; x <= 5; ++x) {
      size_t got = find(xs, n, x), want = findC(xs, n, x);
      if (got != want) {
        printf("find n=%zu x=%u: %zu, want %zu\n", n, x, got, want);
        ++failures;
      }
    }
  }
  uint8_t tags[Max];
  uint32_t ks[Max];
  for (unsigned shape = 0; shape < 64; ++shape) {
    for (size_t i = 0; i < Max; ++i) {
      // Every eleventh shape has no empty slot; the rest have some.
      tags[i] = (uint8_t)((shape % 11 == 0 || (i * 5 + shape) % 7)
                              ? 128 + (i + shape) % 3
                              : 0);
      ks[i] = (uint32_t)((i * 3 + shape) % 4);
    }
    for (size_t n = 0; n <= Max; ++n)
      for (size_t b = 0; b <= n; ++b)
        for (uint8_t t = 128; t < 131; ++t)
          for (uint32_t x = 0; x < 5; ++x) {
            size_t got = probe(tags, n, ks, n, b, t, x);
            size_t want = probeC(tags, ks, n, b, t, x);
            if (got != want) {
              printf("probe shape=%u n=%zu b=%zu t=%u x=%u: %zu, want %zu\n",
                     shape, n, b, t, x, got, want);
              ++failures;
            }
          }
  }
  if (failures)
    printf("%d failures\n", failures);
  return failures != 0;
}
