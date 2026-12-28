// Runs foreign_slices.pia: a C pointer returned through `@length(n)` becomes
// a slice of n bytes, and a null pointer becomes an empty slice.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

uint64_t run(uint32_t n, uint8_t v);
uint64_t words(uint32_t n);
uint64_t skewed(uint32_t n);
uint64_t leases(uint32_t n);
uint64_t shorts(uint32_t n);
uint64_t nests(uint32_t n);
uint64_t picks(uint32_t n);

static void *last;

// malloc, refusing more than 1 MiB so the Pia side sees a null pointer.
// The bytes are junk, which a cast to leases must not read as slices.
void *test_take(uint64_t n) {
  if (n > (1u << 20))
    return NULL;
  last = malloc(n ? n : 1);
  memset(last, 0xa5, n ? n : 1);
  return last;
}

static int check(uint32_t n, uint8_t v, uint64_t want) {
  uint64_t got = run(n, v);
  free(last);
  last = NULL;
  if (got == want)
    return 0;
  fprintf(stderr, "run(%llu, %u) = %llu, want %llu\n", (unsigned long long)n,
          (unsigned)v, (unsigned long long)got, (unsigned long long)want);
  return 1;
}

int main(void) {
  int bad = 0;
  bad |= check(0, 7, 0);
  bad |= check(1, 7, 7);
  bad |= check(4096, 255, 4096ull * 255);
  bad |= check(1u << 20, 3, (1ull << 20) * 3);
  bad |= check(2u << 20, 3, 999999999);
  for (uint32_t n = 0; n <= 4096; n += 1024) {
    uint64_t got = words(n), want = (uint64_t)n * (n ? n - 1 : 0) / 2;
    free(last);
    last = NULL;
    if (got != want) {
      fprintf(stderr, "words(%u) = %llu, want %llu\n", n,
              (unsigned long long)got, (unsigned long long)want);
      bad = 1;
    }
  }
  uint64_t got = skewed(64);
  free(last);
  last = NULL;
  if (got != 0) {
    fprintf(stderr, "skewed(64) = %llu, want 0\n", (unsigned long long)got);
    bad = 1;
  }
  for (uint32_t n = 1; n <= 4096; n *= 4) {
    got = leases(n);
    if (got != (uint64_t)n * 1000 + 42) {
      fprintf(stderr, "leases(%u) = %llu, want %llu\n", n,
              (unsigned long long)got, (unsigned long long)n * 1000 + 42);
      bad = 1;
    }
  }
  // Short strings and leases of words (#1325); test_take's blocks leak
  // here, as leases' do above.
  for (uint32_t n = 1; n <= 4096; n *= 4) {
    got = shorts(n);
    if (got != (uint64_t)n * 1000 + 72) {
      fprintf(stderr, "shorts(%u) = %llu, want %llu\n", n,
              (unsigned long long)got, (unsigned long long)n * 1000 + 72);
      bad = 1;
    }
    got = picks(n);
    if (got != (uint64_t)n * 1000 + 1) {
      fprintf(stderr, "picks(%u) = %llu, want %llu\n", n,
              (unsigned long long)got, (unsigned long long)n * 1000 + 1);
      bad = 1;
    }
    got = nests(n);
    if (got != (uint64_t)n * 1000 + 79) {
      fprintf(stderr, "nests(%u) = %llu, want %llu\n", n,
              (unsigned long long)got, (unsigned long long)n * 1000 + 79);
      bad = 1;
    }
  }
  return bad;
}
