// Runs shared_state_run.pia on eight threads at once: no sale is lost.
#include <pthread.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

bool sell(uint32_t n);
uint64_t sold(void);
uint64_t rush(void);
uint64_t sales(void);
uint64_t at_till(uint32_t k);

enum { kThreads = 8, kSales = 200000 };

static void *shop(void *failed) {
  for (int i = 0; i < kSales; i++)
    if (!sell(2))
      *(int *)failed = 1;
  return 0;
}

static int expect(const char *what, uint64_t got, uint64_t want) {
  if (got == want)
    return 0;
  printf("%s: got %llu, want %llu\n", what, (unsigned long long)got,
         (unsigned long long)want);
  return 1;
}

int main(void) {
  pthread_t threads[kThreads];
  int failed[kThreads] = {0};
  for (int i = 0; i < kThreads; i++)
    if (pthread_create(&threads[i], 0, shop, &failed[i]))
      return 2;
  int wrong = 0;
  for (int i = 0; i < kThreads; i++) {
    pthread_join(threads[i], 0);
    wrong += failed[i];
  }
  const uint64_t all = (uint64_t)kThreads * kSales;
  wrong += expect("sold", sold(), 3 * all);
  wrong += expect("rush", rush(), 2 + 3 * all + 1);
  wrong += expect("sales", sales(), 5 + all);
  wrong += expect("at_till 2", at_till(2), all);
  wrong += expect("at_till 1", at_till(1), 0);
  return wrong != 0;
}
