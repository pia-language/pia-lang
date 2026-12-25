// The litmus battery of tests/memory, run on the machine (ADR 0102, section
// 7). battery.py makes each test's threads into Pia functions, compiled by
// piac as any program is, and a table of what each model says of its
// outcome. The threads of a test run at once over many copies of its cells,
// and no copy may end with an outcome that the language's model, RC11, or
// the model of this machine, x86-TSO or Armv8, forbids. One that does means
// that a model is wrong, or that piac compiles an access to weaker
// instructions than the model has.
//
// An outcome a model allows need not show, so how often each did is printed
// and not checked. LITMUS_MS is how long each test runs, 100 ms if unset.

#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAX_THREADS 4
#define MAX_CELLS 4
#define COPIES 512u
// Each cell has a cache line of its own on every target (at most 128 bytes),
// and the next-line prefetcher's too.
#define STRIDE 64u

struct test {
  const char *name;
  int threads, cells;
  uint64_t (*run[MAX_THREADS])(uint32_t *const *);
  int (*seen)(const uint64_t *, const uint32_t *);
  int rc11, tso, armv8; // whether each model forbids the outcome
};

#include "tests/memory/hardware/battery.h"

static _Alignas(256) uint32_t cells[COPIES * MAX_CELLS * STRIDE];
static uint64_t results[MAX_THREADS][COPIES];

static const struct test *now;
static atomic_int arrived, stop;
static atomic_uint phase;

// Every thread of the test waits for the others: a spin, so that they leave
// together, which gives up its core when there are too few.
static void meet(void) {
  unsigned p = atomic_load(&phase);
  if (atomic_fetch_add(&arrived, 1) + 1 == now->threads) {
    atomic_store(&arrived, 0);
    atomic_store(&phase, p + 1);
    return;
  }
  for (unsigned spins = 0; atomic_load(&phase) == p; ++spins)
    if (spins > 2000)
      sched_yield();
}

static void batch(int t, uint32_t *seed) {
  // A start that is a little off each time brings different accesses
  // together.
  *seed = *seed * 1664525u + 1013904223u;
  for (volatile uint32_t d = (*seed >> 24) * (uint32_t)t; d > 0; --d)
    ;
  for (uint32_t i = 0; i < COPIES; ++i) {
    uint32_t *m[MAX_CELLS];
    for (int c = 0; c < now->cells; ++c)
      m[c] = &cells[(i * MAX_CELLS + (uint32_t)c) * STRIDE];
    results[t][i] = now->run[t](m);
  }
}

static void *other(void *arg) {
  int t = (int)(intptr_t)arg;
  uint32_t seed = 12345u + (uint32_t)t;
  for (;;) {
    meet();
    if (atomic_load(&stop))
      return NULL;
    batch(t, &seed);
    meet();
  }
}

static double seconds(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

// How many copies ended with the test's outcome, of `*ran`.
static uint64_t run(const struct test *test, double budget, uint64_t *ran) {
  pthread_t threads[MAX_THREADS];
  uint32_t seed = 1;
  uint64_t seen = 0;
  now = test;
  atomic_store(&stop, 0);
  for (int t = 1; t < test->threads; ++t)
    if (pthread_create(&threads[t], NULL, other, (void *)(intptr_t)t)) {
      perror("pthread_create");
      exit(1);
    }
  *ran = 0;
  for (double end = seconds() + budget; *ran == 0 || seconds() < end;) {
    memset(cells, 0, sizeof cells);
    meet();
    batch(0, &seed);
    meet();
    for (uint32_t i = 0; i < COPIES; ++i) {
      uint64_t r[MAX_THREADS] = {0};
      uint32_t m[MAX_CELLS];
      for (int t = 0; t < test->threads; ++t)
        r[t] = results[t][i];
      for (int c = 0; c < test->cells; ++c)
        m[c] = cells[(i * MAX_CELLS + (uint32_t)c) * STRIDE];
      seen += test->seen(r, m) != 0;
    }
    *ran += COPIES;
  }
  atomic_store(&stop, 1);
  meet();
  for (int t = 1; t < test->threads; ++t)
    pthread_join(threads[t], NULL);
  return seen;
}

int main(void) {
#if defined(__x86_64__)
  const char *machine = "x86-TSO";
#else
  const char *machine = "Armv8";
#endif
  const char *ms = getenv("LITMUS_MS");
  double budget = (ms ? atof(ms) : 100.0) / 1000.0;
  int bad = 0;
  for (size_t i = 0; i < sizeof battery / sizeof battery[0]; ++i) {
    const struct test *t = &battery[i];
#if defined(__x86_64__)
    int hardware = t->tso;
#else
    int hardware = t->armv8;
#endif
    uint64_t ran, seen = run(t, budget, &ran);
    const char *verdict = t->rc11    ? "RC11 forbids it"
                          : hardware ? machine
                                     : "allowed";
    printf("%-16s %9llu of %llu (%s%s)\n", t->name, (unsigned long long)seen,
           (unsigned long long)ran, verdict,
           !t->rc11 && hardware ? " forbids it" : "");
    if (seen && (t->rc11 || hardware)) {
      printf("  FAILED: this machine showed an outcome that %s forbids\n",
             t->rc11 ? "RC11" : machine);
      bad = 1;
    }
  }
  return bad;
}
