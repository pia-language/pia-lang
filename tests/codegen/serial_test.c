// Calls serial_run.pia's and serial_other_run.pia's functions from several
// threads at once. Each C function they reach is wrong if two calls overlap:
// it leaves the processor between reading its state and writing it.
#include <pthread.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>

uint32_t bump_pia(uint32_t by);
uint32_t bump_deep(uint32_t by);
uint32_t bump_other(uint32_t by);
int32_t last_pia(int32_t x);
uint32_t split_pia(uint32_t x);
uint32_t nested_pia(uint32_t by);

// Volatile, so that each read and write below is one.
static volatile uint32_t count, inside, overlaps;
static int32_t last;

static void begin(void) {
  if (inside)
    ++overlaps;
  inside = 1;
  sched_yield();
}

static void end(void) { inside = 0; }

uint32_t c_bump(uint32_t by) {
  begin();
  uint32_t was = count;
  sched_yield();
  count = was + by;
  end();
  return was;
}

int32_t *c_last(int32_t x) {
  begin();
  last = x;
  sched_yield();
  end();
  return &last;
}

void c_split(uint32_t x, uint16_t *low, uint16_t *high) {
  begin();
  *low = (uint16_t)x;
  *high = (uint16_t)(x >> 16);
  end();
}

uint32_t c_nested(uint32_t by, uint32_t (*f)(uint32_t)) {
  begin();
  end();
  uint32_t was = f(by);
  // The lock is still held after the inner call gave it back.
  begin();
  end();
  return was;
}

enum { kThreads = 4, kRounds = 5000 };

static void *run(void *arg) {
  uint32_t me = (uint32_t)(uintptr_t)arg;
  uintptr_t wrong = 0;
  for (uint32_t i = 0; i < kRounds; ++i) {
    bump_pia(1);
    bump_deep(1);
    bump_other(1);
    nested_pia(1);
    int32_t mine = (int32_t)(me * kRounds + i);
    wrong += last_pia(mine) != mine;
    uint32_t x = me * 0x01010101u + i * 0x10001u;
    wrong += split_pia(x) != x;
  }
  return (void *)wrong;
}

int main(void) {
  pthread_t threads[kThreads];
  for (uintptr_t i = 0; i < kThreads; ++i)
    if (pthread_create(&threads[i], NULL, run, (void *)i))
      return 1;
  uintptr_t wrong = 0;
  for (int i = 0; i < kThreads; ++i) {
    void *w;
    pthread_join(threads[i], &w);
    wrong += (uintptr_t)w;
  }
  if (wrong || overlaps || count != 4u * kThreads * kRounds) {
    printf("%lu wrong results, %u overlaps, count %u\n", (unsigned long)wrong,
           overlaps, count);
    return 1;
  }
  return 0;
}
