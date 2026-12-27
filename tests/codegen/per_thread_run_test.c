// tests/codegen/per_thread_run.pia, on threads that C started: each has its
// own state, a thread that ends leaves its state to the next one, and there
// is no end to how many run one after another.
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>

uint64_t pt_add(uint32_t n);
uint64_t pt_sum(uint8_t x);
uint64_t pt_all(uint32_t n);
uint64_t pt_first(uint8_t x);

enum { kThreads = 32, kSteps = 20000 };

static atomic_int running;

static void *work(void *arg) {
  uint32_t n = (uint32_t)(uintptr_t)arg;
  uint64_t before = pt_add(0);
  atomic_fetch_add(&running, 1);
  while (atomic_load(&running) < kThreads)
    sched_yield();
  uint64_t last = before;
  for (int i = 0; i < kSteps; ++i) {
    uint64_t now = pt_add(n);
    if (now != last + n)
      return (void *)1;
    last = now;
    pt_all(1);
  }
  if (pt_first(0) != 5)
    return (void *)1;
  return (void *)(uintptr_t)(last != before + (uint64_t)kSteps * n);
}

static void *once(void *arg) {
  (void)arg;
  return (void *)(uintptr_t)pt_add(1);
}

int main(void) {
  int bad = 0;
  if (pt_add(1) != 8 || pt_sum(0) != 1) {
    puts("the first thread's state does not start as its initial value");
    bad = 1;
  }
  pthread_t threads[kThreads];
  for (int round = 0; round < 3; ++round) {
    atomic_store(&running, 0);
    for (int i = 0; i < kThreads; ++i)
      pthread_create(&threads[i], 0, work, (void *)(uintptr_t)(i + 1));
    for (int i = 0; i < kThreads; ++i) {
      void *r;
      pthread_join(threads[i], &r);
      if (r) {
        printf("round %d: thread %d saw another's state\n", round, i);
        bad = 1;
      }
    }
  }
  if (pt_all(0) != 3u * kThreads * kSteps) {
    puts("a state that is not @per_thread did not count for every thread");
    bad = 1;
  }
  // Each gives its place back, so the next one goes on from what it left.
  uint64_t last = 0;
  for (int i = 0; i < 3000; ++i) {
    void *r;
    pthread_create(&threads[0], 0, once, 0);
    pthread_join(threads[0], &r);
    if (i && (uint64_t)(uintptr_t)r != last + 1) {
      printf("thread %d did not take over from the one before\n", i);
      return 1;
    }
    last = (uint64_t)(uintptr_t)r;
  }
  if (pt_add(0) != 8) {
    puts("the first thread's state changed");
    bad = 1;
  }
  return bad;
}
