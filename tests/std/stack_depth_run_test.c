// Runs Inputs/stack_depth_run.pia (ADR 0119, section 8): the depth that piac
// read from the code generator's frames, against the depth each function
// reaches when it runs. It runs on a thread whose stack is filled with a
// pattern first, and the lowest byte that changed says how deep it went.

#include <pthread.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

typedef uint64_t (*function)(uint64_t);

#define EACH(X) X(leaf, 1) X(wide, 1) X(many, 1) X(chain, 1) X(descend, 0)
#define DECLARE(f, exact)                                                      \
  uint64_t f(uint64_t);                                                        \
  size_t f##_depth(uint8_t);
EACH(DECLARE)

enum { kStack = 1 << 20, kPattern = 0xa5 };
static _Alignas(65536) uint8_t stack[kStack];

struct run {
  function f;
  size_t used;
};

static uint8_t *stackPointer(void) {
  uint8_t *sp;
#if defined(__x86_64__)
  __asm__ volatile("movq %%rsp, %0" : "=r"(sp));
#else
  __asm__ volatile("mov %0, sp" : "=r"(sp));
#endif
  return sp;
}

static void *body(void *p) {
  struct run *r = p;
  function volatile f = r->f;
  // Once, so that the loader's lazy binding is not measured.
  volatile uint64_t sink = f(3);
  uint8_t *from = stackPointer();
  // What the first call and the start of the thread left below here.
  volatile uint8_t *low = stack;
  for (; low < from; ++low)
    *low = kPattern;
  sink = f(3);
  (void)sink;
  // Before this thread ends, which uses the same bytes.
  for (low = stack; low < from && *low == kPattern;)
    ++low;
  r->used = (size_t)(from - low);
  return NULL;
}

// `exact` when the depth is of the frames as laid out, and not of what
// `@frame(256)` promises.
static int measure(const char *name, function f, size_t claimed, int exact) {
  struct run r = {f, 0};
  pthread_attr_t attr;
  pthread_t thread;
  if (pthread_attr_init(&attr) || pthread_attr_setstack(&attr, stack, kStack) ||
      pthread_create(&thread, &attr, body, &r) || pthread_join(thread, NULL)) {
    printf("%s: no thread\n", name);
    return 1;
  }
  size_t used = r.used;
  if (used > claimed || (exact && claimed > 2 * used + 64)) {
    printf("%s used %zu bytes of stack, and piac says %zu\n", name, used,
           claimed);
    return 1;
  }
  return 0;
}

int main(void) {
  int failed = 0;
#define MEASURE(f, exact) failed |= measure(#f, f, f##_depth(0), exact);
  EACH(MEASURE)
  if (!failed)
    printf("ok\n");
  return failed;
}
