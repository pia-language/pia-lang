// A stack of at most five numbers, by handle (tests/std/foreign_stack_test).
// With LOSES_ONE it keeps no more than three.
#include <stddef.h>
#include <stdint.h>

#ifdef LOSES_ONE
enum { kKept = 3 };
#else
enum { kKept = 5 };
#endif

static struct {
  uint32_t n, v[5];
} stacks[65536];
static uint32_t next;

uint32_t cs_new(void) {
  uint32_t h = next++ % 65536;
  stacks[h].n = 0;
  return h;
}

void cs_push(uint32_t h, uint32_t v) {
  if (stacks[h].n < kKept)
    stacks[h].v[stacks[h].n++] = v;
}

size_t cs_size(uint32_t h) { return stacks[h].n; }

void cs_clear(uint32_t h) { stacks[h].n = 0; }
