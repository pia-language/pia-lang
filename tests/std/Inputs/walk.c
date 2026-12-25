// The stacks of walk.pia. Pushing a fourth value stores 0 in its place.
#include <stdint.h>

static uint32_t values[100][5], last;
static uint64_t sizes[100];

uint32_t cs_new(void) {
  last = (last + 1) % 100;
  sizes[last] = 0;
  return last;
}

void cs_push(uint32_t s, uint32_t v) {
  values[s][sizes[s]] = sizes[s] == 3 ? 0 : v;
  sizes[s]++;
}

uint64_t cs_size(uint32_t s) { return sizes[s]; }

uint32_t cs_top(uint32_t s) { return values[s][sizes[s] - 1]; }
