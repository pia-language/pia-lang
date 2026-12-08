// Runs module_state.pia, compiled by piac --emit=obj: module state keeps its
// value between calls, starts at its initial value, and its invariant
// (count <= 100) holds however often it is bumped.

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

void bump(void);
void start(void);
bool started(void);
uint32_t get(void);
void bump_by(uint32_t n);

static int failures = 0;

#define EXPECT(cond, ...)                                                      \
  do {                                                                         \
    if (!(cond) && failures++ < 10) {                                          \
      fprintf(stderr, __VA_ARGS__);                                            \
      fputc('\n', stderr);                                                     \
    }                                                                          \
  } while (0)

int main(void) {
  EXPECT(get() == 0, "get() = %u at the start", get());
  EXPECT(!started(), "started() at the start");
  bump();
  bump();
  EXPECT(get() == 2, "get() = %u after two bumps", get());
  start();
  EXPECT(started(), "not started() after start()");
  bump_by(50);
  EXPECT(get() == 52, "get() = %u after bump_by(50)", get());
  bump_by(1000);
  EXPECT(get() == 100, "get() = %u after bump_by(1000)", get());
  return failures != 0;
}
