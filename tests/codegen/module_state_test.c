// Runs module_state.pia, compiled by piac --emit=obj: module state keeps its
// value between calls, starts at its initial value, and its invariant
// (count <= 100) holds however often it is bumped. A drop that writes state
// runs in a function that does not name it.

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

void bump(void);
void start(void);
bool started(void);
uint32_t get(void);
void bump_by(uint32_t n);
uint8_t visit(uint8_t id);
uint8_t last_seen(void);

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
  EXPECT(visit(7) == 7, "visit(7) is not 7");
  EXPECT(last_seen() == 7, "last_seen() = %u after visit(7)", last_seen());
  return failures != 0;
}
