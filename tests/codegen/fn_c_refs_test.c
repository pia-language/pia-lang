// Runs fn_c_refs.pia, compiled by piac --emit=obj: function references
// across the C boundary (ADR 0071, step 3). C calls back into Pia through
// references Pia passes, Pia calls C's functions through references C
// gives, and C calls a Pia function whose address Pia returns.

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

typedef uint8_t (*step)(uint8_t);

uint8_t twice_c(step f, uint8_t x) { return f(f(x)); }
static uint8_t inc(uint8_t x) { return x + 1; }
static uint8_t dbl(uint8_t x) { return x * 2; }
step pick_c(uint8_t k) { return k ? dbl : inc; }
int16_t apply_s(int16_t (*f)(int16_t), int16_t x) { return f(x); }
bool test_c(bool (*f)(uint8_t), uint8_t x) { return f(x); }
uint8_t maybe_c(step f, uint8_t x) { return f ? f(x) : 250; }
step find_c(uint8_t k) { return k ? inc : NULL; }
typedef void (*any)(void);
static uint64_t next(uint64_t x) { return x + 1; }
any look_up_c(uint8_t k) { return k ? (any)next : (any)dbl; }
typedef uint32_t (*measure)(const uint8_t *, size_t);
uint32_t measure_c(measure f, const uint8_t *xs, size_t n) {
  return f(xs, n) + 100;
}

uint8_t run_twice(uint8_t x);
uint8_t run_c(uint8_t k, uint8_t x);
int16_t neg_all(int16_t x);
bool check(uint8_t x);
uint8_t apply_ext(step f, uint8_t x);
step give(uint8_t k);
uint8_t run_maybe(bool pass, uint8_t x);
uint8_t run_found(uint8_t k, uint8_t x);
uint64_t run_looked_up(uint8_t x, uint64_t y);
uint32_t count_c(const uint8_t *xs, size_t n);
uint32_t pick_measure(uint8_t k, const uint8_t *xs, size_t n);

static int failures = 0;

#define EXPECT(cond, ...)             \
  do {                                \
    if (!(cond) && failures++ < 10) { \
      fprintf(stderr, __VA_ARGS__);   \
      fputc('\n', stderr);            \
    }                                 \
  } while (0)

int main(void) {
  for (int x = 0; x < 256; ++x) {
    EXPECT(run_twice(x) == (x < 50 ? x / 4 : x), "run_twice(%d)", x);
    EXPECT(run_c(0, x) == (x < 100 ? x + 1 : x), "run_c(0, %d)", x);
    EXPECT(run_c(1, x) == (x < 100 ? (uint8_t)(x * 2) : x), "run_c(1, %d)", x);
    EXPECT(check(x) == (x % 2 == 1), "check(%d)", x);
    EXPECT(apply_ext(inc, x) == (x < 100 ? x + 1 : x), "apply_ext(inc, %d)",
           x);
    EXPECT(apply_ext(give(0), x) == (x < 100 ? x / 2 : x),
           "apply_ext(give(0), %d)", x);
    // C calls `half` as its contract requires, x < 100, as a Pia caller
    // must: piac assumes the precondition (#682).
    if (x < 100)
      EXPECT(give(0)(x) == x / 2, "give(0)(%d)", x);
    EXPECT(run_maybe(true, x) == (x < 100 ? x / 2 : x), "run_maybe(true, %d)",
           x);
    EXPECT(run_maybe(false, x) == (x < 100 ? 250 : x), "run_maybe(false, %d)",
           x);
    EXPECT(run_found(1, x) == (x < 100 ? x + 1 : x), "run_found(1, %d)", x);
    EXPECT(run_found(0, x) == 255, "run_found(0, %d)", x);
  }
  for (int x = -1200; x < 1200; ++x)
    EXPECT(neg_all(x) == (x > -1000 && x < 1000 ? -x : x), "neg_all(%d)", x);

  EXPECT(run_looked_up(30, 7) == 8, "run_looked_up(30, 7)");
  EXPECT(run_looked_up(20, 7) == 7, "run_looked_up(20, 7)");

  uint8_t xs[] = {1, 2, 3, 5, 8};
  EXPECT(count_c(xs, 5) == 103, "count_c");
  EXPECT(pick_measure(0, xs, 5) == 5, "pick_measure(0)");
  EXPECT(pick_measure(1, xs, 5) == 3, "pick_measure(1)");
  EXPECT(pick_measure(1, xs + 1, 2) == 1, "pick_measure(1) of a view");

  if (failures) {
    fprintf(stderr, "%d mismatches\n", failures);
    return 1;
  }
  printf("fn_c_refs: all passed\n");
  return 0;
}
