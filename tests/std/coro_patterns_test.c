// Runs the coroutine patterns of docs/coroutine-patterns.md, each in a file
// of its own under Inputs/coro_patterns.

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

uint64_t running_sum(uint64_t n, uint64_t most);
uint64_t nested_sum(const uint8_t *first, size_t first_len,
                    const uint8_t *second, size_t second_len);
uint8_t brightest(uint32_t rows);
// A slice of records is a pointer per field and one length.
uint64_t first_over(const uint64_t *key, size_t len, const uint32_t *left,
                    const uint32_t *right, uint32_t root, uint64_t low);
uint32_t largest_of(const uint32_t *xs, size_t len);
size_t line_sums(const uint8_t *text, size_t len, uint64_t *sums, size_t n);
uint32_t fight(uint32_t first, uint32_t second, uint8_t rounds);

// Those with tasks on several OS threads.
uint32_t handed(uint8_t n);
uint64_t ask_all(uint8_t n);
uint64_t sum_of_squares(uint16_t n);
_Bool some_is(const uint32_t *xs, size_t len, uint32_t x);
uint64_t heard(uint8_t n, uint64_t pace, uint64_t most);
uint32_t answers(uint8_t members, uint16_t n);
uint32_t best_of(uint32_t a, uint32_t b, uint16_t rounds);

static int failed;

static void check(const char *what, uint64_t got, uint64_t want) {
  if (got == want)
    return;
  printf("%s: got %" PRIu64 ", want %" PRIu64 "\n", what, got, want);
  failed = 1;
}

static uint64_t nested(const char *a, const char *b) {
  return nested_sum((const uint8_t *)a, strlen(a), (const uint8_t *)b,
                    strlen(b));
}

int main(void) {
  check("running_sum all", running_sum(10, 100), 45);
  check("running_sum some", running_sum(10, 4), 6);
  check("running_sum none", running_sum(0, 4), 0);

  // The input may break anywhere, inside a nested sum too.
  check("nested_sum whole", nested("12(34(5))6)", ""), 21);
  check("nested_sum broken", nested("12(34(", "5))6)"), 21);
  check("nested_sum unfinished", nested("12(3", ""), 0);

  check("brightest", brightest(4), 66);
  check("brightest none", brightest(0), 0);

  // 4 over 2 (1, 3) and 6 (5, 7); entry 0 is no node.
  uint64_t key[] = {0, 4, 2, 6, 1, 3, 5, 7};
  uint32_t left[] = {0, 2, 4, 6, 0, 0, 0, 0};
  uint32_t right[] = {0, 3, 5, 7, 0, 0, 0, 0};
  for (uint64_t low = 0; low < 7; ++low)
    check("first_over", first_over(key, 8, left, right, 1, low), low + 1);
  check("first_over none", first_over(key, 8, left, right, 1, 7), 0);

  // The largest in either half, and halves long enough to give way.
  uint32_t xs[300] = {0};
  check("largest_of none", largest_of(xs, 0), 0);
  xs[290] = 9;
  check("largest_of high", largest_of(xs, 300), 9);
  xs[3] = 12;
  check("largest_of low", largest_of(xs, 300), 12);

  // The last line does not end, and room for two of three.
  const char *text = "1 20 3\n\n400,5\n7";
  uint64_t sums[4] = {0};
  size_t bytes = strlen(text);
  check("line_sums", line_sums((const uint8_t *)text, bytes, sums, 4), 3);
  check("line_sums first", sums[0], 24);
  check("line_sums empty", sums[1], 0);
  check("line_sums last", sums[2], 405);
  check("line_sums two", line_sums((const uint8_t *)text, bytes, sums, 2), 2);
  check("line_sums none", line_sums((const uint8_t *)text, 0, sums, 4), 0);

  // 100 and 40: 100 - 11 and 40 - 26, then 89 - 4.
  check("fight none", fight(100, 40, 0), 100);
  check("fight", fight(100, 40, 2), 85);

  check("handed", handed(100), 5050);
  check("handed none", handed(0), 0);

  // 1, 1 + 2 and 1 + 2 + 3.
  check("ask_all", ask_all(3), 10);
  check("ask_all none", ask_all(0), 0);

  check("sum_of_squares", sum_of_squares(1000), 332833500);
  check("sum_of_squares none", sum_of_squares(0), 0);

  static uint32_t many[100000];
  many[70000] = 5;
  check("some_is", some_is(many, 100000, 5), 1);
  check("some_is not", some_is(many, 100000, 6), 0);
  check("some_is none", some_is(many, 0, 0), 0);

  // Sent a millisecond apart with a minute to wait, and then half a second
  // apart with a millisecond to wait: a slow machine may still hear some.
  check("heard all", heard(5, 1000000, 60000000000), 5);
  check("heard late", heard(3, 500000000, 1000000) < 3, 1);

  check("answers", answers(4, 100), 100);
  check("answers of one", answers(1, 10), 10);

  // The first gets to 1,000 in five steps, and the other nowhere near it.
  check("best_of", best_of(995, 10, 64), 1000);
  check("best_of no time", best_of(7, 10, 0), 10);
  return failed;
}
