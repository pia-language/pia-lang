// Runs defer_fallible.pia, compiled by piac --emit=obj (#109). This file
// is the system it calls: test_open gives the id back as the descriptor,
// each call fails for the files it is told to, and `closed` logs the closes
// in order, so a file is closed once on every way out of its scope.

#include <stdint.h>
#include <stdio.h>
#include <string.h>

static int writes_fail[4], closes_fail[4];
static int closed[8], n_closed;

int32_t test_open(int32_t id) { return id < 0 ? -1 : id; }

int32_t test_write(int32_t fd, uint8_t byte) {
  (void)byte;
  return writes_fail[fd] ? -1 : 1;
}

int32_t test_close(int32_t fd) {
  closed[n_closed++] = fd;
  return closes_fail[fd] ? -1 : 0;
}

int32_t save_code(int32_t id, uint8_t byte);
int32_t copy_code(int32_t a, int32_t b, uint8_t byte);

static int expect(const char *what, long got, long want) {
  if (got == want)
    return 0;
  fprintf(stderr, "%s: got %ld, want %ld\n", what, got, want);
  return 1;
}

static void fresh(int write_1, int close_0, int close_1) {
  memset(closed, 0, sizeof closed);
  n_closed = 0;
  writes_fail[1] = write_1;
  closes_fail[0] = close_0;
  closes_fail[1] = close_1;
}

int main(void) {
  int bad = 0;
  for (int w = 0; w < 2; ++w)
    for (int c = 0; c < 2; ++c) {
      fresh(w, 0, c);
      bad |= expect("save", save_code(1, 7), 100 * c + 2 * w);
      bad |= expect("save closes once", n_closed, 1);
      bad |= expect("save closes its file", closed[0], 1);
    }
  fresh(0, 0, 1);
  bad |= expect("no file", save_code(-1, 7), 1);
  bad |= expect("no file closes nothing", n_closed, 0);

  for (int w = 0; w < 2; ++w)
    for (int a = 0; a < 2; ++a)
      for (int b = 0; b < 2; ++b) {
        fresh(w, a, b);
        bad |= expect("copy", copy_code(0, 1, 7), 100 * a + 10 * b + w);
        bad |= expect("copy closes both", n_closed, 2);
        bad |= expect("the last opened first", closed[0], 1);
        bad |= expect("the first opened last", closed[1], 0);
      }
  // The second file does not open, so only the first is closed.
  for (int a = 0; a < 2; ++a) {
    fresh(0, a, 0);
    bad |= expect("half a copy", copy_code(0, -1, 7), 100 * a + 1);
    bad |= expect("half a copy closes one", n_closed, 1);
  }
  return bad;
}
