// Runs box_drop.pia, compiled by piac --emit=obj: a box over a concept
// owns its object and drops it through its descriptor (ADR 0046, the
// cache-line amendment). `closed_c` counts each file's drops: a box that
// goes out of scope full drops its file once, an emptied box drops
// nothing, and a file consumed out of a box is dropped by its new owner.
// A buffer of records is one buffer per field, so a slice of `file` is a
// pointer to its fds and a length, and a slice of `square` one to its
// sides.

#include <stdint.h>
#include <stdio.h>

static int drops[8];

void closed_c(int32_t fd) {
  if (fd >= 0 && fd < 8)
    ++drops[fd];
}

// The drops of file 6, which `nested` asks for while its box holds it.
int32_t dropped_yet(uint32_t area) { return area == 2 ? drops[6] : -1; }

int32_t nested(int32_t fd);
uint32_t nested_kept(int32_t *fd, uint8_t *n, int64_t len);
int32_t nested_consumed(int32_t *fd, uint8_t *n, int64_t len);
uint32_t kept(int32_t *fd, int64_t n);
uint32_t taken(int32_t *s, int64_t n, int32_t *t, int64_t m);
int32_t consumed(int32_t *fd, int64_t n);
uint32_t mismatched(uint8_t *side, int64_t n, int32_t *t, int64_t m);

static int expect(const char *what, long got, long want) {
  if (got == want)
    return 0;
  fprintf(stderr, "%s: got %ld, want %ld\n", what, got, want);
  return 1;
}

int main(void) {
  int bad = 0;
  int32_t a = 1, b = 2, c = 3, d = 4, e = 5;
  uint8_t side = 3;
  bad |= expect("kept", kept(&a, 1), 1);
  bad |= expect("kept drops its file once", drops[1], 1);
  bad |= expect("taken", taken(&b, 1, &c, 1), 1);
  bad |= expect("taken drops nothing", drops[2] + drops[3], 0);
  bad |= expect("taken moves the file", c, 2);
  bad |= expect("consumed", consumed(&d, 1), 4);
  bad |= expect("consumed drops it once", drops[4], 1);
  bad |= expect("mismatched", mismatched(&side, 1, &e, 1), 9);
  bad |= expect("mismatched drops no file", drops[5], 0);
  bad |= expect("nested keeps its file while boxed", nested(6), 0);
  bad |= expect("nested drops its file once", drops[6], 1);
  int32_t f = 7, g = 0;
  uint8_t n = 0;
  bad |= expect("nested_kept", nested_kept(&f, &n, 1), 2);
  bad |= expect("nested_kept drops its file once", drops[7], 1);
  bad |= expect("nested_consumed", nested_consumed(&g, &n, 1), 0);
  bad |= expect("nested_consumed drops its file once", drops[0], 1);
  return bad;
}
