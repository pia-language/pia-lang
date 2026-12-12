// Runs box_concept.pia, compiled by piac --emit=obj: a slice of
// `box Shape` holding a square of side 3 and a 2 by 5 rectangle, whose
// areas sum to 19 through the boxes. `box Shape` is one cache line of 64-bit words (ADR 0046, the
// cache-line amendment): 8 words on x86_64, 16 on Apple silicon. Word 0 is
// the boxed type's descriptor, words 1 and 2 the lease (0 for a box made
// by widen, which has none), and the object starts at word 3 in its C
// layout: square's side is its low byte, and rect's w and h its two low
// bytes. A slice of boxes is a buffer of lines, one box per line, and so
// is a local array of them (`local_pair`). `peek` and `side_of` take a square out of a box, and find that a
// rectangle's box holds no square. `kind` asks which type a box holds.

#include <stdint.h>
#include <stdio.h>

#if defined(__APPLE__) && defined(__aarch64__)
#define WORDS 16
#else
#define WORDS 8
#endif

// The slice of boxes: a pointer to its lines, one box per line, and the
// slice's length.
typedef uint64_t line[WORDS];
uint32_t run(uint8_t *sq_side, uint64_t sq_len, uint8_t *rc_w, uint64_t rc_len,
             uint8_t *rc_h, line *xs, uint64_t xs_len);
uint8_t peek(line *xs, uint64_t xs_len, uint64_t i, uint8_t *s_side,
             uint64_t s_len);
uint8_t side_of(line *xs, uint64_t xs_len, uint64_t i);
uint8_t kind(line *xs, uint64_t xs_len, uint64_t i);
uint32_t local_pair(uint8_t *sq_side, uint64_t sq_len, uint8_t *rc_w,
                    uint64_t rc_len, uint8_t *rc_h);

int main(void) {
  uint8_t sq_side[1] = {0};
  uint8_t rc_w[1] = {0}, rc_h[1] = {0};
  line w[2] = {{0}};
  uint32_t sum = run(sq_side, 1, rc_w, 1, rc_h, w, 2);
  int failures = 0;
  if (sum != 19) {
    fprintf(stderr, "run: expected 19, got %u\n", sum);
    ++failures;
  }
  // Each box names its own type's descriptor, and holds its object.
  if (w[0][0] == 0 || w[1][0] == 0 || w[0][0] == w[1][0]) {
    fprintf(stderr, "descriptors: %llx %llx\n", (unsigned long long)w[0][0],
            (unsigned long long)w[1][0]);
    ++failures;
  }
  if ((w[0][3] & 0xff) != 3 || (w[1][3] & 0xffff) != (2 | 5 << 8)) {
    fprintf(stderr, "objects: %llx %llx\n", (unsigned long long)w[0][3],
            (unsigned long long)w[1][3]);
    ++failures;
  }
  // take and consume copy the square out of box 0, and box 1, a
  // rectangle, is not one.
  uint8_t out[1] = {0};
  uint8_t got = peek(w, 2, 0, out, 1);
  if (got != 3 || out[0] != 3) {
    fprintf(stderr, "peek 0: expected 3, got %u (slot %u)\n", got, out[0]);
    ++failures;
  }
  out[0] = 0;
  got = peek(w, 2, 1, out, 1);
  if (got != 0 || out[0] != 0) {
    fprintf(stderr, "peek 1: expected 0, got %u (slot %u)\n", got, out[0]);
    ++failures;
  }
  if (side_of(w, 2, 0) != 3 ||
      side_of(w, 2, 1) != 0) {
    fprintf(stderr, "side_of: expected 3 and 0\n");
    ++failures;
  }
  // is<square>, is<rect> and is_full compare word 0 with the descriptors.
  if (kind(w, 2, 0) != 1 ||
      kind(w, 2, 1) != 2) {
    fprintf(stderr, "kind: expected 1 and 2\n");
    ++failures;
  }
  // The same two boxes in a local array, `[box Shape; 2]`, on the stack
  // (#1372).
  sq_side[0] = rc_w[0] = rc_h[0] = 0;
  sum = local_pair(sq_side, 1, rc_w, 1, rc_h);
  if (sum != 19) {
    fprintf(stderr, "local_pair: expected 19, got %u\n", sum);
    ++failures;
  }
  return failures ? 1 : 0;
}
