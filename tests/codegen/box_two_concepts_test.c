// Runs box_two_concepts.pia, compiled by piac --emit=obj: a module that
// boxes types as two concepts, some as both (ADR 0046, #2312). Each box
// calls its own concept's requirement, and a boxed file is dropped once.

#include <stdint.h>
#include <stdio.h>

static int drops[8];

void closed_c(int32_t fd) {
  if (fd >= 0 && fd < 8)
    ++drops[fd];
}

uint32_t widened(uint8_t a, uint8_t b);
uint32_t apart(uint8_t a, uint16_t k);
uint32_t made(uint8_t k);
uint32_t held(int32_t fd);
uint32_t consumed(uint8_t k);

static int expect(const char *what, long got, long want) {
  if (got == want)
    return 0;
  fprintf(stderr, "%s: got %ld, want %ld\n", what, got, want);
  return 1;
}

int main(void) {
  int bad = 0;
  bad |= expect("widened", widened(5, 7), 25 + 1007);
  bad |= expect("apart", apart(9, 300), 309);
  bad |= expect("made", made(4), 5006);
  bad |= expect("held", held(3), 30);
  bad |= expect("the Shape drops its file once", drops[3], 1);
  bad |= expect("the Named drops its file once", drops[1], 1);
  bad |= expect("consumed", consumed(42), 42);
  return bad;
}
