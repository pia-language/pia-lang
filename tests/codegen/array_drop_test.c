// Runs array_drop.pia: `closed_c` counts each file's drops, which must be one
// for each file that a local array held, however its scope ends (#1986).

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

static int drops[8];

void closed_c(int32_t fd) {
  if (fd >= 0 && fd < 8)
    ++drops[fd];
}

int32_t both(int32_t a, int32_t b, bool early);
int32_t swapped(int32_t a, int32_t b);

int main(void) {
  int bad = both(0, 1, false) != 1;
  bad |= both(2, 3, true) != 2;
  bad |= swapped(4, 5) != 0;
  for (int i = 0; i < 6; ++i)
    if (drops[i] != 1) {
      fprintf(stderr, "file %d: dropped %d times\n", i, drops[i]);
      bad = 1;
    }
  return bad;
}
