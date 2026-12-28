// Runs record_rows_run.pia: arrays of arrays of records (#2196).
#include <stdint.h>
#include <stdio.h>

int32_t go(uint8_t k);

int main(void) {
  for (int k = 0; k < 256; ++k) {
    int32_t step = go((uint8_t)k);
    if (step != 0) {
      printf("go(%d): step %d is wrong\n", k, step);
      return 1;
    }
  }
  return 0;
}
