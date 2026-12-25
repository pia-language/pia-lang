/* Runs fn_borrowed.pia: borrowed references to functions, plain lambdas
   and lambdas that capture a scalar or a buffer, or write what they
   capture (ADR 0071, section 4). */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
uint8_t m1(uint8_t), m4(uint8_t), m5(uint8_t, uint8_t), m6(uint8_t, uint8_t);
uint32_t total(const uint8_t *, size_t, uint8_t);
uint32_t counted(uint8_t), summed(const uint8_t *, size_t);
void fill(uint8_t *, size_t, uint8_t);
uint8_t stored(uint8_t, bool), stored_bare(uint8_t);
uint8_t over8(uint8_t), over_named(uint8_t), over_value(uint8_t);
uint16_t over16(uint16_t);
uint32_t array(uint8_t), wide_array(uint8_t);
int main(void) {
  if (m1(5) != 6) { printf("m1 %d\n", m1(5)); return 1; }
  if (m4(9) != 3) { printf("m4\n"); return 2; }
  if (m5(5, 9) != 7 || m5(9, 5) != 10) { printf("m5 %d %d\n", m5(5,9), m5(9,5)); return 3; }
  if (m6(5, 9) != 5 || m6(9, 5) != 5) { printf("m6\n"); return 4; }
  uint8_t xs[] = {1, 2, 3, 4};
  if (total(xs, 4, 10) != 50) { printf("total %u\n", total(xs, 4, 10)); return 5; }
  if (counted(3) != 2) {
    printf("counted %u\n", counted(3));
    return 6;
  }
  if (summed(xs, 4) != 10) {
    printf("summed %u\n", summed(xs, 4));
    return 7;
  }
  uint8_t ys[3] = {0};
  fill(ys, 3, 7);
  if (ys[0] != 7 || ys[1] != 7 || ys[2] != 7) {
    printf("fill\n");
    return 8;
  }
  if (stored(5, false) != 6 || stored(5, true) != 7) {
    printf("stored\n");
    return 9;
  }
  if (stored_bare(9) != 3) {
    printf("stored_bare\n");
    return 10;
  }
  if (over8(9) != 4 || over16(1000) != 500 || over_named(9) != 3 ||
      over_value(9) != 7) {
    printf("overloads\n");
    return 11;
  }
  if (array(5) != 10 || wide_array(5) != 2) {
    printf("arrays %u %u\n", array(5), wide_array(5));
    return 12;
  }
  printf("fn_borrowed: all passed\n");
  return 0;
}
