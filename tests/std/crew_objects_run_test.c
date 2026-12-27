// Calls crew_objects_run.pia, whose modules the C linker puts together.
#include <inttypes.h>
#include <stdio.h>

uint32_t turns(uint8_t workers, uint16_t n);
uint32_t echoes(uint8_t workers, uint16_t n);
uint32_t meetings(uint8_t workers);

static int failed = 0;

static void check(const char *what, unsigned workers, uint32_t got,
                  uint32_t want) {
  if (got == want)
    return;
  printf("%s with %u workers: got %" PRIu32 ", want %" PRIu32 "\n", what,
         workers, got, want);
  failed = 1;
}

int main(void) {
  for (unsigned workers = 1; workers <= 4; ++workers) {
    check("turns", workers, turns(workers, 5000), 5000);
    check("echoes", workers, echoes(workers, 2000), 2000);
    check("meetings", workers, meetings(workers), 5);
  }
  return failed;
}
