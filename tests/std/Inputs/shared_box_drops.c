// Counts the drops shared_box_run.pia's files make, so the run can check
// that dropping a box over a concept made in a shared heap drops its
// object once.

#include <stdint.h>

static uint32_t drops[8];

void shared_box_closed(int32_t fd) {
  if (fd >= 0 && fd < 8 && drops[fd] < 1000)
    ++drops[fd];
}

uint32_t shared_box_closes(int32_t fd) {
  return fd >= 0 && fd < 8 ? drops[fd] : 0;
}
