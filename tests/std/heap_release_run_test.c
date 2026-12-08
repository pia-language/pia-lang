// Takes a 64 MiB block from the heap twice through heap_release_run.pia,
// writing every byte, and checks that giving it back stops the process
// being charged for it (issue #1074). macOS measures its footprint,
// phys_footprint, which MADV_DONTNEED left at its peak; Linux measures the
// resident set.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if defined(__APPLE__)
#include <mach/mach.h>
#endif

int32_t cycle(int64_t n);

static double charged[8];

// The bytes the system charges the process for, in MiB.
static double footprint(void) {
#if defined(__APPLE__)
  task_vm_info_data_t info;
  mach_msg_type_number_t count = TASK_VM_INFO_COUNT;
  if (task_info(mach_task_self(), TASK_VM_INFO, (task_info_t)&info, &count) !=
      KERN_SUCCESS)
    return -1;
  return info.phys_footprint / 1048576.0;
#else
  FILE *f = fopen("/proc/self/status", "r");
  if (!f)
    return -1;
  char line[256];
  long kib = -1;
  while (fgets(line, sizeof line, f))
    if (!strncmp(line, "VmRSS:", 6))
      kib = atol(line + 6);
  fclose(f);
  return kib / 1024.0;
#endif
}

int32_t probe(int32_t step) {
  if (step >= 0 && step < 8)
    charged[step] = footprint();
  return 0;
}

int main(void) {
  if (cycle(2) != 0) {
    fprintf(stderr, "the heap did not lend the block\n");
    return 1;
  }
  int bad = 0;
  for (int k = 0; k < 2; ++k) {
    double filled = charged[2 * k], given = charged[2 * k + 1];
    printf("block %d: %.1f MiB filled, %.1f MiB given back\n", k, filled,
           given);
    // Every byte was written, so the 64 MiB were charged; giving the
    // block back must uncharge nearly all of it.
    if (filled < 0 || given < 0 || filled - given < 48) {
      fprintf(stderr, "block %d: giving 64 MiB back uncharged %.1f MiB\n", k,
              filled - given);
      bad = 1;
    }
  }
  return bad;
}
