// Stores 1M entries in a node store through nodes_run.pia, removes them all,
// and stores them again (#1075). Removing a segment's last entry gives its
// key and value blocks back to the heap at once, and the second fill takes
// them again, so the process is charged for no more after it than after the
// first. macOS measures its footprint, phys_footprint; Linux measures the
// resident set.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if defined(__APPLE__)
#include <mach/mach.h>
#endif

int32_t drain(int64_t n);

static double charged[3];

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
  if (step >= 0 && step < 3)
    charged[step] = footprint();
  return 0;
}

int main(void) {
  int32_t code = drain(1000000);
  printf("filled: %.1f MiB, emptied: %.1f MiB, refilled: %.1f MiB\n",
         charged[0], charged[1], charged[2]);
  if (code != 0) {
    fprintf(stderr, "drain returned %d\n", code);
    return 1;
  }
  // 1M entries hold 4-byte keys and 8-byte values, 12 MiB, plus 8 MiB of
  // ids. Refilling reuses the blocks the emptying gave back.
  if (charged[0] < 0 || charged[2] < 0 || charged[2] - charged[0] > 2) {
    fprintf(stderr, "refilling took %.1f MiB more\n", charged[2] - charged[0]);
    return 1;
  }
  return 0;
}
