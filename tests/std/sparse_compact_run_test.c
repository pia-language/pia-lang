// Fills a flat sparse hash map with 2M keys through sparse_compact_run.pia, erases
// all but ten, and checks that compact gives the table and slab back (#1075): the
// process is charged for tens of MiB fewer after it. macOS measures its
// footprint, phys_footprint; Linux measures the resident set.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if defined(__APPLE__)
#include <mach/mach.h>
#endif

int32_t shrink(int64_t n);

static double charged[2];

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
  if (step >= 0 && step < 2)
    charged[step] = footprint();
  return 0;
}

int main(void) {
  int32_t code = shrink(2000000);
  printf("erased: %.1f MiB, compacted: %.1f MiB\n", charged[0], charged[1]);
  if (code != 0) {
    fprintf(stderr, "shrink returned %d\n", code);
    return 1;
  }
  // 2M entries need about 2.7M buckets: a bitmap and block id per 64,
  // and 4-byte keys and 8-byte values packed in slab blocks, about 36
  // MiB, all written (40.3 MiB measured before compact, 4.7 after, on
  // Linux). Ten entries need a few hundred bytes.
  if (charged[0] < 0 || charged[1] < 0 || charged[0] - charged[1] < 24) {
    fprintf(stderr, "compact gave back only %.1f MiB\n",
            charged[0] - charged[1]);
    return 1;
  }
  return 0;
}
