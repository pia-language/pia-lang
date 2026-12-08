// Fills a node sparse map and a node sparse set with 1M keys through
// node_sparse_drain.pia, erases them all, and fills them again (#1075). The
// entries live in a node store, which gives a segment's blocks back to the
// heap as soon as an erase empties it, and the second fill takes them
// again, so the process is charged for no more after it than after the
// first. macOS measures its footprint, phys_footprint; Linux measures the
// resident set.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if defined(__APPLE__)
#include <mach/mach.h>
#endif

int32_t drain_map(int64_t n);
int32_t drain_set(int64_t n);

static double charged[6];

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
  if (step >= 0 && step < 6)
    charged[step] = footprint();
  return 0;
}

// Checks one table's three probes, from first; 0 when the refill cost no
// more than 2 MiB over the first fill.
static int check(const char *name, int32_t code, int first) {
  printf("%s filled: %.1f MiB, emptied: %.1f MiB, refilled: %.1f MiB\n", name,
         charged[first], charged[first + 1], charged[first + 2]);
  if (code != 0) {
    fprintf(stderr, "%s drain returned %d\n", name, code);
    return 1;
  }
  if (charged[first] < 0 || charged[first + 2] < 0 ||
      charged[first + 2] - charged[first] > 2) {
    fprintf(stderr, "%s refilling took %.1f MiB more\n", name,
            charged[first + 2] - charged[first]);
    return 1;
  }
  return 0;
}

int main(void) {
  int failed = check("map", drain_map(1000000), 0);
  failed |= check("set", drain_set(1000000), 3);
  return failed;
}
