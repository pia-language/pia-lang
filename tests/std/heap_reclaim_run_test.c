// Boxes a million records and takes 8,192 blocks of 4 KiB through
// heap_reclaim_run.pia, gives them all back, and checks that the heap kept
// no more than its warm budget while it still runs, and nothing once it is
// trimmed (issue #1258). macOS measures the process's footprint,
// phys_footprint; Linux measures the resident set.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if defined(__APPLE__)
#include <mach/mach.h>
#endif

uint64_t boxes(int64_t n, int64_t step);
int32_t blocks(int64_t step);

static double charged[16];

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
  if (step >= 0 && step < 16)
    charged[step] = footprint();
  return 0;
}

static int bad;

// Checks that at step the process is charged at most `most` MiB more than
// it was at the start.
static void at_most(const char *what, int step, double start, double most) {
  double held = charged[step] - start;
  printf("%s: %.1f MiB held\n", what, held);
  if (charged[step] < 0 || held > most) {
    fprintf(stderr, "%s: %.1f MiB held, expected at most %.1f\n", what, held,
            most);
    bad = 1;
  }
}

static void at_least(const char *what, int step, double start, double least) {
  double held = charged[step] - start;
  printf("%s: %.1f MiB held\n", what, held);
  if (held < least) {
    fprintf(stderr, "%s: %.1f MiB held, expected at least %.1f\n", what, held,
            least);
    bad = 1;
  }
}

int main(void) {
  const int64_t n = 1000000;
  // The pool that boxes come from keeps 8 MiB of idle memory for whichever
  // type needs it next, and the boxes' type the books of the most it ever
  // had, 45 bytes for each 512, until it is trimmed (#2026). A heap of the
  // program's own keeps 1 MiB for each of its two small tiers. Where the system
  // has huge pages, the pool gives one back only once both its spans are idle,
  // so an idle span may wait for the other. The rest of each allowance is what
  // the C library and the program's own pages add.
  const double pool = 8, huge = 2, books = 12, warm = 1, slack = 2;
  double start = footprint();
  for (int round = 0; round < 2; ++round) {
    uint64_t good = boxes(n, 3 * round);
    if (good != (uint64_t)n) {
      fprintf(stderr, "%llu of %lld boxes came back\n",
              (unsigned long long)good, (long long)n);
      return 1;
    }
    at_least("a million boxes", 3 * round, start, 60);
    at_most("none of them left", 3 * round + 1, start,
            pool + huge + books + slack);
    at_most("their cache trimmed", 3 * round + 2, start, slack);
  }
  double before = footprint();
  int32_t failed = blocks(6);
  if (failed) {
    fprintf(stderr, "the blocks failed at %d\n", failed);
    return 1;
  }
  at_least("8,192 blocks of 4 KiB", 6, before, 31);
  at_most("a quarter of them, trimmed", 7, before, 8 + slack);
  at_most("none of them left", 8, before, warm + slack);
  at_most("their heap trimmed", 9, before, slack);
  return bad;
}
