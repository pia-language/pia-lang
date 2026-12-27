// Memory moves between types through one pool of pages (ADR 0132, #2026):
// spans_run.pia gives back most of a million records of one type and boxes
// a million of another, and the process must be charged for little more
// than what is live. It also boxes a record of each of 32 types, which must
// not reserve address space for each. macOS measures the process's
// footprint, phys_footprint; Linux measures the resident set.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if defined(__APPLE__)
#include <mach/mach.h>
#endif

uint64_t shift(int64_t n, int64_t group, int64_t step);
uint32_t many(uint64_t x, int64_t step);

static double charged[16];
static double mapped[16];

// The bytes the system charges the process for, or with `size` what it has
// mapped, in MiB.
static double usage(int size) {
#if defined(__APPLE__)
  task_vm_info_data_t info;
  mach_msg_type_number_t count = TASK_VM_INFO_COUNT;
  if (task_info(mach_task_self(), TASK_VM_INFO, (task_info_t)&info, &count) !=
      KERN_SUCCESS)
    return -1;
  return (size ? info.virtual_size : info.phys_footprint) / 1048576.0;
#else
  FILE *f = fopen("/proc/self/status", "r");
  if (!f)
    return -1;
  const char *name = size ? "VmSize:" : "VmRSS:";
  char line[256];
  long kib = -1;
  while (fgets(line, sizeof line, f))
    if (!strncmp(line, name, strlen(name)))
      kib = atol(line + strlen(name));
  fclose(f);
  return kib / 1024.0;
#endif
}

int32_t probe(int32_t step) {
  if (step >= 0 && step < 16) {
    charged[step] = usage(0);
    mapped[step] = usage(1);
  }
  return 0;
}

static int bad;

static void at_most(const char *what, double got, double most) {
  printf("%s: %.1f MiB\n", what, got);
  if (got < 0 || got > most) {
    fprintf(stderr, "%s: %.1f MiB, expected at most %.1f\n", what, got, most);
    bad = 1;
  }
}

int main(void) {
  if (many(7, 0) != 32) {
    fprintf(stderr, "a type did not keep what was boxed\n");
    return 1;
  }
  // A type maps the books its heap may grow into, under 1 GiB, and no room
  // for blocks; it touches a page of books and a run.
  at_most("address space for 31 more types", mapped[1] - mapped[0], 31 * 1024);
  at_most("memory for 31 more types", charged[1] - charged[0], 4);

  const int64_t n = 1000000;
  double start = usage(0);
  // The first type's survivors, one in fifty, are 512 in a row, 64 KiB, as
  // when a phase of a program leaves its tables behind. The pool gives
  // memory back a span of 1 MiB at a time, so that what stays keeps its
  // large pages: each group keeps the span it is in, two when it crosses a
  // boundary. The rest of those spans is for the next type.
  const double spans = n / (50 * 512) * 1.25, pool = 8, books = 12, slack = 4;
  uint64_t good = shift(n, 512, 2);
  if (good != 2 * (uint64_t)n) {
    fprintf(stderr, "%llu of %lld records came back\n",
            (unsigned long long)good, (long long)(2 * n));
    return 1;
  }
  double live = charged[2] - start;
  printf("a million records: %.1f MiB\n", live);
  at_most("one in fifty of them", charged[3] - start,
          spans + pool + books + slack);
  at_most("and a million of another type", charged[4] - start, live * 1.3);

  // Survivors scattered one by one leave one in each run of the first
  // type's, so no run goes back: the price of never giving one type's slot
  // to another (ADR 0132, section 3). Shown, not bounded.
  start = usage(0);
  if (shift(n, 1, 6) != 2 * (uint64_t)n)
    return 1;
  printf("scattered: %.1f MiB, then %.1f and %.1f\n", charged[6] - start,
         charged[7] - start, charged[8] - start);
  return bad;
}
