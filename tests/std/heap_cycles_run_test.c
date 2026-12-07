// Makes and closes 2,000 heaps through heap_cycles_run.pia and checks
// that close gave back every mapping make took (issue #1069). On Linux
// it counts the lines of /proc/self/maps before and after; elsewhere it
// checks only that every heap was made and used.
#include <stdint.h>
#include <stdio.h>

int32_t cycles(int64_t n);

// The process's mappings, or -1 where /proc/self/maps is missing.
static long mappings(void) {
  FILE *f = fopen("/proc/self/maps", "r");
  if (!f)
    return -1;
  long lines = 0;
  for (int ch; (ch = fgetc(f)) != EOF;)
    lines += ch == '\n';
  fclose(f);
  return lines;
}

int main(void) {
  long before = mappings();
  if (cycles(2000) != 1) {
    fprintf(stderr, "a heap was not made, or did not lend a block\n");
    return 1;
  }
  long after = mappings();
  // A few mappings may come and go with stdio; a heap left behind leaves
  // about 22, so 2,000 heaps leave tens of thousands.
  if (before >= 0 && after > before + 8) {
    fprintf(stderr, "close left %ld mappings behind (%ld before, %ld after)\n",
            after - before, before, after);
    return 1;
  }
  return 0;
}
