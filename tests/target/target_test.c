// Compares the model of this target in src/irgen/Target.pia, which proofs
// and code generation take as true of the machine, with what the machine
// says of itself (ADR 0102, section 7). A machine that disagrees fails the
// test: the model, or the axioms it was proved to meet, must change.
//
// The argument is Target.pia itself: each of the theory's functions must be
// checked here, so that a new fact comes with the question that tests it.

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#if defined(__APPLE__)
#include <sys/sysctl.h>
#else
#include <cpuid.h>
#include <immintrin.h>
#endif

size_t ptr_bits(void), max_align(void), page_size(void), cache_line(void),
    vector_bits(void), masked_bits(void), l1d_bytes(void), l2_bytes(void),
    heap_bytes(void), rope_shift(void);
_Bool little_endian(void), rmw_flags(void), store_releases(void),
    load_acquires(void);

static int bad;
static const char *checked[64];
static size_t checks;

enum how {
  EXACTLY,  // the machine has the model's value
  AT_LEAST, // the model is the smallest part's, or what every one can do
  IF_SAID   // the same, of a machine that may be virtual and not say
};

// What the machine says of the fact `name`; 0 when it does not say.
static void fact(const char *name, size_t model, size_t machine, enum how how) {
  int ok = how == EXACTLY ? machine == model : machine >= model;
  checked[checks++] = name;
  if (how == IF_SAID && machine == 0) {
    printf("%-15s model %zu, and this machine does not say\n", name, model);
    return;
  }
  printf("%-15s model %zu, machine %zu%s\n", name, model, machine,
         ok               ? ""
         : how == EXACTLY ? "  FAILED"
                          : "  FAILED: less than the model");
  bad |= !ok;
}

// The least alignment of malloc's blocks over many sizes, all live at once
// so that no address is given twice.
static size_t malloc_alignment(void) {
  enum { BLOCKS = 6000 };
  static void *blocks[BLOCKS];
  uintptr_t all = 0;
  for (size_t i = 0; i < BLOCKS; ++i) {
    size_t size = i < 5000 ? i + 1 : (i - 4999) * 997;
    blocks[i] = malloc(size);
    if (!blocks[i]) {
      perror("malloc");
      exit(1);
    }
    all |= (uintptr_t)blocks[i];
  }
  for (size_t i = 0; i < BLOCKS; ++i)
    free(blocks[i]);
  return (size_t)(all & -all);
}

// Whether this much address space can be reserved, as a default heap does.
static size_t reservable(size_t bytes) {
#if defined(MAP_NORESERVE)
  int flags = MAP_PRIVATE | MAP_ANON | MAP_NORESERVE;
#else
  int flags = MAP_PRIVATE | MAP_ANON;
#endif
  void *p = mmap(NULL, bytes, PROT_NONE, flags, -1, 0);
  if (p == MAP_FAILED) {
    perror("mmap");
    return 0;
  }
  munmap(p, bytes);
  return bytes;
}

#if defined(__APPLE__)
static size_t ask(const char *name) {
  uint64_t v = 0;
  size_t n = sizeof v;
  return sysctlbyname(name, &v, &n, NULL, 0) == 0 ? (size_t)v : 0;
}

static size_t line_size(void) { return ask("hw.cachelinesize"); }

// The performance cores', which `hw.l1dcachesize` is not.
static size_t l1d_size(void) { return ask("hw.perflevel0.l1dcachesize"); }
static size_t l2_size(void) { return ask("hw.perflevel0.l2cachesize"); }

static size_t widest_vector(void) {
  return ask("hw.optional.AdvSIMD") || ask("hw.optional.neon") ? 128 : 0;
}

// NEON has no masked load or store.
static size_t narrowest_mask(void) { return 0; }

// Whether an atomic add that carries and overflows changes the flags. They
// start as `cmp` of equal values leaves them, which the add would not.
static int add_sets_flags(void) {
  uint64_t before, after, one = 1, old;
  uint64_t cell = UINT64_MAX;
  if (!ask("hw.optional.armv8_1_atomics")) {
    printf("this CPU has no LSE atomics\n");
    bad = 1;
    return 0;
  }
  __asm__ volatile(".arch_extension lse\n"
                   "cmp xzr, xzr\n"
                   "mrs %0, nzcv\n"
                   "ldaddal %3, %2, [%4]\n"
                   "mrs %1, nzcv\n"
                   : "=&r"(before), "=&r"(after), "=&r"(old)
                   : "r"(one), "r"(&cell)
                   : "cc", "memory");
  return before != after;
}
#else
// The line `clflush` flushes, which is a cache line, from the CPU itself; the
// kernel's figure, where /sys has one, must agree.
static size_t line_size(void) {
  unsigned a, b, c, d;
  if (!__get_cpuid(1, &a, &b, &c, &d))
    return 0;
  size_t line = ((b >> 8) & 0xff) * 8;
  FILE *f = fopen(
      "/sys/devices/system/cpu/cpu0/cache/index0/coherency_line_size", "r");
  size_t kernel;
  if (f) {
    if (fscanf(f, "%zu", &kernel) == 1 && kernel != line) {
      printf("the CPU's line is %zu bytes and the kernel's %zu\n", line,
             kernel);
      bad = 1;
    }
    fclose(f);
  }
  return line;
}

static size_t cache_size(int name) {
  long n = sysconf(name);
  return n > 0 ? (size_t)n : 0;
}
static size_t l1d_size(void) { return cache_size(_SC_LEVEL1_DCACHE_SIZE); }
static size_t l2_size(void) { return cache_size(_SC_LEVEL2_CACHE_SIZE); }

static size_t widest_vector(void) {
  __builtin_cpu_init();
  return __builtin_cpu_supports("avx512f") ? 512
         : __builtin_cpu_supports("avx2")  ? 256
                                           : 128;
}

__attribute__((target("avx2"))) static int masks_32(void) {
  int32_t out[8] = {0}, mask[8] = {-1, 0, 0, -1, 0, -1, 0, 0};
  _mm256_maskstore_epi32(out, _mm256_loadu_si256((const __m256i *)mask),
                         _mm256_set1_epi32(7));
  for (int i = 0; i < 8; ++i)
    if (out[i] != (mask[i] ? 7 : 0))
      return 0;
  return 1;
}

// The narrowest lane AVX2 masks; AVX-512's narrower ones are not in the
// model, whose CPU is x86-64-v3.
static size_t narrowest_mask(void) {
  return __builtin_cpu_supports("avx2") && masks_32() ? 32 : 0;
}

static int add_sets_flags(void) {
  uint32_t overflows = 0x7fffffffu, carries = 0xffffffffu, neither = 1;
  unsigned char o1, c1, o2, c2, o3, c3;
#define ADD(cell, o, c)                                                        \
  __asm__ volatile("lock addl $1, %2\n seto %0\n setc %1\n"                    \
                   : "=&q"(o), "=&q"(c), "+m"(cell)                            \
                   :                                                           \
                   : "cc")
  ADD(overflows, o1, c1);
  ADD(carries, o2, c2);
  ADD(neither, o3, c3);
#undef ADD
  return o1 && !c1 && !o2 && c2 && !o3 && !c3;
}
#endif

// Each function the theory declares is among those checked.
static void complete(const char *path) {
  FILE *f = fopen(path, "r");
  char line[512], name[64], next;
  size_t declared = 0;
  if (!f) {
    perror(path);
    exit(1);
  }
  while (fgets(line, sizeof line, f) && strncmp(line, "end", 3) != 0) {
    if (sscanf(line, " let spec %63[a-z0-9_] %c", name, &next) != 2 ||
        next != ':')
      continue; // `is_pow2 (n : usize)` is a definition, not a fact
    ++declared;
    size_t i = 0;
    while (i < checks && strcmp(checked[i], name) != 0)
      ++i;
    if (i == checks) {
      printf("%-15s FAILED: the theory declares it and nothing here checks "
             "it\n",
             name);
      bad = 1;
    }
  }
  fclose(f);
  if (declared == 0) {
    printf("no `let spec` in %s\n", path);
    bad = 1;
  }
}

int main(int argc, char **argv) {
  const uint16_t two = 1;
  unsigned char low;
  memcpy(&low, &two, 1);

  fact("ptr_bits", ptr_bits(), 8 * sizeof(void *), EXACTLY);
  fact("little_endian", little_endian(), low == 1, EXACTLY);
  fact("max_align", max_align(), malloc_alignment(), AT_LEAST);
  fact("page_size", page_size(), (size_t)sysconf(_SC_PAGESIZE), EXACTLY);
  fact("cache_line", cache_line(), line_size(), EXACTLY);
  fact("vector_bits", vector_bits(), widest_vector(), AT_LEAST);
  fact("masked_bits", masked_bits(), narrowest_mask(), EXACTLY);
  fact("rmw_flags", rmw_flags(), (size_t)add_sets_flags(), EXACTLY);
  fact("l1d_bytes", l1d_bytes(), l1d_size(), IF_SAID);
  fact("l2_bytes", l2_bytes(), l2_size(), IF_SAID);
  fact("heap_bytes", heap_bytes(), reservable(heap_bytes()), EXACTLY);
  fact("rope_shift", (size_t)1 << rope_shift(), (size_t)sysconf(_SC_PAGESIZE),
       EXACTLY);
  // The architecture says these, and tests/memory:litmus_test runs what
  // rests on them: under x86-TSO a relaxed message passes in order.
#if defined(__x86_64__)
  int tso = 1;
#else
  int tso = 0;
#endif
  fact("store_releases", store_releases(), (size_t)tso, EXACTLY);
  fact("load_acquires", load_acquires(), (size_t)tso, EXACTLY);

  if (argc != 2) {
    fprintf(stderr, "usage: target_test <Target.pia>\n");
    return 2;
  }
  complete(argv[1]);
  return bad;
}
