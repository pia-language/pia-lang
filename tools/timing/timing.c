// Times each form of battery.py on operands chosen to provoke a difference,
// and says which show none (ADR 0104, section 1).
//
// This is the method of dudect (Reparaz, Balasch and Verbauwhede, "Dude, is my
// code constant time?", DATE 2017): samples of the classes of operands in
// random order, the slowest cut off since they are interrupts, and Welch's
// t-test between each class and random operands. A difference has to show in
// three fresh sets of samples to count, since a few thousand tests at 4.5
// standard errors find one by chance.
//
// Finding nothing says only that a difference is smaller than what would have
// been seen, so each result has that number. Two controls show that the
// battery sees at all: a form that does one more addition for one class, which
// has to be found or no result counts, and one that takes no operand, in which
// nothing may be.
#include "battery.h"

#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(__linux__)
#include <sched.h>
#if defined(__aarch64__)
#include <sys/auxv.h>
#endif
#elif defined(__APPLE__)
#include <pthread.h>
#include <sys/sysctl.h>
#endif

enum { kPool = 1024, kClasses = 13, kSamples = 260000, kRounds = 3 };
static const double kLimit = 4.5;

static uint64_t state = 0x9e3779b97f4a7c15u;
static uint64_t next(void) {
  // xorshift64*
  state ^= state >> 12;
  state ^= state << 25;
  state ^= state >> 27;
  return state * 0x2545f4914f6cdd1du;
}

#if defined(__x86_64__)
#define ARCH "x86_64"
#include <cpuid.h>
#include <x86intrin.h>
static inline uint64_t now(void) {
  _mm_lfence();
  uint64_t t = __rdtsc();
  _mm_lfence();
  return t;
}
static void setDit(int on) { (void)on; }
static int hasDit(void) { return 0; }
#else
#define ARCH "arm64"
static inline uint64_t now(void) {
  uint64_t t;
  __asm__ volatile("isb\n mrs %0, cntvct_el0\n isb" : "=r"(t));
  return t;
}
// PSTATE.DIT, by the name that an assembler for Armv8.0 knows too.
static void setDit(int on) {
  uint64_t v = on ? 1u << 24 : 0;
  __asm__ volatile("msr S3_3_C4_C2_5, %0\n isb" : : "r"(v));
}
#if defined(__APPLE__)
static int sysctlOn(const char *name) {
  int v = 0;
  size_t n = sizeof(v);
  return sysctlbyname(name, &v, &n, NULL, 0) == 0 && v != 0;
}
static int hasDit(void) { return sysctlOn("hw.optional.arm.FEAT_DIT"); }
#else
static int hasDit(void) { return (getauxval(AT_HWCAP) >> 24) & 1; }
#endif
#endif

static int has(const char *feature) {
  if (!*feature)
    return 1;
#if defined(__x86_64__)
#define HAS(name)                                                              \
  if (!strcmp(feature, name))                                                  \
  return __builtin_cpu_supports(name) != 0
  HAS("ssse3");
  HAS("sse4.1");
  HAS("popcnt");
  HAS("avx");
  HAS("avx2");
  HAS("avx512vl");
  HAS("avx512vbmi");
  HAS("avx512dq");
  HAS("bmi");
  HAS("bmi2");
  HAS("aes");
  HAS("pclmul");
#undef HAS
  unsigned a, b, c, d;
  if (!strcmp(feature, "lzcnt"))
    return __get_cpuid(0x80000001, &a, &b, &c, &d) && (c >> 5 & 1);
  if (!strcmp(feature, "sse4a"))
    return __get_cpuid(0x80000001, &a, &b, &c, &d) && (c >> 6 & 1);
  if (!strcmp(feature, "adx"))
    return __get_cpuid_count(7, 0, &a, &b, &c, &d) && (b >> 19 & 1);
  if (!strcmp(feature, "sha"))
    return __get_cpuid_count(7, 0, &a, &b, &c, &d) && (b >> 29 & 1);
#elif defined(__APPLE__)
  char name[64];
  snprintf(name, sizeof(name), "hw.optional.arm.FEAT_%s", feature);
  return sysctlOn(name);
#else
  unsigned long caps = getauxval(AT_HWCAP);
  if (!strcmp(feature, "AES"))
    return caps >> 3 & 1;
  if (!strcmp(feature, "PMULL"))
    return caps >> 4 & 1;
  if (!strcmp(feature, "SHA256"))
    return caps >> 6 & 1;
  if (!strcmp(feature, "SHA3"))
    return caps >> 17 & 1;
  if (!strcmp(feature, "SHA512"))
    return caps >> 21 & 1;
  if (!strcmp(feature, "SVE"))
    return caps >> 22 & 1;
#endif
  return 0;
}

static void cpuName(char *out, size_t n) {
  snprintf(out, n, "unknown");
#if defined(__x86_64__)
  unsigned r[12];
  for (unsigned i = 0; i < 3; ++i)
    __get_cpuid(0x80000002 + i, &r[4 * i], &r[4 * i + 1], &r[4 * i + 2],
                &r[4 * i + 3]);
  unsigned a, b, c, d;
  __get_cpuid(1, &a, &b, &c, &d);
  unsigned family = (a >> 8 & 15) + ((a >> 8 & 15) == 15 ? a >> 20 & 255 : 0);
  unsigned model = (a >> 4 & 15) | (a >> 12 & 0xf0);
  char brand[49];
  memcpy(brand, r, 48);
  brand[48] = 0;
  const char *from = brand;
  while (*from == ' ')
    ++from;
  snprintf(out, n, "%s, family %u model %u", from, family, model);
#elif defined(__APPLE__)
  size_t size = n;
  sysctlbyname("machdep.cpu.brand_string", out, &size, NULL, 0);
#else
  FILE *f =
      fopen("/sys/devices/system/cpu/cpu0/regs/identification/midr_el1", "r");
  if (f) {
    if (fscanf(f, "%63s", out) != 1)
      snprintf(out, n, "unknown");
    fclose(f);
  }
#endif
}

// The classes: each operand alone and both at once, beside random ones.
static void fill(uint8_t *to, int kind) {
  uint64_t w[8];
  for (int i = 0; i < 8; ++i)
    w[i] = next();
  switch (kind) {
  case 0: // random
    break;
  case 1: // zero
    memset(w, 0, sizeof(w));
    break;
  case 2: // one, in every 64 bits
    for (int i = 0; i < 8; ++i)
      w[i] = 1;
    break;
  case 3: // all bits set
    memset(w, 0xff, sizeof(w));
    break;
  case 4: // the top bit of every byte
    memset(w, 0x80, sizeof(w));
    break;
  case 5: // one bit, anywhere
    for (int i = 0; i < 8; ++i)
      w[i] = (uint64_t)1 << (w[i] & 63);
    break;
  case 6: // small numbers, as an early exit looks for
    for (int i = 0; i < 8; ++i)
      w[i] &= 0xff;
    break;
  }
  memcpy(to, w, sizeof(w));
}

static const struct {
  const char *name;
  int a, b;
} kKinds[kClasses] = {
    {"random", 0, 0},        {"0, 0", 1, 1},       {"1, 1", 2, 2},
    {"ones, ones", 3, 3},    {"tops, tops", 4, 4}, {"a bit, a bit", 5, 5},
    {"small, small", 6, 6},  {"0, random", 1, 0},  {"random, 0", 0, 1},
    {"1, random", 2, 0},     {"random, 1", 0, 2},  {"random, ones", 0, 3},
    {"random, small", 0, 6},
};

static Operands pool[kClasses][kPool];
static uint32_t took[kSamples];
static uint8_t kindOf[kSamples];

static int less(const void *x, const void *y) {
  uint32_t a = *(const uint32_t *)x, b = *(const uint32_t *)y;
  return (a > b) - (a < b);
}

typedef struct {
  double t;      // the largest |t| of a class against random operands
  int kind;      // that class
  double differ; // its difference in ticks for one instruction
  double seen;   // the smallest difference that every class would have shown
} Result;

static Result measure(const Form *f, int repeats) {
  for (int i = 0; i < kSamples; ++i) {
    int k = (int)(next() % kClasses);
    const Operands *o = &pool[k][next() % kPool];
    // In the cache, whichever it is.
    Operands here = *o;
    __asm__ volatile("" : : "r"(&here) : "memory");
    uint64_t from = now();
    for (int r = 0; r < repeats; ++r)
      f->run(&here);
    took[i] = (uint32_t)(now() - from);
    kindOf[i] = (uint8_t)k;
  }
  static uint32_t sorted[kSamples];
  memcpy(sorted, took, sizeof(took));
  qsort(sorted, kSamples, sizeof(sorted[0]), less);
  Result out = {0, 0, 0, 0};
  // Cut at a few places, since a difference may be in the tail.
  static const double kCuts[] = {0.5, 0.8, 0.95};
  for (unsigned c = 0; c < sizeof(kCuts) / sizeof(kCuts[0]); ++c) {
    uint32_t top = sorted[(int)(kCuts[c] * (kSamples - 1))];
    double n[kClasses] = {0}, mean[kClasses] = {0}, m2[kClasses] = {0};
    for (int i = 0; i < kSamples; ++i) {
      if (took[i] > top)
        continue;
      int k = kindOf[i];
      double x = took[i];
      n[k] += 1;
      double d = x - mean[k];
      mean[k] += d / n[k];
      m2[k] += d * (x - mean[k]);
    }
    double each = (double)repeats * f->times;
    for (int k = 1; k < kClasses; ++k) {
      // A class with next to nothing under the cut is a slower one.
      if (n[k] < 100 || n[0] < 100) {
        out.t = 1e6;
        out.kind = k;
        continue;
      }
      double error =
          sqrt(m2[0] / (n[0] - 1) / n[0] + m2[k] / (n[k] - 1) / n[k]);
      double differ = mean[k] - mean[0];
      // Ticks are whole numbers, so all may be the same.
      double t = error > 0 ? fabs(differ) / error : (differ != 0 ? 1e6 : 0);
      if (t > out.t) {
        out.t = t;
        out.kind = k;
        out.differ = differ / each;
      }
      if (c == 2 && kLimit * error / each > out.seen)
        out.seen = kLimit * error / each;
    }
  }
  return out;
}

// Whether `f` shows no difference, over as many rounds as it takes to say.
static int same(const Form *f, int repeats, Result *r, int *rounds) {
  for (*rounds = 1;; ++*rounds) {
    *r = measure(f, repeats);
    if (r->t < kLimit)
      return 1;
    if (*rounds == kRounds)
      return 0;
  }
}

int main(int argc, char **argv) {
  int dit = 0;
  const char *only = NULL;
  for (int i = 1; i < argc; ++i) {
    if (!strcmp(argv[i], "--dit"))
      dit = 1;
    else
      only = argv[i];
  }
  if (dit && !hasDit()) {
    fprintf(stderr, "timing: this CPU has no DIT\n");
    return 3;
  }
#if defined(__linux__)
  cpu_set_t set;
  CPU_ZERO(&set);
  CPU_SET(sched_getcpu(), &set);
  sched_setaffinity(0, sizeof(set), &set);
#elif defined(__APPLE__)
  // A performance core.
  pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0);
#endif
  for (int k = 0; k < kClasses; ++k)
    for (int i = 0; i < kPool; ++i) {
      fill(pool[k][i].a, kKinds[k].a);
      fill(pool[k][i].b, kKinds[k].b);
    }
#if defined(__aarch64__)
  if (hasDit())
    setDit(dit);
  uint64_t hz;
  __asm__ volatile("mrs %0, cntfrq_el0" : "=r"(hz));
  // A tick may be 40 ns.
  const int repeats = hz < 500000000 ? 24 : 4;
#else
  const int repeats = 1;
#endif

  char cpu[128];
  cpuName(cpu, sizeof(cpu));
  printf("{\n  \"arch\": \"" ARCH
         "\",\n  \"cpu\": \"%s\",\n  \"dit\": %s,\n  \"samples\": %d,\n"
         "  \"limit\": %.1f,\n  \"forms\": [\n",
         cpu, dit ? "true" : "false", kSamples, kLimit);
  int bad = 0, first = 1;
  for (int i = 0; i < kFormCount; ++i) {
    const Form *f = &kForms[i];
    const int control = f->key[0] == '!';
    if (!control && ((only && strcmp(only, f->key)) || !has(f->needs)))
      continue;
    Result r;
    int rounds;
    int ok = same(f, repeats, &r, &rounds);
    if (!strcmp(f->key, "!differs") && ok) {
      fprintf(stderr,
              "timing: one more addition was not seen (t = %.1f), so "
              "nothing here counts\n",
              r.t);
      bad = 1;
    }
    if (!strcmp(f->key, "!same") && !ok) {
      fprintf(stderr,
              "timing: no operand, and yet a difference (t = %.1f), so "
              "nothing here counts\n",
              r.t);
      bad = 1;
    }
    printf("%s    {\"key\": \"%s\", \"form\": \"%s\", \"same\": %s, "
           "\"t\": %.1f, \"rounds\": %d, \"class\": \"%s\", "
           "\"ticks\": %.4f, \"seen\": %.4f}",
           first ? "" : ",\n", f->key, f->form, ok ? "true" : "false", r.t,
           rounds, kKinds[r.kind].name, r.differ, r.seen);
    first = 0;
    fflush(stdout);
  }
  printf("\n  ]\n}\n");
  return bad;
}
