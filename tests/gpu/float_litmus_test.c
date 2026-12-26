// The litmus battery for the Apple GPU's float model (ADR 0068, sections
// 6 and 7): every kernel of float_litmus.pia on the GPU, checked twice.
// The inputs are random bit patterns, so they cover the whole exponent
// range, mixed with the cases a device is most likely to treat
// differently: subnormals, zeros of both signs, the smallest normals, the
// largest finite values, infinities and NaNs.
//
// The first check is against the same spread on the CPU, bit for bit, on
// every cell that involves no subnormal: there the device must round as
// IEEE 754 does and must not fuse a product into a sum it was told to
// keep apart. The second is against the facts the verifier assumes of
// placed float code (src/verify/FloatTerms.cpp, deviceOp), on every cell: they hold
// whether the device keeps subnormals or reads and returns them as zero,
// which an Apple GPU does. A cell that breaks either fails the test, and
// the cells where the device and the CPU differ are counted by cause.

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define N 1000003u
#define ROW 8u

typedef void cpu2(const float *, uint64_t, const float *, uint64_t, float *,
                  uint64_t);
typedef int32_t gpu2(const float *, uint64_t, const float *, uint64_t, float *,
                     uint64_t);
cpu2 add_cpu, sub_cpu, mul_cpu, lt_cpu, le_cpu, eq_cpu, rows_cpu;
gpu2 add_gpu, sub_gpu, mul_gpu, lt_gpu, le_gpu, eq_gpu, rows_gpu, dot_gpu;
void muladd_cpu(const float *, uint64_t, const float *, uint64_t, const float *,
                uint64_t, float *, uint64_t);
int32_t muladd_gpu(const float *, uint64_t, const float *, uint64_t,
                   const float *, uint64_t, float *, uint64_t);
int32_t fused_gpu(const float *, uint64_t, const float *, uint64_t,
                  const float *, uint64_t, float *, uint64_t);
int32_t copy_gpu(const float *, uint64_t, float *, uint64_t);
void neg_cpu(const float *, uint64_t, float *, uint64_t);
int32_t neg_gpu(const float *, uint64_t, float *, uint64_t);

// The model's constants for f32: the relative error of one rounding, the
// smallest normal, and the least magnitude that rounds to an infinity.
static const double EPS = 0x1p-24, NORMAL = 0x1p-126;
static const double OVERFLOW_AT = 0x1p128 - 0x1p103;
// The exact results below are computed in double, which is itself rounded
// when two addends are far apart: this covers that.
static const double DOUBLE_EPS = 0x1p-52;

static uint64_t state = 0x9e3779b97f4a7c15ull;

static uint32_t next(void) {
  state ^= state << 13;
  state ^= state >> 7;
  state ^= state << 17;
  return (uint32_t)(state >> 16);
}

static float from_bits(uint32_t u) {
  float f;
  memcpy(&f, &u, 4);
  return f;
}

static uint32_t bits(float f) {
  uint32_t u;
  memcpy(&u, &f, 4);
  return u;
}

// One input: a random pattern, or one of the edge classes.
static float input(void) {
  uint32_t r = next(), sign = next() & 0x80000000u;
  switch (r % 16) {
  case 0:
    return from_bits(sign | (next() & 0x007fffffu)); // subnormal
  case 1:
    return from_bits(sign); // zero
  case 2:
    return from_bits(sign | 0x00800000u | (next() & 0xffu)); // smallest normals
  case 3:
    return from_bits(sign | 0x7f7fff00u | (next() & 0xffu)); // largest finite
  case 4:
    return from_bits(sign | 0x7f800000u); // infinity
  case 5:
    return from_bits(sign | 0x7fc00000u | (next() & 0xffu)); // NaN
  case 6:
  case 7:
  case 8: // near 1
    return from_bits(sign | 0x3f000000u | (next() & 0x01ffffffu));
  case 9:
  case 10: // small normals
    return from_bits(sign | ((1u + next() % 60u) << 23) |
                     (next() & 0x007fffffu));
  default:
    return from_bits(next());
  }
}

static int subnormal(float f) {
  return f != 0.0f && fabsf(f) < 1.17549435e-38f;
}

// Whether the exact value `e` is below the normal range. The device
// flushes such a result even where rounding it would have given the
// smallest normal, which a test of the CPU's rounded result misses.
static int below_normal(double e) { return e != 0.0 && fabs(e) < 0x1p-126; }

static int same(float x, float y) {
  return bits(x) == bits(y) || (isnan(x) && isnan(y));
}

struct tally {
  const char *name;
  uint64_t n, differ, nan, subnormal_out, subnormal_in, wrong, unmodelled;
};

static void report(const char *what, const struct tally *t, uint64_t i,
                   float gpu, float cpu, const float *in, unsigned count) {
  if ((what[0] == 'w' ? t->wrong : t->unmodelled) > 5)
    return;
  fprintf(stderr, "%s[%llu] %s: GPU %08x (%g), CPU %08x (%g), inputs", t->name,
          (unsigned long long)i, what, bits(gpu), gpu, bits(cpu), cpu);
  for (unsigned j = 0; j < count; ++j)
    fprintf(stderr, " %08x (%g)", bits(in[j]), in[j]);
  fprintf(stderr, "\n");
}

// One cell: `flushed` says a subnormal was involved, `modelled` that the
// GPU's value satisfies the verifier's facts.
static void cell(struct tally *t, uint64_t i, float gpu, float cpu, int flushed,
                 int modelled, const float *in, unsigned count) {
  ++t->n;
  if (!modelled) {
    ++t->unmodelled;
    report("breaks the model", t, i, gpu, cpu, in, count);
  }
  if (same(gpu, cpu))
    return;
  ++t->differ;
  if (!flushed) {
    ++t->wrong;
    report("wrong bits", t, i, gpu, cpu, in, count);
  } else if (isnan(gpu) || isnan(cpu)) {
    ++t->nan;
  } else if (subnormal(cpu)) {
    ++t->subnormal_out;
  } else {
    ++t->subnormal_in;
  }
}

static int done(const struct tally *t) {
  printf("%-7s %llu of %llu cells differ from the CPU: subnormal result "
         "%llu, subnormal input %llu, NaN from a subnormal %llu, wrong %llu; "
         "%llu break the model\n",
         t->name, (unsigned long long)t->differ, (unsigned long long)t->n,
         (unsigned long long)t->subnormal_out,
         (unsigned long long)t->subnormal_in, (unsigned long long)t->nan,
         (unsigned long long)t->wrong, (unsigned long long)t->unmodelled);
  return t->wrong != 0 || t->unmodelled != 0;
}

static int ran(const char *name, int32_t status) {
  if (status == 0)
    return 1;
  fprintf(stderr, "%s: the GPU run failed with %d\n", name, status);
  return 0;
}

// The verifier's facts of a rounded result `r` of the exact value `e`
// whose operands are finite: finite when `e` is clear of the overflow
// threshold, and within `eps |e| + slack` of it when finite.
static int rounded(float r, double e, double slack) {
  if (fabs(e) + 2 * NORMAL < OVERFLOW_AT && !isfinite(r))
    return 0;
  if (!isfinite(r))
    return 1;
  return fabs((double)r - e) <= (EPS + DOUBLE_EPS) * fabs(e) + slack;
}

static double sum_slack(void) { return 4 * NORMAL; }

static double product_slack(float a, float b) {
  return NORMAL * (fabs((double)a) + fabs((double)b) + 2);
}

static int sum_ok(float r, float a, float b, int sub) {
  if (!isfinite(a) || !isfinite(b))
    return 1;
  return rounded(r, sub ? (double)a - b : (double)a + b, sum_slack());
}

static int mul_ok(float r, float a, float b) {
  if (!isfinite(a) || !isfinite(b))
    return 1;
  return rounded(r, (double)a * b, product_slack(a, b));
}

// `a * b + d`, strict or fused: the product is within its own bound of
// the exact one, and the sum is rounded from there.
static int muladd_ok(float r, float a, float b, float d) {
  if (!isfinite(a) || !isfinite(b) || !isfinite(d))
    return 1;
  double p = (double)a * b;
  double perr = EPS * fabs(p) + product_slack(a, b);
  if (fabs(p) + perr + fabs((double)d) + 2 * NORMAL < OVERFLOW_AT &&
      !isfinite(r))
    return 0;
  if (!isfinite(r))
    return 1;
  double e = fma((double)a, (double)b, (double)d);
  return fabs((double)r - e) <=
         perr + (EPS + DOUBLE_EPS) * (fabs(e) + perr) + sum_slack();
}

// A comparison, 1 or 0 in `r`: `what` is '<', 'l' for <= or '='. It
// agrees with the order of the values wherever they are at least two
// smallest normals apart.
static int order_ok(float r, float a, float b, char what) {
  if (r != 0.0f && r != 1.0f)
    return 0;
  if (!isfinite(a) || !isfinite(b))
    return 1;
  double gap = 2 * NORMAL, x = a, y = b;
  if (what == '=')
    return r == 0.0f || fabs(x - y) < gap;
  // As differences: a sum with `gap` would be rounded away in double.
  if (r == 1.0f)
    return x - y < gap;
  return !(y - x >= gap);
}

// Pia.Float.Matvec's bound for a licensed dot product of ROW terms on the
// device: gamma ROW of the sum of magnitudes, and for each term the step
// error that flushing allows.
static int dot_ok(float r, const float *a, const float *b) {
  double e = 0, mag = 0, ba = 0, bb = 0;
  for (unsigned j = 0; j < ROW; ++j) {
    if (!isfinite(a[j]) || !isfinite(b[j]))
      return 1;
    e += (double)a[j] * b[j];
    mag += fabs((double)a[j] * b[j]);
    ba = fmax(ba, fabs((double)a[j]));
    bb = fmax(bb, fabs((double)b[j]));
  }
  // The bound's own precondition: the terms cannot overflow in any order.
  if (ROW * (ba * bb) > 1.0e30)
    return 1;
  if (!isfinite(r))
    return 0;
  double gamma = 1.01 * (ROW + 1) * EPS;
  return fabs((double)r - e) <=
         (gamma + ROW * DOUBLE_EPS) * mag + 1.01 * ROW * NORMAL * (ba + bb + 6);
}

// Whether the CPU's strict reduction of a row meets a subnormal on the
// way: in an input, a product or a partial sum.
static int row_flushes(const float *a, const float *b) {
  volatile float s = 0.0f;
  for (unsigned j = 0; j < ROW; ++j) {
    volatile float p = a[j] * b[j];
    if (subnormal(a[j]) || subnormal(b[j]) || below_normal((double)a[j] * b[j]))
      return 1;
    s = s + p;
    if (subnormal(s))
      return 1;
  }
  return 0;
}

int main(void) {
  float *a = malloc(4 * N * ROW), *b = malloc(4 * N * ROW), *d = malloc(4 * N);
  float *cpu = malloc(4 * N), *gpu = malloc(4 * N);
  if (!a || !b || !d || !cpu || !gpu)
    return 2;
  for (uint64_t i = 0; i < (uint64_t)N * ROW; ++i) {
    a[i] = input();
    b[i] = input();
  }
  // The later rows have one side of ordinary magnitude, so that the dot
  // product's bound is exercised and not only its precondition.
  for (uint64_t i = (uint64_t)N * ROW / 2; i < (uint64_t)N * ROW; ++i) {
    a[i] = from_bits((next() & 0x80000000u) | 0x3f000000u |
                     (next() & 0x01ffffffu));
    if (next() % 64 == 0)
      a[i] = from_bits(next() & 0x807fffffu);
  }
  for (uint64_t i = 0; i < N; ++i)
    d[i] = input();
  int bad = 0;

  struct {
    const char *name;
    cpu2 *cpu;
    gpu2 *gpu;
    char what;
  } binary[] = {{"add", add_cpu, add_gpu, '+'}, {"sub", sub_cpu, sub_gpu, '-'},
                {"mul", mul_cpu, mul_gpu, '*'}, {"lt", lt_cpu, lt_gpu, '<'},
                {"le", le_cpu, le_gpu, 'l'},    {"eq", eq_cpu, eq_gpu, '='}};
  for (unsigned k = 0; k < sizeof binary / sizeof binary[0]; ++k) {
    struct tally t = {binary[k].name, 0, 0, 0, 0, 0, 0, 0};
    char what = binary[k].what;
    binary[k].cpu(a, N, b, N, cpu, N);
    if (!ran(t.name, binary[k].gpu(a, N, b, N, gpu, N)))
      return 1;
    for (uint64_t i = 0; i < N; ++i) {
      float in[2] = {a[i], b[i]};
      int ok = what == '+'   ? sum_ok(gpu[i], a[i], b[i], 0)
               : what == '-' ? sum_ok(gpu[i], a[i], b[i], 1)
               : what == '*' ? mul_ok(gpu[i], a[i], b[i])
                             : order_ok(gpu[i], a[i], b[i], what);
      int flushed = subnormal(a[i]) || subnormal(b[i]) || subnormal(cpu[i]) ||
                    (what == '*' && below_normal((double)a[i] * b[i]));
      cell(&t, i, gpu[i], cpu[i], flushed, ok, in, 2);
    }
    bad |= done(&t);
  }

  // A load and a store keep the bits, subnormal or not.
  {
    struct tally t = {"copy", 0, 0, 0, 0, 0, 0, 0};
    if (!ran(t.name, copy_gpu(a, N, gpu, N)))
      return 1;
    for (uint64_t i = 0; i < N; ++i)
      cell(&t, i, gpu[i], a[i], 0, 1, &a[i], 1);
    bad |= done(&t);
  }

  // `0.0 - a`, a difference.
  {
    struct tally t = {"neg", 0, 0, 0, 0, 0, 0, 0};
    neg_cpu(a, N, cpu, N);
    if (!ran(t.name, neg_gpu(a, N, gpu, N)))
      return 1;
    for (uint64_t i = 0; i < N; ++i)
      cell(&t, i, gpu[i], cpu[i], subnormal(a[i]),
           sum_ok(gpu[i], 0.0f, a[i], 1), &a[i], 1);
    bad |= done(&t);
  }

  // Strict: twice rounded, as on the CPU.
  muladd_cpu(a, N, b, N, d, N, cpu, N);
  {
    struct tally t = {"muladd", 0, 0, 0, 0, 0, 0, 0};
    if (!ran(t.name, muladd_gpu(a, N, b, N, d, N, gpu, N)))
      return 1;
    for (uint64_t i = 0; i < N; ++i) {
      float in[3] = {a[i], b[i], d[i]};
      int flushed = subnormal(a[i]) || subnormal(b[i]) || subnormal(d[i]) ||
                    below_normal((double)a[i] * b[i]) || subnormal(cpu[i]);
      cell(&t, i, gpu[i], cpu[i], flushed, muladd_ok(gpu[i], a[i], b[i], d[i]),
           in, 3);
    }
    bad |= done(&t);
  }

  // Licensed to fuse: each cell is the twice-rounded value or the fused one.
  {
    struct tally t = {"fused", 0, 0, 0, 0, 0, 0, 0};
    uint64_t once = 0;
    if (!ran(t.name, fused_gpu(a, N, b, N, d, N, gpu, N)))
      return 1;
    for (uint64_t i = 0; i < N; ++i) {
      float in[3] = {a[i], b[i], d[i]};
      float f = fmaf(a[i], b[i], d[i]);
      int flushed = subnormal(a[i]) || subnormal(b[i]) || subnormal(d[i]) ||
                    below_normal((double)a[i] * b[i]) || subnormal(cpu[i]) ||
                    below_normal(fma((double)a[i], (double)b[i], (double)d[i]));
      int fusedHere = !same(gpu[i], cpu[i]) && same(gpu[i], f);
      once += fusedHere;
      cell(&t, i, gpu[i], fusedHere ? f : cpu[i], flushed,
           muladd_ok(gpu[i], a[i], b[i], d[i]), in, 3);
    }
    bad |= done(&t);
    printf("fused   %llu cells were rounded once\n", (unsigned long long)once);
  }

  // A strict reduction in each thread.
  rows_cpu(a, (uint64_t)N * ROW, b, (uint64_t)N * ROW, cpu, N);
  {
    struct tally t = {"rows", 0, 0, 0, 0, 0, 0, 0};
    if (!ran(t.name,
             rows_gpu(a, (uint64_t)N * ROW, b, (uint64_t)N * ROW, gpu, N)))
      return 1;
    for (uint64_t i = 0; i < N; ++i)
      cell(&t, i, gpu[i], cpu[i],
           row_flushes(&a[i * ROW], &b[i * ROW]) || subnormal(cpu[i]),
           dot_ok(gpu[i], &a[i * ROW], &b[i * ROW]), &a[i * ROW], ROW);
    bad |= done(&t);
  }

  // The licensed reduction: any order and any fusing, within the bound.
  {
    struct tally t = {"dot", 0, 0, 0, 0, 0, 0, 0};
    uint64_t bounded = 0;
    if (!ran(t.name,
             dot_gpu(a, (uint64_t)N * ROW, b, (uint64_t)N * ROW, gpu, N)))
      return 1;
    for (uint64_t i = 0; i < N; ++i) {
      bounded += isfinite(gpu[i]) && isfinite(cpu[i]);
      cell(&t, i, gpu[i], gpu[i], 1, dot_ok(gpu[i], &a[i * ROW], &b[i * ROW]),
           &a[i * ROW], ROW);
    }
    bad |= done(&t);
    printf("dot     %llu rows are finite on both\n",
           (unsigned long long)bounded);
  }

  free(a);
  free(b);
  free(d);
  free(cpu);
  free(gpu);
  return bad;
}
