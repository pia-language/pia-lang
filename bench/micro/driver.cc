// The micro benchmark driver (ADR 0117, sections 1 and 2): one Google
// Benchmark program per language, linked with that language's cases.
//
// A case is a C function `uint64_t mb_<case>(int32_t n, int32_t iters)` in
// any language. It builds what it needs, runs its operations `iters` times,
// and calls micro_resume and micro_pause, defined here, around exactly the
// work to time; it starts paused. A case that cannot do its work (memory
// ran out) calls micro_fail, and the run is reported as an error. It returns a
// value made from every operation it timed, which the driver keeps. So the
// clock, the iteration count and the statistics are this file's, the same for
// every language, and only the work differs.
//
// The cases come from the header named by MICRO_CASES, a list of
// MICRO_CASE(name, items) lines, where items is the operations one
// iteration does at size n, MICRO_SIZES(...), the sizes to run, and
// optionally MICRO_LANGS(...), the programs tools/bench/micro_bench.py runs
// (pia, cpp and rust when it is missing), which this file ignores.
// MICRO_LANG names the language, which goes in each benchmark's name:
// <case>/<lang>/<n>.
//
// When the environment sets MICRO_COUNT=1, for a run under
// `valgrind --tool=cachegrind --instr-at-start=no`, the clock's
// resume and pause also turn cachegrind's instrumentation on and off, so
// the count is the timed operations' alone (section 4). Outside Valgrind a
// client request is a few instructions that do nothing.
//
// When it sets MICRO_PERF=1, resume and pause also start and stop the CPU's
// hardware counters (counters.h), and each benchmark reports
// `hw_<event>_per_item` counters (cycles, instructions, branch, L1 data, last
// level cache and data TLB misses) over the same timed region.

#include "bench/micro/counters.h"

#include <benchmark/benchmark.h>
#include <valgrind/cachegrind.h>

#include <cinttypes>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>

#define MICRO_STR2(x) #x
#define MICRO_STR(x) MICRO_STR2(x)

extern "C" {
#define MICRO_CASE(name, items) uint64_t mb_##name(int32_t n, int32_t iters);
#define MICRO_SIZES(...)
#define MICRO_LANGS(...)
#include MICRO_STR(MICRO_CASES)
#undef MICRO_CASE
#undef MICRO_SIZES
#undef MICRO_LANGS
}

namespace {

benchmark::State *current = nullptr;
bool counting = false;
bool perf = false;
bool failed = false;

using CaseFn = uint64_t (*)(int32_t, int32_t);

// Runs one case: the batch is the iteration count Google Benchmark asks
// for, done in one call, with the timer paused around everything the case
// does not mark as timed.
void runCase(benchmark::State &state, CaseFn fn, int64_t itemsPerIter) {
  int32_t n = static_cast<int32_t>(state.range(0));
  benchmark::IterationCount k = state.max_iterations;
  if (k > 1000000000)
    k = 1000000000;
  current = &state;
  if (perf)
    micro::resetCounters();
  while (state.KeepRunningBatch(k)) {
    state.PauseTiming();
    uint64_t kept = fn(n, static_cast<int32_t>(k));
    benchmark::DoNotOptimize(kept);
    state.ResumeTiming();
    if (state.skipped())
      break;
  }
  current = nullptr;
  state.SetItemsProcessed(state.iterations() * itemsPerIter);
  state.counters["items_per_iteration"] = static_cast<double>(itemsPerIter);
  if (!perf)
    return;
  double items = static_cast<double>(state.iterations()) *
                 static_cast<double>(itemsPerIter);
  for (int e = 0; e < micro::NumEvents; ++e) {
    int64_t total = micro::counterTotal(e);
    if (total >= 0 && items > 0)
      state.counters["hw_" + std::string(micro::eventName(e)) + "_per_item"] =
          static_cast<double>(total) / items;
  }
}

} // namespace

extern "C" int32_t micro_resume(int32_t) {
  if (current)
    current->ResumeTiming();
  if (counting)
    CACHEGRIND_START_INSTRUMENTATION;
  if (perf)
    micro::startCounters();
  return 0;
}

// A case calls micro_fail when it cannot do its work, such as when memory
// runs out; the run is then reported as an error rather than timed.
extern "C" int32_t micro_fail(int32_t code) {
  if (current)
    current->SkipWithError("the case failed (code " + std::to_string(code) +
                           "), so nothing it did was timed");
  else
    std::fprintf(stderr, "a case failed (code %d)\n", code);
  failed = true;
  return 0;
}

extern "C" int32_t micro_pause(int32_t) {
  if (perf)
    micro::stopCounters();
  if (counting)
    CACHEGRIND_STOP_INSTRUMENTATION;
  if (current)
    current->PauseTiming();
  return 0;
}

// `--check <n>` runs each case once at size n with no clock and prints
// what it returns, one `<case> <value>` line each, so a test can check that
// every language's cases do the same work (section 1).
static int check(int64_t n) {
#define MICRO_CASE(name, items)                                                \
  std::printf("%s %" PRIu64 "\n", #name, mb_##name(static_cast<int32_t>(n), 1));
#define MICRO_SIZES(...)
#define MICRO_LANGS(...)
#include MICRO_STR(MICRO_CASES)
#undef MICRO_CASE
#undef MICRO_SIZES
#undef MICRO_LANGS
  return failed ? 1 : 0;
}

int main(int argc, char **argv) {
  if (argc == 3 && std::strcmp(argv[1], "--check") == 0)
    return check(std::atol(argv[2]));
  const char *count = std::getenv("MICRO_COUNT");
  counting = count && std::strcmp(count, "1") == 0;
  const char *perfEnv = std::getenv("MICRO_PERF");
  perf = perfEnv && std::strcmp(perfEnv, "1") == 0 && micro::openCounters();
  static const int64_t sizes[] = {
#define MICRO_CASE(name, items)
#define MICRO_SIZES(...) __VA_ARGS__
#define MICRO_LANGS(...)
#include MICRO_STR(MICRO_CASES)
#undef MICRO_CASE
#undef MICRO_SIZES
#undef MICRO_LANGS
  };
#define MICRO_CASE(name, items)                                                \
  for (int64_t n : sizes)                                                      \
    benchmark::RegisterBenchmark(#name "/" MICRO_STR(MICRO_LANG),              \
                                 [](benchmark::State &st) {                    \
                                   int64_t n = st.range(0);                    \
                                   (void)n;                                    \
                                   runCase(st, mb_##name, (items));            \
                                 })                                            \
        ->Arg(n);
#define MICRO_SIZES(...)
#define MICRO_LANGS(...)
#include MICRO_STR(MICRO_CASES)
#undef MICRO_CASE
#undef MICRO_SIZES
#undef MICRO_LANGS
  benchmark::Initialize(&argc, argv);
  if (benchmark::ReportUnrecognizedArguments(argc, argv))
    return 1;
  benchmark::RunSpecifiedBenchmarks();
  benchmark::Shutdown();
  return failed ? 1 : 0;
}
