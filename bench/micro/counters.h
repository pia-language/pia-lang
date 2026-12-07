// Hardware counters for the micro benchmark driver (ADR 0117, section 4).
//
// When the environment sets MICRO_PERF=1, the driver counts CPU events over
// exactly the region a case times, alongside the clock: micro_resume starts
// the counters and micro_pause stops them, so setup, teardown and the
// driver's own bookkeeping are not counted. On Linux the counters come from
// perf_event_open (no root needed at perf_event_paranoid <= 2, user space
// only); on macOS from the kperf framework that Instruments uses, which
// needs root (`sudo`). Elsewhere, or when the machine exposes no counters
// (most cloud VMs), nothing is counted and the run says so once.
//
// Counting is per thread: the cases are single-threaded.

#ifndef PIA_BENCH_MICRO_COUNTERS_H
#define PIA_BENCH_MICRO_COUNTERS_H

#include <cstdint>

namespace micro {

// The events the driver reports, as `<name>_per_item` counters. A machine
// may lack some of them; those are left out of its report.
enum Event : int {
  Cycles,
  Instructions,
  BranchMisses,
  L1dMisses,  // L1 data cache load misses
  LlcMisses,  // last-level cache load misses
  DtlbMisses, // data TLB load misses
  NumEvents,
};

// The name each event is reported under.
const char *eventName(int event);

// Opens the counters. Returns false, after saying why on stderr, when none
// could be opened.
bool openCounters();

// Starts and stops counting. Totals accumulate across starts and stops.
void startCounters();
void stopCounters();

// Clears the totals.
void resetCounters();

// The total for an event since the last reset, or -1 when the machine does
// not count it or the kernel could not schedule it for the whole run.
int64_t counterTotal(int event);

} // namespace micro

#endif // PIA_BENCH_MICRO_COUNTERS_H
