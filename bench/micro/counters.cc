// Hardware counters for the micro benchmark driver; see counters.h.

#include "bench/micro/counters.h"

#include <cstdio>

namespace micro {

namespace {
const char *const names[NumEvents] = {
    "cycles",     "instructions", "branch_misses",
    "l1d_misses", "llc_misses",   "dtlb_misses",
};
} // namespace

const char *eventName(int event) { return names[event]; }

} // namespace micro

#if defined(__linux__)

#include <linux/perf_event.h>
#include <sys/ioctl.h>
#include <sys/syscall.h>
#include <unistd.h>

#include <cerrno>
#include <cstring>

namespace micro {
namespace {

// One group, so every event counts over the same instants. A group the PMU
// cannot hold at once is multiplexed, and then its totals are estimates;
// counterTotal refuses those rather than scale them.
int leader = -1;
int fds[NumEvents] = {-1, -1, -1, -1, -1, -1};
// Each open event's place in the group's read buffer.
int slot[NumEvents] = {-1, -1, -1, -1, -1, -1};
int opened = 0;

uint64_t cacheEvent(uint64_t cache) {
  return cache | (PERF_COUNT_HW_CACHE_OP_READ << 8) |
         (PERF_COUNT_HW_CACHE_RESULT_MISS << 16);
}

int openEvent(uint32_t type, uint64_t config) {
  perf_event_attr attr;
  std::memset(&attr, 0, sizeof attr);
  attr.size = sizeof attr;
  attr.type = type;
  attr.config = config;
  attr.disabled = leader < 0 ? 1 : 0; // the leader starts the group
  // User space only: the operations a case times, and what an unprivileged
  // process may count at perf_event_paranoid 2.
  attr.exclude_kernel = 1;
  attr.exclude_hv = 1;
  attr.read_format = PERF_FORMAT_GROUP | PERF_FORMAT_TOTAL_TIME_ENABLED |
                     PERF_FORMAT_TOTAL_TIME_RUNNING;
  return static_cast<int>(
      syscall(SYS_perf_event_open, &attr, 0, -1, leader, 0));
}

} // namespace

bool openCounters() {
  struct Spec {
    uint32_t type;
    uint64_t config;
  };
  const Spec specs[NumEvents] = {
      {PERF_TYPE_HARDWARE, PERF_COUNT_HW_CPU_CYCLES},
      {PERF_TYPE_HARDWARE, PERF_COUNT_HW_INSTRUCTIONS},
      {PERF_TYPE_HARDWARE, PERF_COUNT_HW_BRANCH_MISSES},
      {PERF_TYPE_HW_CACHE, cacheEvent(PERF_COUNT_HW_CACHE_L1D)},
      {PERF_TYPE_HW_CACHE, cacheEvent(PERF_COUNT_HW_CACHE_LL)},
      {PERF_TYPE_HW_CACHE, cacheEvent(PERF_COUNT_HW_CACHE_DTLB)},
  };
  int firstErr = 0;
  for (int e = 0; e < NumEvents; ++e) {
    int fd = openEvent(specs[e].type, specs[e].config);
    if (fd < 0) {
      if (!firstErr)
        firstErr = errno;
      std::fprintf(stderr, "micro: %s is not counted here (%s)\n", names[e],
                   std::strerror(errno));
      continue;
    }
    if (leader < 0)
      leader = fd;
    fds[e] = fd;
    slot[e] = opened++;
  }
  if (leader < 0) {
    std::fprintf(stderr,
                 "micro: no hardware counters (%s); this machine exposes no "
                 "PMU, or /proc/sys/kernel/perf_event_paranoid is above 2\n",
                 std::strerror(firstErr));
    return false;
  }
  resetCounters();
  return true;
}

void startCounters() {
  if (leader >= 0)
    ioctl(leader, PERF_EVENT_IOC_ENABLE, PERF_IOC_FLAG_GROUP);
}

void stopCounters() {
  if (leader >= 0)
    ioctl(leader, PERF_EVENT_IOC_DISABLE, PERF_IOC_FLAG_GROUP);
}

void resetCounters() {
  if (leader >= 0)
    ioctl(leader, PERF_EVENT_IOC_RESET, PERF_IOC_FLAG_GROUP);
}

int64_t counterTotal(int event) {
  if (leader < 0 || slot[event] < 0)
    return -1;
  // nr, time_enabled, time_running, then one value per event.
  uint64_t buf[3 + NumEvents];
  ssize_t got = read(leader, buf, sizeof buf);
  if (got < static_cast<ssize_t>((3 + opened) * sizeof(uint64_t)))
    return -1;
  if (buf[2] < buf[1]) {
    static bool said = false;
    if (!said)
      std::fprintf(stderr, "micro: the counters were multiplexed, so they "
                           "are not reported\n");
    said = true;
    return -1;
  }
  return static_cast<int64_t>(buf[3 + slot[event]]);
}

} // namespace micro

#elif defined(__APPLE__)

// macOS has no public counter API. kperf (the private framework under
// Instruments' CPU Counters) programs the PMU, and kperfdata names the
// events for this CPU; both are loaded at run time, so the driver still
// starts on a Mac without them. Programming the PMU needs root.

#include <dlfcn.h>

#include <cstddef>

namespace micro {
namespace {

using kpc_config_t = uint64_t;
struct kpep_db;
struct kpep_config;
struct kpep_event;

constexpr uint32_t kClassFixed = 1u << 0;
constexpr uint32_t kClassConfigurable = 1u << 1;
constexpr int kMaxCounters = 32;

struct Kperf {
  int (*force_all_ctrs_set)(int);
  int (*set_counting)(uint32_t);
  int (*set_thread_counting)(uint32_t);
  int (*set_config)(uint32_t, kpc_config_t *);
  int (*get_thread_counters)(uint32_t, uint32_t, uint64_t *);
  int (*db_create)(const char *, kpep_db **);
  int (*db_event)(kpep_db *, const char *, kpep_event **);
  int (*config_create)(kpep_db *, kpep_config **);
  int (*config_force_counters)(kpep_config *);
  int (*config_add_event)(kpep_config *, kpep_event **, uint32_t, uint32_t *);
  int (*config_kpc_classes)(kpep_config *, uint32_t *);
  int (*config_kpc_count)(kpep_config *, size_t *);
  int (*config_kpc_map)(kpep_config *, size_t *, size_t);
  int (*config_kpc)(kpep_config *, kpc_config_t *, size_t);
} k;

bool ready = false;
bool running = false;
// The counter register each event reads, or -1.
int reg[NumEvents] = {-1, -1, -1, -1, -1, -1};
uint64_t total[NumEvents];
uint64_t base[kMaxCounters];

template <typename F> bool load(void *lib, const char *name, F &fn) {
  fn = reinterpret_cast<F>(dlsym(lib, name));
  return fn != nullptr;
}

bool loadKperf() {
  void *kperf =
      dlopen("/System/Library/PrivateFrameworks/kperf.framework/kperf",
             RTLD_LAZY);
  void *data = dlopen(
      "/System/Library/PrivateFrameworks/kperfdata.framework/kperfdata",
      RTLD_LAZY);
  if (!kperf || !data)
    return false;
  return load(kperf, "kpc_force_all_ctrs_set", k.force_all_ctrs_set) &&
         load(kperf, "kpc_set_counting", k.set_counting) &&
         load(kperf, "kpc_set_thread_counting", k.set_thread_counting) &&
         load(kperf, "kpc_set_config", k.set_config) &&
         load(kperf, "kpc_get_thread_counters", k.get_thread_counters) &&
         load(data, "kpep_db_create", k.db_create) &&
         load(data, "kpep_db_event", k.db_event) &&
         load(data, "kpep_config_create", k.config_create) &&
         load(data, "kpep_config_force_counters", k.config_force_counters) &&
         load(data, "kpep_config_add_event", k.config_add_event) &&
         load(data, "kpep_config_kpc_classes", k.config_kpc_classes) &&
         load(data, "kpep_config_kpc_count", k.config_kpc_count) &&
         load(data, "kpep_config_kpc_map", k.config_kpc_map) &&
         load(data, "kpep_config_kpc", k.config_kpc);
}

// Each event's names in this CPU's event database, Apple silicon first,
// then Intel; the first one the database has is used.
const char *const candidates[NumEvents][4] = {
    {"FIXED_CYCLES", "CPU_CLK_UNHALTED.THREAD", "CPU_CLK_UNHALTED.CORE",
     nullptr},
    {"FIXED_INSTRUCTIONS", "INST_RETIRED.ANY", nullptr, nullptr},
    {"BRANCH_MISPRED_NONSPEC", "BR_MISP_RETIRED.ALL_BRANCHES", nullptr,
     nullptr},
    {"L1D_CACHE_MISS_LD_NONSPEC", "L1D_CACHE_MISS_LD",
     "MEM_LOAD_RETIRED.L1_MISS", nullptr},
    // Apple silicon names no last-level cache event; L2 misses are the
    // nearest the database has on some chips.
    {"L2C_CACHE_MISS_LD", "MEM_LOAD_RETIRED.L3_MISS", nullptr, nullptr},
    {"L1D_TLB_MISS_NONSPEC", "L1D_TLB_MISS",
     "DTLB_LOAD_MISSES.WALK_COMPLETED", nullptr},
};

void readRegs(uint64_t *out) {
  for (int i = 0; i < kMaxCounters; ++i)
    out[i] = 0;
  k.get_thread_counters(0, kMaxCounters, out);
}

} // namespace

bool openCounters() {
  if (!loadKperf()) {
    std::fprintf(stderr, "micro: kperf could not be loaded, so nothing is "
                         "counted\n");
    return false;
  }
  if (k.force_all_ctrs_set(1) != 0) {
    std::fprintf(stderr, "micro: the counters need root on macOS; run "
                         "under sudo to count\n");
    return false;
  }
  kpep_db *db = nullptr;
  kpep_config *cfg = nullptr;
  if (k.db_create(nullptr, &db) != 0 || k.config_create(db, &cfg) != 0 ||
      k.config_force_counters(cfg) != 0) {
    std::fprintf(stderr, "micro: this CPU's event database is missing\n");
    return false;
  }
  int added[NumEvents];
  int n = 0;
  for (int e = 0; e < NumEvents; ++e) {
    added[e] = -1;
    for (const char *name : candidates[e]) {
      kpep_event *ev = nullptr;
      if (!name || k.db_event(db, name, &ev) != 0 || !ev)
        continue;
      if (k.config_add_event(cfg, &ev, 0, nullptr) == 0)
        added[e] = n++;
      break;
    }
    if (added[e] < 0)
      std::fprintf(stderr, "micro: %s is not counted here\n", names[e]);
  }
  uint32_t classes = 0;
  size_t count = 0;
  size_t map[kMaxCounters] = {};
  kpc_config_t regs[kMaxCounters] = {};
  if (n == 0 || k.config_kpc_classes(cfg, &classes) != 0 ||
      k.config_kpc_count(cfg, &count) != 0 ||
      k.config_kpc_map(cfg, map, sizeof map) != 0 ||
      k.config_kpc(cfg, regs, sizeof regs) != 0) {
    std::fprintf(stderr, "micro: the counters could not be configured\n");
    return false;
  }
  if ((classes & kClassConfigurable) && count &&
      k.set_config(classes, regs) != 0) {
    std::fprintf(stderr, "micro: the counters could not be programmed\n");
    return false;
  }
  if (k.set_counting(classes) != 0 || k.set_thread_counting(classes) != 0) {
    std::fprintf(stderr, "micro: counting could not be turned on\n");
    return false;
  }
  for (int e = 0; e < NumEvents; ++e)
    if (added[e] >= 0)
      reg[e] = static_cast<int>(map[added[e]]);
  (void)kClassFixed;
  ready = true;
  resetCounters();
  return true;
}

void startCounters() {
  if (!ready || running)
    return;
  readRegs(base);
  running = true;
}

void stopCounters() {
  if (!ready || !running)
    return;
  uint64_t now[kMaxCounters];
  readRegs(now);
  for (int e = 0; e < NumEvents; ++e)
    if (reg[e] >= 0)
      total[e] += now[reg[e]] - base[reg[e]];
  running = false;
}

void resetCounters() {
  for (int e = 0; e < NumEvents; ++e)
    total[e] = 0;
}

int64_t counterTotal(int event) {
  if (!ready || reg[event] < 0)
    return -1;
  return static_cast<int64_t>(total[event]);
}

} // namespace micro

#else

namespace micro {
bool openCounters() {
  std::fprintf(stderr, "micro: hardware counters are not supported on this "
                       "system\n");
  return false;
}
void startCounters() {}
void stopCounters() {}
void resetCounters() {}
int64_t counterTotal(int) { return -1; }
} // namespace micro

#endif
