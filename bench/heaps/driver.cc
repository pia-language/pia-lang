// Runs one case of heaps.pia or heaps.cpp and prints a line of JSON: how long
// an object took, and what the process was charged for as it went. One case a
// process, so that no case finds the memory of the one before.
//
//   pair N T            T threads at once each make and drop N objects
//   batch ROUNDS K T    T threads, each K objects made, then dropped
//   shift N GROUP OUT   N of one type, all but 1 group in OUT dropped, N of
//                       another: MiB resident after each of the three
//   handoff ROUNDS K T  T threads, each hands K objects to another, which
//                       drops them
//   beside ROUNDS K PASSES MIXED
//                       one thread reads half of K objects of 32 bytes over
//                       and over while another drops the other half: every
//                       second one, on the lines being read, when MIXED is 1,
//                       and else a half that shares no line with them
//   types ROUNDS T      T threads make and drop one of each of 64 types
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <thread>
#include <vector>

#if defined(__APPLE__)
#include <mach/mach.h>
#else
#include <unistd.h>
#endif

extern "C" {
uint64_t hl_pair(int64_t n);
uint64_t hl_batch(int64_t rounds, int64_t k);
uint64_t hl_shift(int64_t n, int64_t group, int64_t out_of);
uint64_t hl_handoff(int64_t rounds, int64_t k);
uint64_t hl_beside(int64_t rounds, int64_t k, int64_t passes, int64_t mixed);
uint64_t hl_types0(uint64_t i);
uint64_t hl_types1(uint64_t i);
uint64_t hl_types2(uint64_t i);
uint64_t hl_types3(uint64_t i);
uint64_t hl_types4(uint64_t i);
uint64_t hl_types5(uint64_t i);
uint64_t hl_types6(uint64_t i);
uint64_t hl_types7(uint64_t i);
int32_t heaps_probe(int32_t step);
}

namespace {

double resident() {
#if defined(__APPLE__)
  task_vm_info_data_t info;
  mach_msg_type_number_t count = TASK_VM_INFO_COUNT;
  task_info(mach_task_self(), TASK_VM_INFO,
            reinterpret_cast<task_info_t>(&info), &count);
  return double(info.phys_footprint) / (1 << 20);
#else
  long all = 0, here = 0;
  FILE *f = fopen("/proc/self/statm", "r");
  if (!f || fscanf(f, "%ld %ld", &all, &here) != 2)
    here = 0;
  if (f)
    fclose(f);
  return double(here) * double(sysconf(_SC_PAGESIZE)) / (1 << 20);
#endif
}

double at[3];

// `run` on t threads at once; seconds until the last is done.
template <typename F> double timed(int64_t t, F run) {
  auto start = std::chrono::steady_clock::now();
  std::vector<std::thread> others;
  for (int64_t i = 1; i < t; ++i)
    others.emplace_back(run);
  run();
  for (auto &o : others)
    o.join();
  return std::chrono::duration<double>(std::chrono::steady_clock::now() - start)
      .count();
}

} // namespace

int32_t heaps_probe(int32_t step) {
  at[step] = resident();
  return 0;
}

int main(int argc, char **argv) {
  std::string what = argc > 1 ? argv[1] : "";
  auto arg = [&](int i) { return i < argc ? atoll(argv[i]) : 1; };
  if (what == "shift") {
    uint64_t good = 0;
    double s = timed(1, [&] { good = hl_shift(arg(2), arg(3), arg(4)); });
    if (good != 2 * uint64_t(arg(2)))
      return fprintf(stderr, "%llu objects came back intact\n",
                     (unsigned long long)good),
             1;
    printf("{\"ns\": %.2f, \"mib\": [%.1f, %.1f, %.1f]}\n",
           s * 1e9 / double(2 * arg(2)), at[0], at[1], at[2]);
    return 0;
  }
  double s = 0, each = 0;
  if (what == "pair") {
    each = double(arg(2));
    s = timed(arg(3), [&] { hl_pair(arg(2)); });
  } else if (what == "batch" || what == "handoff") {
    auto run = what == "batch" ? hl_batch : hl_handoff;
    each = double(arg(2)) * double(arg(3));
    s = timed(arg(4), [&] {
      if (run(arg(2), arg(3)) != uint64_t(arg(2)) * uint64_t(arg(3)))
        abort();
    });
  } else if (what == "beside") {
    // Nanoseconds for each object that the other thread drops.
    each = double(arg(2)) * double(arg(3)) / 2;
    s = timed(1, [&] { hl_beside(arg(2), arg(3), arg(4), arg(5)); });
  } else if (what == "types") {
    each = double(arg(2)) * 64;
    s = timed(arg(3), [&] {
      uint64_t total = 0;
      for (int64_t i = 0; i < arg(2); ++i)
        for (auto f : {hl_types0, hl_types1, hl_types2, hl_types3, hl_types4,
                       hl_types5, hl_types6, hl_types7})
          total += f(uint64_t(i));
      if (total == 1)
        abort();
    });
  } else {
    fprintf(stderr, "usage: pair|batch|shift|handoff|beside|types <numbers>\n");
    return 2;
  }
  printf("{\"ns\": %.2f, \"mib\": [%.1f]}\n", s * 1e9 / each, resident());
  return 0;
}
