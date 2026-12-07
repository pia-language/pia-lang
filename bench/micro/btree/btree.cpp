// The B+ tree's micro benchmark cases (ADR 0117, section 6), the same
// cases as btree.pia, on one of three C++ ordered maps, chosen when this
// file is compiled: std::map (the default), absl::btree_map (MICRO_ABSL)
// or boost::container::flat_map (MICRO_BOOST_FLAT), a sorted vector. Each
// uses its default allocator, starts empty and is not presized. Each case
// builds what it needs, then times only its operations between
// micro_resume and micro_pause, which bench/micro/driver.cc defines, and
// returns a value made from them.

#include <cstdint>

#if defined(MICRO_ABSL)
#if defined(__x86_64__)
// Abseil includes <bmi2intrin.h> when BMI2 is on, which clang 19 refuses
// unless <immintrin.h> came first.
#include <immintrin.h>
#endif
#include "absl/container/btree_map.h"
using Map = absl::btree_map<uint32_t, uint64_t>;
#elif defined(MICRO_BOOST_FLAT)
#include <algorithm>
#include <utility>
#include <vector>

#include <boost/container/flat_map.hpp>
using Map = boost::container::flat_map<uint32_t, uint64_t>;
#else
#include <map>
using Map = std::map<uint32_t, uint64_t>;
#endif

extern "C" int32_t micro_resume(int32_t);
extern "C" int32_t micro_pause(int32_t);
extern "C" int32_t micro_fail(int32_t);

namespace {

uint32_t key(uint64_t i) { return static_cast<uint32_t>(i * 2654435761u); }

void fill(Map &m, int32_t n) {
  for (int32_t i = 0; i < n; i++)
    m.emplace(key(i), static_cast<uint64_t>(i));
}

// The map a lookup, walk or erase case starts from, built untimed. A flat
// map built one emplace at a time shifts half of its vector on each, which
// takes minutes at a million keys, so it is built sorted in one step: the
// same map, sooner.
void filled(Map &m, int32_t n) {
#if defined(MICRO_BOOST_FLAT)
  std::vector<std::pair<uint32_t, uint64_t>> v;
  v.reserve(n);
  for (int32_t i = 0; i < n; i++)
    v.emplace_back(key(i), static_cast<uint64_t>(i));
  std::sort(v.begin(), v.end());
  m.insert(boost::container::ordered_unique_range, v.begin(), v.end());
#else
  fill(m, n);
#endif
}

// A flat map's insert and erase shift half its vector on each call: n of
// them cost n^2/4 moves, about 400 s at 1,048,576 keys. Past this size the
// flat map's insert and erase report a failure instead of running.
constexpr int32_t kFlatMax = 65536;

bool too_big(int32_t n) {
#if defined(MICRO_BOOST_FLAT)
  if (n > kFlatMax) {
    micro_fail(2);
    return true;
  }
#endif
  (void)n;
  return false;
}

} // namespace

// n inserts into an empty map, then the map is destroyed, both timed.
extern "C" uint64_t mb_insert(int32_t n, int32_t iters) {
  if (too_big(n))
    return 0;
  uint64_t total = 0;
  micro_resume(0);
  for (int32_t it = 0; it < iters; it++) {
    Map m;
    fill(m, n);
    total += m.size();
  }
  micro_pause(0);
  return total;
}

// n lookups of keys the map holds, adding up their values.
extern "C" uint64_t mb_lookup_hit(int32_t n, int32_t iters) {
  Map m;
  filled(m, n);
  uint64_t hits = 0;
  micro_resume(0);
  for (int32_t it = 0; it < iters; it++)
    for (int32_t i = 0; i < n; i++) {
      auto f = m.find(key(i));
      if (f != m.end())
        hits += f->second;
    }
  micro_pause(0);
  return hits;
}

// n lookups of keys the map lacks, counting any found (0).
extern "C" uint64_t mb_lookup_miss(int32_t n, int32_t iters) {
  Map m;
  filled(m, n);
  uint64_t found = 0;
  micro_resume(0);
  for (int32_t it = 0; it < iters; it++)
    for (int32_t i = 0; i < n; i++)
      found += m.count(key(static_cast<uint64_t>(i) + n));
  micro_pause(0);
  return found;
}

// Every key in order, adding them up.
extern "C" uint64_t mb_walk(int32_t n, int32_t iters) {
  Map m;
  filled(m, n);
  uint64_t sum = 0;
  micro_resume(0);
  for (int32_t it = 0; it < iters; it++)
    for (const auto &[k, v] : m)
      sum += k;
  micro_pause(0);
  return sum;
}

// Every key of a full map, in insertion order; filling and destroying the
// map are not timed.
extern "C" uint64_t mb_erase(int32_t n, int32_t iters) {
  if (too_big(n))
    return 0;
  uint64_t erased = 0;
  for (int32_t it = 0; it < iters; it++) {
    Map m;
    filled(m, n);
    micro_resume(0);
    for (int32_t i = 0; i < n; i++)
      erased += m.erase(key(i));
    micro_pause(0);
  }
  return erased;
}
