// The B+ tree's micro benchmark cases (ADR 0117, section 6) on std::map,
// the same cases as btree.pia: each builds what it needs, then times only
// its operations between micro_resume and micro_pause, which
// bench/micro/driver.cc defines, and returns a value made from them.

#include <cstdint>
#include <map>

extern "C" int32_t micro_resume(int32_t);
extern "C" int32_t micro_pause(int32_t);

namespace {

using Map = std::map<uint32_t, uint64_t>;

uint32_t key(uint64_t i) { return static_cast<uint32_t>(i * 2654435761u); }

void fill(Map &m, int32_t n) {
  for (int32_t i = 0; i < n; i++)
    m.emplace(key(i), static_cast<uint64_t>(i));
}

} // namespace

// n inserts into an empty map, then the map is destroyed, both timed.
extern "C" uint64_t mb_insert(int32_t n, int32_t iters) {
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
  fill(m, n);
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
  fill(m, n);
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
  fill(m, n);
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
  uint64_t erased = 0;
  for (int32_t it = 0; it < iters; it++) {
    Map m;
    fill(m, n);
    micro_resume(0);
    for (int32_t i = 0; i < n; i++)
      erased += m.erase(key(i));
    micro_pause(0);
  }
  return erased;
}
