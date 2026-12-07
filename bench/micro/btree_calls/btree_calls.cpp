// The cases of btree_calls.pia on std::map: each builds what it needs,
// then times only its operations between micro_resume and micro_pause,
// which bench/micro/driver.cc defines, and returns a value made from them.

#include <cstdint>
#include <map>

extern "C" int32_t micro_resume(int32_t);
extern "C" int32_t micro_pause(int32_t);

namespace {

using Map = std::map<uint32_t, uint64_t>;

uint32_t key(uint64_t i) { return static_cast<uint32_t>(i * 2654435761u); }

void fill(Map &m, int32_t n) {
  for (int32_t i = 0; i < n; i++)
    m.insert({key(i), static_cast<uint64_t>(i)});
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

// n inserts of keys the map holds, counting the ones that added a key (0).
extern "C" uint64_t mb_insert_present(int32_t n, int32_t iters) {
  Map m;
  fill(m, n);
  uint64_t added = 0;
  micro_resume(0);
  for (int32_t it = 0; it < iters; it++)
    for (int32_t i = 0; i < n; i++)
      added += m.insert({key(i), static_cast<uint64_t>(i)}).second;
  micro_pause(0);
  return added;
}
