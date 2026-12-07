// The sparse hash map's micro benchmark cases (ADR 0117, section 6) on
// Google's sparse_hash_map, the same cases as sparse_hash.pia: each builds
// what it needs, then times only its operations between micro_resume and
// micro_pause, which bench/micro/driver.cc defines, and returns a value
// made from them. The map uses its default allocator, starts empty and is
// not presized. It hashes with std::hash, its default, or with Pia's hash
// when MICRO_MIX is defined.

#include <cstddef>
#include <cstdint>
#include <sparsehash/sparse_hash_map>

extern "C" int32_t micro_resume(int32_t);
extern "C" int32_t micro_pause(int32_t);

namespace {

#if defined(MICRO_MIX)
// Pia's hash of a u32 (Pia.Core.Hash.mix, SplitMix64's finaliser), for the
// rows that hash alike on both sides (MICRO_MIX). std::hash<uint32_t> is
// the identity, which these keys, a multiplicative hash of i already, flatter.
struct Mix {
  size_t operator()(uint32_t v) const {
    uint64_t x = v;
    x = (x ^ (x >> 30)) * 13787848793156543929ull;
    x = (x ^ (x >> 27)) * 10723151780598845931ull;
    return x ^ (x >> 31);
  }
};
using Map = google::sparse_hash_map<uint32_t, uint64_t, Mix>;
#else
using Map = google::sparse_hash_map<uint32_t, uint64_t>;
#endif

uint32_t key(uint64_t i) { return static_cast<uint32_t>(i * 2654435761u); }

// sparse_hash_map needs a key it never holds before it can erase: key i is
// 2^32 - 1 only for i = 4,050,964,655, far past every key a case uses.
void prepare(Map &m) { m.set_deleted_key(UINT32_MAX); }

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
    prepare(m);
    fill(m, n);
    total += m.size();
  }
  micro_pause(0);
  return total;
}

// n lookups of keys the map holds, adding up their values.
extern "C" uint64_t mb_lookup_hit(int32_t n, int32_t iters) {
  Map m;
  prepare(m);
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
  prepare(m);
  fill(m, n);
  uint64_t found = 0;
  micro_resume(0);
  for (int32_t it = 0; it < iters; it++)
    for (int32_t i = 0; i < n; i++)
      found += m.count(key(static_cast<uint64_t>(i) + n));
  micro_pause(0);
  return found;
}

// Every key of a full map, in insertion order; filling and destroying the
// map are not timed.
extern "C" uint64_t mb_erase(int32_t n, int32_t iters) {
  uint64_t erased = 0;
  for (int32_t it = 0; it < iters; it++) {
    Map m;
    prepare(m);
    fill(m, n);
    micro_resume(0);
    for (int32_t i = 0; i < n; i++)
      erased += m.erase(key(i));
    micro_pause(0);
  }
  return erased;
}
