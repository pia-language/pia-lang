// The text micro benchmark cases (ADR 0117, section 6; #1141), the same
// cases as text.pia, on one of three C++ maps chosen when this file is
// compiled: std::unordered_map (the default), absl::flat_hash_map
// (MICRO_ABSL) or ankerl::unordered_dense::map (MICRO_ANKERL), keyed by
// std::string. Every map hashes with FNV-1a, as Pia.Text.String does, and
// looks a word up by its std::string_view, copying it into a std::string
// only on a miss, as Pia's insert_by does. Each map starts empty, is not
// presized, and is destroyed inside the timed loop that made it.

#include <cstdint>
#include <cstring>
#include <functional>
#include <string>
#include <string_view>

// FNV-1a over the bytes, Pia.Text.String's hash.
struct Fnv {
  using is_transparent = void;
  using is_avalanching = void; // ankerl: use the hash as it is
  size_t operator()(std::string_view s) const {
    uint64_t h = 14695981039346656037ull;
    for (unsigned char c : s)
      h = (h ^ c) * 1099511628211ull;
    return h;
  }
};

#if defined(MICRO_ABSL)
#if defined(__x86_64__)
// Abseil includes <bmi2intrin.h> when BMI2 is on, which clang 19 refuses
// unless <immintrin.h> came first.
#include <immintrin.h>
#endif
#include "absl/container/flat_hash_map.h"
using Map = absl::flat_hash_map<std::string, uint64_t, Fnv, std::equal_to<>>;
#elif defined(MICRO_ANKERL)
#include "ankerl/unordered_dense.h"
using Map =
    ankerl::unordered_dense::map<std::string, uint64_t, Fnv, std::equal_to<>>;
#else
#include <unordered_map>
using Map = std::unordered_map<std::string, uint64_t, Fnv, std::equal_to<>>;
#endif

extern "C" int32_t micro_resume(int32_t);
extern "C" int32_t micro_pause(int32_t);

namespace {

// SplitMix64's finaliser over j + the golden gamma, as text.pia's mixed.
uint64_t mixed(uint64_t j) {
  uint64_t x = j + 11400714819323198485ull;
  x = (x ^ (x >> 30)) * 13787848793156543929ull;
  x = (x ^ (x >> 27)) * 10723151780598845931ull;
  return x ^ (x >> 31);
}

// Word j: 3 to 12 lowercase letters, spelled as text.pia's spell does.
size_t spell(uint64_t j, char *w) {
  uint64_t h = mixed(j);
  size_t n = 3 + h % 10;
  for (size_t t = 0; t < n; t++)
    w[t] = static_cast<char>(97 + ((h >> (4 + 5 * t)) & 31) % 26);
  return n;
}

// The word seen at sighting i of n: one of n / 8.
uint64_t wordOf(int32_t i, int32_t n) {
  return (static_cast<uint64_t>(i) * 2654435761u) % (n / 8);
}

void countAll(Map &m, int32_t n) {
  char w[16];
  for (int32_t i = 0; i < n; i++) {
    std::string_view b(w, spell(wordOf(i, n), w));
    auto f = m.find(b);
    if (f != m.end())
      f->second += 1;
    else
      m.emplace(std::string(b), 1);
  }
}

} // namespace

// n sightings into an empty map, then the map is destroyed, all timed.
extern "C" uint64_t mb_count(int32_t n, int32_t iters) {
  uint64_t total = 0;
  micro_resume(0);
  for (int32_t it = 0; it < iters; it++) {
    Map m;
    countAll(m, n);
    total += m.size();
  }
  micro_pause(0);
  return total;
}

// n sightings into a map that has every word already: each a hit and a
// bump.
extern "C" uint64_t mb_recount(int32_t n, int32_t iters) {
  Map m;
  countAll(m, n);
  uint64_t size0 = m.size();
  micro_resume(0);
  for (int32_t it = 0; it < iters; it++)
    countAll(m, n);
  micro_pause(0);
  return size0;
}
