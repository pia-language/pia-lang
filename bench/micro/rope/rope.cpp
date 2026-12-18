// The rope micro benchmark cases (ADR 0117, section 6; ADR 0133 step 4;
// #1141) on absl::Cord, the same cases as rope.pia: n bytes appended in
// 64-byte pieces, read by offset, searched with Cord::Find and copied out
// a chunk at a time into a 64 KiB window. The cord starts empty and is
// destroyed inside the timed loop that made it.

#include <cstdint>
#include <algorithm>
#include <cstring>

#if defined(__x86_64__)
// Abseil includes <bmi2intrin.h> when BMI2 is on, which clang 19 refuses
// unless <immintrin.h> came first.
#include <immintrin.h>
#endif
#include "absl/strings/cord.h"
#include "absl/strings/string_view.h"

extern "C" int32_t micro_resume(int32_t);
extern "C" int32_t micro_pause(int32_t);
extern "C" int32_t micro_fail(int32_t);

namespace {

// Piece k: 64 letters, or for the last 48 letters then the needle.
void spell(uint64_t k, bool last, char *w) {
  for (int j = 0; j < 64; j++)
    w[j] = last && j >= 48 ? static_cast<char>(48 + (j - 48) % 10)
                           : static_cast<char>(97 + (k * 31 + j * 7) % 26);
}

absl::Cord made(int32_t n) {
  absl::Cord c;
  char w[64];
  uint64_t pieces = static_cast<uint64_t>(n) / 64;
  for (uint64_t k = 0; k < pieces; k++) {
    spell(k, k + 1 == pieces, w);
    c.Append(absl::string_view(w, 64));
  }
  return c;
}

constexpr char kNeedle[] = "0123456789012345";

} // namespace

extern "C" uint64_t mb_build(int32_t n, int32_t iters) {
  uint64_t total = 0;
  micro_resume(0);
  for (int32_t it = 0; it < iters; it++) {
    absl::Cord c = made(n);
    total += c.size();
  }
  micro_pause(0);
  return total;
}

extern "C" uint64_t mb_read(int32_t n, int32_t iters) {
  absl::Cord c = made(n);
  uint64_t m = c.size();
  uint64_t total = 0;
  micro_resume(0);
  for (int32_t it = 0; it < iters; it++) {
    uint64_t x = 0;
    for (int32_t i = 0; i < n; i++)
      x ^= static_cast<unsigned char>(
          c[(static_cast<uint64_t>(i) * 2654435761u) % m]);
    total ^= x;
  }
  micro_pause(0);
  return total;
}

extern "C" uint64_t mb_find(int32_t n, int32_t iters) {
  absl::Cord c = made(n);
  uint64_t total = 0;
  micro_resume(0);
  for (int32_t it = 0; it < iters; it++) {
    absl::Cord::CharIterator f = c.Find(absl::string_view(kNeedle, 16));
    if (f == c.char_end())
      micro_fail(2);
    else
      total += static_cast<uint64_t>(absl::Cord::Distance(c.char_begin(), f));
  }
  micro_pause(0);
  return total;
}

extern "C" uint64_t mb_copy(int32_t n, int32_t iters) {
  absl::Cord c = made(n);
  static char window[65536];
  uint64_t total = 0;
  micro_resume(0);
  for (int32_t it = 0; it < iters; it++) {
    uint64_t x = 0;
    size_t at = 0;
    for (absl::string_view chunk : c.Chunks()) {
      while (!chunk.empty()) {
        size_t take = std::min(chunk.size(), sizeof window - at);
        std::memcpy(window + at, chunk.data(), take);
        if (at == 0)
          x ^= static_cast<unsigned char>(window[0]);
        at = (at + take) % sizeof window;
        chunk.remove_prefix(take);
      }
    }
    total ^= x;
  }
  micro_pause(0);
  return total;
}
