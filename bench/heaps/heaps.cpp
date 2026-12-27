// heaps.pia's program in C++, on operator new and delete, whichever
// allocator the binary links: each link is 64 bytes, as Pia's is.
#include <cstdint>
#include <thread>
#include <utility>

extern "C" int32_t heaps_probe(int32_t);

namespace {

template <int Kind> struct Link {
  uint64_t tag;
  Link *next;
  uint64_t spare[2]; // Pia's box says its length and its block's number.
  uint64_t a, b, c, d;
};
static_assert(sizeof(Link<0>) == 64);

template <int Kind> Link<Kind> *more(Link<Kind> *c, uint64_t a) {
  return new Link<Kind>{1, c, {1, a}, a, 1, 2, a};
}

template <int Kind> uint64_t drop(Link<Kind> *c) {
  uint64_t good = 0;
  while (c) {
    good += c->a == c->d;
    auto *next = c->next;
    delete c;
    c = next;
  }
  return good;
}

// Pia.Core.Hash.mix.
uint64_t mix(uint64_t x) {
  x = (x ^ (x >> 30)) * 13787848793156543929u;
  x = (x ^ (x >> 27)) * 10723151780598845931u;
  return x ^ (x >> 31);
}

Link<0> *grown(int64_t k) {
  Link<0> *c = nullptr;
  for (int64_t i = 0; i < k; ++i)
    c = more(c, i);
  return c;
}

struct Small {
  Small *next;
  uint64_t spare[3]; // The rest of Pia's box, and its tag.
};
static_assert(sizeof(Small) == 32);

uint64_t drop(Small *c) {
  uint64_t seen = 0;
  while (c) {
    ++seen;
    auto *next = c->next;
    delete c;
    c = next;
  }
  return seen;
}

uint64_t links(const Small *c) { return c ? links(c->next) + 1 : 0; }

template <int Kind> struct Tagged {
  uint64_t v, w;
};

template <int Kind> uint64_t kept(uint64_t i) {
  auto *t = new Tagged<Kind>{i, Kind};
  asm volatile("" : "+r"(t) : : "memory");
  uint64_t v = t->v;
  delete t;
  return v;
}

template <int From, int... Kinds>
uint64_t each(uint64_t i, std::integer_sequence<int, Kinds...>) {
  return (kept<From + Kinds>(i) + ...);
}

} // namespace

extern "C" uint64_t hl_pair(int64_t n) {
  uint64_t total = 0;
  for (int64_t i = 0; i < n; ++i) {
    auto *l = new Link<0>{uint64_t(i), nullptr, {2, 3}, 4, 5, 6, 7};
    asm volatile("" : "+r"(l) : : "memory");
    total += l->tag + l->d;
    delete l;
  }
  return total;
}

extern "C" uint64_t hl_batch(int64_t rounds, int64_t k) {
  uint64_t good = 0;
  for (int64_t r = 0; r < rounds; ++r)
    good += drop(grown(k));
  return good;
}

extern "C" uint64_t hl_shift(int64_t n, int64_t group, int64_t out_of) {
  Link<0> *stay = nullptr, *loose = nullptr;
  for (int64_t i = 0; i < n; ++i) {
    auto &c = mix(i / group) % out_of == 0 ? stay : loose;
    c = more(c, i);
  }
  heaps_probe(0);
  uint64_t good = drop(loose);
  heaps_probe(1);
  Link<1> *fresh = nullptr;
  for (int64_t i = 0; i < n; ++i)
    fresh = more(fresh, i);
  heaps_probe(2);
  good += drop(fresh);
  return good + drop(stay);
}

extern "C" uint64_t hl_handoff(int64_t rounds, int64_t k) {
  uint64_t good = 0;
  for (int64_t r = 0; r < rounds; ++r) {
    uint64_t got = 0;
    auto *c = grown(k);
    std::thread([&] { got = drop(c); }).join();
    good += got;
  }
  return good;
}

extern "C" uint64_t hl_beside(int64_t rounds, int64_t k, int64_t passes,
                              int64_t mixed) {
  uint64_t good = 0;
  for (int64_t r = 0; r < rounds; ++r) {
    Small *mine = nullptr, *given = nullptr;
    for (int64_t i = 0; i < k; ++i) {
      auto &c = (mixed ? i % 2 == 0 : i < k / 2) ? mine : given;
      c = new Small{c, {0, 0, 1}};
    }
    uint64_t got = 0;
    std::thread other([&] { got = drop(given); });
    for (int64_t p = 0; p < passes; ++p) {
      good += links(mine);
      asm volatile("" : : : "memory");
    }
    other.join();
    good += got;
    drop(mine);
  }
  return good;
}

extern "C" uint64_t hl_types0(uint64_t i) {
  return each<1>(i, std::make_integer_sequence<int, 8>());
}
extern "C" uint64_t hl_types1(uint64_t i) {
  return each<9>(i, std::make_integer_sequence<int, 8>());
}
extern "C" uint64_t hl_types2(uint64_t i) {
  return each<17>(i, std::make_integer_sequence<int, 8>());
}
extern "C" uint64_t hl_types3(uint64_t i) {
  return each<25>(i, std::make_integer_sequence<int, 8>());
}
extern "C" uint64_t hl_types4(uint64_t i) {
  return each<33>(i, std::make_integer_sequence<int, 8>());
}
extern "C" uint64_t hl_types5(uint64_t i) {
  return each<41>(i, std::make_integer_sequence<int, 8>());
}
extern "C" uint64_t hl_types6(uint64_t i) {
  return each<49>(i, std::make_integer_sequence<int, 8>());
}
extern "C" uint64_t hl_types7(uint64_t i) {
  return each<57>(i, std::make_integer_sequence<int, 8>());
}
