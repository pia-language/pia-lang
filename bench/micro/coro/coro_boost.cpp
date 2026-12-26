// The cases of coro.pia on Boost.Context's fibers: each coroutine has a
// stack of its own, of Boost's default size, from its default stack
// allocator, fixedsize_stack (malloc). A value crosses through a variable
// both sides see, as Pia.Coro's slots do. What times what is in coro.pia.

#include <boost/context/fiber.hpp>
#include <cstdint>
#include <utility>
#include <vector>

extern "C" int32_t micro_resume(int32_t);
extern "C" int32_t micro_pause(int32_t);

namespace {

namespace ctx = boost::context;

struct Slots {
  ctx::fiber caller;
  uint64_t in = 0;
  uint64_t out = 0;
};

uint64_t yield(Slots &s, uint64_t v) {
  s.out = v;
  s.caller = std::move(s.caller).resume();
  return s.in;
}

template <class F> ctx::fiber make(Slots &s, F body) {
  return ctx::fiber([&s, body](ctx::fiber &&caller) mutable {
    s.caller = std::move(caller);
    s.out = body(s);
    return std::move(s.caller);
  });
}

struct Node {
  uint64_t key;
  uint32_t left, right;
};

void walk(const std::vector<Node> &ns, Slots &s, uint32_t i) {
  if (i == 0)
    return;
  walk(ns, s, ns[i].left);
  yield(s, ns[i].key);
  walk(ns, s, ns[i].right);
}

void plant(std::vector<Node> &ns, uint32_t at, uint32_t lo, uint32_t n) {
  uint32_t l = n / 2, r = n - l - 1;
  ns[at] = {lo + l, l ? at + 1 : 0, r ? at + 1 + l : 0};
  if (l)
    plant(ns, at + 1, lo, l);
  if (r)
    plant(ns, at + 1 + l, lo + l + 1, r);
}

} // namespace

extern "C" uint64_t mb_resume(int32_t n, int32_t iters) {
  uint64_t most = uint64_t(iters) * uint64_t(n) + 1, total = 0;
  Slots s;
  ctx::fiber f = make(s, [most](Slots &s) {
    uint64_t sent = s.in;
    for (uint64_t i = 0; i < most; i++)
      sent = yield(s, i + sent);
    return uint64_t(0);
  });
  micro_resume(0);
  for (int32_t it = 0; it < iters; it++)
    for (int32_t i = 0; i < n; i++)
      if (f) {
        s.in = 1;
        f = std::move(f).resume();
        total += s.out;
      }
  micro_pause(0);
  return total;
}

extern "C" uint64_t mb_spawn(int32_t n, int32_t iters) {
  uint64_t total = 0;
  micro_resume(0);
  for (int32_t it = 0; it < iters; it++)
    for (int32_t i = 0; i < n; i++) {
      Slots s;
      ctx::fiber f =
          make(s, [own = uint64_t(i)](Slots &s) { return own + s.in; });
      s.in = 1;
      f = std::move(f).resume();
      total += s.out;
    }
  micro_pause(0);
  return total;
}

extern "C" uint64_t mb_walk(int32_t n, int32_t iters) {
  std::vector<Node> ns(4096);
  plant(ns, 1, 1, static_cast<uint32_t>(n));
  uint64_t total = 0;
  micro_resume(0);
  for (int32_t it = 0; it < iters; it++) {
    Slots s;
    ctx::fiber f = make(s, [&ns](Slots &s) {
      walk(ns, s, 1);
      return uint64_t(0);
    });
    while (f) {
      f = std::move(f).resume();
      if (f)
        total += s.out;
    }
  }
  micro_pause(0);
  return total;
}
