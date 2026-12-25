// The cases of coro.pia on C++20's coroutines, which have no stack: the
// compiler splits each one into a frame on the heap, and a recursive walk
// is a coroutine per level. `Gen` is what std::generator (C++23) does for
// a recursive generator: the root holds the innermost frame, so a resume
// goes straight to it. What times what is in coro.pia.

#include <coroutine>
#include <cstdint>
#include <exception>
#include <utility>
#include <vector>

extern "C" int32_t micro_resume(int32_t);
extern "C" int32_t micro_pause(int32_t);

namespace {

struct Gen {
  struct promise_type {
    promise_type *root = this;
    std::coroutine_handle<promise_type> inner; // the root's innermost frame
    std::coroutine_handle<promise_type> parent;
    uint64_t in = 0, out = 0;

    promise_type() {
      inner = std::coroutine_handle<promise_type>::from_promise(*this);
    }
    Gen get_return_object() { return Gen{inner}; }
    std::suspend_always initial_suspend() noexcept { return {}; }
    struct Final {
      bool await_ready() noexcept { return false; }
      std::coroutine_handle<>
      await_suspend(std::coroutine_handle<promise_type> h) noexcept {
        promise_type &p = h.promise();
        if (!p.parent)
          return std::noop_coroutine();
        p.root->inner = p.parent;
        return p.parent;
      }
      void await_resume() noexcept {}
    };
    Final final_suspend() noexcept { return {}; }
    struct Sent {
      promise_type *root;
      bool await_ready() noexcept { return false; }
      void await_suspend(std::coroutine_handle<>) noexcept {}
      uint64_t await_resume() noexcept { return root->in; }
    };
    Sent yield_value(uint64_t v) noexcept {
      root->out = v;
      return {root};
    }
    struct Nested {
      std::coroutine_handle<promise_type> child;
      bool await_ready() noexcept { return !child; }
      std::coroutine_handle<>
      await_suspend(std::coroutine_handle<promise_type> h) noexcept {
        child.promise().root = h.promise().root;
        child.promise().parent = h;
        h.promise().root->inner = child;
        return child;
      }
      void await_resume() noexcept {}
    };
    Nested await_transform(Gen &&g) noexcept { return {g.h}; }
    struct First {
      uint64_t in;
      bool await_ready() noexcept { return true; }
      void await_suspend(std::coroutine_handle<>) noexcept {}
      uint64_t await_resume() noexcept { return in; }
    };
    struct Arg {};
    First await_transform(Arg) noexcept { return {root->in}; }
    void return_value(uint64_t v) noexcept { root->out = v; }
    void unhandled_exception() { std::terminate(); }
  };

  std::coroutine_handle<promise_type> h;
  explicit Gen(std::coroutine_handle<promise_type> h) : h(h) {}
  Gen(Gen &&o) noexcept : h(std::exchange(o.h, nullptr)) {}
  ~Gen() {
    if (h)
      h.destroy();
  }
  bool live() const { return !h.done(); }
  uint64_t resume(uint64_t v) {
    promise_type &p = h.promise();
    p.in = v;
    p.inner.resume();
    return p.out;
  }
};

struct Node {
  uint64_t key;
  uint32_t left, right;
};

Gen count(uint64_t most) {
  uint64_t sent = co_await Gen::promise_type::Arg{};
  for (uint64_t i = 0; i < most; i++)
    sent = co_yield i + sent;
  co_return 0;
}

Gen once(uint64_t own) { co_return own + co_await Gen::promise_type::Arg{}; }

Gen walk(const std::vector<Node> &ns, uint32_t i) {
  if (ns[i].left)
    co_await walk(ns, ns[i].left);
  co_yield ns[i].key;
  if (ns[i].right)
    co_await walk(ns, ns[i].right);
  co_return 0;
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
  uint64_t total = 0;
  Gen g = count(uint64_t(iters) * uint64_t(n) + 1);
  micro_resume(0);
  for (int32_t it = 0; it < iters; it++)
    for (int32_t i = 0; i < n; i++)
      if (g.live())
        total += g.resume(1);
  micro_pause(0);
  return total;
}

extern "C" uint64_t mb_spawn(int32_t n, int32_t iters) {
  uint64_t total = 0;
  micro_resume(0);
  for (int32_t it = 0; it < iters; it++)
    for (int32_t i = 0; i < n; i++) {
      Gen g = once(static_cast<uint64_t>(i));
      total += g.resume(1);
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
    Gen g = walk(ns, 1);
    while (g.live()) {
      uint64_t y = g.resume(0);
      if (g.live())
        total += y;
    }
  }
  micro_pause(0);
  return total;
}
