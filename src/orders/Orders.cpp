#include "orders/Orders.h"

#include <algorithm>
#include <map>
#include <ranges>
#include <set>
#include <utility>

namespace pia::orders {
namespace {

// For each thread, how many of its events come before.
using Clock = std::vector<int>;

void join(Clock &into, const Clock &c) {
  if (into.size() < c.size())
    into.resize(c.size(), 0);
  for (size_t i = 0; i < c.size(); ++i)
    into[i] = std::max(into[i], c[i]);
}

bool has(const Clock &c, Id e) {
  return e.isInit() ||
         (size_t(e.thread) < c.size() && e.at < c[size_t(e.thread)]);
}

bool acquires(Order o) {
  return o == Order::Acquire || o == Order::AcqRel || o == Order::SeqCst;
}
bool releases(Order o) {
  return o == Order::Release || o == Order::AcqRel || o == Order::SeqCst;
}

// A run so far: its events, and for each life of a place its atomic writes
// in the order they take effect, the value it starts with left out.
struct Graph {
  Run threads;
  std::map<std::pair<uint64_t, int>, std::vector<Id>> writes;
  // What comes before the events: an event names its clocks here. Those that
  // only follow the one before them in their thread share its clocks, so an
  // entry for the event's own thread means nothing.
  std::vector<Clock> clocks{Clock{}};
  unsigned next = 0; // the stamp of the next event

  const Event &operator[](Id e) const {
    return threads[size_t(e.thread)][size_t(e.at)];
  }
  Event &operator[](Id e) { return threads[size_t(e.thread)][size_t(e.at)]; }

  // The events that had to happen for `e` to: those before it in its
  // thread, and what they saw. `e` itself counts.
  Clock needs(Id e) const { return own((*this)[e].needs, e); }
  // The events that `e` can rely on: those that happen before it. `e` itself
  // counts.
  Clock happened(Id e) const { return own((*this)[e].happened, e); }
  // Whether `a` happens before `b`, or is it.
  bool before(Id a, Id b) const {
    if (a.thread == b.thread)
      return a.at <= b.at;
    return has(clocks[size_t((*this)[b].happened)], a);
  }

  // Works out what comes before `e`, the last of its thread, whose fields
  // are otherwise set.
  void place(Id e) {
    Event &x = (*this)[e];
    if (e.at > 0) {
      const Event &last = (*this)[{e.thread, e.at - 1}];
      x.needs = last.needs;
      x.happened = last.happened;
    } else {
      x.needs = x.happened = 0;
      each([&](Id s) {
        if ((*this)[s].kind == Kind::Spawn &&
            int((*this)[s].place) == e.thread) {
          x.needs = keep(needs(s));
          x.happened = keep(happened(s));
        }
      });
    }
    if (x.kind == Kind::Read && !x.from.isInit()) {
      also(x.needs, needs(x.from));
      if (acquires(x.order))
        also(x.happened, given(x.from));
    }
    if (x.kind == Kind::Fence && acquires(x.order)) {
      Clock c;
      for (int i = 0; i < e.at; ++i) {
        const Event &r = (*this)[{e.thread, i}];
        if (r.kind == Kind::Read && r.order != Order::Plain && !r.from.isInit())
          join(c, given(r.from));
      }
      also(x.happened, c);
    }
    if (x.kind == Kind::Join) {
      int t = int(x.place);
      Id last{t, int(threads[size_t(t)].size()) - 1};
      also(x.needs, needs(last));
      also(x.happened, happened(last));
    }
    if (x.kind == Kind::Write && x.order != Order::Plain)
      x.gives = keep(released(e));
  }

  // Where the write that `e` is, or saw, stands among those of its place: 0
  // is the first value.
  int rank(Id e) const {
    const Event &x = (*this)[e];
    Id w = x.kind == Kind::Read ? x.from : e;
    if (w.isInit())
      return 0;
    const std::vector<Id> &ws = writes.at({x.place, x.life});
    return int(std::find(ws.begin(), ws.end(), w) - ws.begin()) + 1;
  }
  template <typename F> void each(F f) const {
    for (int t = 0; t < int(threads.size()); ++t)
      for (int i = 0; i < int(threads[size_t(t)].size()); ++i)
        f(Id{t, i});
  }

private:
  Clock own(int clock, Id e) const {
    Clock c = clocks[size_t(clock)];
    if (c.size() < threads.size())
      c.resize(threads.size(), 0);
    c[size_t(e.thread)] = e.at + 1;
    return c;
  }
  int keep(Clock c) {
    clocks.push_back(std::move(c));
    return int(clocks.size()) - 1;
  }
  void also(int &clock, const Clock &more) {
    Clock c = clocks[size_t(clock)];
    join(c, more);
    clock = keep(std::move(c));
  }

  // What a read that acquires learns from the write `w`.
  const Clock &given(Id w) const { return clocks[size_t((*this)[w].gives)]; }

  // What the write `w` gives such a read: what its thread had released by
  // then, and, as `w` updates another write, what that one gives (a C++20
  // release sequence).
  Clock released(Id w) const {
    const Event &x = (*this)[w];
    Clock c;
    if (releases(x.order))
      c = happened(w);
    else
      for (int i = w.at - 1; i >= 0; --i) {
        const Event &f = (*this)[{w.thread, i}];
        if (f.kind == Kind::Fence && releases(f.order)) {
          c = happened({w.thread, i});
          break;
        }
      }
    if (x.updates)
      if (Id from = (*this)[{w.thread, w.at - 1}].from; !from.isInit())
        join(c, given(from));
    return c;
  }
};

// Whether `a` comes before `b` by what one place shows: `b` saw or replaced
// `a`, or something after it.
bool seenBefore(const Graph &g, Id a, Id b) {
  const Event &x = g[a], &y = g[b];
  int i = g.rank(a), j = g.rank(b);
  if (x.kind == Kind::Write && y.kind == Kind::Read)
    return i <= j;
  return i < j;
}

bool touches(const Event &e) {
  return e.kind == Kind::Read || e.kind == Kind::Write;
}

// The memory model orders atomic events. The others are never at one place
// at one time, or it is a race.
bool atomic(const Event &e) { return touches(e) && e.order != Order::Plain; }

// Whether it is a number the program asked for.
bool chosen(const Event &e) {
  return e.kind == Kind::Choice || e.kind == Kind::Turns;
}

bool samePlace(const Event &x, const Event &y) {
  return atomic(x) && atomic(y) && x.place == y.place && x.life == y.life;
}

bool overlap(const Event &x, const Event &y) {
  return x.place < y.place + y.size && y.place < x.place + x.size;
}

// Whether the seq_cst events of `g` can stand in one order (RC11's psc).
bool oneOrder(const Graph &g) {
  std::vector<Id> sc, atomics;
  g.each([&](Id e) {
    if (g[e].order == Order::SeqCst)
      sc.push_back(e);
    if (atomic(g[e]))
      atomics.push_back(e);
  });
  size_t m = sc.size();
  if (m < 2)
    return true;
  auto happens = [&](Id a, Id b) { return a != b && g.before(a, b); };
  // What one place shows: the next writes, a read before the writes after
  // what it saw, and what happens before.
  auto here = [&](Id a, Id b) {
    return a != b && samePlace(g[a], g[b]) &&
           (g.before(a, b) ||
            (g[b].kind == Kind::Write && seenBefore(g, a, b)));
  };
  // The nearest event of its thread after `e`, or before it, that is not at
  // its place. What happens before or after any such does so for this one.
  auto other = [&](Id e, int step) -> std::optional<Id> {
    const std::vector<Event> &thread = g.threads[size_t(e.thread)];
    for (int i = e.at + step; i >= 0 && i < int(thread.size()); i += step)
      if (!samePlace(thread[size_t(i)], g[e]))
        return Id{e.thread, i};
    return std::nullopt;
  };
  // Between two accesses: RC11's scb.
  auto accesses = [&](Id a, Id b) {
    if ((a.thread == b.thread && a.at < b.at) || here(a, b))
      return true;
    std::optional<Id> i = other(a, 1), j = other(b, -1);
    return i && j && happens(*i, *j);
  };
  // From a fence, what follows it is enough, and so to one: psc has hb on
  // that side.
  auto fromFence = [&](Id f, Id b) {
    return (b.at > 0 && g.before(f, {b.thread, b.at - 1})) ||
           std::any_of(atomics.begin(), atomics.end(),
                       [&](Id i) { return happens(f, i) && here(i, b); });
  };
  auto toFence = [&](Id a, Id f) {
    return (a.at + 1 < int(g.threads[size_t(a.thread)].size()) &&
            g.before({a.thread, a.at + 1}, f)) ||
           std::any_of(atomics.begin(), atomics.end(),
                       [&](Id j) { return happens(j, f) && here(a, j); });
  };
  auto fences = [&](Id a, Id b) {
    return happens(a, b) ||
           std::any_of(atomics.begin(), atomics.end(), [&](Id i) {
             return happens(a, i) &&
                    std::any_of(atomics.begin(), atomics.end(), [&](Id j) {
                      return happens(j, b) && i != j && samePlace(g[i], g[j]) &&
                             seenBefore(g, i, j);
                    });
           });
  };
  std::vector<std::vector<bool>> psc(m, std::vector<bool>(m));
  for (size_t a = 0; a < m; ++a)
    for (size_t b = 0; b < m; ++b) {
      if (a == b)
        continue;
      bool from = g[sc[a]].kind == Kind::Fence;
      bool to = g[sc[b]].kind == Kind::Fence;
      psc[a][b] = from ? to ? fences(sc[a], sc[b]) : fromFence(sc[a], sc[b])
                  : to ? toFence(sc[a], sc[b])
                       : accesses(sc[a], sc[b]);
    }
  for (size_t k = 0; k < m; ++k)
    for (size_t i = 0; i < m; ++i)
      if (psc[i][k])
        for (size_t j = 0; j < m; ++j)
          if (psc[k][j])
            psc[i][j] = true;
  for (size_t i = 0; i < m; ++i)
    if (psc[i][i])
      return false;
  return true;
}

// Whether RC11 allows `g`, to which the atomic event `added` was the last to
// come, and which was allowed without it. That no event needs itself holds
// by how the search adds them.
bool allowed(const Graph &g, Id added) {
  std::vector<Id> here;
  g.each([&](Id e) {
    if (samePlace(g[e], g[added]))
      here.push_back(e);
  });
  for (Id e : here) {
    if (g[e].kind == Kind::Write && g[e].updates &&
        g.rank(e) != g.rank(Id{e.thread, e.at - 1}) + 1)
      return false;
    for (Id a : here)
      if (a != e && g.before(a, e) && seenBefore(g, e, a))
        return false;
  }
  return oneOrder(g);
}

// A use of what `e` uses, one of them a write and one not atomic, where
// neither happens before the other.
std::optional<Id> race(const Graph &g, Id e) {
  const Event &x = g[e];
  std::optional<Id> found;
  if (touches(x))
    g.each([&](Id a) {
      const Event &y = g[a];
      if (found || a.thread == e.thread || !touches(y) || !overlap(x, y) ||
          (x.kind == Kind::Read && y.kind == Kind::Read) ||
          (atomic(x) && atomic(y)))
        return;
      if (!g.before(a, e) && !g.before(e, a))
        found = a;
    });
  return found;
}

// An atomic event that shares only a part of its place with the atomic `x`,
// of which the model says nothing.
std::optional<Id> splits(const Graph &g, const Event &x) {
  std::optional<Id> found;
  if (atomic(x))
    g.each([&](Id a) {
      const Event &y = g[a];
      if (atomic(y) && y.life == x.life && overlap(x, y) &&
          (x.place != y.place || x.size != y.size))
        found = a;
    });
  return found;
}

// Leaves a thread's code.
struct Stop {};

class Search {
public:
  Search(const std::function<void(Thread &)> &first, const Options &options)
      : first_(first), options_(options) {}

  Result run() {
    Graph g;
    g.threads.emplace_back();
    result_.complete = true;
    visit(std::move(g), {});
    return std::move(result_);
  }

private:
  // How far a thread goes on what its graph holds.
  struct Reached {
    enum { Ended, Waits, Wants, Fails } how = Waits;
    Event event;       // what it wants to do next
    bool more = false; // whether the graph has new events
    int awaits = 0;    // how many reads a loop that waits has just made
    std::string what;  // what failed
    std::vector<Id> racing;
  };

  // Runs one thread's code against the graph: what is there is answered from
  // it. An event that is not there goes on it, if there is one way it can
  // go; an atomic read or write stops the code.
  class Replay final : public Thread {
  public:
    Replay(Search &s, Graph &g, int me) : s_(s), g_(g), me_(me) {}

    uint64_t load(uint64_t place, unsigned size, Order order,
                  int where) override {
      Event e;
      e.kind = Kind::Read;
      e.order = order;
      e.place = place;
      e.size = size;
      e.where = where;
      return step(e).value;
    }
    void store(uint64_t place, unsigned size, uint64_t value, Order order,
               int where) override {
      Event e;
      e.kind = Kind::Write;
      e.order = order;
      e.place = place;
      e.size = size;
      e.value = value;
      e.where = where;
      step(e);
    }
    uint64_t change(uint64_t place, unsigned size, const Update &update,
                    Order order, int where) override {
      Event e;
      e.kind = Kind::Read;
      e.order = order;
      e.place = place;
      e.size = size;
      e.where = where;
      e.updates = true;
      uint64_t old = step(e).value;
      e.kind = Kind::Write;
      e.value = update(old);
      step(e);
      return old;
    }
    uint64_t exchangeIf(uint64_t place, unsigned size, uint64_t expected,
                        uint64_t value, Order order, Order failed,
                        int where) override {
      Event e;
      e.kind = Kind::Read;
      e.place = place;
      e.size = size;
      e.where = where;
      e.order = failed;
      e.expects = expected;
      e.matched = order;
      e.failed = failed;
      uint64_t old = step(e).value;
      if (old == expected) {
        e.kind = Kind::Write;
        e.order = order;
        e.updates = true;
        e.value = value;
        step(e);
      }
      return old;
    }
    void fence(Order order, int where) override {
      Event e;
      e.kind = Kind::Fence;
      e.order = order;
      e.where = where;
      step(e);
    }
    int spawn(std::function<void(Thread &)> body, int where) override {
      Event e;
      e.kind = Kind::Spawn;
      e.where = where;
      int t = int(step(e).place);
      s_.bodies_[t] = std::move(body);
      return t;
    }
    void join(int thread, int where) override {
      if (at_ == int(g_.threads[me_].size()) &&
          (g_.threads[thread].empty() ||
           g_.threads[thread].back().kind != Kind::End))
        throw Stop();
      Event e;
      e.kind = Kind::Join;
      e.place = uint64_t(thread);
      e.where = where;
      step(e);
    }
    uint64_t choose(uint64_t among, Kind kind) override {
      if (among < 2)
        return 0;
      Event e;
      e.kind = kind;
      e.place = among;
      e = step(e);
      // After some turns of the others, they are what goes on.
      choice_ = kind == Kind::Turns && e.value > 0 ? -1 : at_ - 1;
      return e.value;
    }
    void leads(int where) override {
      if (choice_ >= 0)
        g_[{me_, choice_}].where = where;
      choice_ = -1;
    }
    void note(uint64_t what, uint64_t value) override {
      Event e;
      e.kind = Kind::Note;
      e.place = what;
      e.value = value;
      step(e);
    }
    int number() const override { return me_; }
    void await(bool ok, int reads) override {
      if (ok || at_ < int(g_.threads[me_].size()))
        return;
      out_.awaits = reads;
      throw Stop();
    }
    void check(bool ok, const std::string &what, int where) override {
      if (ok || at_ < int(g_.threads[me_].size()))
        return;
      out_.how = Reached::Fails;
      out_.what = what;
      out_.event.where = where;
      throw Stop();
    }

    Reached go(const std::function<void(Thread &)> &body) {
      try {
        body(*this);
        Event e;
        e.kind = Kind::End;
        step(e);
        out_.how = Reached::Ended;
      } catch (const Stop &) {
      }
      return std::move(out_);
    }

  private:
    Event step(const Event &e) {
      if (at_ == int(g_.threads[me_].size())) {
        if (atomic(e) || chosen(e)) {
          out_.how = Reached::Wants;
          out_.event = e;
          throw Stop();
        }
        out_.more = true;
        if (std::optional<Id> other = s_.append(g_, me_, e)) {
          out_.how = Reached::Fails;
          out_.racing = {{me_, at_}, *other};
          out_.what = races(g_[{me_, at_}], g_[*other]);
          throw Stop();
        }
      }
      return g_.threads[me_][at_++];
    }

    Search &s_;
    Graph &g_;
    int me_;
    int at_ = 0;
    int choice_ = -1; // the one that has not led anywhere yet
    Reached out_;
  };

  void fail(const Graph &g, std::string what, std::vector<Id> racing = {}) {
    if (!result_.failure)
      result_.failure = failure(g, std::move(what), std::move(racing));
  }

  static Failure failure(const Graph &g, std::string what,
                         std::vector<Id> racing) {
    Failure f;
    f.what = std::move(what);
    f.racing = std::move(racing);
    f.run = g.threads;
    // Oldest first, each after what it needs.
    std::vector<Id> left;
    g.each([&](Id e) { left.push_back(e); });
    std::sort(left.begin(), left.end(),
              [&](Id a, Id b) { return g[a].stamp < g[b].stamp; });
    while (!left.empty()) {
      auto it = std::find_if(left.begin(), left.end(), [&](Id e) {
        const Clock needs = g.needs(e);
        return std::none_of(left.begin(), left.end(),
                            [&](Id a) { return a != e && has(needs, a); });
      });
      f.steps.push_back(*it);
      left.erase(it);
    }
    return f;
  }

  // Relaxed loads of several threads, each followed in its thread by a write
  // that the next one could have seen, round to the first: if each write
  // took effect before the load above it they all could, which no order of
  // the threads' steps shows. A pair of a release and an acquire between two
  // of the threads orders them, and one that is left is not enough for all
  // to be early.
  static std::vector<Id> early(const Graph &g) {
    std::vector<Id> loads, stores;
    g.each([&](Id e) {
      if (g[e].kind == Kind::Read && g[e].order == Order::Relaxed)
        loads.push_back(e);
      else if (g[e].kind == Kind::Write && atomic(g[e]))
        stores.push_back(e);
    });
    auto fenced = [&](Id from, Id to, auto holds) {
      for (int i = from.at + 1; i < to.at; ++i)
        if (const Event &f = g.threads[size_t(from.thread)][size_t(i)];
            f.kind == Kind::Fence && holds(f.order))
          return true;
      return false;
    };
    std::vector<Id> path;
    // `free` counts the steps from a write to a load that order nothing.
    std::function<bool(int)> round = [&](int free) {
      Id load = path.back();
      for (Id w : stores) {
        if (w.thread != load.thread || w.at < load.at)
          continue;
        bool gives = releases(g[w].order) || fenced(load, w, releases);
        for (Id next : loads) {
          if (!samePlace(g[w], g[next]) || next.thread == w.thread ||
              g.before(next, w))
            continue;
          // Whether the next thread acquires what this one gives before all
          // that it writes afterwards.
          bool takes = false;
          for (Id v : stores)
            takes |= v.thread == next.thread && v.at > next.at &&
                     fenced(next, v, acquires);
          int now = free + !(gives && takes);
          if (next == path.front()) {
            bool places = std::any_of(path.begin(), path.end(), [&](Id e) {
              return g[e].place != g[next].place;
            });
            if (now >= 2 && places)
              return true;
            continue;
          }
          if (std::any_of(path.begin(), path.end(),
                          [&](Id e) { return e.thread == next.thread; }) ||
              next < path.front())
            continue;
          path.push_back(next);
          if (round(now))
            return true;
          path.pop_back();
        }
      }
      return false;
    };
    for (Id load : loads) {
      path = {load};
      if (round(0))
        return path;
    }
    return {};
  }

  static std::string races(const Event &x, const Event &y) {
    bool both = x.kind == Kind::Write && y.kind == Kind::Write;
    return both ? "a race: two writes, and nothing says which is first"
                : "a race: a read and a write, and nothing says which is first";
  }

  bool over() {
    if (result_.runs + result_.blocked >= options_.maxRuns)
      result_.complete = false;
    return result_.failure || !result_.complete;
  }

  // Goes on from `g`, to which the atomic event or choice `added` was the last
  // to come.
  void visit(Graph g, std::optional<Id> added) {
    if (over())
      return;
    if (added && !chosen(g[*added])) {
      if (!allowed(g, *added))
        return;
      if (std::optional<Id> other = race(g, *added)) {
        fail(g, races(g[*added], g[*other]), {*added, *other});
        return;
      }
    }
    bool waits = false, stale = false;
    // A thread's code is known once the one that starts it has run.
    bodies_.assign(g.threads.size(), nullptr);
    bodies_[0] = first_;
    std::vector<bool> done(g.threads.size());
    for (int t = 0; t < int(g.threads.size()); ++t) {
      if (done[t] || !bodies_[t])
        continue;
      done[t] = true;
      // The code may start a thread, which moves `bodies_`.
      const std::function<void(Thread &)> body = bodies_[t];
      Reached r = Replay(*this, g, t).go(body);
      if (r.more && (r.how == Reached::Ended || r.how == Reached::Waits)) {
        // Threads that waited may go on, the lowest first.
        done.assign(g.threads.size(), false);
        waits = stale = false;
        t = -1;
        continue;
      }
      switch (r.how) {
      case Reached::Ended:
        break;
      case Reached::Waits:
        waits = true;
        if (r.awaits)
          stale |= seesOld(g, t, r.awaits);
        break;
      case Reached::Fails:
        fail(g, r.what, r.racing);
        return;
      case Reached::Wants:
        add(std::move(g), t, r.event);
        return;
      }
      t = -1; // it may have started one numbered before it
    }
    if (!waits) {
      ++result_.runs;
      if (!result_.early)
        if (std::vector<Id> loads = early(g); !loads.empty())
          result_.early =
              failure(g,
                      "a relaxed load may see a write that waits for what "
                      "follows it",
                      std::move(loads));
      if (options_.seen)
        options_.seen(g.threads);
    } else if (stale) {
      ++result_.blocked;
    } else {
      fail(g, "a deadlock: every thread that has not ended waits");
    }
  }

  static bool started(const Graph &g, int t) {
    bool found = false;
    g.each([&](Id e) {
      found |= g[e].kind == Kind::Spawn && int(g[e].place) == t;
    });
    return found;
  }

  // Whether one of the last `reads` reads of `t` saw a write that another
  // has replaced: a loop that waits reads again, and sees the later one in
  // the end.
  static bool seesOld(const Graph &g, int t, int reads) {
    for (int i = int(g.threads[t].size()) - 1; i >= 0 && reads > 0; --i) {
      const Event &r = g.threads[t][i];
      if (r.kind != Kind::Read)
        continue;
      --reads;
      auto it = g.writes.find({r.place, r.life});
      if (atomic(r) && it != g.writes.end() &&
          g.rank(Id{t, i}) < int(it->second.size()))
        return true;
    }
    return false;
  }

  // Thread `t` does `e`, which is not atomic, next. Gives what it races with.
  std::optional<Id> append(Graph &g, int t, Event e) {
    Id me{t, int(g.threads[t].size())};
    e.stamp = g.next++;
    if (e.kind == Kind::Spawn) {
      int child = 1;
      while (child < int(g.threads.size()) && started(g, child))
        ++child;
      if (child == int(g.threads.size())) {
        g.threads.emplace_back();
        bodies_.resize(g.threads.size());
      }
      e.place = uint64_t(child);
    }
    g.threads[t].push_back(e);
    g.place(me);
    if (e.kind == Kind::Read)
      g[me].value = holds(g, me).value;
    return race(g, me);
  }

  // The runs in which thread `t` does `e` next, an atomic event or a choice.
  void add(Graph g, int t, Event e) {
    Id me{t, int(g.threads[t].size())};
    e.stamp = g.next++;
    g.threads[t].push_back(e);
    g.place(me);
    if (chosen(e)) {
      for (uint64_t v = 0; v < e.place && !over(); ++v) {
        g[me].value = v;
        visit(g, me);
      }
      return;
    }
    Held held = holds(g, me);
    g[me].life = lives_.try_emplace(held.by, int(lives_.size())).first->second;
    if (std::optional<Id> other = splits(g, g[me])) {
      result_.split = {g[*other].where, e.where};
      result_.complete = false;
      return;
    }
    if (e.kind == Kind::Write) {
      addWrite(std::move(g), me);
      return;
    }
    g[me].first = held.value;
    addRead(std::move(g), me);
  }

  // What the place of the newest event `me` holds by the writes that happen
  // before it, and which of those that are not atomic say so.
  struct Held {
    uint64_t value = 0;
    std::vector<Id> by;
  };
  Held holds(const Graph &g, Id me) {
    const Event &x = g[me];
    std::vector<Id> plain, atomics;
    g.each([&](Id w) {
      if (w != me && g[w].kind == Kind::Write && overlap(x, g[w]) &&
          g.before(w, me))
        (atomic(g[w]) ? atomics : plain).push_back(w);
    });
    Held out;
    for (unsigned i = 0; i < x.size; ++i) {
      uint64_t at = x.place + i;
      auto covers = [&](Id w) {
        return g[w].place <= at && at < g[w].place + g[w].size;
      };
      std::optional<Id> last;
      for (Id w : plain)
        if (covers(w) && (!last || g.before(*last, w)))
          last = w;
      if (last)
        out.by.push_back(*last);
      // An atomic place read as plain memory holds its newest value.
      if (!atomic(x)) {
        std::optional<Id> base = last;
        for (Id w : atomics)
          if (covers(w) && (!base || g.before(*base, w)) &&
              (last == base || g.rank(w) > g.rank(*last)))
            last = w;
      }
      uint64_t byte = last
                          ? g[*last].value >> (8 * (at - g[*last].place)) & 0xFF
                      : options_.memory ? options_.memory(at)
                                        : 0;
      out.value |= byte << (8 * i);
    }
    std::sort(out.by.begin(), out.by.end());
    out.by.erase(std::unique(out.by.begin(), out.by.end()), out.by.end());
    return out;
  }

  void addRead(Graph g, Id me) {
    std::vector<Id> sources{Id{}};
    if (auto it = g.writes.find({g[me].place, g[me].life});
        it != g.writes.end())
      sources.insert(sources.end(), it->second.begin(), it->second.end());
    // The newest first, which is what most code expects.
    for (Id source : std::views::reverse(sources)) {
      Graph next = g;
      see(next, me, source);
      visit(std::move(next), me);
    }
  }

  static void see(Graph &g, Id r, Id w) {
    Event &e = g[r];
    e.from = w;
    e.value = w.isInit() ? e.first : g[w].value;
    if (e.expects) {
      e.updates = e.value == *e.expects;
      e.order = e.updates ? e.matched : e.failed;
    }
    g.place(r);
  }

  void addWrite(Graph g, Id w) {
    // A read that was there first may see this write too. What came after
    // the read, but is no cause of the write, goes, to be done again. Each
    // run is reached from one such graph only: the one where all that goes
    // was added seeing the newest writes there were.
    const Clock needs = g.needs(w);
    std::vector<Id> reads;
    g.each([&](Id r) {
      if (g[r].kind == Kind::Read && samePlace(g[r], g[w]) && !has(needs, r))
        reads.push_back(r);
    });
    for (Id r : reads) {
      std::vector<Id> gone;
      unsigned from = g[r].stamp;
      g.each([&](Id e) {
        if (g[e].stamp > from && !has(needs, e))
          gone.push_back(e);
      });
      auto newest = [&](Id e) { return addedNewest(g, e, needs, w); };
      if (!newest(r) || !std::all_of(gone.begin(), gone.end(), newest))
        continue;
      Graph next = g;
      for (Id e : gone) {
        std::vector<Event> &es = next.threads[e.thread];
        if (int(es.size()) > e.at)
          es.resize(size_t(e.at));
      }
      for (auto &[p, ws] : next.writes)
        std::erase_if(ws, [&](Id x) {
          return x.at >= int(next.threads[x.thread].size());
        });
      see(next, r, w);
      placed(std::move(next), w);
      if (over())
        return;
    }
    placed(std::move(g), w);
  }

  // Whether `e`, when it was added, saw the newest write of its place, or
  // was it: among the events there were then, and those `w` needs. Of what a
  // thread chose, only the first counts, or each would come again.
  static bool addedNewest(const Graph &g, Id e, const Clock &needs, Id w) {
    const Event &x = g[e];
    if (chosen(x))
      return x.value == 0;
    if (!atomic(x))
      return true;
    auto was = [&](Id a) {
      return a != w && (g[a].stamp <= x.stamp || has(needs, a));
    };
    if (x.kind == Kind::Write) {
      bool seen = false;
      g.each([&](Id r) {
        seen |= g[r].kind == Kind::Read && g[r].from == e && was(r);
      });
      if (seen)
        return false;
    } else if (!x.from.isInit() && !was(x.from)) {
      return false;
    }
    auto it = g.writes.find({x.place, x.life});
    if (it == g.writes.end())
      return true;
    int mine = g.rank(e);
    for (size_t i = size_t(mine); i < it->second.size(); ++i)
      if (was(it->second[i]))
        return false;
    return true;
  }

  // The runs of `g` for each place `w` can have among its place's writes.
  void placed(Graph g, Id w) {
    std::vector<Id> &ws = g.writes[{g[w].place, g[w].life}];
    size_t low = 0, high = ws.size();
    if (g[w].updates)
      low = high = size_t(g.rank(Id{w.thread, w.at - 1}));
    for (size_t i = high + 1; i-- > low;) {
      Graph next = g;
      std::vector<Id> &at = next.writes[{next[w].place, next[w].life}];
      at.insert(at.begin() + long(i), w);
      visit(std::move(next), w);
    }
  }

  const std::function<void(Thread &)> &first_;
  const Options &options_;
  Result result_;
  std::vector<std::function<void(Thread &)>> bodies_;
  std::map<std::vector<Id>, int> lives_;
};

} // namespace

Result everyOrder(const std::function<void(Thread &)> &first,
                  const Options &options) {
  return Search(first, options).run();
}

} // namespace pia::orders
