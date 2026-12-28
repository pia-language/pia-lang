// Tests of the search of a program's orders (#81): the litmus tests of RC11
// with the outcomes and the number of runs each has, a ticket lock, and small
// random programs against a check of every graph they could give.
#include "orders/Orders.h"

#include <algorithm>
#include <array>
#include <map>
#include <random>
#include <set>

#include <gtest/gtest.h>

namespace pia::orders {
namespace {

constexpr uint64_t kX = 0x100, kY = 0x200, kZ = 0x300;

using Body = std::function<void(Thread &)>;

Body store(uint64_t place, uint64_t value, Order order) {
  return [=](Thread &t) { t.store(place, 4, value, order); };
}
Body load(uint64_t place, Order order) {
  return [=](Thread &t) { t.load(place, 4, order); };
}
Body fence(Order order) {
  return [=](Thread &t) { t.fence(order); };
}
uint64_t addOne(uint64_t v) { return v + 1; }
Body increment(uint64_t place, Order order) {
  return [=](Thread &t) { t.change(place, 4, addOne, order); };
}
Body then(const std::vector<Body> &parts) {
  return [=](Thread &t) {
    for (const Body &part : parts)
      part(t);
  };
}

struct Seen {
  Result result;
  std::set<std::string>
      reads; // what the threads read or chose, one string a run
};

Seen inEveryOrder(const std::vector<Body> &threads) {
  Seen out;
  Options options;
  options.seen = [&](const Run &run) {
    std::string reads;
    for (size_t t = 1; t < run.size(); ++t)
      for (const Event &e : run[t])
        if (e.kind == Kind::Read || e.kind == Kind::Choice ||
            e.kind == Kind::Turns)
          reads += std::to_string(e.value);
    out.reads.insert(reads);
  };
  out.result = everyOrder(
      [&](Thread &t) {
        std::vector<int> started;
        started.reserve(threads.size());
        for (const Body &body : threads)
          started.push_back(t.spawn(body));
        for (int s : started)
          t.join(s);
      },
      options);
  return out;
}

void gives(const std::vector<Body> &threads, uint64_t runs,
           const std::set<std::string> &reads) {
  Seen seen = inEveryOrder(threads);
  EXPECT_FALSE(seen.result.failure) << seen.result.failure->what;
  EXPECT_TRUE(seen.result.complete);
  EXPECT_EQ(seen.result.runs, runs);
  EXPECT_EQ(seen.reads, reads);
}

uint64_t runs(const std::vector<Body> &threads) {
  Seen seen = inEveryOrder(threads);
  EXPECT_FALSE(seen.result.failure) << seen.result.failure->what;
  EXPECT_TRUE(seen.result.complete);
  return seen.result.runs;
}

std::string failure(const std::vector<Body> &threads) {
  Seen seen = inEveryOrder(threads);
  return seen.result.failure ? seen.result.failure->what : "";
}

const std::string kRace = "a race: a read and a write, and nothing says "
                          "which is first";

constexpr Order kPlain = Order::Plain, kRelaxed = Order::Relaxed,
                kAcquire = Order::Acquire, kRelease = Order::Release,
                kAcqRel = Order::AcqRel, kSeqCst = Order::SeqCst;

TEST(Orders, MessagePassing) {
  gives({then({store(kX, 1, kRelaxed), store(kY, 1, kRelaxed)}),
         then({load(kY, kRelaxed), load(kX, kRelaxed)})},
        4, {"00", "01", "10", "11"});
  gives({then({store(kX, 1, kRelaxed), store(kY, 1, kRelease)}),
         then({load(kY, kAcquire), load(kX, kRelaxed)})},
        3, {"00", "01", "11"});
  gives(
      {then({store(kX, 1, kRelaxed), fence(kRelease), store(kY, 1, kRelaxed)}),
       then({load(kY, kRelaxed), fence(kAcquire), load(kX, kRelaxed)})},
      3, {"00", "01", "11"});
}

// Each number is tried once with each way the threads' steps can meet, also
// when a read that came before it is done again.
TEST(Orders, Choices) {
  auto choose = [](uint64_t among) -> Body {
    return [=](Thread &t) { t.choose(among); };
  };
  gives({then({choose(3), choose(2)})}, 6,
        {"00", "01", "10", "11", "20", "21"});
  gives({then({choose(1)})}, 1, {""});
  gives({then({[](Thread &t) { t.choose(3, Kind::Turns); }, choose(2)})}, 6,
        {"00", "01", "10", "11", "20", "21"});
  gives({then({load(kX, kRelaxed), choose(2)}), then({store(kX, 1, kRelaxed)})},
        4, {"00", "01", "10", "11"});
  gives({then({choose(2), load(kX, kRelaxed)}), then({store(kX, 1, kRelaxed)})},
        4, {"00", "01", "10", "11"});
  gives({then({load(kX, kRelaxed), choose(2)}),
         then({choose(2), store(kX, 1, kRelaxed)})},
        8, {"000", "001", "010", "011", "100", "101", "110", "111"});
}

TEST(Orders, StoreBuffering) {
  gives({then({store(kX, 1, kRelease), load(kY, kAcquire)}),
         then({store(kY, 1, kRelease), load(kX, kAcquire)})},
        4, {"00", "01", "10", "11"});
  gives({then({store(kX, 1, kSeqCst), load(kY, kSeqCst)}),
         then({store(kY, 1, kSeqCst), load(kX, kSeqCst)})},
        3, {"01", "10", "11"});
  gives({then({store(kX, 1, kRelaxed), fence(kSeqCst), load(kY, kRelaxed)}),
         then({store(kY, 1, kRelaxed), fence(kSeqCst), load(kX, kRelaxed)})},
        3, {"01", "10", "11"});
}

// RC11 forbids both threads to read what the other writes afterwards. Pia
// allows it where the loads are not ordered, and the search says so.
TEST(Orders, LoadBuffering) {
  auto program = [](const std::vector<Body> &middle, Order read, Order write) {
    std::vector<Body> threads;
    for (auto [from, to] : {std::pair(kX, kY), std::pair(kY, kX)}) {
      std::vector<Body> parts = middle;
      parts.insert(parts.begin(), load(from, read));
      parts.push_back(store(to, 1, write));
      threads.push_back(then(parts));
    }
    return threads;
  };
  auto early = [](const std::vector<Body> &threads) {
    return inEveryOrder(threads).result.early.has_value();
  };
  gives(program({}, Order::Ordered, kRelaxed), 3, {"00", "01", "10"});
  EXPECT_FALSE(early(program({}, Order::Ordered, kRelaxed)));
  EXPECT_FALSE(early(program({}, kAcquire, kRelaxed)));
  EXPECT_FALSE(early(program({fence(kAcqRel)}, kRelaxed, kRelaxed)));
  EXPECT_TRUE(early(program({}, kRelaxed, kRelaxed)));
  EXPECT_TRUE(early(program({}, kRelaxed, kRelease)));
  EXPECT_TRUE(early(program({fence(kAcquire)}, kRelaxed, kRelaxed)));
  // One place cannot be read before it is written.
  EXPECT_FALSE(early({increment(kX, kRelaxed), increment(kX, kRelaxed)}));
  // Of three threads, one that acquires.
  auto third = [&](Order read) {
    return early({then({load(kX, kRelaxed), store(kY, 1, kRelaxed)}),
                  then({load(kY, kRelaxed), store(kZ, 1, kRelaxed)}),
                  then({load(kZ, read), store(kX, 1, kRelaxed)})});
  };
  EXPECT_TRUE(third(kRelaxed));
  EXPECT_FALSE(third(kAcquire));
}

TEST(Orders, Coherence) {
  gives(
      {store(kX, 1, kRelaxed), then({load(kX, kRelaxed), load(kX, kRelaxed)})},
      3, {"00", "01", "11"});
  EXPECT_EQ(runs({store(kX, 1, kRelaxed), store(kX, 2, kRelaxed),
                  store(kX, 3, kRelaxed), store(kX, 4, kRelaxed)}),
            24u);
  EXPECT_EQ(runs({store(kX, 1, kRelaxed), load(kX, kRelaxed),
                  load(kX, kRelaxed), load(kX, kRelaxed), load(kX, kRelaxed)}),
            16u);
}

// Whether two readers must agree on which of two writes came first.
TEST(Orders, IndependentReads) {
  auto program = [](Order write, Order read) -> std::vector<Body> {
    return {store(kX, 1, write), store(kY, 1, write),
            then({load(kX, read), load(kY, read)}),
            then({load(kY, read), load(kX, read)})};
  };
  EXPECT_EQ(runs(program(kRelease, kAcquire)), 16u);
  Seen seen = inEveryOrder(program(kSeqCst, kSeqCst));
  EXPECT_EQ(seen.result.runs, 15u);
  EXPECT_FALSE(seen.reads.contains("1010"));
}

TEST(Orders, WriteOrders) {
  auto program = [](Order o) -> std::vector<Body> {
    return {then({store(kX, 1, o), store(kY, 2, o)}),
            then({store(kY, 1, o), store(kX, 2, o)})};
  };
  EXPECT_EQ(runs(program(kRelaxed)), 4u);
  EXPECT_EQ(runs(program(kSeqCst)), 3u);
}

TEST(Orders, ReadModifyWrite) {
  Body inc = increment(kX, kRelaxed);
  gives({inc, inc}, 2, {"01", "10"});
  gives({inc, inc, inc}, 6, {"012", "021", "102", "120", "201", "210"});
  EXPECT_EQ(runs({then({inc, inc}), then({inc, inc})}), 6u);
  auto swap = [](uint64_t value) -> Body {
    return [=](Thread &t) { t.exchangeIf(kX, 4, 0, value, kAcqRel, kRelaxed); };
  };
  gives({swap(1), swap(2)}, 2, {"01", "20"});
}

// An update of a released value passes on what it released.
TEST(Orders, ReleaseSequence) {
  gives({then({store(kY, 1, kRelaxed), store(kX, 1, kRelease)}),
         increment(kX, kRelaxed),
         [](Thread &t) {
           if (t.load(kX, 4, kAcquire) == 2)
             t.load(kY, 4, kRelaxed);
         }},
        6, {"00", "01", "10", "11", "121"});
}

TEST(Orders, Races) {
  EXPECT_EQ(failure({store(kZ, 1, kPlain), load(kZ, kPlain)}), kRace);
  auto pass = [](Order write, Order read) -> std::vector<Body> {
    return {then({store(kZ, 1, kPlain), store(kY, 1, write)}), [=](Thread &t) {
              if (t.load(kY, 4, read))
                t.load(kZ, 4, kPlain);
            }};
  };
  EXPECT_EQ(failure(pass(kRelaxed, kAcquire)), kRace);
  EXPECT_EQ(failure(pass(kRelease, kRelaxed)), kRace);
  gives(pass(kRelease, kAcquire), 2, {"0", "11"});
}

// Each thread takes a ticket and waits for its turn.
TEST(Orders, TicketLock) {
  auto threads = [](size_t n, Order look, Order pass) {
    return std::vector<Body>(n, [=](Thread &t) {
      uint64_t mine = t.change(kX, 4, addOne, kRelaxed);
      t.await(t.load(kY, 4, look) == mine);
      uint64_t count = t.load(kZ, 4, kPlain);
      t.store(kZ, 4, count + 1, kPlain);
      t.change(kY, 4, addOne, pass);
    });
  };
  EXPECT_EQ(runs(threads(2, kAcquire, kRelease)), 2u);
  EXPECT_EQ(runs(threads(3, kAcquire, kRelease)), 6u);
  EXPECT_EQ(runs(threads(4, kAcquire, kRelease)), 24u);
  EXPECT_EQ(failure(threads(2, kRelaxed, kRelease)), kRace);
  EXPECT_EQ(failure(threads(2, kAcquire, kRelaxed)), kRace);
}

TEST(Orders, Deadlock) {
  auto waits = [](uint64_t mine, uint64_t other) -> Body {
    return [=](Thread &t) {
      t.await(t.load(other, 4, kAcquire) == 1);
      t.store(mine, 4, 1, kRelease);
    };
  };
  EXPECT_EQ(failure({waits(kX, kY), waits(kY, kX)}),
            "a deadlock: every thread that has not ended waits");
}

// Eight bytes written as one, then used as two atomic places, and then as
// plain memory again.
TEST(Orders, PlainThenAtomic) {
  auto both = [](Thread &t) {
    t.change(kX, 4, addOne, kRelaxed);
    t.change(kX + 4, 4, addOne, kRelaxed);
  };
  Result r = everyOrder([&](Thread &t) {
    t.store(kX, 8, 0x700000005, kPlain);
    int other = t.spawn(both);
    both(t);
    t.join(other);
    t.check(t.load(kX, 8, kPlain) == 0x900000007, "the sum is wrong");
    t.store(kX, 8, 1, kPlain);
    t.check(t.load(kX, 4, kRelaxed) == 1, "the new value is not seen");
  });
  EXPECT_FALSE(r.failure) << r.failure->what;
  EXPECT_EQ(r.runs, 4u);
}

TEST(Orders, StopsAtTheMost) {
  Options options;
  options.maxRuns = 3;
  Result r = everyOrder(
      [&](Thread &t) {
        t.spawn(store(kX, 1, kRelaxed));
        t.spawn(store(kX, 2, kRelaxed));
        t.store(kX, 4, 3, kRelaxed);
      },
      options);
  EXPECT_FALSE(r.failure);
  EXPECT_FALSE(r.complete);
}

// RC11 as it is written down, for graphs of a few events: relations as
// matrices, and no search. It shares no code with what it checks.
class Model {
public:
  // `reads` gives each read the write it saw, by index, or -1; `writes` the
  // order of each place's writes.
  Model(const std::vector<Event> &events, const std::vector<int> &threads,
        const std::vector<int> &reads,
        const std::map<uint64_t, std::vector<int>> &writes)
      : events_(events), n_(events.size()) {
    Relation rf = none(), sb = none(), mo = none(), rmw = none(), fr = none(),
             starts = none();
    for (size_t a = 0; a < n_; ++a)
      for (size_t b = a + 1; b < n_; ++b)
        if (threads[a] == threads[b]) {
          sb[a][b] = true;
          rmw[a][b] = b == a + 1 && events_[a].updates &&
                      events_[a].kind == Kind::Read && events_[b].updates &&
                      events_[b].kind == Kind::Write;
        } else if (events_[a].kind == Kind::Spawn &&
                   int(events_[a].place) == threads[b]) {
          starts[a][b] = true;
        }
    for (const auto &[place, order] : writes)
      for (size_t i = 0; i < order.size(); ++i)
        for (size_t j = i + 1; j < order.size(); ++j)
          mo[size_t(order[i])][size_t(order[j])] = true;
    for (size_t r = 0; r < n_; ++r) {
      if (events_[r].kind != Kind::Read)
        continue;
      int from = reads[r];
      if (from >= 0)
        rf[size_t(from)][r] = true;
      for (size_t w = 0; w < n_; ++w)
        if (atomicAt(w, events_[r].place) && events_[w].kind == Kind::Write &&
            (from < 0 || mo[size_t(from)][w]))
          fr[r][w] = true;
    }
    Relation eco = closed(either({rf, mo, fr}));
    // A release write or fence, the updates that follow it, and a read that
    // acquires or a fence after it.
    Relation sequence = itself([&](size_t e) { return writesAtomic(e); });
    for (size_t i = 0; i < n_; ++i)
      sequence = either({sequence, then(sequence, then(rf, rmw))});
    Relation released = either(
        {itself([&](size_t e) { return releases(e) && writesAtomic(e); }),
         then(itself([&](size_t e) { return releases(e) && fence(e); }), sb)});
    Relation acquired = either(
        {itself([&](size_t e) {
           return acquires(e) && events_[e].kind == Kind::Read;
         }),
         then(sb, itself([&](size_t e) { return acquires(e) && fence(e); }))});
    Relation sw = then(then(then(released, sequence), rf), acquired);
    Relation hb = closed(either({sb, sw, starts}));
    allowed = !loops(hb) && !loops(then(hb, eco)) &&
              !loops(closed(either({sb, rf, starts}))) &&
              !crosses(rmw, then(fr, mo)) && inOneOrder(sb, hb, mo, fr, eco);
  }

  bool allowed = false;

private:
  using Relation = std::vector<std::vector<bool>>;

  bool atomicAt(size_t e, uint64_t place) const {
    return events_[e].kind != Kind::Fence && events_[e].order != Order::Plain &&
           events_[e].kind != Kind::Spawn && events_[e].place == place;
  }
  bool writesAtomic(size_t e) const {
    return events_[e].kind == Kind::Write && events_[e].order != Order::Plain;
  }
  bool fence(size_t e) const { return events_[e].kind == Kind::Fence; }
  bool releases(size_t e) const {
    Order o = events_[e].order;
    return o == kRelease || o == kAcqRel || o == kSeqCst;
  }
  bool acquires(size_t e) const {
    Order o = events_[e].order;
    return o == kAcquire || o == kAcqRel || o == kSeqCst;
  }

  Relation none() const { return Relation(n_, std::vector<bool>(n_)); }
  template <typename F> Relation itself(F holds) const {
    Relation r = none();
    for (size_t i = 0; i < n_; ++i)
      r[i][i] = holds(i);
    return r;
  }
  Relation either(const std::vector<Relation> &parts) const {
    Relation r = none();
    for (const Relation &p : parts)
      for (size_t i = 0; i < n_; ++i)
        for (size_t j = 0; j < n_; ++j)
          r[i][j] = r[i][j] || p[i][j];
    return r;
  }
  Relation then(const Relation &a, const Relation &b) const {
    Relation r = none();
    for (size_t i = 0; i < n_; ++i)
      for (size_t k = 0; k < n_; ++k)
        for (size_t j = 0; a[i][k] && j < n_; ++j)
          r[i][j] = r[i][j] || b[k][j];
    return r;
  }
  Relation closed(Relation r) const {
    for (size_t k = 0; k < n_; ++k)
      for (size_t i = 0; i < n_; ++i)
        for (size_t j = 0; r[i][k] && j < n_; ++j)
          r[i][j] = r[i][j] || r[k][j];
    return r;
  }
  bool loops(const Relation &r) const {
    for (size_t i = 0; i < n_; ++i)
      if (r[i][i])
        return true;
    return false;
  }
  bool crosses(const Relation &a, const Relation &b) const {
    for (size_t i = 0; i < n_; ++i)
      for (size_t j = 0; j < n_; ++j)
        if (a[i][j] && b[i][j])
          return true;
    return false;
  }

  // Whether RC11's partial order of the seq_cst events has no cycle.
  bool inOneOrder(const Relation &sb, const Relation &hb, const Relation &mo,
                  const Relation &fr, const Relation &eco) const {
    Relation elsewhere = sb, near = hb;
    for (size_t i = 0; i < n_; ++i)
      for (size_t j = 0; j < n_; ++j) {
        bool same =
            atomicAt(i, events_[i].place) && atomicAt(j, events_[i].place);
        elsewhere[i][j] = elsewhere[i][j] && !same;
        near[i][j] = near[i][j] && same;
      }
    Relation scb =
        either({sb, then(then(elsewhere, hb), elsewhere), near, mo, fr});
    auto seqCst = [&](size_t e) { return events_[e].order == kSeqCst; };
    Relation access = itself([&](size_t e) { return seqCst(e) && !fence(e); });
    Relation fences = itself([&](size_t e) { return seqCst(e) && fence(e); });
    Relation base = then(then(either({access, then(fences, hb), fences}), scb),
                         either({access, then(hb, fences), fences}));
    Relation between =
        then(then(fences, either({hb, then(then(hb, eco), hb)})), fences);
    return !loops(closed(either({base, between})));
  }

  const std::vector<Event> &events_;
  size_t n_;
};

// How many graphs of `threads`, whose first starts the others, RC11 allows:
// each choice of what the reads see and of how the writes are ordered.
uint64_t allowedGraphs(const std::vector<std::vector<Event>> &threads) {
  std::vector<Event> events;
  std::vector<int> owner, reads;
  std::map<uint64_t, std::vector<int>> writes;
  for (size_t t = 0; t < threads.size(); ++t)
    for (const Event &e : threads[t]) {
      if (e.kind == Kind::Write && e.order != kPlain)
        writes[e.place].push_back(int(events.size()));
      events.push_back(e);
      owner.push_back(int(t));
      reads.push_back(-1);
    }
  uint64_t count = 0;
  std::function<void(size_t)> choose = [&](size_t at) {
    while (at < events.size() && events[at].kind != Kind::Read)
      ++at;
    if (at == events.size()) {
      count += Model(events, owner, reads, writes).allowed;
      return;
    }
    reads[at] = -1;
    choose(at + 1);
    if (auto it = writes.find(events[at].place); it != writes.end())
      for (int w : std::vector<int>(it->second)) {
        reads[at] = w;
        choose(at + 1);
      }
  };
  std::function<void(std::map<uint64_t, std::vector<int>>::iterator)> order =
      [&](auto it) {
        if (it == writes.end()) {
          choose(0);
          return;
        }
        std::sort(it->second.begin(), it->second.end());
        do
          order(std::next(it));
        while (std::next_permutation(it->second.begin(), it->second.end()));
      };
  order(writes.begin());
  return count;
}

TEST(Orders, AgreesWithTheModel) {
  std::mt19937 random(81);
  auto pick = [&](unsigned n) { return random() % n; };
  uint64_t total = 0;
  for (int program = 0; program < 1500; ++program) {
    std::vector<std::vector<Event>> threads(2 + pick(2));
    unsigned left = 6;
    for (size_t t = 0; t < threads.size(); ++t) {
      if (t > 0) {
        Event e;
        e.kind = Kind::Spawn;
        e.place = t;
        threads[0].insert(threads[0].begin() + long(t) - 1, e);
      }
      for (unsigned i = 0, m = 1 + pick(3); i < m && left > 0; ++i, --left) {
        Event e;
        e.size = 4;
        e.place = pick(2) ? kX : kY;
        e.value = t + 1;
        unsigned strength = pick(3);
        switch (pick(9)) {
        case 0:
        case 1:
        case 2:
          e.kind = Kind::Read;
          e.order = std::array{kRelaxed, kAcquire, kSeqCst}[strength];
          break;
        case 3:
        case 4:
        case 5:
          e.kind = Kind::Write;
          e.order = std::array{kRelaxed, kRelease, kSeqCst}[strength];
          break;
        case 6:
          e.kind = Kind::Read;
          e.updates = true;
          e.order = std::array{kRelaxed, kAcqRel, kSeqCst}[strength];
          threads[t].push_back(e);
          e.kind = Kind::Write;
          break;
        case 7:
          e.kind = Kind::Fence;
          e.order = std::array{kAcquire, kRelease, kSeqCst}[strength];
          break;
        default: // to a place of the thread's own
          e.kind = Kind::Write;
          e.order = kPlain;
          e.place = 0x1000 + 16 * t;
        }
        threads[t].push_back(e);
      }
    }
    std::function<void(Thread &, size_t)> run = [&](Thread &t, size_t me) {
      for (const Event &e : threads[me])
        if (e.kind == Kind::Spawn)
          t.spawn([&, other = size_t(e.place)](Thread &u) { run(u, other); });
        else if (e.kind == Kind::Fence)
          t.fence(e.order);
        else if (e.updates && e.kind == Kind::Read)
          t.change(e.place, 4, addOne, e.order);
        else if (e.kind == Kind::Read)
          t.load(e.place, 4, e.order);
        else if (!e.updates)
          t.store(e.place, 4, e.value, e.order);
    };
    Result r = everyOrder([&](Thread &t) { run(t, 0); });
    ASSERT_FALSE(r.failure) << r.failure->what;
    uint64_t want = allowedGraphs(threads);
    ASSERT_EQ(r.runs, want) << "program " << program;
    total += want;
  }
  EXPECT_GT(total, 5000u);
}

} // namespace
} // namespace pia::orders
