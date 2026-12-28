// Runs a small concurrent program in every order it could take (#81).
//
// A run is a graph: what each thread did, which write each read saw, and
// the order of the writes to each place. The search builds graphs one event
// at a time and keeps those that the memory model allows, RC11 (ADR 0052).
// Two orders that give the same graph are the same run, so each run is
// found once and none is remembered: this is the TruSt search of
// Kokologiannakis, Marmanis, Gladstein and Vafeiadis (POPL 2022).
#ifndef PIA_ORDERS_ORDERS_H
#define PIA_ORDERS_ORDERS_H

#include <cstdint>
#include <functional>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace pia::orders {

// `Ordered` is a relaxed load that Pia writes `@ordered`: what follows it in
// its thread does not take effect before it.
enum class Order : uint8_t {
  Plain,
  Relaxed,
  Acquire,
  Release,
  AcqRel,
  SeqCst,
  Ordered
};

// A Choice is which task goes on, and Turns how many of the others take a turn
// before the one that stopped goes on: both are numbers the program asks for. A
// Note orders nothing: it is there for who reads the run.
enum class Kind : uint8_t {
  Read,
  Write,
  Fence,
  Spawn,
  Join,
  Choice,
  Turns,
  Note,
  End
};

// The `at`th event of `thread`, or the first value of a place, which was
// there before anything ran.
struct Id {
  int thread = -1;
  int at = 0;
  bool isInit() const { return thread < 0; }
  auto operator<=>(const Id &) const = default;
};

struct Event {
  Kind kind = Kind::Read;
  Order order = Order::Plain;
  uint64_t place = 0; // the address, the thread for Spawn and Join, or how
                      // many a Choice or Turns is among
  // Which life of the place an atomic event is in. A write that is not
  // atomic starts one, as it orders all that came before and after.
  int life = 0;
  unsigned size = 0;    // in bytes
  uint64_t value = 0;   // read, written or chosen
  uint64_t first = 0;   // for an atomic read, what the place starts with
  Id from;              // for a read, the write it saw
  bool updates = false; // half of a read-modify-write
  // For the read of a compare-and-swap: what it compares with, and the two
  // orders, of which `order` is the one it had.
  std::optional<uint64_t> expects;
  Order matched = Order::Plain, failed = Order::Plain;
  unsigned stamp = 0; // when the search added it
  int where = 0;      // the caller's name for the source location
  // Indices of what comes before it, kept by the search.
  int needs = 0, happened = 0, gives = 0;
};

// What a thread's code calls. Each call may leave the code for good, when
// the search has seen as much of the thread as it needs for now.
class Thread {
public:
  virtual ~Thread() = default;
  virtual uint64_t load(uint64_t place, unsigned size, Order order,
                        int where = 0) = 0;
  virtual void store(uint64_t place, unsigned size, uint64_t value, Order order,
                     int where = 0) = 0;
  // Writes `update(old)`, and returns `old`.
  using Update = std::function<uint64_t(uint64_t)>;
  virtual uint64_t change(uint64_t place, unsigned size, const Update &update,
                          Order order, int where = 0) = 0;
  // Writes `value` if the place holds `expected`, and returns what it held.
  // When that is something else, this is a load of the order `failed`.
  virtual uint64_t exchangeIf(uint64_t place, unsigned size, uint64_t expected,
                              uint64_t value, Order order, Order failed,
                              int where = 0) = 0;
  virtual void fence(Order order, int where = 0) = 0;
  // Starts another thread, and gives its number.
  virtual int spawn(std::function<void(Thread &)> body, int where = 0) = 0;
  virtual void join(int thread, int where = 0) = 0;
  // A number below `among`, each in runs of its own.
  virtual uint64_t choose(uint64_t among, Kind kind = Kind::Choice) = 0;
  // Says where the thread's last choice led, if nothing has yet.
  virtual void leads(int where) = 0;
  // Leaves a note in the run: its `place` is `what`.
  virtual void note(uint64_t what, uint64_t value) = 0;
  // Goes on only in runs where `ok`: what a loop that waits for a value
  // does, since a turn that changes nothing would only come again. The turn
  // made the thread's last `reads` reads.
  virtual void await(bool ok, int reads = 1) = 0;
  // Ends the search: `ok` is false in this run.
  virtual void check(bool ok, const std::string &what, int where = 0) = 0;
  // This thread's number. The first is 0.
  virtual int number() const = 0;
};

using Run = std::vector<std::vector<Event>>;

struct Failure {
  std::string what;
  Run run;
  std::vector<Id> steps;  // in an order that gives the run
  std::vector<Id> racing; // for a race, its two events
};

struct Result {
  std::optional<Failure> failure;
  // A run that shows orders which the search leaves out: a relaxed load
  // that is not `Ordered` may see a write that waits for what follows it.
  // Pia's memory model allows that and RC11 does not (ADR 0052, notes from
  // step 3), so nothing is known then. `racing` has the loads.
  std::optional<Failure> early;
  // Two atomic events that share only a part of their places, of which the
  // model says nothing: where they are.
  std::optional<std::pair<int, int>> split;
  uint64_t runs = 0;     // complete ones
  uint64_t blocked = 0;  // that ended in threads waiting for a write that
                         // another run has
  bool complete = false; // whether every run was seen
};

struct Options {
  uint64_t maxRuns = 1'000'000;
  // What a byte of memory holds before the program runs, or 0.
  std::function<uint8_t(uint64_t)> memory;
  // Called with each complete run.
  std::function<void(const Run &)> seen;
};

Result everyOrder(const std::function<void(Thread &)> &first,
                  const Options &options = {});

} // namespace pia::orders

#endif // PIA_ORDERS_ORDERS_H
