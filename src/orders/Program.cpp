#include "orders/Program.h"

#include "codegen/Codegen.h"
#include "codegen/Spreads.h"
#include "comptime/Jit.h"
#include "orders/Orders.h"
#include "support/Cat.h"
#include "llvm/Analysis/LoopInfo.h"
#include "llvm/Analysis/ValueTracking.h"
#include "llvm/ExecutionEngine/Orc/LLJIT.h"
#include "llvm/ExecutionEngine/Orc/ThreadSafeModule.h"
#include "llvm/IR/DebugInfoMetadata.h"
#include "llvm/IR/Dominators.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/InlineAsm.h"
#include "llvm/IR/InstIterator.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/Verifier.h"
#include "llvm/Passes/PassBuilder.h"
#include "llvm/Transforms/Scalar/SROA.h"
#include "llvm/Transforms/Utils/BasicBlockUtils.h"
#include "llvm/Transforms/Utils/LoopSimplify.h"
#include "llvm/Transforms/Utils/ModuleUtils.h"

#include <csetjmp>
#include <exception>
#include <sys/mman.h>
#include <utility>

namespace pia::orders {
namespace {

// Where the search keeps a thread's memory: addresses that nothing real has,
// since every access to them is an event and not a load or a store.
constexpr uint64_t kMemory = uint64_t(1) << 60;
constexpr uint64_t kPerThread = uint64_t(1) << 36;
// The slots that started threads have, a bit each (piaOrdersClaimSlot). Slot 0
// is no thread's and the first thread has the next one to itself.
constexpr uint64_t kSlots = kMemory - 8;
constexpr int kFirstSlot = 2, kLastSlot = 63;

// A number below `among` that Pia.Task's queue asked for.
struct Drawn {
  uint64_t among = 0, value = 0;
};

// The code of one thread, as the search runs it again and again.
struct Running {
  Thread *thread = nullptr;
  jmp_buf *leave = nullptr;
  std::exception_ptr stopped;
  uint64_t next = 0; // the first free byte of its memory
  int reads = 0;     // how many it made
  int changes = 0;   // and how many events of any other kind
  std::vector<Drawn> drawn; // what Pia.Task's queue asked for
  int queues = 0;           // how many times it was run
  std::vector<int> parts;   // the threads of its spreads that it waits for
  int inParts = 0;          // how many spreads it runs an iteration of
  uint64_t slot = 0;        // what it finds its `@per_thread` states by
};

struct Program {
  std::vector<std::string> places; // the names of source locations
  std::string unknown;             // what the search cannot run
  uint32_t running = 0;            // the number of the `@anyorder` function
  bool slots = false;              // whether the search follows threads' slots
  bool asksForSlots = false;       // whether it has to, which a run showed
  std::vector<Drawn> drawn;        // by thread 0 when it last ran
  int queues = 0;
};

thread_local Running *running = nullptr;
thread_local Program *program = nullptr;

// Calls the search. It leaves the thread's code by an exception, which
// cannot pass through compiled Pia, so that is jumped over.
template <typename F> auto ask(F f) {
  Running &r = *running;
  try {
    return f(*r.thread);
  } catch (...) {
    r.stopped = std::current_exception();
  }
  longjmp(*r.leave, 1);
}

[[noreturn]] void giveUp(const std::string &why) {
  if (program->unknown.empty())
    program->unknown = why;
  ask([&](Thread &t) { t.check(false, why); });
  // It had failed there before, so the check was passed over.
  running->stopped = std::make_exception_ptr(std::runtime_error(why));
  longjmp(*running->leave, 1);
}

// Runs `code` as the thread `t`. setjmp's frame holds nothing that a jump
// would lose.
void enter(Thread &t, const std::function<void()> &code) {
  jmp_buf leave;
  Running mine;
  mine.thread = &t;
  mine.leave = &leave;
  mine.next = kMemory + uint64_t(t.number()) * kPerThread;
  Running *before = running;
  running = &mine;
  if (setjmp(leave) == 0)
    code();
  running = before;
  if (t.number() == 0) {
    program->drawn = std::move(mine.drawn);
    program->queues = mine.queues;
  }
  if (mine.stopped)
    std::rethrow_exception(mine.stopped);
}

uint64_t take(uint64_t bytes, uint64_t align) {
  Running &r = *running;
  align = std::max<uint64_t>(align, 16);
  uint64_t at = (r.next + align - 1) / align * align;
  r.next = at + std::max<uint64_t>(bytes, 1);
  return at;
}

extern "C" {

uint64_t piaOrdersLoad(uint64_t at, uint32_t size, uint32_t order,
                       uint32_t where) {
  ++running->reads;
  return ask(
      [&](Thread &t) { return t.load(at, size, Order(order), int(where)); });
}

void piaOrdersStore(uint64_t at, uint32_t size, uint64_t value, uint32_t order,
                    uint32_t where) {
  ++running->changes;
  ask([&](Thread &t) { t.store(at, size, value, Order(order), int(where)); });
}

uint64_t piaOrdersChange(uint64_t at, uint32_t size, uint32_t op, uint64_t with,
                         uint32_t order, uint32_t where) {
  ++running->changes;
  unsigned bits = 8 * size;
  auto update = [=](uint64_t old) -> uint64_t {
    llvm::APInt a(64, old), b(64, with);
    a = a.trunc(bits);
    b = b.trunc(bits);
    switch (llvm::AtomicRMWInst::BinOp(op)) {
    case llvm::AtomicRMWInst::Xchg:
      return b.getZExtValue();
    case llvm::AtomicRMWInst::Add:
      return (a + b).getZExtValue();
    case llvm::AtomicRMWInst::Sub:
      return (a - b).getZExtValue();
    case llvm::AtomicRMWInst::And:
      return (a & b).getZExtValue();
    case llvm::AtomicRMWInst::Nand:
      return (~(a & b)).getZExtValue();
    case llvm::AtomicRMWInst::Or:
      return (a | b).getZExtValue();
    case llvm::AtomicRMWInst::Xor:
      return (a ^ b).getZExtValue();
    case llvm::AtomicRMWInst::Max:
      return llvm::APIntOps::smax(a, b).getZExtValue();
    case llvm::AtomicRMWInst::Min:
      return llvm::APIntOps::smin(a, b).getZExtValue();
    case llvm::AtomicRMWInst::UMax:
      return llvm::APIntOps::umax(a, b).getZExtValue();
    default:
      return llvm::APIntOps::umin(a, b).getZExtValue();
    }
  };
  return ask([&](Thread &t) {
    return t.change(at, size, update, Order(order), int(where));
  });
}

uint64_t piaOrdersExchangeIf(uint64_t at, uint32_t size, uint64_t expected,
                             uint64_t value, uint32_t order, uint32_t failed,
                             uint32_t where) {
  uint64_t old = ask([&](Thread &t) {
    return t.exchangeIf(at, size, expected, value, Order(order), Order(failed),
                        int(where));
  });
  // One that fails has only read, as a loop that waits for it does.
  ++(old == expected ? running->changes : running->reads);
  return old;
}

void piaOrdersFence(uint32_t order, uint32_t where) {
  ++running->changes;
  ask([&](Thread &t) { t.fence(Order(order), int(where)); });
}

uint64_t chooses(uint64_t among, Kind kind) {
  ++running->changes;
  uint64_t v = ask([&](Thread &t) { return t.choose(among, kind); });
  running->drawn.push_back({among, v});
  return v;
}

// Which of the `among` tasks in the queue goes on.
uint64_t piaOrdersChoose(uint64_t among) {
  return chooses(among, Kind::Choice);
}

// How many turns the `others` in the queue take before the first task, which
// `run` was given, goes on.
uint64_t piaOrdersShare(uint64_t others) {
  return chooses(others + 1, Kind::Turns);
}

void piaOrdersQueue() { ++running->queues; }

// A task's code goes on.
void piaOrdersGoesOn(uint32_t where) { running->thread->leads(int(where)); }

// A call that `Calls` asks for starts, is given a number, returns, or returns
// a number.
enum Told : uint64_t { Enters, Given, Returns, Gives, Buffer };
void piaOrdersTells(uint64_t what, uint64_t value) {
  ++running->changes;
  ask([&](Thread &t) { t.note(what, value); });
}

uint64_t piaOrdersMemory(uint64_t bytes, uint64_t align) {
  return take(bytes, align);
}

void piaOrdersCopy(uint64_t to, uint64_t from, uint64_t bytes, uint32_t where) {
  // All is read before any is written, as memmove needs.
  std::vector<uint64_t> held;
  for (uint64_t i = 0; i < bytes; i += 8)
    held.push_back(piaOrdersLoad(
        from + i, uint32_t(std::min<uint64_t>(8, bytes - i)), 0, where));
  for (uint64_t i = 0; i < bytes; i += 8)
    piaOrdersStore(to + i, uint32_t(std::min<uint64_t>(8, bytes - i)),
                   held[i / 8], 0, where);
}

void piaOrdersFill(uint64_t to, uint32_t byte, uint64_t bytes, uint32_t where) {
  uint64_t value = 0x0101010101010101ull * (byte & 0xFF);
  for (uint64_t i = 0; i < bytes; i += 8)
    piaOrdersStore(to + i, uint32_t(std::min<uint64_t>(8, bytes - i)), value, 0,
                   where);
}

// A loop's turn starts, and gives what `piaOrdersTurnEnds` needs to say
// whether it changed anything.
uint64_t piaOrdersTurnStarts() {
  return uint64_t(uint32_t(running->changes)) << 32 | uint32_t(running->reads);
}

void piaOrdersTurnEnds(uint64_t start, uint32_t same) {
  int reads = running->reads - int(uint32_t(start));
  if (same && running->changes == int(start >> 32) && reads > 0)
    ask([&](Thread &t) { t.await(false, reads); });
}

void piaOrdersForeign(const char *name) {
  giveUp(cat("it reaches ", name, ", which the search does not know"));
}

// The program stops itself, as Pia.Task's queue does when every task waits.
void piaOrdersAbort() {
  const char *why = "it aborts, as a run whose tasks all wait does";
  ask([&](Thread &t) { t.check(false, why); });
  giveUp(why);
}

// A thread's slot, its entry in the table of each `@per_thread` state (ADR
// 0132), as src/codegen/ThreadSlots.cpp has them: who starts a thread takes the
// lowest that is free, and the thread gives it back as it ends, with what it
// left in its states. Each is an event, so that every way in which threads can
// come by the states of others is searched. It makes many more runs, so it is
// done only for a function whose threads use such states: the first run of one
// that finds a slot here ends the search, which starts again with slots.

void piaOrdersFreeSlot(uint64_t slot) {
  if (slot < uint64_t(kFirstSlot) || !program->slots)
    return;
  ++running->changes;
  ask([&](Thread &t) {
    return t.change(
        kSlots, 8, [=](uint64_t had) { return had & ~(uint64_t(1) << slot); },
        Order::Release);
  });
}

void piaOrdersSetSlot(uint64_t slot) { running->slot = slot; }

void piaOrdersGiveSlot() { piaOrdersFreeSlot(std::exchange(running->slot, 0)); }

uint64_t piaOrdersClaimSlot() {
  if (!program->slots)
    return kFirstSlot;
  ++running->changes;
  auto lowest = [](uint64_t had) {
    return llvm::countr_one(had | ((uint64_t(1) << kFirstSlot) - 1));
  };
  uint64_t had = ask([&](Thread &t) {
    return t.change(
        kSlots, 8,
        [=](uint64_t had) {
          int slot = lowest(had);
          return slot > kLastSlot ? had : had | uint64_t(1) << slot;
        },
        Order::Acquire);
  });
  int slot = lowest(had);
  return slot > kLastSlot ? 0 : uint64_t(slot);
}

uint64_t piaOrdersFindSlot() {
  // Whichever worker runs an iteration, the program's own thread or one that
  // ran others, has states that the search does not know.
  if (running->inParts > 0)
    giveUp("an iteration of a spread uses @per_thread state, which may be any "
           "worker's");
  if (running->thread->number() == 0)
    return 1;
  if (!program->slots) {
    program->asksForSlots = true;
    giveUp("a thread that it starts uses @per_thread state");
  }
  if (running->slot == 0)
    running->slot = piaOrdersClaimSlot();
  if (running->slot == 0)
    giveUp("it has too many threads that use @per_thread state");
  return running->slot;
}

// The functions of the system that the search knows.

int32_t piaOrdersThreadCreate(uint64_t id, uint64_t, uint64_t start,
                              uint64_t with) {
  ++running->changes;
  int t = ask([&](Thread &self) {
    return self.spawn([start, with](Thread &child) {
      // The program made the number from its function's address.
      using Start = void *(*)(uint64_t);
      auto body =
          reinterpret_cast<Start>(start); // NOLINT(performance-no-int-to-ptr)
      enter(child, [&] {
        body(with);
        piaOrdersGiveSlot();
      });
    });
  });
  piaOrdersStore(id, 8, uint64_t(t), 0, 0);
  return 0;
}

int32_t piaOrdersThreadJoin(uint64_t id, uint64_t) {
  ++running->changes;
  ask([&](Thread &t) { t.join(int(id)); });
  return 0;
}

// The runtime of a `spread`, lib/Pia/Task/Spread.pia, with as many workers as
// it has iterations: this thread runs the first of the `n`, and one of its own
// runs each of the others. `part` runs iterations of the body, which finds
// what it captured at `with`.
void piaOrdersSpread(void (*part)(uint64_t, uint64_t, uint64_t), uint64_t with,
                     uint64_t n) {
  if (n == 0)
    return;
  // What a jump out of here would lose is not in this frame.
  size_t others = running->parts.size();
  ++running->changes;
  for (uint64_t i = 1; i < n; ++i) {
    int t = ask([&](Thread &self) {
      return self.spawn([part, with, i](Thread &child) {
        enter(child, [&] {
          running->inParts = 1;
          part(with, i, i + 1);
        });
      });
    });
    running->parts.push_back(t);
  }
  ++running->inParts;
  part(with, 0, 1);
  --running->inParts;
  ++running->changes;
  while (running->parts.size() > others) {
    ask([&](Thread &t) { t.join(running->parts.back()); });
    running->parts.pop_back();
  }
}

uint64_t piaOrdersMap(uint64_t, uint64_t bytes, int32_t, int32_t, int32_t,
                      int64_t) {
  return take(bytes, 4096);
}

int32_t piaOrdersNothing() { return 0; }

// Advice that leaves what the pages hold as it is. Any other may clear them.
int32_t piaOrdersAdvise(uint64_t, uint64_t, int32_t advice) {
  bool keeps = false;
#ifdef MADV_HUGEPAGE
  keeps |= advice == MADV_HUGEPAGE || advice == MADV_NOHUGEPAGE;
#endif
#ifdef MADV_FREE_REUSE
  keeps |= advice == MADV_FREE_REUSE;
#endif
  if (!keeps)
    giveUp("it gives pages back with 'madvise', which the search does not "
           "follow");
  return 0;
}

// Which of a test's `@anyorder` functions its `main` is to run.
uint32_t piaOrdersCase() { return program->running; }

int64_t piaOrdersSysconf(int32_t) { return 2; }
}

struct Known {
  const char *name;
  void *does;
};

const Known kKnown[] = {
    {"pthread_create", reinterpret_cast<void *>(&piaOrdersThreadCreate)},
    {"pthread_join", reinterpret_cast<void *>(&piaOrdersThreadJoin)},
    {"mmap", reinterpret_cast<void *>(&piaOrdersMap)},
    {"munmap", reinterpret_cast<void *>(&piaOrdersNothing)},
    {"madvise", reinterpret_cast<void *>(&piaOrdersAdvise)},
    {"sched_yield", reinterpret_cast<void *>(&piaOrdersNothing)},
    {"abort", reinterpret_cast<void *>(&piaOrdersAbort)},
    {"sysconf", reinterpret_cast<void *>(&piaOrdersSysconf)},
    {"pia_orders_case", reinterpret_cast<void *>(&piaOrdersCase)},
    {"__pia_my_thread_slot", reinterpret_cast<void *>(&piaOrdersFindSlot)},
    {"__pia_find_thread_slot", reinterpret_cast<void *>(&piaOrdersFindSlot)},
    {"__pia_claim_thread_slot", reinterpret_cast<void *>(&piaOrdersClaimSlot)},
    {"__pia_set_thread_slot", reinterpret_cast<void *>(&piaOrdersSetSlot)},
    {"__pia_free_thread_slot", reinterpret_cast<void *>(&piaOrdersFreeSlot)},
    {"__pia_give_thread_slot", reinterpret_cast<void *>(&piaOrdersGiveSlot)},
};

const Known kHooks[] = {
    {"pia.orders.load", reinterpret_cast<void *>(&piaOrdersLoad)},
    {"pia.orders.store", reinterpret_cast<void *>(&piaOrdersStore)},
    {"pia.orders.change", reinterpret_cast<void *>(&piaOrdersChange)},
    {"pia.orders.exchange_if", reinterpret_cast<void *>(&piaOrdersExchangeIf)},
    {"pia.orders.fence", reinterpret_cast<void *>(&piaOrdersFence)},
    {"pia.orders.choose", reinterpret_cast<void *>(&piaOrdersChoose)},
    {"pia.orders.share", reinterpret_cast<void *>(&piaOrdersShare)},
    {"pia.orders.spread", reinterpret_cast<void *>(&piaOrdersSpread)},
    {"pia.orders.queue", reinterpret_cast<void *>(&piaOrdersQueue)},
    {"pia.orders.goes_on", reinterpret_cast<void *>(&piaOrdersGoesOn)},
    {"pia.orders.tells", reinterpret_cast<void *>(&piaOrdersTells)},
    {"pia.orders.memory", reinterpret_cast<void *>(&piaOrdersMemory)},
    {"pia.orders.copy", reinterpret_cast<void *>(&piaOrdersCopy)},
    {"pia.orders.fill", reinterpret_cast<void *>(&piaOrdersFill)},
    {"pia.orders.turn_starts", reinterpret_cast<void *>(&piaOrdersTurnStarts)},
    {"pia.orders.turn_ends", reinterpret_cast<void *>(&piaOrdersTurnEnds)},
    {"pia.orders.foreign", reinterpret_cast<void *>(&piaOrdersForeign)},
};

Order orderOf(llvm::AtomicOrdering o) {
  switch (o) {
  case llvm::AtomicOrdering::NotAtomic:
    return Order::Plain;
  case llvm::AtomicOrdering::Unordered:
  case llvm::AtomicOrdering::Monotonic:
    return Order::Relaxed;
  case llvm::AtomicOrdering::Acquire:
    return Order::Acquire;
  case llvm::AtomicOrdering::Release:
    return Order::Release;
  case llvm::AtomicOrdering::AcquireRelease:
    return Order::AcqRel;
  case llvm::AtomicOrdering::SequentiallyConsistent:
    return Order::SeqCst;
  }
  return Order::SeqCst;
}

// Puts calls of the search where the code touches memory.
class Instrument {
public:
  Instrument(llvm::Module &m, Program &p)
      : m_(m), p_(p), b_(m), i32_(b_.getInt32Ty()), i64_(b_.getInt64Ty()),
        none_(b_.getVoidTy()), dl_(m.getDataLayout()) {}

  void run() {
    p_.places.emplace_back();
    std::vector<llvm::Function *> fs;
    for (llvm::Function &f : m_)
      if (!f.isDeclaration())
        fs.push_back(&f);
    for (llvm::Function *f : fs) {
      loops(*f);
      accesses(*f);
      goesOn(*f);
    }
  }

private:
  llvm::Value *call(const char *name, llvm::Type *gives,
                    llvm::ArrayRef<llvm::Value *> args) {
    llvm::SmallVector<llvm::Type *> types;
    for (llvm::Value *v : args)
      types.push_back(v->getType());
    llvm::FunctionCallee f = m_.getOrInsertFunction(
        name, llvm::FunctionType::get(gives, types, false));
    return b_.CreateCall(f, args);
  }

  llvm::Value *n(uint64_t v) { return b_.getInt32(uint32_t(v)); }
  llvm::Value *address(llvm::Value *ptr) {
    return b_.CreatePtrToInt(ptr, i64_);
  }
  llvm::Value *order(llvm::AtomicOrdering o) { return n(uint64_t(orderOf(o))); }

  llvm::Value *where(const llvm::Instruction &i) {
    const llvm::DebugLoc &at = i.getDebugLoc();
    return place(at ? cat(at->getFilename().str(), ":", at.getLine())
                    : cat("in '", i.getFunction()->getName().str(), "'"));
  }

  llvm::Value *place(const std::string &name) {
    auto [it, fresh] = named_.try_emplace(name, p_.places.size());
    if (fresh)
      p_.places.push_back(name);
    return n(it->second);
  }

  // Whether only loads and stores of its function reach `a`.
  static bool isPrivate(const llvm::Value &a) {
    return llvm::all_of(a.users(), [&](const llvm::User *u) {
      if (auto *l = llvm::dyn_cast<llvm::LoadInst>(u))
        return !l->isAtomic();
      if (auto *s = llvm::dyn_cast<llvm::StoreInst>(u))
        return !s->isAtomic() && s->getValueOperand() != &a;
      if (llvm::isa<llvm::GetElementPtrInst>(u))
        return isPrivate(*u);
      auto *i = llvm::dyn_cast<llvm::IntrinsicInst>(u);
      return i && i->isLifetimeStartOrEnd();
    });
  }

  // The dependency that `@ordered` puts after a relaxed load (lowerOrdered
  // in src/codegen/Emit.cpp).
  static bool ordersLoad(const llvm::InlineAsm &text) {
    return text.getConstraintString() == "r,~{memory}" &&
           (text.getAsmString().empty() ||
            text.getAsmString() == "cbz $0, 1f\n1:");
  }
  static bool isOrdered(const llvm::LoadInst &load) {
    auto depends = [](const llvm::User *u) {
      auto *c = llvm::dyn_cast<llvm::CallInst>(u);
      auto *text =
          c ? llvm::dyn_cast<llvm::InlineAsm>(c->getCalledOperand()) : nullptr;
      return text && ordersLoad(*text);
    };
    return load.getOrdering() == llvm::AtomicOrdering::Monotonic &&
           llvm::any_of(load.users(), [&](const llvm::User *u) {
             return depends(u) || (llvm::isa<llvm::ZExtInst>(u) &&
                                   llvm::any_of(u->users(), depends));
           });
  }

  // Memory that is this thread's own, or never changes: it is left alone.
  bool leaves(llvm::Value *ptr) {
    llvm::Value *o = llvm::getUnderlyingObject(ptr, 0);
    if (auto *a = llvm::dyn_cast<llvm::AllocaInst>(o))
      return kept_.contains(a);
    auto *g = llvm::dyn_cast<llvm::GlobalVariable>(o);
    return g && g->isConstant();
  }

  // The value of type `t` at `at`, read in pieces of up to 8 bytes.
  llvm::Value *read(llvm::Type *t, llvm::Value *at, llvm::Value *ord,
                    llvm::Value *w) {
    if (t->isAggregateType()) {
      llvm::Value *v = llvm::PoisonValue::get(t);
      each(t, [&](unsigned i, llvm::Type *part, uint64_t offset) {
        v = b_.CreateInsertValue(
            v, read(part, b_.CreateAdd(at, b_.getInt64(offset)), ord, w), i);
      });
      return v;
    }
    uint64_t size = dl_.getTypeStoreSize(t);
    llvm::Type *whole = b_.getIntNTy(unsigned(8 * size));
    llvm::Value *v = llvm::ConstantInt::get(whole, 0);
    for (uint64_t i = 0; i < size; i += 8) {
      uint64_t k = std::min<uint64_t>(8, size - i);
      llvm::Value *piece =
          call("pia.orders.load", i64_,
               {b_.CreateAdd(at, b_.getInt64(i)), n(k), ord, w});
      v = b_.CreateOr(v, b_.CreateShl(b_.CreateZExtOrTrunc(piece, whole),
                                      llvm::ConstantInt::get(whole, 8 * i)));
    }
    return from(v, t);
  }

  void write(llvm::Value *v, llvm::Value *at, llvm::Value *ord,
             llvm::Value *w) {
    llvm::Type *t = v->getType();
    if (t->isAggregateType()) {
      each(t, [&](unsigned i, llvm::Type *, uint64_t offset) {
        write(b_.CreateExtractValue(v, i),
              b_.CreateAdd(at, b_.getInt64(offset)), ord, w);
      });
      return;
    }
    uint64_t size = dl_.getTypeStoreSize(t);
    llvm::Type *whole = b_.getIntNTy(unsigned(8 * size));
    llvm::Value *all = b_.CreateZExt(bits(v), whole);
    for (uint64_t i = 0; i < size; i += 8)
      call("pia.orders.store", none_,
           {b_.CreateAdd(at, b_.getInt64(i)),
            n(std::min<uint64_t>(8, size - i)),
            b_.CreateZExtOrTrunc(
                b_.CreateLShr(all, llvm::ConstantInt::get(whole, 8 * i)), i64_),
            ord, w});
  }

  template <typename F> void each(llvm::Type *t, F f) {
    if (auto *s = llvm::dyn_cast<llvm::StructType>(t)) {
      const llvm::StructLayout *l = dl_.getStructLayout(s);
      for (unsigned i = 0; i < s->getNumElements(); ++i)
        f(i, s->getElementType(i), l->getElementOffset(i));
      return;
    }
    auto *a = llvm::cast<llvm::ArrayType>(t);
    uint64_t step = dl_.getTypeAllocSize(a->getElementType());
    for (unsigned i = 0; i < a->getNumElements(); ++i)
      f(i, a->getElementType(), i * step);
  }

  // A scalar or a vector as an integer of its bits, and back.
  llvm::Value *bits(llvm::Value *v) {
    llvm::Type *t = v->getType();
    llvm::Type *i = b_.getIntNTy(unsigned(dl_.getTypeSizeInBits(t)));
    if (t->isPtrOrPtrVectorTy())
      v = b_.CreatePtrToInt(v, dl_.getIntPtrType(t));
    return b_.CreateBitCast(v, i);
  }
  llvm::Value *from(llvm::Value *v, llvm::Type *t) {
    v = b_.CreateTrunc(v, b_.getIntNTy(unsigned(dl_.getTypeSizeInBits(t))));
    if (t->isPtrOrPtrVectorTy())
      return b_.CreateIntToPtr(b_.CreateBitCast(v, dl_.getIntPtrType(t)), t);
    return b_.CreateBitCast(v, t);
  }

  // A loop whose turn changed nothing would take the same turn again, until
  // another thread writes what it read. The search is told of such a turn,
  // so that it need not take it twice.
  void loops(llvm::Function &f) {
    llvm::DominatorTree dt(f);
    llvm::LoopInfo info(dt);
    for (llvm::Loop *l : info.getLoopsInPreorder()) {
      llvm::BasicBlock *latch = l->getLoopLatch();
      if (!latch || !l->getLoopPreheader() || writesOwn(*l))
        continue;
      b_.SetInsertPoint(&*l->getHeader()->getFirstInsertionPt());
      llvm::Value *start = call("pia.orders.turn_starts", i64_, {});
      b_.SetInsertPoint(latch->getTerminator());
      llvm::Value *same = b_.getTrue();
      for (llvm::PHINode &phi : l->getHeader()->phis()) {
        llvm::Value *next = phi.getIncomingValueForBlock(latch);
        if (next == &phi || countsDown(phi, next, *l))
          continue;
        if (!phi.getType()->isSingleValueType()) {
          same = b_.getFalse();
          break;
        }
        same = b_.CreateAnd(same, b_.CreateICmpEQ(bits(&phi), bits(next)));
      }
      call("pia.orders.turn_ends", none_, {start, b_.CreateZExt(same, i32_)});
    }
  }

  // Whether the loop stores to memory of its function that is not watched.
  static bool writesOwn(const llvm::Loop &l) {
    for (const llvm::BasicBlock *at : l.blocks())
      for (const llvm::Instruction &i : *at)
        if (auto *s = llvm::dyn_cast<llvm::StoreInst>(&i))
          if (llvm::isa<llvm::AllocaInst>(
                  llvm::getUnderlyingObject(s->getPointerOperand(), 0)))
            return true;
    return false;
  }

  // Whether `phi` only shows that the loop ends: it goes down by one from
  // more turns than a machine can take, and is compared with 0.
  static bool countsDown(llvm::PHINode &phi, llvm::Value *next,
                         const llvm::Loop &l) {
    auto *first = llvm::dyn_cast<llvm::ConstantInt>(
        phi.getIncomingValueForBlock(l.getLoopPreheader()));
    auto *step = llvm::dyn_cast<llvm::BinaryOperator>(next);
    if (!first || !step || first->getValue().getActiveBits() < 48 ||
        step->getOperand(0) != &phi)
      return false;
    auto *by = llvm::dyn_cast<llvm::ConstantInt>(step->getOperand(1));
    bool down =
        by &&
        ((step->getOpcode() == llvm::Instruction::Sub && by->isOne()) ||
         (step->getOpcode() == llvm::Instruction::Add && by->isMinusOne()));
    auto ends = [](llvm::User *u) {
      auto *c = llvm::dyn_cast<llvm::ICmpInst>(u);
      return c && llvm::isa<llvm::ConstantInt>(c->getOperand(1)) &&
             llvm::cast<llvm::ConstantInt>(c->getOperand(1))->isZero();
    };
    return down &&
           llvm::all_of(phi.users(),
                        [&](llvm::User *u) { return u == step || ends(u); }) &&
           llvm::all_of(step->users(), [&](llvm::User *u) {
             return u == &phi || ends(u) || onlyGivesWay(*u);
           });
  }

  // Whether what `u` works out only decides if `sched_yield` is called, which
  // does nothing to a run: a lock may give way once in so many turns.
  static bool onlyGivesWay(const llvm::User &u) {
    if (auto *branch = llvm::dyn_cast<llvm::CondBrInst>(&u)) {
      // The two ways meet at once, and bring the same values with them.
      const llvm::BasicBlock *from[2] = {}, *to[2] = {};
      for (unsigned k : {0u, 1u}) {
        from[k] = branch->getParent();
        to[k] = branch->getSuccessor(k);
        if (givesWay(*to[k])) {
          from[k] = to[k];
          to[k] = to[k]->getSingleSuccessor();
        }
      }
      return to[0] == to[1] && from[0] != from[1] &&
             llvm::all_of(to[0]->phis(), [&](const llvm::PHINode &p) {
               return p.getIncomingValueForBlock(from[0]) ==
                      p.getIncomingValueForBlock(from[1]);
             });
    }
    return (llvm::isa<llvm::BinaryOperator>(u) ||
            llvm::isa<llvm::ICmpInst>(u) || llvm::isa<llvm::CastInst>(u)) &&
           llvm::all_of(u.users(),
                        [](const llvm::User *v) { return onlyGivesWay(*v); });
  }

  // Whether `at` calls `sched_yield`, if anything, and goes on to one place.
  static bool givesWay(const llvm::BasicBlock &at) {
    return at.getSinglePredecessor() && at.getSingleSuccessor() &&
           llvm::all_of(at, [](const llvm::Instruction &i) {
             return i.isTerminator() || callsYield(i);
           });
  }

  // A call of `sched_yield`, or of the function that Pia code names it by.
  static bool callsYield(const llvm::Instruction &i) {
    auto *c = llvm::dyn_cast<llvm::CallInst>(&i);
    const llvm::Function *f = c ? c->getCalledFunction() : nullptr;
    if (!f)
      return false;
    if (f->isDeclaration())
      return f->getName() == "sched_yield";
    return f->size() == 1 &&
           llvm::all_of(f->front(), [](const llvm::Instruction &j) {
             auto *d = llvm::dyn_cast<llvm::CallInst>(&j);
             const llvm::Function *g = d ? d->getCalledFunction() : nullptr;
             return j.isTerminator() || (g && g->getName() == "sched_yield");
           });
  }

  void accesses(llvm::Function &f) {
    std::vector<llvm::Instruction *> is;
    kept_.clear();
    for (llvm::Instruction &i : llvm::instructions(f)) {
      is.push_back(&i);
      if (auto *a = llvm::dyn_cast<llvm::AllocaInst>(&i); a && isPrivate(*a))
        kept_.insert(a);
    }
    for (llvm::Argument &a : f.args())
      if (a.hasByValAttr() && !a.use_empty())
        foreign(&*f.getEntryBlock().getFirstInsertionPt(),
                "a parameter passed as a copy in memory");
    // What an instruction reaches is looked up before any is replaced.
    std::vector<bool> leave;
    for (llvm::Instruction *i : is) {
      llvm::Value *ptr = llvm::getLoadStorePointerOperand(i);
      leave.push_back(ptr && leaves(ptr));
    }
    for (auto [i, left] : llvm::zip(is, leave)) {
      if (left)
        continue;
      b_.SetInsertPoint(i);
      if (llvm::Value *v = replace(*i)) {
        if (!i->getType()->isVoidTy())
          i->replaceAllUsesWith(v);
        i->eraseFromParent();
      }
    }
  }

  // Says when a turn of a task starts: `f` is what is left of a function that
  // waits (src/transforms/Generators.cpp).
  void goesOn(llvm::Function &f) {
    const llvm::DISubprogram *in = f.getSubprogram();
    if (!in || !f.getName().contains(".body"))
      return;
    b_.SetInsertPoint(&*f.getEntryBlock().getFirstInsertionPt());
    call("pia.orders.goes_on", none_,
         {place(cat(in->getFilename().str(), ":", in->getLine()))});
  }

  void foreign(llvm::Instruction *at, const std::string &name) {
    b_.SetInsertPoint(at);
    call("pia.orders.foreign", none_, {b_.CreateGlobalString(name)});
  }

  // What takes the place of `i`, or null to keep it.
  llvm::Value *replace(llvm::Instruction &i) {
    llvm::Value *w = where(i);
    if (auto *a = llvm::dyn_cast<llvm::AllocaInst>(&i)) {
      if (kept_.contains(a))
        return nullptr;
      llvm::Value *size = b_.CreateMul(
          b_.CreateZExtOrTrunc(a->getArraySize(), i64_),
          b_.getInt64(dl_.getTypeAllocSize(a->getAllocatedType())));
      return b_.CreateIntToPtr(call("pia.orders.memory", i64_,
                                    {size, b_.getInt64(a->getAlign().value())}),
                               a->getType());
    }
    if (auto *l = llvm::dyn_cast<llvm::LoadInst>(&i))
      return read(l->getType(), address(l->getPointerOperand()),
                  isOrdered(*l) ? b_.getInt32(uint32_t(Order::Ordered))
                                : order(l->getOrdering()),
                  w);
    if (auto *s = llvm::dyn_cast<llvm::StoreInst>(&i)) {
      write(s->getValueOperand(), address(s->getPointerOperand()),
            order(s->getOrdering()), w);
      return s;
    }
    if (auto *r = llvm::dyn_cast<llvm::AtomicRMWInst>(&i)) {
      if (r->isFloatingPointOperation() ||
          r->getOperation() > llvm::AtomicRMWInst::UMin) {
        foreign(&i, "an atomic operation of a kind it has not met");
        return nullptr;
      }
      llvm::Type *t = r->getType();
      llvm::Value *old = call("pia.orders.change", i64_,
                              {address(r->getPointerOperand()),
                               n(dl_.getTypeStoreSize(t)), n(r->getOperation()),
                               b_.CreateZExt(bits(r->getValOperand()), i64_),
                               order(r->getOrdering()), w});
      return from(old, t);
    }
    if (auto *c = llvm::dyn_cast<llvm::AtomicCmpXchgInst>(&i)) {
      llvm::Type *t = c->getCompareOperand()->getType();
      llvm::Value *expected = b_.CreateZExt(bits(c->getCompareOperand()), i64_);
      llvm::Value *old = call(
          "pia.orders.exchange_if", i64_,
          {address(c->getPointerOperand()), n(dl_.getTypeStoreSize(t)),
           expected, b_.CreateZExt(bits(c->getNewValOperand()), i64_),
           order(c->getSuccessOrdering()), order(c->getFailureOrdering()), w});
      llvm::Value *both = b_.CreateInsertValue(
          llvm::PoisonValue::get(c->getType()), from(old, t), 0);
      return b_.CreateInsertValue(both, b_.CreateICmpEQ(old, expected), 1);
    }
    if (auto *x = llvm::dyn_cast<llvm::FenceInst>(&i)) {
      // One for a signal handler of its own thread orders nothing here.
      if (x->getSyncScopeID() != llvm::SyncScope::SingleThread)
        call("pia.orders.fence", none_, {order(x->getOrdering()), w});
      return x;
    }
    if (auto *c = llvm::dyn_cast<llvm::CallBase>(&i))
      return replaceCall(*c, w);
    return nullptr;
  }

  llvm::Value *replaceCall(llvm::CallBase &c, llvm::Value *w) {
    if (auto *x = llvm::dyn_cast<llvm::MemTransferInst>(&c)) {
      call("pia.orders.copy", none_,
           {address(x->getRawDest()), address(x->getRawSource()),
            b_.CreateZExtOrTrunc(x->getLength(), i64_), w});
      return x;
    }
    if (auto *x = llvm::dyn_cast<llvm::MemSetInst>(&c)) {
      call("pia.orders.fill", none_,
           {address(x->getRawDest()), b_.CreateZExt(x->getValue(), i32_),
            b_.CreateZExtOrTrunc(x->getLength(), i64_), w});
      return x;
    }
    if (auto *x = llvm::dyn_cast<llvm::IntrinsicInst>(&c)) {
      if (x->getIntrinsicID() == llvm::Intrinsic::trap)
        call("abort", none_, {});
      return nullptr;
    }
    if (auto *text = llvm::dyn_cast<llvm::InlineAsm>(c.getCalledOperand())) {
      if (!text->getAsmString().empty() && !ordersLoad(*text))
        foreign(&c, cat("the assembly '", text->getAsmString().str(), "'"));
      return nullptr;
    }
    // Not getCalledFunction, which gives nothing where the call and the unit's
    // one declaration of a C function differ in type.
    auto *f = llvm::dyn_cast<llvm::Function>(c.getCalledOperand());
    if (f && f->isDeclaration() && !f->getName().starts_with("pia.orders.") &&
        llvm::none_of(kKnown,
                      [&](const Known &k) { return f->getName() == k.name; }))
      foreign(&c, cat("'", f->getName().str(), "'"));
    return nullptr;
  }

  llvm::Module &m_;
  Program &p_;
  llvm::IRBuilder<> b_;
  llvm::Type *i32_, *i64_, *none_;
  const llvm::DataLayout &dl_;
  std::map<std::string, size_t> named_;
  llvm::SmallPtrSet<llvm::AllocaInst *, 16> kept_;
};

// Has the program ask the search for its threads' slots: takes out the
// routines that src/codegen/ThreadSlots.cpp put in, and the short way to a
// thread's own slot, which says 0 when the routine is to be called.
void askForSlots(llvm::Module &m) {
  auto isTheirs = [](const llvm::Constant *c) {
    llvm::StringRef name = c->getName();
    return name.starts_with("__pia_") &&
           (name.contains("_thread_slot") || name == "__pia_thread_key");
  };
  llvm::removeFromUsedLists(
      m, [&](llvm::Constant *c) { return isTheirs(c->stripPointerCasts()); });
  for (llvm::Function &f : m)
    for (llvm::Instruction &i : llvm::make_early_inc_range(instructions(f)))
      if (auto *c = llvm::dyn_cast<llvm::CallInst>(&i))
        if (auto *text = llvm::dyn_cast<llvm::InlineAsm>(c->getCalledOperand());
            text && text->getAsmString().contains("__pia_thread_slot")) {
          c->replaceAllUsesWith(llvm::Constant::getNullValue(c->getType()));
          c->eraseFromParent();
        }
  for (llvm::Function &f : m)
    if (isTheirs(&f)) {
      f.deleteBody();
      f.setComdat(nullptr);
    }
  for (llvm::GlobalVariable &g : llvm::make_early_inc_range(m.globals()))
    if (isTheirs(&g) && g.use_empty())
      g.eraseFromParent();
}

// Gives Pia.Task.Queue's function `name` another body, which asks `hook`. What
// is exported calls the one that the module's own code calls too, which takes
// the state as well.
void askInstead(llvm::Module &m, llvm::StringRef name, llvm::StringRef hook) {
  llvm::Function *draw = m.getFunction(cat("__pia$Pia$Task$Queue$", name));
  if (!draw || draw->isDeclaration())
    return;
  for (llvm::Instruction &i : llvm::instructions(*draw))
    if (auto *c = llvm::dyn_cast<llvm::CallInst>(&i))
      if (llvm::Function *own = c->getCalledFunction();
          own && !own->isDeclaration()) {
        draw = own;
        break;
      }
  const llvm::GlobalValue::LinkageTypes linkage = draw->getLinkage();
  draw->deleteBody();
  draw->setLinkage(linkage);
  llvm::IRBuilder<> b(llvm::BasicBlock::Create(m.getContext(), "entry", draw));
  llvm::Type *i64 = b.getInt64Ty();
  b.CreateRet(
      b.CreateCall(m.getOrInsertFunction(hook, i64, i64), {draw->getArg(0)}));
}

// Has the search say which of the tasks in Pia.Task's queue goes on next, and
// tell it when a queue starts.
void askForTurns(llvm::Module &m) {
  askInstead(m, "draw", "pia.orders.choose");
  askInstead(m, "share", "pia.orders.share");
  for (llvm::Function &f : m)
    if (!f.isDeclaration() && f.getName().starts_with("Pia.Task.run<")) {
      llvm::IRBuilder<> b(&*f.getEntryBlock().getFirstInsertionPt());
      b.CreateCall(m.getOrInsertFunction("pia.orders.queue", b.getVoidTy()));
    }
}

// Has the search run each `spread`, though the program may bring the runtime
// that its other tasks use. It goes by another name here, since piac has its
// own runtime under that one.
void askForSpreads(llvm::Module &m) {
  if (llvm::Function *f = m.getFunction(codegen::kSpreadRuntime)) {
    f->deleteBody();
    f->setName("pia.orders.spread");
  }
}

// Has each call of a function of `names` tell what it is given and returns.
void askForCalls(llvm::Module &m, const std::vector<std::string> &names) {
  llvm::Type *i64 = llvm::Type::getInt64Ty(m.getContext());
  llvm::FunctionCallee tells = m.getOrInsertFunction(
      "pia.orders.tells", llvm::Type::getVoidTy(m.getContext()), i64, i64);
  for (llvm::Function &f : m) {
    // `f#2<u32>` is an instance of the second of the functions named `f`, and
    // `__pia$M$f` is the code of `M.f` where it is not generic.
    std::string called =
        f.getName()
            .take_until([](char c) { return c == '<' || c == '#'; })
            .str();
    if (llvm::StringRef own = called; own.consume_front("__pia$"))
      called = llvm::join(llvm::split(own, '$'), ".");
    auto is = llvm::find(names, called);
    if (f.isDeclaration() || is == names.end())
      continue;
    llvm::IRBuilder<> b(&*f.getEntryBlock().getFirstInsertionPt());
    auto tell = [&](Told what, llvm::Value *v) {
      b.CreateCall(tells, {b.getInt64(what), v});
    };
    tell(Enters, b.getInt64(uint64_t(is - names.begin())));
    for (llvm::Argument &a : f.args())
      if (a.getType()->isPointerTy())
        tell(Buffer, b.CreatePtrToInt(&a, i64));
      else if (a.getType() == i64)
        tell(Given, &a);
    for (llvm::BasicBlock &block : f) {
      auto *r = llvm::dyn_cast<llvm::ReturnInst>(block.getTerminator());
      if (!r)
        continue;
      b.SetInsertPoint(r);
      llvm::Value *v = r->getReturnValue();
      if (v && (v->getType() == i64 || v->getType()->isIntegerTy(1)))
        tell(Gives, b.CreateZExt(v, i64));
      if (auto *s =
              v ? llvm::dyn_cast<llvm::StructType>(v->getType()) : nullptr)
        for (unsigned k = 0; k < s->getNumElements(); ++k)
          if (s->getElementType(k) == i64)
            tell(Gives, b.CreateExtractValue(v, k));
      tell(Returns, b.getInt64(0));
    }
  }
}

// Leaves the code as it is written, but for the locals that never needed
// memory, and lets nothing after the search reorder what it calls.
void prepare(llvm::Module &m) {
  for (llvm::Function &f : m) {
    f.removeFnAttr(llvm::Attribute::Memory);
    f.removeFnAttr(llvm::Attribute::Speculatable);
    f.removeFnAttr(llvm::Attribute::WillReturn);
    for (llvm::Instruction &i : llvm::instructions(f))
      if (auto *c = llvm::dyn_cast<llvm::CallBase>(&i))
        c->removeFnAttr(llvm::Attribute::Memory);
  }
  llvm::PassBuilder pb(m.getContext());
  llvm::LoopAnalysisManager lam;
  llvm::FunctionAnalysisManager fam;
  llvm::CGSCCAnalysisManager cam;
  llvm::ModuleAnalysisManager mam;
  pb.registerModuleAnalyses(mam);
  pb.registerCGSCCAnalyses(cam);
  pb.registerFunctionAnalyses(fam);
  pb.registerLoopAnalyses(lam);
  pb.crossRegisterProxies(lam, fam, cam, mam);
  llvm::FunctionPassManager fpm;
  fpm.addPass(llvm::SROAPass(llvm::SROAOptions::PreserveCFG));
  fpm.addPass(llvm::LoopSimplifyPass());
  llvm::ModulePassManager mpm;
  mpm.addPass(llvm::createModuleToFunctionPassAdaptor(std::move(fpm)));
  mpm.run(m, mam);
  // A block's only way in gives its phis their values, by another name.
  for (llvm::Function &f : m)
    for (llvm::BasicBlock &at : f)
      if (at.getSinglePredecessor())
        for (llvm::PHINode &phi : llvm::make_early_inc_range(at.phis()))
          if (phi.getIncomingValue(0) != &phi) {
            phi.replaceAllUsesWith(phi.getIncomingValue(0));
            phi.eraseFromParent();
          }
}

std::string number(uint64_t v) {
  return v < 65536 ? cat(v) : cat("0x", llvm::utohexstr(v, true));
}

const char *orderName(Order o) {
  switch (o) {
  case Order::Plain:
    return "";
  case Order::Relaxed:
    return " (relaxed)";
  case Order::Acquire:
    return " (acquire)";
  case Order::Release:
    return " (release)";
  case Order::AcqRel:
    return " (acq_rel)";
  case Order::SeqCst:
    return " (seq_cst)";
  case Order::Ordered:
    return " (relaxed, @ordered)";
  }
  return "";
}

// Writes the steps of a run that goes wrong, with a letter for each place:
// its atomic reads and writes, and the two that race. What the others read
// follows from these.
class Report {
public:
  Report(const Failure &f, const Program &p) : f_(f), p_(p) {}

  std::vector<Step> steps() {
    std::vector<Step> out;
    for (Id id : f_.steps) {
      const Event &e = at(id);
      if (e.kind == Kind::End || e.kind == Kind::Note)
        continue;
      if (e.place == kSlots &&
          (e.kind == Kind::Read || e.kind == Kind::Write)) {
        if (std::string what = slot(id, e); !what.empty())
          out.push_back({id.thread, what, ""});
        continue;
      }
      std::string late;
      if (e.kind == Kind::Read || e.kind == Kind::Write) {
        bool plain = e.order == Order::Plain;
        if (plain && std::find(f_.racing.begin(), f_.racing.end(), id) ==
                         f_.racing.end())
          continue;
        if (e.kind == Kind::Write)
          last_[e.place] = id;
        else if (auto it = last_.find(e.place);
                 it != last_.end() && !plain && !(it->second == e.from))
          late = cat(", not the ", number(at(it->second).value), " of thread ",
                     it->second.thread);
      }
      out.push_back(
          {id.thread, describe(e) + late, p_.places[size_t(e.where)]});
    }
    return out;
  }

private:
  const Event &at(Id id) const {
    return f_.run[size_t(id.thread)][size_t(id.at)];
  }

  // What to say of a thread's slot that is taken, or given back: whose states
  // it still has, if anyone's.
  std::string slot(Id id, const Event &e) {
    if (e.kind == Kind::Read)
      return "";
    uint64_t changed = slots_ ^ e.value;
    bool taken = (changed & e.value) != 0;
    slots_ = e.value;
    if (!taken) {
      left_[changed] = id.thread;
      return "";
    }
    auto it = left_.find(changed);
    return it == left_.end()
               ? ""
               : cat("gives a new thread the @per_thread states that thread ",
                     it->second, " left");
  }

  // `a` to `z`, then `a1` and on, in the order they are first seen.
  std::string name(uint64_t place) {
    size_t n = names_.try_emplace(place, names_.size()).first->second;
    std::string out(1, char('a' + n % 26));
    return n < 26 ? out : cat(out, n / 26);
  }

  std::string describe(const Event &e) {
    switch (e.kind) {
    case Kind::Read:
      return cat("reads ", number(e.value), " from ", name(e.place),
                 orderName(e.order));
    case Kind::Write:
      return cat("writes ", number(e.value), " to ", name(e.place),
                 orderName(e.order));
    case Kind::Fence:
      return cat("fence", orderName(e.order));
    case Kind::Spawn:
      return cat("starts thread ", e.place);
    case Kind::Join:
      return cat("joins thread ", e.place);
    case Kind::Choice:
      return cat("lets task ", e.value + 1, " of the ", e.place,
                 " in the queue go on");
    case Kind::Turns:
      return e.value == 0
                 ? cat("goes on before the ", e.place - 1, " in the queue")
                 : cat("lets the queue take ", e.value,
                       e.value == 1 ? " turn" : " turns", " first");
    case Kind::Note:
      break;
    case Kind::End:
      return "ends";
    }
    return "";
  }

  const Failure &f_;
  const Program &p_;
  std::map<uint64_t, Id> last_; // the last write of a place, of those so far
  std::map<uint64_t, size_t> names_;
  uint64_t slots_ = 0;           // the slots that threads have
  std::map<uint64_t, int> left_; // the thread that last had each other one
};

// What the queue draws from after `dice`, as lib/Pia/Task/Queue.pia's `mix`.
uint64_t mix(uint64_t dice) {
  dice ^= dice << 13;
  dice ^= dice >> 7;
  return dice ^ dice << 17;
}

// A seed with which `run_deterministic` takes the turns of the failure
// `f`, whose code asked for `p.drawn`. There is none to give when it does not
// depend on them, or has threads, or more than one queue, or when so few seeds
// would do that it takes too long to find one.
std::optional<uint64_t> seedOf(const Failure &f, const Program &p) {
  constexpr uint64_t kMost = uint64_t(1) << 22;
  if (p.queues != 1 || p.drawn.empty() || f.run.size() != 1)
    return std::nullopt;
  size_t at = 0;
  uint64_t ways = 1;
  std::vector<uint64_t> chose;
  for (const Event &e : f.run[0])
    if (e.kind == Kind::Choice || e.kind == Kind::Turns)
      chose.push_back(e.value);
  for (const Drawn &d : p.drawn) {
    if (d.among < 2)
      continue;
    if (at == chose.size() || chose[at++] != d.value || ways > kMost / d.among)
      return std::nullopt;
    ways *= d.among;
  }
  if (ways == 1 || at != chose.size())
    return std::nullopt;
  for (uint64_t n = 1; n <= 4 * kMost; ++n) {
    // Small seeds give numbers that depend on each other, so after some of
    // them the bits are spread.
    uint64_t seed = n <= 1 << 16 ? n : n * 0x9E3779B97F4A7C15;
    uint64_t dice = seed;
    if (llvm::all_of(p.drawn, [&](const Drawn &d) {
          dice = mix(dice);
          return dice % d.among == d.value;
        }))
      return seed;
  }
  return std::nullopt;
}

// Adds the calls that a thread of a run made to `calls`.
void readCalls(const std::vector<Event> &thread,
               const std::vector<std::string> &names, Calls &calls) {
  auto order = [](Order o) {
    switch (o) {
    case Order::Plain:
      return ".plain";
    case Order::Relaxed:
    case Order::Ordered:
      return ".relaxed";
    case Order::Acquire:
      return ".acquire";
    case Order::Release:
      return ".release";
    case Order::AcqRel:
      return ".acq_rel";
    case Order::SeqCst:
      break;
    }
    return ".seq_cst";
  };
  constexpr uint64_t kWords = 32;
  std::string name;
  std::vector<std::string> given, gives, steps;
  std::optional<uint64_t> cell;
  // Where each buffer that it is given starts, and how many words it has.
  std::vector<std::pair<uint64_t, uint64_t>> buffers;
  bool inside = false, sized = true;
  // Where `place` is among the words, if it is one, with those of one buffer
  // after those of the one before it.
  auto word = [&](uint64_t place) -> std::optional<uint64_t> {
    if (buffers.empty())
      return place >= *cell && place - *cell < kWords
                 ? std::optional((place - *cell) / 8)
                 : std::nullopt;
    uint64_t before = 0;
    for (auto [at, words] : buffers) {
      if (place >= at && (place - at) / 8 < words)
        return before + (place - at) / 8;
      before += words;
    }
    return std::nullopt;
  };
  for (size_t i = 0; i < thread.size(); ++i) {
    const Event &e = thread[i];
    if (e.kind == Kind::Note) {
      switch (Told(e.place)) {
      case Enters:
        name = names[e.value];
        given.clear(), gives.clear(), steps.clear();
        cell.reset();
        buffers.clear();
        inside = sized = true;
        break;
      case Buffer:
        buffers.emplace_back(e.value, 0);
        sized = false;
        break;
      case Given:
        // The number after a buffer is its length.
        if (!sized)
          buffers.back().second = e.value, sized = true;
        if (cell || !buffers.empty())
          given.push_back(std::to_string(e.value));
        else
          cell = e.value;
        break;
      case Gives:
        gives.push_back(std::to_string(e.value));
        break;
      case Returns:
        calls.seen.insert(cat("(\"", name, "\", [", llvm::join(given, ", "),
                              "], [", llvm::join(gives, ", "), "], [",
                              llvm::join(steps, ", "), "])"));
        inside = false;
      }
      continue;
    }
    if (!inside || e.place == kSlots)
      continue;
    if (e.kind != Kind::Read && e.kind != Kind::Write) {
      steps.emplace_back(".other");
      continue;
    }
    bool writes = e.kind == Kind::Write;
    std::optional<uint64_t> at;
    if (cell || !buffers.empty())
      at = word(e.place);
    if (!at) {
      bool data = cell && buffers.empty() && e.place >= *cell;
      steps.push_back(data ? cat(".use ", writes ? "true" : "false")
                           : std::string(".other"));
    } else if (e.updates && !writes) {
      // Its other half comes next.
      ++i;
      steps.push_back(cat(".swap ", order(e.order), " ", *at, " ", e.value, " ",
                          thread[i].value));
    } else {
      steps.push_back(cat(writes ? ".store " : ".load ", order(e.order), " ",
                          *at, " ", e.value));
    }
  }
}

using Main = int32_t (*)(uint64_t, uint64_t, uint64_t);

// The program's `@anyorder` functions, in the order of their numbers.
std::vector<std::string> anyOrderNames(const llvm::Module &m) {
  std::map<unsigned, std::string> found;
  for (const llvm::Function &f : m) {
    llvm::StringRef name = f.getName().split("pia_anyorder_").second;
    unsigned k = 0;
    if (!f.isDeclaration() && !name.consumeInteger(10, k) &&
        name.consume_front("_"))
      found[k] = name.str();
  }
  std::vector<std::string> out;
  out.reserve(found.size());
  for (auto &[k, name] : found)
    out.push_back(std::move(name));
  return out;
}

// Searches the orders of `run`, for the function `name` or `main` itself.
Verdict check(Main run, Program &p, const std::string &name, uint64_t maxRuns,
              Calls *calls) {
  Verdict out;
  out.name = name;
  Options options;
  options.maxRuns = maxRuns;
  // Only the program's own globals are read before they are written.
  options.memory = [](uint64_t at) {
    // The program gives its addresses as numbers.
    // NOLINTNEXTLINE(performance-no-int-to-ptr)
    return at >= kSlots ? uint8_t(0) : *reinterpret_cast<const uint8_t *>(at);
  };
  if (calls)
    options.seen = [&](const Run &run) {
      std::vector<std::string> names(calls->functions.begin(),
                                     calls->functions.end());
      for (const std::vector<Event> &thread : run)
        readCalls(thread, names, *calls);
    };
  Program *before = std::exchange(program, &p);
  auto search = [&] {
    return everyOrder(
        [&](Thread &t) {
          int32_t code = 0;
          enter(t, [&] { code = run(0, 0, 0); });
          t.check(code == 0, name.empty() ? cat("main returns ", code)
                                          : cat("it is false"));
        },
        options);
  };
  p.slots = p.asksForSlots = false;
  Result r = search();
  if (p.asksForSlots) {
    p.slots = true;
    p.unknown.clear();
    r = search();
  }
  program = before;

  out.runs = r.runs;
  out.holds = !r.failure && !r.early && r.complete;
  if (!p.unknown.empty()) {
    out.holds = false;
    out.why = p.unknown;
    return out;
  }
  if (r.failure) {
    out.failed = true;
    out.why = r.failure->what;
    out.steps = Report(*r.failure, p).steps();
    out.seed = seedOf(*r.failure, p);
  } else if (r.early) {
    out.why = r.early->what;
    for (Id id : r.early->racing) {
      const Event &e = r.early->run[size_t(id.thread)][size_t(id.at)];
      out.why = cat(out.why, "\n  ", p.places[size_t(e.where)], ": thread ",
                    id.thread, "'s load can come after what its ",
                    "thread writes later: make it acquire, or write ",
                    "@ordered (atomic_load relaxed c)");
    }
  } else if (r.split) {
    out.why = cat("two atomic accesses share a part of a place, of which the "
                  "memory model says nothing\n  ",
                  p.places[size_t(r.split->first)], "\n  ",
                  p.places[size_t(r.split->second)]);
  } else if (!r.complete) {
    out.why = cat("it has more than ", maxRuns, " orders");
  }
  return out;
}

} // namespace

std::vector<Verdict> checkProgram(std::unique_ptr<llvm::LLVMContext> context,
                                  std::unique_ptr<llvm::Module> module,
                                  uint64_t maxRuns, std::string &error,
                                  Calls *calls) {
  Program p;
  llvm::Function *entry = module->getFunction("main");
  if (!entry || entry->isDeclaration()) {
    error = "the program has no main and no @anyorder function";
    return {};
  }
  std::vector<std::string> names = anyOrderNames(*module);
  askForSlots(*module);
  askForTurns(*module);
  askForSpreads(*module);
  if (calls)
    askForCalls(*module, {calls->functions.begin(), calls->functions.end()});
  prepare(*module);
  Instrument(*module, p).run();
  std::string text;
  llvm::raw_string_ostream os(text);
  if (llvm::verifyModule(*module, &os)) {
    error = cat("the watched program is not valid: ", text);
    return {};
  }
  // `main` takes what the system gives it, which here is nothing.
  size_t params = entry->arg_size();
  entry->setName("pia.orders.main");
  entry->setLinkage(llvm::GlobalValue::ExternalLinkage);
  if (params > 3) {
    error = "main takes more than the system gives";
    return {};
  }

  auto jit = comptime::objectLinker();
  auto failed = [&](llvm::Error e) {
    error = cat("cannot run the program: ", llvm::toString(std::move(e)));
    return std::vector<Verdict>();
  };
  if (!jit)
    return failed(jit.takeError());
  llvm::orc::SymbolMap symbols;
  auto add = [&](const Known &k) {
    symbols[(*jit)->mangleAndIntern(k.name)] = {
        llvm::orc::ExecutorAddr::fromPtr(k.does),
        llvm::JITSymbolFlags::Exported | llvm::JITSymbolFlags::Callable};
  };
  for (const Known &k : kHooks)
    add(k);
  for (const Known &k : kKnown)
    add(k);
  if (llvm::Error e = (*jit)->getMainJITDylib().define(
          llvm::orc::absoluteSymbols(std::move(symbols))))
    return failed(std::move(e));
  if (llvm::Error e = (*jit)->addIRModule(
          llvm::orc::ThreadSafeModule(std::move(module), std::move(context))))
    return failed(std::move(e));
  auto address = (*jit)->lookup("pia.orders.main");
  if (!address)
    return failed(address.takeError());
  auto run = address->toPtr<Main>();

  std::vector<Verdict> out;
  if (names.empty())
    names.emplace_back();
  for (const std::string &name : names) {
    p.unknown.clear();
    out.push_back(check(run, p, name, maxRuns, calls));
    ++p.running;
  }
  return out;
}

std::string report(const Verdict &v) {
  std::string it = v.name.empty() ? "main" : cat("'", v.name, "'");
  if (v.holds)
    return cat(it, v.name.empty() ? " gives 0" : " is true",
               " in every order (", v.runs, ")\n");
  if (!v.failed)
    return cat(it, " is not known: ", v.why, "\n");
  std::string out = cat(it, " failed: ", v.why,
                        v.steps.empty() ? "" : ", in this order:", "\n");
  for (const Step &s : v.steps)
    out += cat("  thread ", s.thread, "  ", s.where,
               s.where.empty() ? "" : "  ", s.what, "\n");
  if (v.seed)
    out += cat("To take this order again, write `run_deterministic ", *v.seed,
               "` for `run`.\n");
  return out;
}

} // namespace pia::orders
