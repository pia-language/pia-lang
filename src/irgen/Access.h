// A walk that follows memory through a function's control flow, for analyses
// of what is done to it (ADR 0141, step 1). At each point it knows which
// memory each buffer may be, and keeps a state for each piece of memory. What
// a state means is the analysis's: the walk joins states where paths meet and
// goes round a loop until nothing changes.
#pragma once

#include "dialect/PiaDialect.h"

#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/Dialect/SCF/IR/SCF.h"

#include <map>
#include <set>
#include <tuple>
#include <vector>

namespace pia::irgen::access {

// The fields read from a value, outermost first.
using Path = std::vector<llvm::StringRef>;

// A piece of memory: the buffer that a value was, or held at `path`, when it
// was made. Memory made in a loop is new in each round, so what this round made
// is told apart from what the last one did, and that from what any before made.
struct Memory {
  // The value, or the slot of a state that an operation left it in.
  const void *made;
  // That operation, or the one with the block that the value is an argument of.
  mlir::Operation *in;
  Path path;
  unsigned rounds = 0; // since it was made: 0, 1, or 2 for more

  static Memory of(mlir::Value v, Path path) {
    auto arg = mlir::dyn_cast<mlir::BlockArgument>(v);
    return {v.getAsOpaquePointer(),
            arg ? arg.getOwner()->getParentOp() : v.getDefiningOp(),
            std::move(path), 0};
  }
  bool operator<(const Memory &o) const {
    return std::tie(made, in, path, rounds) <
           std::tie(o.made, o.in, o.path, o.rounds);
  }
};

// Memory that a buffer may be, and the calls that what is known of it does not
// concern: those that gave it back on the way, and those that did something to
// it only where the buffer is other memory.
struct Reach {
  Memory memory;
  std::set<mlir::Operation *> through;

  bool operator<(const Reach &o) const {
    return std::tie(memory, through) < std::tie(o.memory, o.through);
  }
};
using Reaches = std::set<Reach>;

// Where the buffers in a `t` are: arrays, slices, and those in its fields.
inline void buffersIn(mlir::Type t, Path &path, std::vector<Path> &out) {
  if (mlir::isa<SliceType, ArrayType>(t)) {
    out.push_back(path);
    return;
  }
  auto rt = mlir::dyn_cast<RecordType>(t);
  if (!rt || path.size() > 8)
    return;
  for (auto [i, name] : llvm::enumerate(rt.getFieldNames())) {
    if (rt.isSpecField(i))
      continue;
    path.push_back(name);
    buffersIn(rt.getFieldTypes()[i], path, out);
    path.pop_back();
  }
}

inline std::vector<Path> buffersIn(mlir::Type t) {
  Path path;
  std::vector<Path> out;
  buffersIn(t, path, out);
  return out;
}

// An analysis has
//   State                       what it knows of a piece of memory; `State{}`
//                               is what it knows of one nothing was done to
//   bool join(State &, const State &)
//                               where two paths meet; whether it changed
//   void nextRound(State &)     a loop goes round again
//   void onlyThere(const State *here, const State &there,
//                  std::set<Operation *> &calls)
//                               adds the calls that did something to a piece
//                               of memory on one path, and not on the other
//   void step(Operation *, Walk &, bool report)
//                               what an operation does to the states. Once
//                               these are known, `report` is set, and it may
//                               give errors and add operations before it; it
//                               then sees one in a loop twice or more, for
//                               the first round and for those after
// and says of the function
//   Value castSource(Value)     the buffer that a cast views, or null
//   bool isSlot(Value)          whether a buffer is the slot of a state
//   bool mayMove(Value, Value)  whether a call may move what the one slot
//                               holds to the other
//   ArrayRef<Value> lentFrom(Value)
//                               what a call's result may hold buffers of
//   bool repeats(Operation *)   whether an operation runs its regions, which
//                               the walk does not know, more than once
//   bool followsPlaces()        whether it wants the next one
//   void placed(Walk &, Operation *, Value slot, const Path &, const Memory &)
//                               an operation may put memory in a state's slot
//   void atEdge(Operation *, Walk &, bool after)
//                               a loop starts, or a round of it is over and
//                               what it carries has its next values; only
//                               while it reports
//   void atExit(Operation *, Walk &)
//                               a `for` loop is over
template <typename Analysis> class Walk {
public:
  using State = typename Analysis::State;

  explicit Walk(Analysis &analysis) : analysis_(analysis) {}

  // Walks `body`, and stops at its end, where the queries below still answer.
  void run(mlir::Region &body) {
    report_ = true;
    walkRegion(body);
  }

  // Walks on from `op` to the end of its block, after `run`.
  void resume(mlir::Operation *op) {
    for (; op; op = op->getNextNode())
      walkOp(op);
  }

  // The memory that the buffer at `path` of `v` may be, here.
  Reaches reach(mlir::Value v, Path path) const {
    v = rootOf(v, path);
    if (v.getDefiningOp<EmptyOp>())
      return {};
    return held(point_, {v, std::move(path)});
  }

  // The value that `v` is a part of, at `path`, which leads to the part there.
  mlir::Value rootOf(mlir::Value v, Path &path) const {
    for (;;) {
      if (auto s = v.getDefiningOp<SliceOp>()) {
        v = s.getBuffer();
      } else if (mlir::Value from = analysis_.castSource(v)) {
        v = from;
      } else if (auto f = v.getDefiningOp<FieldOp>()) {
        path.insert(path.begin(), f.getField());
        v = f->getOperand(0);
      } else if (auto rec = v.getDefiningOp<RecordOp>(); rec && !path.empty()) {
        std::optional<unsigned> i =
            mlir::cast<RecordType>(rec.getType()).fieldIndex(path.front());
        if (!i)
          return v;
        path.erase(path.begin());
        v = rec->getOperand(*i);
      } else {
        return v;
      }
    }
  }

  // What is known of the memory of `v` at `path` no longer concerns it where
  // that is what `calls` did.
  void clear(mlir::Value v, Path path,
             llvm::ArrayRef<mlir::Operation *> calls) {
    v = rootOf(v, path);
    if (v.getDefiningOp<EmptyOp>())
      return;
    Cell cell{v, std::move(path)};
    Reaches out;
    for (Reach r : held(point_, cell)) {
      r.through.insert(calls.begin(), calls.end());
      out.insert(std::move(r));
    }
    point_.holds[cell] = std::move(out);
  }

  // No state holds `m` here.
  void release(const Memory &m) {
    for (auto &[cell, reaches] : point_.holds)
      if (analysis_.isSlot(cell.first))
        for (auto it = reaches.begin(); it != reaches.end();)
          it = !(it->memory < m) && !(m < it->memory) ? reaches.erase(it)
                                                      : std::next(it);
  }

  // The memory that the slot of a state may hold at `path`, here.
  Reaches inSlot(mlir::Value slot, Path path) const {
    return held(point_, {slot, std::move(path)});
  }

  // `call` does something to `m` here: it concerns whatever may be `m`.
  void concerns(const Memory &m, mlir::Operation *call) {
    for (auto &[cell, reaches] : point_.holds) {
      // Most cells hold no reach of `m` that the call goes through: they
      // stay as they are, uncopied (#2166).
      bool touched = llvm::any_of(reaches, [&](const Reach &r) {
        return !(r.memory < m) && !(m < r.memory) && r.through.count(call);
      });
      if (!touched)
        continue;
      Reaches out;
      for (Reach r : reaches) {
        if (!(r.memory < m) && !(m < r.memory))
          r.through.erase(call);
        out.insert(std::move(r));
      }
      reaches = std::move(out);
    }
  }

  // The state of `m` here.
  State &state(const Memory &m) { return point_.states[m]; }
  const State *find(const Memory &m) const {
    auto it = point_.states.find(m);
    return it == point_.states.end() ? nullptr : &it->second;
  }

private:
  // A value that something gave its buffers to, or a state's slot, and a path.
  using Cell = std::pair<mlir::Value, Path>;
  struct CellLess {
    bool operator()(const Cell &a, const Cell &b) const {
      const void *x = a.first.getAsOpaquePointer();
      const void *y = b.first.getAsOpaquePointer();
      return std::tie(x, a.second) < std::tie(y, b.second);
    }
  };
  struct Point {
    std::map<Cell, Reaches, CellLess> holds;
    std::map<Memory, State> states;
  };
  using Carried = std::vector<std::pair<Cell, Reaches>>;

  // What a value or a slot was made with, where nothing else is known.
  static Reaches held(const Point &p, const Cell &c) {
    auto it = p.holds.find(c);
    if (it != p.holds.end())
      return it->second;
    return {Reach{Memory::of(c.first, c.second), {}}};
  }

  // What `to` holds once it is given `from`.
  void carry(mlir::Value to, mlir::Value from, Carried &out) const {
    for (const Path &path : buffersIn(to.getType()))
      out.push_back({{to, path}, reach(from, path)});
  }
  void put(Carried &&given) {
    for (auto &[cell, reaches] : given)
      point_.holds[cell] = std::move(reaches);
  }

  // What was done to memory on the way to `there` alone does not concern what
  // may be that memory on the way to `here`.
  bool leaveOut(Point &here, const Point &there) {
    bool changed = false;
    // The calls each reach gains, found first: a cell whose reaches gain
    // none is left as it is, rather than copied and compared, since a
    // function that holds many heaps has thousands of cells (#2166).
    std::vector<std::pair<const Reach *, std::set<mlir::Operation *>>> gains;
    for (auto &[cell, reaches] : here.holds) {
      gains.clear();
      for (const Reach &r : reaches) {
        auto it = there.states.find(r.memory);
        if (it == there.states.end())
          continue;
        auto was = here.states.find(r.memory);
        std::set<mlir::Operation *> through = r.through;
        analysis_.onlyThere(was == here.states.end() ? nullptr : &was->second,
                            it->second, through);
        if (through != r.through)
          gains.push_back({&r, std::move(through)});
      }
      if (gains.empty())
        continue;
      Reaches out;
      auto gain = gains.begin();
      for (const Reach &r : reaches) {
        Reach next = r;
        if (gain != gains.end() && gain->first == &r)
          next.through = std::move((gain++)->second);
        out.insert(std::move(next));
      }
      changed |= out < reaches || reaches < out;
      reaches = std::move(out);
    }
    return changed;
  }

  bool join(Point &into, Point from) {
    leaveOut(from, into);
    bool changed = leaveOut(into, from);
    for (const auto &[cell, reaches] : from.holds) {
      auto [it, added] = into.holds.try_emplace(cell);
      changed |= added;
      // A slot that one path left alone holds what it did at first.
      if (added && analysis_.isSlot(cell.first))
        it->second = held({}, cell);
      for (const Reach &r : reaches) {
        size_t had = it->second.size();
        it->second.insert(it->second.end(), r);
        changed |= it->second.size() != had;
      }
    }
    for (auto &[cell, reaches] : into.holds)
      if (analysis_.isSlot(cell.first) && !from.holds.count(cell))
        for (const Reach &r : held({}, cell))
          changed |= reaches.insert(r).second;
    for (const auto &[memory, state] : from.states)
      changed |= analysis_.join(into.states[memory], state);
    return changed;
  }

  // `m` once `loop` has gone round.
  static Memory older(Memory m, mlir::Operation *loop) {
    if (loop->isAncestor(m.in))
      m.rounds = std::min(m.rounds + 1, 2u);
    return m;
  }
  static Reaches older(const Reaches &reaches, mlir::Operation *loop) {
    Reaches out;
    for (Reach r : reaches) {
      r.memory = older(std::move(r.memory), loop);
      out.insert(std::move(r));
    }
    return out;
  }

  // `loop` goes round again, with `next` given to what it carries.
  void nextRound(mlir::Operation *loop, Carried next) {
    for (auto &[cell, reaches] : next)
      reaches = older(reaches, loop);
    Point was = std::exchange(point_, {});
    for (auto &[cell, reaches] : was.holds)
      point_.holds[cell] = older(reaches, loop);
    for (auto &[memory, state] : was.states) {
      analysis_.nextRound(state);
      analysis_.join(point_.states[older(memory, loop)], state);
    }
    put(std::move(next));
  }

  // Goes round `loop` from here until the start of a round knows all that any
  // round before leaves, and stops at the start of one. `body` walks a round
  // and gives what it hands to the next. The first round is walked by itself:
  // what it was given may be done with once the second begins.
  void repeat(mlir::Operation *loop, llvm::function_ref<Carried()> body) {
    if (report_)
      analysis_.atEdge(loop, *this, /*after=*/false);
    Point first = point_;
    bool report = std::exchange(report_, false);
    nextRound(loop, body());
    Point later = point_;
    do {
      point_ = later;
      nextRound(loop, body());
    } while (join(later, point_));
    report_ = report;
    if (report)
      for (const Point *start : {&first, &later}) {
        point_ = *start;
        put(body());
        analysis_.atEdge(loop, *this, /*after=*/true);
      }
    point_ = std::move(first);
    join(point_, later);
  }

  void walkRegion(mlir::Region &region) {
    for (mlir::Block &block : region)
      for (mlir::Operation *op = block.empty() ? nullptr : &block.front(); op;
           op = op->getNextNode())
        walkOp(op);
  }

  void walkIf(mlir::scf::IfOp op) {
    Point before = point_;
    auto arm = [&](mlir::Region &region, auto yield) {
      walkRegion(region);
      Carried chosen;
      if (op->getNumResults() > 0)
        for (auto [to, from] :
             llvm::zip(op.getResults(), yield().getOperands()))
          carry(to, from, chosen);
      put(std::move(chosen));
    };
    arm(op.getThenRegion(), [&] { return op.thenYield(); });
    Point then = std::exchange(point_, std::move(before));
    arm(op.getElseRegion(), [&] { return op.elseYield(); });
    join(point_, std::move(then));
  }

  void walkFor(mlir::scf::ForOp op) {
    Carried first, after;
    for (auto [to, from] : llvm::zip(op.getRegionIterArgs(), op.getInitArgs()))
      carry(to, from, first);
    put(std::move(first));
    repeat(op, [&] {
      walkRegion(op.getRegion());
      Carried next;
      for (auto [to, from] :
           llvm::zip(op.getRegionIterArgs(), op.getYieldedValues()))
        carry(to, from, next);
      return next;
    });
    analysis_.atExit(op, *this);
    for (auto [to, from] : llvm::zip(op.getResults(), op.getRegionIterArgs()))
      carry(to, from, after);
    put(std::move(after));
  }

  void walkWhile(mlir::scf::WhileOp op) {
    Carried first, after;
    for (auto [to, from] : llvm::zip(op.getBeforeArguments(), op.getInits()))
      carry(to, from, first);
    put(std::move(first));
    auto test = [&](mlir::ValueRange given) {
      walkRegion(op.getBefore());
      Carried out;
      for (auto [to, from] : llvm::zip(given, op.getConditionOp().getArgs()))
        carry(to, from, out);
      return out;
    };
    repeat(op, [&] {
      put(test(op.getAfterArguments()));
      walkRegion(op.getAfter());
      Carried next;
      for (auto [to, from] :
           llvm::zip(op.getBeforeArguments(), op.getYieldOp().getOperands()))
        carry(to, from, next);
      return next;
    });
    // The condition runs once more, and has been reported on.
    bool report = std::exchange(report_, false);
    after = test(op.getResults());
    report_ = report;
    put(std::move(after));
  }

  void walkOp(mlir::Operation *op) {
    if (auto branch = mlir::dyn_cast<mlir::scf::IfOp>(op))
      return walkIf(branch);
    if (auto loop = mlir::dyn_cast<mlir::scf::ForOp>(op))
      return walkFor(loop);
    if (auto loop = mlir::dyn_cast<mlir::scf::WhileOp>(op))
      return walkWhile(loop);
    analysis_.step(op, *this, report_);
    if (op->getNumRegions() > 0) {
      auto body = [&] {
        for (mlir::Region &region : op->getRegions())
          walkRegion(region);
        return Carried();
      };
      if (analysis_.repeats(op))
        repeat(op, body);
      else
        body();
    }
    if (mlir::isa<SliceOp, FieldOp, RecordOp, EmptyOp>(op))
      return;
    Carried given;
    auto load = mlir::dyn_cast<LoadOp>(op);
    for (mlir::Value result : op->getResults()) {
      if (analysis_.castSource(result))
        continue;
      std::vector<Path> paths = buffersIn(result.getType());
      if (paths.empty())
        continue;
      // Which of its buffers a call gave back, it does not say: each of the
      // result's buffers may be any of those it was lent. Worked out once
      // for all of them, since a heap is dozens of buffers (#2166).
      Reaches lent;
      for (mlir::Value from : analysis_.lentFrom(result))
        for (Path &its : buffersIn(from.getType()))
          for (Reach r : reach(from, its)) {
            r.through.insert(op);
            lent.insert(lent.end(), std::move(r));
          }
      for (Path &path : paths) {
        Reaches all = lent;
        all.insert(Reach{Memory::of(result, path), {}});
        if (load && analysis_.isSlot(load.getBuffer()))
          all.merge(held(point_, {load.getBuffer(), path}));
        given.push_back({{result, path}, std::move(all)});
      }
    }
    if (auto store = mlir::dyn_cast<StoreOp>(op)) {
      if (analysis_.isSlot(store.getBuffer()))
        for (Path &path : buffersIn(store.getValue().getType()))
          given.push_back(
              {{store.getBuffer(), path}, reach(store.getValue(), path)});
    } else if (!load && !mlir::isMemoryEffectFree(op)) {
      std::vector<mlir::Value> slots;
      for (mlir::Value v : op->getOperands())
        if (analysis_.isSlot(v) && !llvm::is_contained(slots, v))
          slots.push_back(v);
      // What the slots held, and the states of that memory: all that
      // `written` reads of the point before the op, rather than a copy of
      // the whole point at every op that writes memory (#2166).
      Point was;
      for (mlir::Value slot : slots)
        for (const Path &path : buffersIn(slotType(slot))) {
          Cell cell{slot, path};
          Reaches reaches = held(point_, cell);
          for (const Reach &r : reaches)
            if (auto it = point_.states.find(r.memory);
                it != point_.states.end())
              was.states.try_emplace(r.memory, it->second);
          was.holds.emplace(std::move(cell), std::move(reaches));
        }
      for (mlir::Value slot : slots)
        written(op, slot, slots, was, given);
    }
    if (analysis_.followsPlaces())
      for (const auto &[cell, reaches] : given) {
        if (!analysis_.isSlot(cell.first))
          continue;
        // A call puts nothing there that it was not given, and what it was
        // given to keep the analysis knows.
        Reaches had = mlir::isa<StoreOp>(op) ? Reaches() : held(point_, cell);
        for (const Reach &r : reaches)
          if (llvm::none_of(had, [&](const Reach &h) {
                return !(h.memory < r.memory) && !(r.memory < h.memory);
              }))
            analysis_.placed(*this, op, cell.first, cell.second, r.memory);
      }
    put(std::move(given));
  }

  // `op` may write `slot` and the others of `slots`, which held what they do in
  // `was`. It may leave in `slot` what that held, or memory that nothing here
  // has seen. It may also move there what another held, and then two slots that
  // were apart still are: so what each holds has a name of its own from here,
  // and what may be memory they held may be what either holds now.
  void written(mlir::Operation *op, mlir::Value slot,
               llvm::ArrayRef<mlir::Value> slots, const Point &was,
               Carried &given) {
    bool alone = true;
    std::set<Memory> before;
    for (mlir::Value from : slots) {
      if (from != slot && !analysis_.mayMove(from, slot))
        continue;
      alone &= from == slot;
      for (const Path &path : buffersIn(slotType(from)))
        for (const Reach &r : held(was, {from, path}))
          before.insert(r.memory);
    }
    // A value made with memory that a slot was given has it to its own name.
    if (!alone)
      for (const Memory &m : before) {
        auto v = mlir::Value::getFromOpaquePointer(m.made);
        if (m.rounds == 0 && !analysis_.isSlot(v))
          point_.holds.try_emplace({v, m.path}, Reaches{Reach{m, {}}});
      }
    std::vector<Path> paths = buffersIn(slotType(slot));
    if (alone) {
      for (Path &path : paths) {
        Reaches all = held(was, {slot, path});
        all.insert(Reach{Memory{slot.getAsOpaquePointer(), op, path, 0}, {}});
        given.push_back({{slot, path}, std::move(all)});
      }
      return;
    }
    // Each buffer of the slot gets a name of its own, and wherever a cell
    // held memory of `before` it may now hold that name too. Which cells
    // those are, and through which calls, is the same for every buffer, so
    // it is found once rather than once per buffer of a heap that has
    // dozens, over thousands of cells (#1803). A name that is itself in
    // `before` would be found by the next buffer's search: then search
    // again for each, as the walk always did.
    std::vector<Memory> nows;
    for (const Path &path : paths)
      nows.push_back(Memory{slot.getAsOpaquePointer(), op, path, 0});
    bool once = llvm::none_of(
        nows, [&](const Memory &now) { return before.contains(now); });
    State known;
    for (const Memory &m : before)
      if (auto it = was.states.find(m); it != was.states.end())
        analysis_.join(known, it->second);
    using Throughs = std::set<std::set<mlir::Operation *>>;
    std::vector<std::pair<Reaches *, Throughs>> found;
    auto search = [&] {
      found.clear();
      for (auto &[cell, reaches] : point_.holds) {
        Throughs throughs;
        for (const Reach &r : reaches)
          if (before.contains(r.memory))
            throughs.insert(r.through);
        if (!throughs.empty())
          found.push_back({&reaches, std::move(throughs)});
      }
    };
    if (once)
      search();
    for (auto [path, now] : llvm::zip(paths, nows)) {
      point_.states[now] = known;
      if (!once)
        search();
      for (auto &[reaches, throughs] : found)
        for (const std::set<mlir::Operation *> &through : throughs)
          reaches->insert(Reach{now, through});
      given.push_back({{slot, path}, {Reach{std::move(now), {}}}});
    }
  }

  static mlir::Type slotType(mlir::Value slot) {
    if (auto s = mlir::dyn_cast<SliceType>(slot.getType()))
      return s.getElementType();
    if (auto a = mlir::dyn_cast<ArrayType>(slot.getType()))
      return a.getElementType();
    return slot.getType();
  }

  Analysis &analysis_;
  Point point_;
  bool report_ = false;
};

} // namespace pia::irgen::access
