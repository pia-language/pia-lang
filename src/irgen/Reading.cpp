// Gen's methods for `read x do ... done` (ADR 0141, step 4): inside, x is
// read, and not written or given away. What the source does to x by name is
// refused as it is generated. A write through another name for its memory is
// found once the function is, on the walk that follows memory (access::Walk).
#include "irgen/Gen.h"

namespace pia::irgen {

// Whether no `read` block is open that says `b` is only read.
bool Gen::notRead(const BindingPtr &b, const Node &at, const std::string &how) {
  if (contract_ || ghost_ || writingBack_)
    return true;
  for (const Reading &r : readings_)
    if (r.x == b && !r.end) {
      fail(at, cat("'", b->name, "' is only read in the 'read' block at ",
                   where(*r.node), ", so it cannot be ",
                   llvm::StringRef(how).rtrim(',').str()));
      return false;
    }
  return true;
}

// `read x do e done`: the value of `e`, inside which x is only read.
R Gen::genReading(const Node &n, Type expected) {
  const Node &place = *n.kids[0];
  if (contract_ || ghost_)
    return fail(n, "a 'read' block is code, not part of a contract, a spec "
                   "function or a lemma");
  // A state is its slot's one value, `s.[0]`, by now (sema::rewriteState).
  const Node *name = &place;
  if (place.kind == NodeKind::Index && place.kids[0]->kind == NodeKind::Name)
    name = place.kids[0].get();
  if (name->kind != NodeKind::Name)
    return fail(place, cat("'read' takes a name, not a field: bind it first, "
                           "as in 'let part = ",
                           spelled(place), " in read part do ... done'"));
  BindingPtr b = lookup(name->text);
  if (!b)
    return fail(place, cat("unknown name '", name->text, "'"));
  R v = genExpr(place, Type());
  if (!v)
    return v;
  unconsume(place);
  // The moves of x and of its parts, by where they are.
  auto moves = [&] {
    std::map<BindingPtr, const Node *> out;
    for (const auto &[x, m] : moved_)
      if (x == b || llvm::any_of(parts_, [&](const auto &p) {
            return p.first.first == b.get() && p.second == x;
          }))
        out[x] = m.node;
    return out;
  };
  const auto had = moves();
  const Value was = b->value;
  auto mark = [&](const Node &at) {
    return create<mlir::UnrealizedConversionCastOp>(loc(at), b_.getIndexType(),
                                                    v->value);
  };
  const size_t here = readings_.size();
  readings_.push_back({b, &n, mark(n), nullptr});
  R out = genExpr(*n.kids[1], expected);
  if (!out)
    return out;
  readings_[here].end = mark(n);
  const std::string only =
      cat("' is only read in the 'read' block at ", where(n));
  for (const auto &[x, at] : moves())
    if (!had.contains(x))
      return fail(at ? *at : n,
                  cat("'", x->name, only, ", so it cannot be moved there"));
  if (b->value != was)
    return fail(n, cat("'", b->name, only,
                       ", but it may have another value at its end"));
  passLenders(n, *n.kids[1]);
  return out;
}

// Whether `op`, inside `r`, writes a part of the buffer that x is a part of
// through its operand `i`: then a goal at `op` says that they share no element.
bool Gen::readPartApart(const Reading &r, mlir::Operation *op, unsigned i) {
  Value x = mlir::UnrealizedConversionCastOp(r.begin).getOperand(0);
  Value used = op->getOperand(i);
  auto store = mlir::dyn_cast<StoreOp>(op);
  if (!mlir::isa<SliceType>(x.getType()) ||
      !(mlir::isa<SliceType>(used.getType()) ||
        (store && mlir::isa<ArrayType>(used.getType()))))
    return false;
  // Whole, neither leaves anything to the other.
  if (!x.getDefiningOp<SliceOp>() || (!store && !used.getDefiningOp<SliceOp>()))
    return false;
  Value a = bufferOf(x), b = bufferOf(used);
  if (!a || !b || !sameStorage(a, b))
    return false;
  // The elements of a cast view are not its storage's.
  if (store && castSource(b))
    return false;
  OpBuilder::InsertionGuard guard(b_);
  b_.setInsertionPoint(op);
  apartGoal(
      op->getLoc(), x, used,
      cat("this does not overlap '", r.x->name, "', which is only read here"),
      "", store ? store.getIndex() : Value());
  return true;
}

// What the operations inside the `read` blocks of a function write, and whom
// they give memory to.
struct Gen::ReadUses {
  struct State {
    // An element of a buffer may hold it, where the walk does not look.
    bool inElement = false;
  };
  using Walk = access::Walk<ReadUses>;

  Gen &gen;
  const Node &body;
  const std::vector<Kept> &kept;
  llvm::DenseMap<mlir::Operation *, const Kept *> keptAt;
  // The blocks that each operation is in.
  llvm::DenseMap<mlir::Operation *, std::vector<unsigned>> inside;
  std::set<std::tuple<mlir::Operation *, unsigned, unsigned>> shown;
  bool ok = true;

  ReadUses(Gen &gen, mlir::func::FuncOp fn, const Node &body,
           const std::vector<Kept> &kept)
      : gen(gen), body(body), kept(kept) {
    for (const Kept &k : kept)
      if (!k.open && k.by.empty())
        keptAt[k.at] = &k;
    llvm::DenseMap<mlir::Operation *, unsigned> begins, ends;
    for (auto [i, r] : llvm::enumerate(gen.readings_)) {
      begins[r.begin] = i;
      ends[r.end] = i;
    }
    std::vector<unsigned> open;
    fn.walk<mlir::WalkOrder::PreOrder>([&](mlir::Operation *op) {
      if (auto it = begins.find(op); it != begins.end())
        open.push_back(it->second);
      else if (auto it = ends.find(op); it != ends.end())
        std::erase(open, it->second);
      else if (!open.empty())
        inside[op] = open;
    });
  }

  bool join(State &into, const State &from) {
    bool was = std::exchange(into.inElement, into.inElement || from.inElement);
    return was != into.inElement;
  }
  void nextRound(State &) {}
  void onlyThere(const State *, const State &, std::set<mlir::Operation *> &) {}
  Value castSource(Value v) const { return Gen::castSource(v); }
  bool isSlot(Value v) const { return gen.stateAt(v) != nullptr; }
  bool mayMove(Value from, Value to) const {
    return gen.mayHold(to.getType(), from.getType());
  }
  llvm::ArrayRef<Value> lentFrom(Value v) const {
    auto it = gen.borrowedFrom_.find(v);
    return it == gen.borrowedFrom_.end() ? llvm::ArrayRef<Value>()
                                         : llvm::ArrayRef<Value>(it->second);
  }
  bool repeats(mlir::Operation *op) const {
    return !mlir::isa<contract::ContractDialect>(op->getDialect());
  }
  bool followsPlaces() const { return false; }
  void placed(Walk &, mlir::Operation *, Value, const access::Path &,
              const access::Memory &) {}
  void atEdge(mlir::Operation *, Walk &, bool) {}
  void atExit(mlir::Operation *, Walk &) {}

  // Pieces of memory, and whether an element of some buffer may be one.
  struct Touched {
    std::set<access::Memory> memory;
    bool anyElement = false;

    bool meets(const Touched &o) const {
      return (anyElement && o.anyElement) ||
             llvm::any_of(memory,
                          [&](const auto &m) { return o.memory.contains(m); });
    }
  };

  // Whether an element of `t`, a slice or an array, holds memory of its own.
  bool holdsMore(Type t) const {
    Type e = gen.elementType(t);
    return e && !access::buffersIn(e).empty();
  }

  // Whether `m` was read from an element of a buffer, or lent by a call that
  // was given such a buffer.
  bool fromElement(const access::Memory &m) const {
    Value v = Value::getFromOpaquePointer(m.made);
    if (auto load = v.getDefiningOp<LoadOp>())
      return !isSlot(load.getBuffer());
    return llvm::any_of(lentFrom(v), [&](Value from) {
      return llvm::any_of(access::buffersIn(from.getType()),
                          [&](const access::Path &p) {
                            return holdsMore(typeAt(from.getType(), p));
                          });
    });
  }
  static Type typeAt(Type t, const access::Path &path) {
    for (llvm::StringRef name : path) {
      auto rt = mlir::cast<RecordType>(t);
      t = rt.getFieldTypes()[*rt.fieldIndex(name)];
    }
    return t;
  }

  void add(Walk &walk, const access::Reaches &reaches, Touched &out) const {
    for (const access::Reach &r : reaches) {
      const State *s = walk.find(r.memory);
      out.anyElement |= (s && s->inElement) || fromElement(r.memory);
      out.memory.insert(r.memory);
    }
  }

  // The memory of what `r` reads.
  Touched read(Walk &walk, const Reading &r) const {
    Touched out;
    Value v = mlir::UnrealizedConversionCastOp(r.begin).getOperand(0);
    for (const access::Path &path : access::buffersIn(v.getType())) {
      add(walk, walk.reach(v, path), out);
      out.anyElement |= holdsMore(typeAt(v.getType(), path));
    }
    if (r.x->state && r.x->entry)
      add(walk, walk.reach(r.x->entry, {}), out);
    return out;
  }

  // Adds the memory that `op` may write by its operand `i`.
  void written(Walk &walk, mlir::Operation *op, unsigned i,
               Touched &out) const {
    Value v = op->getOperand(i);
    std::vector<access::Path> paths = access::buffersIn(v.getType());
    if (paths.empty())
      return;
    if (auto c = mlir::dyn_cast<CopyOp>(op); c && v != c.getDst())
      return;
    bool changes = true, moved = false;
    if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op))
      if (auto it = gen.sigs_.find(call.getCallee().str());
          it != gen.sigs_.end() && i < it->second.params.size()) {
        const sema::Param &p = it->second.params[i];
        // What a call is given to own it may write where a region lends it so,
        // and its caller may still have that under another name (#2180).
        moved = !p.spec && sema::hasModifier(p.modifiers, "moved");
        changes = writes(p) || sema::hasModifier(p.modifiers, "mutable");
      }
    if (!moved && !gen.usesKept(op, i, /*lent=*/false))
      return;
    const bool stores = mlir::isa<StoreOp, CopyOp>(op);
    for (const access::Path &path : paths) {
      if (!gen.mayWriteAt(v.getType(), path, changes))
        continue;
      add(walk, walk.reach(v, path), out);
      Type buffer = typeAt(v.getType(), path);
      if (stores || !holdsMore(buffer))
        continue;
      // A call may write what the elements hold too.
      Type e = gen.elementType(buffer);
      if (!isSlot(v))
        out.anyElement = true;
      else
        for (const access::Path &its : access::buffersIn(e))
          if (gen.mayWriteAt(e, its, changes))
            add(walk, walk.inSlot(v, its), out);
    }
  }

  void refuse(mlir::Operation *op, const Reading &r, const std::string &what) {
    if (std::exchange(ok, false))
      gen.failAt(body, op->getLoc(),
                 cat("'", r.x->name, "' is only read in the 'read' block at ",
                     where(*r.node), ", and ", what));
  }

  // Whether `op` may run code that nobody here can name, or change the state
  // that holds `memory` without being given it.
  bool changesStates(mlir::Operation *op) const {
    if (mlir::isa<mlir::func::CallIndirectOp, BoxCallOp, BoxDropOp>(op))
      return true;
    auto call = mlir::dyn_cast<mlir::func::CallOp>(op);
    const Options::StaticFootprints *fp = gen.options_.footprints;
    auto it = call ? gen.sigs_.find(call.getCallee().str()) : gen.sigs_.end();
    return fp && it != gen.sigs_.end() && !op->hasAttr("pia.in_contract") &&
           (fp->reenters.contains(it->second.name) ||
            fp->changes.contains(it->second.name));
  }
  bool inState(Walk &walk, const Touched &memory) const {
    for (const auto &scope : gen.scopes_)
      for (const auto &[name, x] : scope) {
        Type t =
            x->state && x->entry ? gen.elementType(x->entry.getType()) : Type();
        if (!t)
          continue;
        Touched held;
        add(walk, walk.reach(x->entry, {}), held);
        for (const access::Path &path : access::buffersIn(t))
          add(walk, walk.inSlot(x->entry, path), held);
        if (held.meets(memory))
          return true;
      }
    return false;
  }

  void step(mlir::Operation *op, Walk &walk, bool report) {
    if (op->hasAttr("pia.in_contract"))
      return;
    auto blocks = inside.find(op);
    if (report && ok && blocks != inside.end())
      for (unsigned b : blocks->second)
        check(op, walk, b);
    stored(op, walk);
  }

  // Notes what `op` puts in an element of a buffer.
  void stored(mlir::Operation *op, Walk &walk) {
    auto note = [&](Value v) {
      for (const access::Path &path : access::buffersIn(v.getType()))
        for (const access::Reach &r : walk.reach(v, path))
          walk.state(r.memory).inElement = true;
    };
    if (auto s = mlir::dyn_cast<StoreOp>(op)) {
      if (!isSlot(s.getBuffer()))
        note(s.getValue());
    } else if (mlir::isa<mlir::func::CallOp, mlir::func::CallIndirectOp,
                         BoxCallOp>(op)) {
      for (unsigned i = 0; i < op->getNumOperands(); ++i) {
        Value to = op->getOperand(i);
        bool takes = !isSlot(to) && gen.usesKept(op, i, /*lent=*/false) &&
                     llvm::any_of(access::buffersIn(to.getType()),
                                  [&](const access::Path &p) {
                                    return holdsMore(typeAt(to.getType(), p));
                                  });
        if (takes)
          for (unsigned j = 0; j < op->getNumOperands(); ++j)
            if (j != i &&
                gen.mayHold(to.getType(), op->getOperand(j).getType()))
              note(op->getOperand(j));
      }
    }
  }

  void check(mlir::Operation *op, Walk &walk, unsigned b) {
    const Reading &r = gen.readings_[b];
    const Touched x = read(walk, r);
    if (x.memory.empty())
      return;
    if (auto k = keptAt.find(op); k != keptAt.end()) {
      Value v = op->getOperand(0);
      Touched given;
      access::Path path;
      std::vector<access::Path> shared;
      gen.sharedPaths(v.getType(), path, shared);
      for (const access::Path &p : shared)
        add(walk, walk.reach(v, p), given);
      if (given.meets(x))
        refuse(op, r,
               cat("this gives its memory to '", k->second->param,
                   "', which may keep it"));
      return;
    }
    if (auto s = mlir::dyn_cast<StoreOp>(op)) {
      Touched given;
      for (const access::Path &p : access::buffersIn(s.getValue().getType()))
        if (mlir::isa<SliceType>(typeAt(s.getValue().getType(), p)))
          add(walk, walk.reach(s.getValue(), p), given);
      if (given.meets(x)) {
        refuse(op, r,
               op->hasAttr("pia.moved_out") ? "this moves a part of it out"
               : isSlot(s.getBuffer())
                   ? "this gives its memory to a state, which keeps it"
                   : "this stores its memory in a buffer, another way to it");
        return;
      }
    }
    for (unsigned i = 0; i < op->getNumOperands() && ok; ++i) {
      Touched out;
      written(walk, op, i, out);
      if (!out.meets(x) || shown.contains({op, i, b}))
        continue;
      if (!gen.readPartApart(r, op, i)) {
        refuse(op, r, "this may write its memory");
        return;
      }
      shown.insert({op, i, b});
    }
    if (ok && changesStates(op) && inState(walk, x))
      refuse(op, r,
             "a state holds its memory, which this call may write: it may run "
             "code that nothing here names");
  }
};

// Checks the `read` blocks of the function just generated.
bool Gen::checkReadings(const Node &body, mlir::func::FuncOp fn,
                        const std::vector<Kept> &kept) {
  if (readings_.empty())
    return true;
  ReadUses uses(*this, fn, body, kept);
  ReadUses::Walk(uses).run(fn.getBody());
  for (Reading &r : readings_) {
    r.begin.erase();
    r.end.erase();
  }
  readings_.clear();
  return uses.ok;
}

} // namespace pia::irgen
