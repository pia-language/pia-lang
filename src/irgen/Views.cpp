// Gen's methods for the other names of a buffer that is written (#2124, #2128).
// The verifier follows a buffer through slices, fields and branches. It does
// not know what memory a view that a call lent is, nor one that a loop hands to
// its next round. So it is told, after each write, which of these saw it, and
// after a write through one, which buffers did.
//
// A local has a new value wherever it changes, so what each may be is found by
// following values back to where they were made, with no regard to where one is
// used. A state is one slot that changes in place: what it holds is Kept.cpp's.
#include "irgen/Gen.h"

#include "irgen/Access.h"
#include "mlir/IR/Dominance.h"

namespace pia::irgen {

namespace {

// Whether an index or an integer is 0 or more by its type.
bool isCount(Value v) {
  auto range = mlir::dyn_cast<IntType>(v.getType());
  return v.getType().isIndex() || (range && !range.getLo().isNegative());
}

// `sign` times an index of a slice, added to `sum`, its number under a null
// value. Each addition has a goal that it is exact, or a slice's bounds say so.
void addIndex(Value v, int64_t sign, std::map<const void *, int64_t> &sum) {
  llvm::SmallVector<Value> todo{v};
  while (!todo.empty()) {
    Value x = todo.pop_back_val();
    if (auto i = x.getDefiningOp<ToIndexOp>())
      todo.push_back(i.getOperand());
    else if (auto i = x.getDefiningOp<FromIndexOp>(); i && isCount(x))
      todo.push_back(i.getOperand());
    else if (auto a = x.getDefiningOp<AddOp>();
             a && a.getOverflow() == OverflowMode::proof)
      todo.append({a.getLhs(), a.getRhs()});
    else if (auto c = x.getDefiningOp<ConstantOp>();
             c && c.getValue().getActiveBits() < 48)
      sum[nullptr] += sign * static_cast<int64_t>(c.getValue().getZExtValue());
    else
      sum[x.getAsOpaquePointer()] += sign;
  }
}

// The buffer that the slices `v` is made by start from, with where `v` starts
// there and, if `end`, how long it is, times `sign` in `sum`.
Value addSpan(Value v, bool end, int64_t sign,
              std::map<const void *, int64_t> &sum) {
  for (auto s = v.getDefiningOp<SliceOp>(); s; s = v.getDefiningOp<SliceOp>()) {
    addIndex(end ? s.getHi() : s.getLo(), sign, sum);
    end = false;
    v = s.getBuffer();
  }
  return end ? Value() : v;
}

} // namespace

struct Gen::Views {
  // A buffer: what a value is, or holds at a path. By its StorageKey.
  using Node = unsigned;
  // Memory that a buffer may be, by the node it was made as, with the last call
  // on the way that lent it, and the last that lent it `out`.
  struct Reach {
    Node memory;
    mlir::Operation *lent = nullptr;
    mlir::Operation *apart = nullptr;
    // The buffer it was given to a call as, whose elements hold all of it.
    const void *within = nullptr;

    bool operator<(const Reach &o) const {
      return std::tie(memory, lent, apart, within) <
             std::tie(o.memory, o.lent, o.apart, o.within);
    }
  };
  // Where a buffer goes: to another, by a call that lends it, if any, and
  // whether it lends it `out`, and the buffer it was given to that call as,
  // where that is an argument itself.
  struct Edge {
    Node to;
    mlir::Operation *call;
    bool out;
    Value within;

    explicit Edge(Node to, mlir::Operation *call = nullptr, bool out = false,
                  Value within = {})
        : to(to), call(call), out(out), within(within) {}
  };
  struct KeyLess {
    bool operator()(const StorageKey &a, const StorageKey &b) const {
      const void *x = a.first.getAsOpaquePointer();
      const void *y = b.first.getAsOpaquePointer();
      return std::tie(x, a.second) < std::tie(y, b.second);
    }
  };
  // How the verifier knows a buffer.
  enum class Known {
    Followed, // by itself, through branches too
    Lent,     // a call lent it, or a branch chose it from such
    Carried,  // a loop handed it on, or a branch chose it from such
  };

  Gen &gen;
  mlir::DominanceInfo dominance;
  std::map<StorageKey, Node, KeyLess> nodes;
  std::vector<StorageKey> keys;
  std::vector<std::vector<Edge>> edges;
  std::vector<std::set<Reach>> reaches;
  std::vector<Known> known;
  llvm::DenseMap<mlir::Operation *, bool> forOld;

  // Where a type holds buffers, and which of them are its own (`shared` has the
  // others): asked of each value, and a map's type holds dozens.
  struct Held {
    std::vector<access::Path> all, shared;
    std::vector<Type> elements; // of `all`
    std::vector<Type> sharedElements;
  };
  llvm::DenseMap<Type, std::unique_ptr<Held>> held;

  explicit Views(Gen &gen) : gen(gen) {}

  const Held &in(Type t) {
    std::unique_ptr<Held> &h = held[t];
    if (!h) {
      h = std::make_unique<Held>();
      h->all = access::buffersIn(t);
      access::Path path;
      gen.sharedPaths(t, path, h->shared);
      for (const access::Path &p : h->all)
        h->elements.push_back(gen.elementType(typeAt(t, p)));
      for (const access::Path &p : h->shared)
        h->sharedElements.push_back(gen.elementType(typeAt(t, p)));
    }
    return *h;
  }

  // The buffer at `path` of `v`, seen through slices, casts, and records taken
  // apart.
  static StorageKey keyOf(Value v, access::Path path) {
    for (;;) {
      if (auto s = v.getDefiningOp<SliceOp>()) {
        v = s.getBuffer();
      } else if (Value from = castSource(v)) {
        v = from;
      } else if (auto f = v.getDefiningOp<FieldOp>()) {
        path.insert(path.begin(), f.getField());
        v = f->getOperand(0);
      } else if (auto rec = v.getDefiningOp<RecordOp>(); rec && !path.empty()) {
        std::optional<unsigned> i =
            mlir::cast<RecordType>(rec.getType()).fieldIndex(path.front());
        if (!i)
          return {v, std::move(path)};
        path.erase(path.begin());
        v = rec->getOperand(*i);
      } else {
        return {v, std::move(path)};
      }
    }
  }
  Node nodeOf(Value v, const access::Path &path) {
    auto [it, added] = nodes.try_emplace(keyOf(v, path), keys.size());
    if (added) {
      keys.push_back(it->first);
      edges.emplace_back();
      reaches.emplace_back();
      known.push_back(Known::Followed);
    }
    return it->second;
  }

  static Type typeAt(Type t, const access::Path &path) {
    for (llvm::StringRef name : path) {
      auto rt = mlir::cast<RecordType>(t);
      t = rt.getFieldTypes()[*rt.fieldIndex(name)];
    }
    return t;
  }

  // `to` may be what `from` is.
  void flows(Value from, Value to) {
    for (const access::Path &path : in(to.getType()).all) {
      Node a = nodeOf(from, path), b = nodeOf(to, path);
      edges[a].emplace_back(b);
    }
  }

  const sema::FuncSig *signature(mlir::Operation *op) const {
    auto call = mlir::dyn_cast<mlir::func::CallOp>(op);
    auto it = call ? gen.sigs_.find(call.getCallee().str()) : gen.sigs_.end();
    return it == gen.sigs_.end() ? nullptr : &it->second;
  }

  // The result `v` of `call` may hold what `from` holds: all of it where the
  // call says so by name. From a region it is none of the buffers of a value
  // that has one owner. A buffer in a record is lent as what it is, and a plain
  // slice maybe as other numbers, by a `cast`.
  void lends(mlir::func::CallOp call, Value from, Value v, bool named,
             bool out) {
    const Held &to = in(v.getType()), &its = in(from.getType());
    const auto &sources = named ? its.all : its.shared;
    const auto &sourceTypes = named ? its.elements : its.sharedElements;
    const auto &results = named ? to.all : to.shared;
    const auto &resultTypes = named ? to.elements : to.sharedElements;
    std::vector<Node> lenders;
    lenders.reserve(sources.size());
    for (const access::Path &p : sources)
      lenders.push_back(nodeOf(from, p));
    for (auto [path, type] : llvm::zip(results, resultTypes)) {
      Node b = nodeOf(v, path);
      for (auto [a, p, sourceType] : llvm::zip(lenders, sources, sourceTypes))
        if (p.empty() || type == sourceType) {
          edges[a].emplace_back(b, call, out, p.empty() ? from : Value());
          known[b] = Known::Lent;
        }
    }
  }

  // What the results of `call` may hold, as Gen::noteBorrowed has it.
  void results(mlir::func::CallOp call) {
    const sema::FuncSig *sig = signature(call);
    bool out = sig && sema::hasModifier(sig->lentModifiers, "out");
    auto lent = [&](Value v, llvm::ArrayRef<std::string> regions, auto names) {
      if (!holdsSlice(v.getType()) || !gen.borrowedFrom_.count(v))
        return;
      for (auto [p, from] : llvm::zip(sig->params, call.getOperands())) {
        if (p.spec || !p.type || !holdsSlice(p.type))
          continue;
        if (names(p.name))
          lends(call, from, v, /*named=*/true, out);
        else if (llvm::any_of(p.regions, [&](const auto &r) {
                   return llvm::is_contained(regions, r);
                 }))
          lends(call, from, v, /*named=*/false, out);
      }
    };
    unsigned next = 0;
    if (sig) {
      std::vector<size_t> through = threaded(*sig);
      next = call.getNumResults() - through.size();
      if (next > 0)
        lent(call.getResult(0), sig->resultRegions, [&](const auto &name) {
          return name == sig->resultLender ||
                 llvm::is_contained(sig->moreLenders, name);
        });
      for (auto [i, v] :
           llvm::zip(through, call.getResults().drop_front(next))) {
        const sema::Param &p = sig->params[i];
        lent(v, p.regions, [&](const auto &name) {
          return name == p.lender ||
                 (name == p.name && !sema::hasModifier(p.modifiers, "out"));
        });
      }
    }
    // Two names for a view that a call lent share what it is a view of too.
    // What it lent `out` is a part of that, apart from what others lend.
    for (auto [k, v] : llvm::enumerate(call.getResults()))
      for (const access::Path &path : in(v.getType()).all) {
        Node n = nodeOf(v, path);
        bool alone = out && k == 0 && next > 0;
        if (alone || known[n] == Known::Followed)
          reaches[n].insert({n, nullptr, alone ? call : nullptr});
      }
  }

  // Finds the buffers of `body`, where each comes from, and what writes them.
  // Whether there is any that the verifier does not follow.
  bool find(mlir::Region &body) {
    auto made = [&](mlir::ValueRange values) {
      for (Value v : values)
        for (const access::Path &path : in(v.getType()).all)
          if (Node n = nodeOf(v, path); keys[n].first == v)
            reaches[n].insert({n});
    };
    auto carried = [&](mlir::ValueRange values) {
      for (Value v : values)
        for (const access::Path &path : in(v.getType()).all)
          known[nodeOf(v, path)] = Known::Carried;
    };
    made(body.getArguments());
    body.walk<mlir::WalkOrder::PreOrder>([&](mlir::Operation *op) {
      if (auto branch = mlir::dyn_cast<mlir::scf::IfOp>(op)) {
        if (op->getNumResults() > 0)
          for (auto yield : {branch.thenYield(), branch.elseYield()})
            for (auto [from, to] :
                 llvm::zip(yield.getOperands(), op->getResults()))
              flows(from, to);
      } else if (auto loop = mlir::dyn_cast<mlir::scf::ForOp>(op)) {
        for (auto [init, next, arg, result] :
             llvm::zip(loop.getInitArgs(), loop.getYieldedValues(),
                       loop.getRegionIterArgs(), loop.getResults())) {
          flows(init, arg);
          flows(next, arg);
          flows(arg, result);
        }
        carried(loop.getRegionIterArgs());
        carried(loop.getResults());
      } else if (auto loop = mlir::dyn_cast<mlir::scf::WhileOp>(op)) {
        for (auto [init, next, arg] :
             llvm::zip(loop.getInits(), loop.getYieldOp().getOperands(),
                       loop.getBeforeArguments())) {
          flows(init, arg);
          flows(next, arg);
        }
        for (auto [last, arg, result] :
             llvm::zip(loop.getConditionOp().getArgs(),
                       loop.getAfterArguments(), loop.getResults())) {
          flows(last, arg);
          flows(last, result);
        }
        carried(loop.getBeforeArguments());
        carried(loop.getAfterArguments());
        carried(loop.getResults());
      } else {
        for (mlir::Region &region : op->getRegions())
          made(region.getArguments());
        if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op))
          results(call);
        else if (!mlir::isa<SliceOp, FieldOp, RecordOp, EmptyOp>(op))
          made(op->getResults());
      }
    });
    if (llvm::all_of(known, [](Known k) { return k == Known::Followed; }))
      return false;
    follow();
    return true;
  }

  static Value within(const Reach &r) {
    return Value::getFromOpaquePointer(r.within);
  }

  // Whether `v`, once it is made from `w`, is made again whenever `w` is: not
  // where a loop that `w` is made in hands `v` on.
  static bool lasts(Value w, Value v) {
    auto arg = mlir::dyn_cast<mlir::BlockArgument>(v);
    mlir::Operation *loop =
        arg ? arg.getOwner()->getParentOp() : v.getDefiningOp();
    return !mlir::isa<mlir::LoopLikeOpInterface>(loop) ||
           !loop->isAncestor(w.getParentBlock()->getParentOp());
  }

  // Sends what each buffer may be to all that may be it.
  void follow() {
    std::vector<std::pair<Node, Reach>> work;
    for (Node n = 0; n < reaches.size(); ++n)
      for (const Reach &r : reaches[n])
        work.emplace_back(n, r);
    while (!work.empty()) {
      auto [n, r] = work.back();
      work.pop_back();
      for (const Edge &e : edges[n]) {
        Reach next = r;
        if (e.call) {
          next.lent = e.call;
          if (e.out)
            next.apart = e.call;
          if (e.within)
            next.within = e.within.getAsOpaquePointer();
        }
        // In the next iteration, what it was given as is another buffer.
        if (next.within && !lasts(within(next), keys[e.to].first))
          next.within = nullptr;
        if (reaches[e.to].insert(next).second)
          work.emplace_back(e.to, next);
      }
    }
    // A branch chooses: the verifier follows that, but not what it chose from.
    std::vector<Node> chosen;
    for (Node n = 0; n < known.size(); ++n)
      if (known[n] != Known::Followed)
        chosen.push_back(n);
    while (!chosen.empty()) {
      Node n = chosen.back();
      chosen.pop_back();
      for (const Edge &e : edges[n])
        if (known[e.to] < known[n] &&
            keys[e.to].first.getDefiningOp<mlir::scf::IfOp>()) {
          known[e.to] = known[n];
          chosen.push_back(e.to);
        }
    }
  }

  // Whether a call may write the buffer at `path` of a `t` it is given: each
  // that is not lent to be read alone where it may change what the `t` holds,
  // as an `inout` or a `mutable` parameter's may (#2180), and else
  // only one that is lent to be written.
  bool mayWrite(Type t, const access::Path &path, bool changes) const {
    for (llvm::StringRef name : path) {
      auto rt = mlir::cast<RecordType>(t);
      unsigned i = *rt.fieldIndex(name);
      bool lent = gen.lendsToWrite(rt, name);
      if (rt.isLentField(i) && !lent)
        return false;
      changes |= lent;
      t = rt.getFieldTypes()[i];
    }
    return changes;
  }

  // The callee, where `op` is a call that hands no buffer back and so may only
  // write what it is lent: its code, once it is all here, says whether it does.
  mlir::FlatSymbolRefAttr lentOnlyTo(mlir::Operation *op) {
    auto call = mlir::dyn_cast<mlir::func::CallOp>(op);
    const sema::FuncSig *sig = signature(op);
    if (!call || !sig || op->hasAttr("pia.unsafe") ||
        llvm::any_of(sig->params, [&](const sema::Param &p) {
          return !p.spec && writes(p) && !in(p.type).all.empty();
        }))
      return {};
    return call.getCalleeAttr();
  }

  // The buffers that `op` may write.
  std::vector<Node> writtenBy(mlir::Operation *op) {
    if (op->hasAttr("pia.in_contract"))
      return {};
    if (auto s = mlir::dyn_cast<StoreOp>(op))
      return {nodeOf(s.getBuffer(), {})};
    if (auto c = mlir::dyn_cast<CopyOp>(op))
      return {nodeOf(c.getDst(), {})};
    if (auto h = mlir::dyn_cast<contract::HavocOthersOp>(op);
        h && (h->hasAttr("pia.written") || h->hasAttr("pia.captured")))
      return {nodeOf(h.getBuffer(), {})};
    const sema::FuncSig *sig = signature(op);
    if (!sig || (sig->item &&
                 (hasFlag(*sig->item, "spec") || hasFlag(*sig->item, "lemma"))))
      return {};
    std::vector<Node> out;
    for (auto [p, v] : llvm::zip(sig->params, op->getOperands())) {
      // A step of a generator writes its frame alone, and nothing it views.
      bool changes = writes(p) || sema::hasModifier(p.modifiers, "mutable");
      if (p.spec || gen.isFrame(p.type) ||
          !(changes || sema::hasModifier(p.modifiers, "moved")))
        continue;
      for (const access::Path &path : in(v.getType()).all)
        if (mayWrite(v.getType(), path, changes))
          out.push_back(nodeOf(v, path));
    }
    return out;
  }

  // Where `n` is lent `out`: the calls whose results it may be, by the memory
  // that they made.
  bool isLentOut(Node n, mlir::Operation *call) const {
    return llvm::any_of(
        reaches[n], [&](const Reach &r) { return !r.lent && r.apart == call; });
  }

  // Whether `y` starts where `x` ends in one buffer, or later, by the sums that
  // say where they are: what is over is lengths, which are 0 or more.
  bool follows(Value x, Value y) const {
    std::map<const void *, int64_t> over;
    Value a = addSpan(x, /*end=*/true, -1, over);
    Value b = addSpan(y, /*end=*/false, 1, over);
    return a && Gen::sameStorage(a, b) &&
           llvm::all_of(over, [](const auto &term) {
             const auto &[of, times] = term;
             return times >= 0 && (times == 0 || !of ||
                                   isCount(Value::getFromOpaquePointer(of)));
           });
  }

  // How a buffer may be the one written.
  struct Saw {
    // The verifier cannot tell when it is.
    bool unseen = false;
    // Nothing says when it is not, or it is not where these are apart: the
    // part that is written, and the one that it lies in.
    bool maybe = false;
    std::set<std::pair<const void *, const void *>> parts;
  };

  // Tells the verifier, after `op`, that the buffers that saw what it wrote
  // hold unknown elements. `views` has those that may be each memory.
  void
  forget(mlir::Operation *op,
         const std::map<Node, std::vector<std::pair<Node, Reach>>> &views) {
    std::vector<Node> written = writtenBy(op);
    if (written.empty())
      return;
    std::set<Node> isWritten(written.begin(), written.end());
    auto alone = [&](Node w) {
      return llvm::all_of(reaches[w], [&](const Reach &r) {
        auto it = views.find(r.memory);
        return it == views.end() ||
               llvm::all_of(it->second, [&](const auto &view) {
                 return isWritten.contains(view.first) ||
                        (known[view.first] == Known::Followed &&
                         known[w] == Known::Followed);
               });
      });
    };
    if (llvm::all_of(isWritten, alone))
      return;
    // The buffers of a record often may be the same memory: each is asked of
    // once. The calls that lent it `out` count where what is written is their
    // result.
    std::set<std::tuple<Reach, Known, const void *>> wrote;
    const std::map<Node, Value> parts = partsOf(op);
    for (Node w : isWritten)
      for (Reach r : reaches[w]) {
        if (r.apart && !isLentOut(w, r.apart))
          r.apart = nullptr;
        // The part of it that `op` is given.
        if (Value part = parts.at(w))
          r.within = part.getAsOpaquePointer();
        wrote.insert({r, known[w], keys[w].first.getAsOpaquePointer()});
      }
    std::map<Node, Saw> saw;
    for (const auto &[r, how, whole] : wrote) {
      auto it = views.find(r.memory);
      if (it == views.end())
        continue;
      for (const auto &[n, its] : it->second) {
        if ((known[n] == Known::Followed && how == Known::Followed) ||
            isWritten.contains(n))
          continue;
        // No other field of a record views what one of its fields owns.
        if (const auto &[v, path] = keys[n];
            v.getAsOpaquePointer() == whole &&
            !llvm::is_contained(in(v.getType()).shared, path))
          continue;
        // Two parts of one allocator's memory, each lent alone.
        if (r.apart && its.apart && r.apart != its.apart &&
            isLentOut(n, its.apart))
          continue;
        Value x = within(r), y = within(its);
        if (x && y && (follows(x, y) || follows(y, x)))
          continue;
        Saw &s = saw[n];
        s.unseen |= known[n] == Known::Carried || how == Known::Carried ||
                    r.lent != its.lent;
        if (x && y && dominance.properlyDominates(x, op) &&
            dominance.properlyDominates(y, op) &&
            (Gen::commonView(x, y) ||
             Gen::sameStorage(Gen::storageBuffer(x), Gen::storageBuffer(y))))
          s.parts.insert({r.within, its.within});
        else
          s.maybe = true;
      }
    }
    std::erase_if(saw, [&](const auto &item) {
      const auto &[n, s] = item;
      return !dominance.properlyDominates(keys[n].first, op) ||
             !usedAfter(n, op) || told(op, n, s.unseen);
    });
    gen.b_.setInsertionPointAfter(op);
    // Whether two parts of one buffer share no element.
    std::map<std::pair<const void *, const void *>, Value> apart;
    mlir::Location l = op->getLoc();
    for (const auto &[n, s] : saw) {
      const auto &[v, path] = keys[n];
      Value x = v;
      for (llvm::StringRef name : path)
        x = gen.create<FieldOp>(l, typeAt(x.getType(), {name}), x, name);
      Value unless;
      if (!s.maybe)
        for (const auto &pair : s.parts) {
          Value &is = apart[pair];
          if (!is) {
            Value a = Value::getFromOpaquePointer(pair.first);
            Value b = Value::getFromOpaquePointer(pair.second);
            // Null where both are parts of the storage itself.
            Value base = Gen::commonView(a, b);
            is = gen.spansApart(l, gen.spanOf(l, a, base),
                                gen.spanOf(l, b, base));
          }
          unless = unless ? gen.create<mlir::arith::AndIOp>(l, unless, is) : is;
        }
      auto h = gen.create<contract::HavocOthersOp>(
          l, x, unless ? unless : x, Value(), Value(), Value(), Value());
      h->setAttr("pia.lent", gen.b_.getUnitAttr());
      if (mlir::FlatSymbolRefAttr callee = lentOnlyTo(op))
        h->setAttr("pia.written_by", callee);
      if (unless)
        h->setAttr("pia.unless_apart", gen.b_.getUnitAttr());
    }
  }

  // The buffers that `op` is given as one operand each, by themselves.
  std::map<Node, Value> partsOf(mlir::Operation *op) {
    std::map<Node, Value> parts;
    for (Value v : op->getOperands())
      for (const access::Path &path : in(v.getType()).all) {
        auto [it, added] =
            parts.insert({nodeOf(v, path), path.empty() ? v : Value()});
        if (!added && it->second != v)
          it->second = Value();
      }
    return parts;
  }

  // Whether the loans in the source said so already. What they say of the
  // buffer written the verifier may set aside, as it follows that one: with
  // `unseen`, not here.
  bool told(mlir::Operation *op, Node n, bool unseen) {
    for (op = op->getNextNode();
         op && mlir::isa<FieldOp, contract::HavocOthersOp>(op);
         op = op->getNextNode())
      if (auto h = mlir::dyn_cast<contract::HavocOthersOp>(op);
          h && h->hasAttr("pia.lent") && !(unseen && h.getOwner()) &&
          keyOf(h.getBuffer(), {}) == keys[n])
        return true;
    return false;
  }

  // Whether what comes after `at`, before `n` is made again, may read its
  // elements. An `old` reads what they were before the function began.
  bool usedAfter(Node n, mlir::Operation *at) {
    const Value v = keys[n].first;
    std::vector<StorageKey> work = {keys[n]};
    std::set<StorageKey, KeyLess> seen = {keys[n]};
    auto same = [&](Value x, access::Path path) {
      if (seen.insert({x, path}).second)
        work.emplace_back(x, std::move(path));
    };
    while (!work.empty()) {
      auto [x, path] = work.back();
      work.pop_back();
      for (mlir::OpOperand &use : x.getUses()) {
        mlir::Operation *op = use.getOwner();
        if (auto f = mlir::dyn_cast<FieldOp>(op); f && !path.empty()) {
          if (f.getField() == path.front())
            same(f, {path.begin() + 1, path.end()});
        } else if (auto rec = mlir::dyn_cast<RecordOp>(op)) {
          access::Path in = {mlir::cast<RecordType>(rec.getType())
                                 .getFieldNames()[use.getOperandNumber()]};
          in.insert(in.end(), path.begin(), path.end());
          same(rec, std::move(in));
        } else if (auto s = mlir::dyn_cast<SliceOp>(op)) {
          same(s, path);
        } else if (!mlir::isa<contract::HavocOthersOp, LenOp>(op) &&
                   !onlyOld(op) && runsAfter(op, at, v)) {
          return true;
        }
      }
    }
    return false;
  }
  // Whether `op` only makes what `old` reads. Asked of each op once: what a
  // contract says shares most of its values.
  bool onlyOld(mlir::Operation *op, unsigned depth = 0) {
    if (mlir::isa<contract::OldOp>(op))
      return true;
    if (op->use_empty() || op->getNumRegions() > 0 || depth == 200)
      return false;
    if (auto it = forOld.find(op); it != forOld.end())
      return it->second;
    bool only = llvm::all_of(op->getUsers(), [&](mlir::Operation *user) {
      return onlyOld(user, depth + 1);
    });
    forOld[op] = only;
    return only;
  }
  static bool runsAfter(mlir::Operation *use, mlir::Operation *at, Value v) {
    for (mlir::Block *b = at->getBlock();;) {
      mlir::Operation *here = b->findAncestorOpInBlock(*at);
      if (mlir::Operation *u = b->findAncestorOpInBlock(*use);
          u && here->isBeforeInBlock(u))
        return true;
      if (b == v.getParentBlock())
        return false;
      // A loop that `v` is made outside of comes round to what is before.
      mlir::Operation *parent = b->getParentOp();
      if (mlir::isa<mlir::LoopLikeOpInterface>(parent) &&
          parent->isProperAncestor(use))
        return true;
      b = parent->getBlock();
    }
  }

  void run(mlir::Region &body) {
    if (!find(body))
      return;
    std::map<Node, std::vector<std::pair<Node, Reach>>> views;
    for (Node n = 0; n < reaches.size(); ++n)
      for (const Reach &r : reaches[n])
        views[r.memory].emplace_back(n, r);
    std::vector<mlir::Operation *> ops;
    body.walk([&](mlir::Operation *op) { ops.push_back(op); });
    mlir::OpBuilder::InsertionGuard guard(gen.b_);
    for (mlir::Operation *op : ops)
      forget(op, views);
  }
};

void Gen::forgetOtherNames(mlir::func::FuncOp fn) {
  Views(*this).run(fn.getBody());
}

} // namespace pia::irgen
