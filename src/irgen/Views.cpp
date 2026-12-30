// Gen's methods for the other names of a buffer that is written (#2124, #2128).
// The verifier follows a buffer through slices, fields and branches. It does
// not know what memory a view that a call lent is, nor one that a loop hands to
// its next round. So it is told, after each write, which of these saw it, and
// after a write through one, which buffers did.
//
// A local has a new value wherever it changes, so what each may be is found by
// following values back to where they were made, with no regard to where one is
// used. What the elements of a buffer view is kept as one, whichever of them it
// is. A state is one slot that changes in place: what it holds is Kept.cpp's.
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
    // What puts it in an element, if that is how it goes.
    mlir::Operation *put;
    // Whether only a region that the two have in common says so, of a call
    // that may write an allocator there: it answers for what it lends.
    bool answered = false;

    explicit Edge(Node to, mlir::Operation *call = nullptr, bool out = false,
                  Value within = {}, mlir::Operation *put = nullptr)
        : to(to), call(call), out(out), within(within), put(put) {}
  };
  struct KeyLess {
    bool operator()(const StorageKey &a, const StorageKey &b) const {
      const void *x = a.first.getAsOpaquePointer();
      const void *y = b.first.getAsOpaquePointer();
      return std::tie(x, a.second) < std::tie(y, b.second);
    }
  };
  struct TypeLess {
    bool operator()(Type a, Type b) const {
      return a.getAsOpaquePointer() < b.getAsOpaquePointer();
    }
  };
  struct ValueLess {
    bool operator()(Value a, Value b) const {
      return a.getAsOpaquePointer() < b.getAsOpaquePointer();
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
  std::vector<Type> elements; // the type of its elements, for each node
  // What the elements of a piece of memory hold at a path, as one buffer for
  // all of them, and the memory for each such buffer (#2192).
  std::map<std::pair<Node, access::Path>, Node> contents;
  std::map<Node, Node> holder;
  // Adds the edges in and out of the contents of what a buffer is known to be
  // so far, for each operation that puts slices there or reads them.
  std::vector<std::function<void()>> passes;
  std::set<std::tuple<Node, Node, mlir::Operation *>> linked;
  // Casts from elements of a type that has not every bit pattern.
  std::vector<ViewOp> overTyped;
  // Views of elements of such a type, `type`, that a cast of `from` made here,
  // or in a call that lent what `from` holds at `path`.
  struct TypedView {
    mlir::Operation *at;
    StorageKey view;
    Value from;
    access::Path path;
    Type type;
  };
  std::vector<TypedView> typedViews;
  // What a call takes over and may write, of elements of such a type.
  struct Taken {
    mlir::func::CallOp call;
    Value from;
    access::Path path;
    Type type;
  };
  std::vector<Taken> takers;
  bool changed = false;
  llvm::DenseMap<mlir::Operation *, bool> forOld;
  // A call that is given memory it may hand out again, in a result with one
  // owner or as `borrowed(r) out` (#2287): what such a value is, only its
  // callee and its type say, so no edge has it. By argument, the buffer given
  // and the results that may be it.
  struct Give {
    mlir::Operation *call;
    Node from;
    std::vector<Node> to;
    // Those that the callee proves apart from what it still holds.
    std::vector<Node> fresh;
    // Whether the call only borrows `from`, so it holds that still.
    bool borrowed;
    // Those of `to` that may hold none of `from` if an owner holds it: their
    // function was checked where it returns (checkOwners).
    std::vector<Node> checked;
  };
  std::vector<Give> gives;
  // A `call` that was given memory which an older name still has. What came of
  // the call, and what came of the older names in another way, may be one.
  struct Exposed {
    mlir::Operation *call;
    std::set<Node> given, kept;
  };
  std::vector<Exposed> exposed;

  // Where a type holds buffers, and which of them are its own (`shared` has the
  // others): asked of each value, and a map's type holds dozens.
  struct Held {
    std::vector<access::Path> all, shared;
    std::vector<Type> elements; // of `all`
    std::vector<Type> sharedElements;
    // Those that a copy of it shares, or arrays of such: what it holds of
    // others' as an element.
    std::vector<access::Path> kept;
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
      h->kept = h->shared;
      for (const access::Path &p : h->all)
        if (Type at = typeAt(t, p);
            mlir::isa<ArrayType>(at) && gen.holdsViews(at, /*shared=*/true))
          h->kept.push_back(p);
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
      origins.emplace_back();
      reaches.emplace_back();
      known.push_back(Known::Followed);
      elements.push_back(
          gen.elementType(typeAt(it->first.first.getType(), it->first.second)));
    }
    return it->second;
  }

  // What the elements of `memory` hold at `path`, where that is a buffer of
  // `element`s. It may be memory of its own: an argument's elements view what
  // the caller put there.
  Node contentOf(Node memory, const access::Path &path, Type element) {
    auto [it, added] = contents.try_emplace({memory, path}, keys.size());
    if (added) {
      Node n = it->second;
      keys.emplace_back();
      edges.emplace_back();
      origins.emplace_back();
      reaches.push_back({{n}});
      known.push_back(Known::Lent);
      elements.push_back(element);
      holder[n] = memory;
      changed = true;
    }
    return it->second;
  }
  // The same, for all the memory that `buffer` may be: each with its path and
  // the type of its elements.
  struct Content {
    Node node;
    const access::Path &path;
    Type element;
  };
  std::vector<Content> contentsOf(Node buffer) {
    std::vector<Content> out;
    Type t = elements[buffer];
    if (!t)
      return out;
    std::set<Node> memories;
    for (const Reach &r : reaches[buffer])
      memories.insert(r.memory);
    for (const access::Path &path : in(t).kept) {
      Type element = gen.elementType(typeAt(t, path));
      for (Node m : memories)
        out.push_back({contentOf(m, path, element), path, element});
    }
    return out;
  }
  void link(Node from, Node to, mlir::Operation *by, mlir::Operation *put,
            bool answered = false) {
    if (from == to || !linked.insert({from, to, put}).second)
      return;
    edges[from].emplace_back(to, by, false, Value(), put);
    edges[from].back().answered = answered;
    changed = true;
  }

  // An element of `buffer` is `v`: put there, or taken from there by a load,
  // `at`.
  void element(Value buffer, Value v, mlir::Operation *at) {
    if (in(v.getType()).kept.empty())
      return;
    Node b = nodeOf(buffer, {});
    passes.emplace_back([this, b, v, at] {
      for (const Content &c : contentsOf(b)) {
        Node n = nodeOf(v, c.path);
        if (mlir::isa<LoadOp>(at))
          link(c.node, n, at, nullptr);
        else
          link(n, c.node, nullptr, at);
      }
    });
  }
  // The elements of `to` may be those of `from`.
  void copies(Value from, Value to, mlir::Operation *at) {
    Node a = nodeOf(from, {}), b = nodeOf(to, {});
    if (!elements[a] || in(elements[a]).kept.empty())
      return;
    passes.emplace_back([this, a, b, at] {
      for (const Content &x : contentsOf(a))
        for (const Content &y : contentsOf(b))
          if (x.path == y.path)
            link(x.node, y.node, nullptr, at);
    });
  }
  // `call` may put the slices that `from` holds, or its elements do, in the
  // elements of what `to` holds, or what those of `from` hold in `to` itself
  // where that is a result.
  void handsOver(mlir::func::CallOp call, Value from, Value to, bool result,
                 bool answered = false) {
    std::vector<Node> its, out;
    bool any = false;
    auto buffers = [&](Value v, std::vector<Node> &nodes) {
      for (const access::Path &p : in(v.getType()).all) {
        nodes.push_back(nodeOf(v, p));
        Type e = elements[nodes.back()];
        any |= e && !in(e).kept.empty();
      }
    };
    buffers(from, its);
    buffers(to, out);
    if (!any)
      return;
    std::vector<Node> views;
    if (result)
      for (const access::Path &p : in(to.getType()).shared)
        views.push_back(nodeOf(to, p));
    // What a call lends is never known to be only what it was given.
    for (Node v : views)
      for (Node b : its)
        if (Type e = elements[b]; e && holdsKept(e, elements[v]))
          known[v] = std::max(known[v], Known::Lent);
    passes.emplace_back([this, call, its, out, views, answered] {
      std::vector<Content> held;
      for (Node b : its)
        for (const Content &c : contentsOf(b))
          held.push_back(c);
      for (Node v : views)
        for (const Content &c : held)
          if (c.element == elements[v])
            link(c.node, v, call, nullptr, answered);
      for (Node b : out)
        for (const Content &c : contentsOf(b)) {
          for (Node a : its)
            if (elements[a] == c.element)
              link(a, c.node, call, call, answered);
          for (const Content &x : held)
            if (x.element == c.element)
              link(x.node, c.node, call, call, answered);
        }
    });
  }
  // Whether an element of type `t` holds a buffer of `element`s of others'.
  bool holdsKept(Type t, Type element) {
    return llvm::any_of(in(t).kept, [&](const access::Path &p) {
      return gen.elementType(typeAt(t, p)) == element;
    });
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
  void lends(mlir::func::CallOp call, Value from, Value v, bool named, bool out,
             bool self, bool elementsOnly = false) {
    const Held &to = in(v.getType()), &its = in(from.getType());
    const auto &sources = named ? its.all : its.shared;
    const auto &sourceTypes = named ? its.elements : its.sharedElements;
    const auto &results = named ? to.all : to.shared;
    const auto &resultTypes = named ? to.elements : to.sharedElements;
    const sema::FuncSig &sig = *signature(call);
    bool answered = !named && llvm::any_of(sig.params, [&](const auto &p) {
      return !p.spec && writes(p) && !p.regions.empty();
    });
    handsOver(call, from, v, /*result=*/true, answered);
    if (elementsOnly)
      return;
    auto shared = [](const Held &h, const access::Path &p) {
      return llvm::is_contained(h.shared, p);
    };
    const bool none = Gen::noElements(from);
    std::vector<Node> lenders;
    lenders.reserve(sources.size());
    for (const access::Path &p : sources)
      lenders.push_back(nodeOf(from, p));
    for (auto [path, type] : llvm::zip(results, resultTypes)) {
      Node b = nodeOf(v, path);
      for (auto [a, p, sourceType] : llvm::zip(lenders, sources, sourceTypes))
        if ((p.empty() && !none) || (!p.empty() && type == sourceType)) {
          edges[a].emplace_back(b, call, out, p.empty() ? from : Value());
          // What a value owns stays apart from the rest of it.
          edges[a].back().answered =
              answered || out ||
              (self && p != path && !(shared(its, p) && shared(to, path)));
          known[b] = Known::Lent;
        }
      // One that a call cast, of a slice that it says it lent. What only shares
      // a region with a record is that record's to keep whole, as what an
      // allocator lends is.
      if (out || self || !type || gen.anyBytes(type))
        continue;
      for (auto [p, sourceType] : llvm::zip(sources, sourceTypes))
        if ((named || p.empty()) && sourceType && type != sourceType)
          typedViews.push_back({call, {v, path}, from, p, type});
    }
  }

  // What the results of `call` may hold, as Gen::noteBorrowed has it.
  void results(mlir::func::CallOp call) {
    const sema::FuncSig *sig = signature(call);
    bool out = sig && sema::hasModifier(sig->lentModifiers, "out");
    auto lent = [&](Value v, llvm::ArrayRef<std::string> regions, auto names,
                    const sema::Param *back) {
      if (!holdsSlice(v.getType()) || !gen.borrowedFrom_.count(v))
        return;
      for (auto [p, from] : llvm::zip(sig->params, call.getOperands())) {
        if (p.spec || !p.type || !holdsSlice(p.type))
          continue;
        if (names(p.name))
          lends(call, from, v, /*named=*/true, out, /*self=*/&p == back);
        else if (llvm::any_of(p.regions, [&](const auto &r) {
                   return llvm::is_contained(regions, r);
                 }))
          lends(call, from, v, /*named=*/false, out, /*self=*/false,
                /*elementsOnly=*/inElements(p));
      }
    };
    unsigned next = 0;
    if (sig) {
      std::vector<size_t> through = threaded(*sig);
      next = call.getNumResults() - through.size();
      if (next > 0)
        lent(
            call.getResult(0), sig->resultRegions,
            [&](const auto &name) {
              return name == sig->resultLender ||
                     llvm::is_contained(sig->moreLenders, name);
            },
            nullptr);
      for (auto [i, v] :
           llvm::zip(through, call.getResults().drop_front(next))) {
        const sema::Param &p = sig->params[i];
        lent(
            v, p.regions,
            [&](const auto &name) {
              return name == p.lender ||
                     (name == p.name && !sema::hasModifier(p.modifiers, "out"));
            },
            &p);
      }
    }
    // What the call may write may keep what it is given from the same region.
    if (sig)
      for (auto [p, to] : llvm::zip(sig->params, call.getOperands()))
        if (!p.spec && (writes(p) || sema::hasModifier(p.modifiers, "mutable")))
          for (auto [q, from] : llvm::zip(sig->params, call.getOperands()))
            if (!q.spec && from != to &&
                (q.name == p.lender || shareRegion(p, q)))
              handsOver(call, from, to, /*result=*/false);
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

  // Whether `p` is a slice of which only the elements may borrow from a region:
  // it says no `borrowed(r)`, so nothing in the region keeps it (checkOwners).
  static bool inElements(const sema::Param &p) {
    return mlir::isa_and_nonnull<SliceType>(p.type) && !p.inRegion &&
           !p.regions.empty() && !sema::hasModifier(p.modifiers, "moved");
  }

  // Whether a parameter may be left with what others hold, as its type says.
  static bool mayKeepOthers(const sema::Param &p) {
    return !p.regions.empty() || !p.lender.empty();
  }

  // Notes what `call` may hand out again of what it is given. What it takes
  // whole, or gives a new value, may go to any value it makes in the same
  // region, and what it only borrows there to one with one owner, or that it
  // lends `out`.
  void hands(mlir::func::CallOp call) {
    const sema::FuncSig *sig = signature(call);
    if (!sig || call->hasAttr("pia.in_contract") ||
        (sig->item &&
         (hasFlag(*sig->item, "spec") || hasFlag(*sig->item, "lemma"))))
      return;
    std::vector<size_t> through = threaded(*sig);
    const unsigned first = call.getNumResults() - through.size();
    auto meets = [](llvm::ArrayRef<std::string> a,
                    llvm::ArrayRef<std::string> b) {
      return (a.empty() && b.empty()) || llvm::any_of(a, [&](const auto &r) {
               return llvm::is_contained(b, r);
             });
    };
    for (auto [i, p] : llvm::enumerate(sig->params)) {
      if (i >= call.getNumOperands() || p.spec || gen.isFrame(p.type))
        continue;
      Value v = call.getOperand(i);
      const bool gone = sema::hasModifier(p.modifiers, "moved") ||
                        llvm::is_contained(through, i);
      for (const access::Path &path : in(v.getType()).all) {
        if (Value slice = sliceAt(v, path); slice && Gen::noElements(slice))
          continue;
        // What it only borrows it takes nothing out of that has one owner.
        // A slice is in a region if it says `borrowed(r)`, not if its elements
        // hold what is (checkOwners).
        if (!gone && (!llvm::is_contained(in(v.getType()).shared, path) ||
                      inElements(p)))
          continue;
        Give give{call, nodeOf(v, path), {}, {}, !gone, {}};
        auto to = [&](Value x, llvm::ArrayRef<std::string> regions, bool out,
                      bool lends) {
          if (!meets(p.regions, regions) || (!gone && regions.empty()))
            return;
          for (const access::Path &at : in(x.getType()).all) {
            Node n = nodeOf(x, at);
            if (!gone && !out && llvm::is_contained(in(x.getType()).shared, at))
              continue;
            if (viewsStorage(elements[n]) ==
                    viewsStorage(elements[give.from]) &&
                llvm::none_of(edges[give.from], [&](const Edge &e) {
                  return e.to == n && e.call == call && !e.answered;
                })) {
              (out ? give.fresh : give.to).push_back(n);
              if (!lends)
                give.checked.push_back(n);
            }
          }
        };
        if (first > 0)
          to(call.getResult(0), sig->resultRegions, gen.lendsFresh(*sig),
             /*lends=*/true);
        for (auto [j, x] :
             llvm::zip(through, call.getResults().drop_front(first)))
          // No parameter keeps another's slice, unless a region or its lender
          // says so, but for one that had one owner.
          if (j != i && (!p.regions.empty() ||
                         !llvm::is_contained(in(v.getType()).shared, path)))
            to(x, sig->params[j].regions, /*out=*/false,
               /*lends=*/mayKeepOthers(sig->params[j]));
        if (!give.to.empty() || !give.fresh.empty())
          gives.push_back(std::move(give));
      }
    }
  }

  // Where a buffer comes from by one step.
  struct Origin {
    Node node;
    mlir::Operation *put; // what puts it in an element, if that is the step
    bool given;           // whether only `gives` has the step
    // Whether the callee proves the result apart from what it still holds, and
    // whether that is so of `node`, as the call only borrows it.
    bool fresh, held;
    bool checked = false; // Give::checked
  };
  std::vector<std::vector<Origin>> origins;
  // When each value is made: those that one operation makes, together.
  llvm::DenseMap<Value, unsigned> made;

  void order(mlir::Region &region) {
    for (mlir::Block &block : region) {
      const unsigned entry = made.size() + 1;
      for (Value v : block.getArguments())
        made[v] = entry;
      for (mlir::Operation &op : block) {
        for (mlir::Region &inner : op.getRegions())
          order(inner);
        const unsigned now = made.size() + 1;
        for (Value v : op.getResults())
          made[v] = now;
      }
    }
  }
  void trace(mlir::Region &body) {
    order(body);
    for (Node from = 0; from < edges.size(); ++from)
      for (const Edge &e : edges[from])
        origins[e.to].push_back({from, e.put, false, e.out, false});
    for (const Give &g : gives) {
      for (Node to : g.to)
        origins[to].push_back({g.from, nullptr, true, false, false,
                               llvm::is_contained(g.checked, to)});
      for (Node to : g.fresh)
        origins[to].push_back({g.from, nullptr, true, true, g.borrowed});
    }
  }

  // Whether what has one owner holds `n`.
  bool isOwned(Node n) {
    const auto &[v, path] = keys[n];
    return v && !llvm::is_contained(in(v.getType()).shared, path);
  }

  // Calls `each` with the pairs that the buffers `a` and `b`, which one
  // operation makes, may be: of a branch, or a round of a loop, both from the
  // same one. A call leaves apart what each owner holds, the fields of one
  // record, and what it lends that is new.
  template <typename F> void together(Node a, Node b, F each) {
    const StorageKey x = keys[a], y = keys[b];
    auto both = [&](auto values, unsigned i, unsigned j) {
      auto s = nodes.find(keyOf(values[i], x.second)),
           t = nodes.find(keyOf(values[j], y.second));
      if (s != nodes.end() && t != nodes.end())
        each(s->second, t->second, false);
    };
    if (auto arg = mlir::dyn_cast<mlir::BlockArgument>(x.first)) {
      mlir::Operation *op = arg.getOwner()->getParentOp();
      const unsigned i = arg.getArgNumber(),
                     j = mlir::cast<mlir::BlockArgument>(y.first)
                             .getArgNumber();
      if (auto loop = mlir::dyn_cast<mlir::scf::ForOp>(op)) {
        if (i == 0 || j == 0)
          return;
        both(loop.getInitArgs(), i - 1, j - 1);
        both(loop.getYieldedValues(), i - 1, j - 1);
      } else if (auto loop = mlir::dyn_cast<mlir::scf::WhileOp>(op)) {
        if (arg.getOwner()->getParent() == &loop.getBefore()) {
          both(loop.getInits(), i, j);
          both(loop.getYieldOp().getOperands(), i, j);
        } else {
          both(loop.getConditionOp().getArgs(), i, j);
        }
      }
      return;
    }
    mlir::Operation *op = x.first.getDefiningOp();
    const unsigned i = mlir::cast<mlir::OpResult>(x.first).getResultNumber(),
                   j = mlir::cast<mlir::OpResult>(y.first).getResultNumber();
    if (auto branch = mlir::dyn_cast<mlir::scf::IfOp>(op)) {
      both(branch.thenYield().getOperands(), i, j);
      both(branch.elseYield().getOperands(), i, j);
    } else if (auto loop = mlir::dyn_cast<mlir::scf::ForOp>(op)) {
      both(loop.getRegionIterArgs(), i, j);
    } else if (auto loop = mlir::dyn_cast<mlir::scf::WhileOp>(op)) {
      both(loop.getConditionOp().getArgs(), i, j);
    } else if (mlir::isa<mlir::func::CallOp>(op)) {
      const access::Path &p = x.second, &q = y.second;
      auto fresh = [&](Node n) {
        return llvm::any_of(origins[n],
                            [](const Origin &o) { return o.fresh; });
      };
      if ((isOwned(a) && isOwned(b)) || fresh(a) || fresh(b) ||
          (i == j && p.size() == q.size() && !p.empty() &&
           std::equal(p.begin(), p.end() - 1, q.begin())))
        return;
      const bool one = isOwned(a) || isOwned(b);
      for (const Origin &s : origins[a])
        for (const Origin &t : origins[b])
          if (!one || !(s.checked || t.checked))
            each(s.node, t.node, s.given || t.given);
    }
  }

  // Whether `a` and `b` may be one buffer, or parts of one, when `at` runs:
  // with `given`, by a way that has a step of `gives`. The one made last is
  // followed to what it was made from, so two values are only compared as they
  // were at one time.
  bool mayBeOne(Node a, Node b, mlir::Operation *at, bool given) {
    // Only what is put in elements asks when it is.
    if (contents.empty())
      at = nullptr;
    if (at != apartAt) {
      apart.clear();
      apartAt = at;
    }
    std::vector<uint64_t> seen;
    bool found = false;
    auto add = [&](Node x, Node y, bool g) {
      g |= !given;
      if (x == y) {
        found |= g;
        return;
      }
      const uint64_t pair = uint64_t(std::min(x, y)) << 32 |
                            uint64_t(std::max(x, y)) << 1 | uint64_t(g);
      if (apart.insert(pair).second)
        seen.push_back(pair);
    };
    add(a, b, false);
    for (size_t next = 0; next < seen.size() && !found; ++next) {
      const Node x = seen[next] >> 32, y = uint32_t(seen[next]) >> 1;
      const bool g = seen[next] & 1;
      auto follow = [&](Node n, Node other) {
        for (const Origin &o : origins[n])
          if ((!o.put || mayPrecede(o.put, at)) && !(o.held && o.node == other))
            add(o.node, other, g || o.given);
      };
      const bool inX = holder.contains(x), inY = holder.contains(y);
      const unsigned when = inX ? 0 : made.lookup(keys[x].first),
                     then = inY ? 0 : made.lookup(keys[y].first);
      // What elements hold was put there at any time.
      if (inX || when > then)
        follow(x, y);
      if (inY || then > when)
        follow(y, x);
      if (!inX && !inY && when == then)
        together(x, y, [&](Node s, Node t, bool by) { add(s, t, g || by); });
    }
    // A pair on the way may be one too.
    if (found)
      for (uint64_t pair : seen)
        apart.erase(pair);
    return found;
  }
  // The pairs that are known to be apart when `apartAt` runs.
  llvm::DenseSet<uint64_t> apart;
  mlir::Operation *apartAt = nullptr;

  // Finds the calls that were given memory whose older names are still used.
  void expose() {
    if (gives.empty())
      return;
    std::vector<std::vector<Node>> back(edges.size()), on = back, all = back;
    for (Node to = 0; to < edges.size(); ++to)
      for (const Origin &o : origins[to]) {
        all[o.node].push_back(to);
        // What is new is no part of what it was lent from.
        if (!o.fresh) {
          back[to].push_back(o.node);
          on[o.node].push_back(to);
        }
      }
    auto reach = [](std::vector<Node> work,
                    const std::vector<std::vector<Node>> &next) {
      std::vector<bool> seen(next.size());
      std::vector<Node> out;
      while (!work.empty()) {
        const Node n = work.back();
        work.pop_back();
        if (seen[n])
          continue;
        seen[n] = true;
        out.push_back(n);
        work.insert(work.end(), next[n].begin(), next[n].end());
      }
      return out;
    };
    // The gives of one call are next to each other.
    std::map<Node, bool> after;
    mlir::Operation *last = nullptr;
    for (const Give &g : gives) {
      if (g.call != last)
        after.clear();
      last = g.call;
      auto isKept = [&](Node n) {
        if (holder.contains(n))
          return true;
        auto [it, added] = after.insert({n, false});
        if (added)
          it->second = dominance.properlyDominates(keys[n].first, g.call) &&
                       usedAfter(n, g.call);
        return it->second;
      };
      std::vector<Node> kept;
      for (Node n : reach(reach({g.from}, back), on))
        if (isKept(n) && mayBeOne(g.from, n, g.call, /*given=*/false))
          kept.push_back(n);
      if (kept.empty())
        continue;
      std::vector<Node> given = g.to;
      given.insert(given.end(), g.fresh.begin(), g.fresh.end());
      const std::vector<Node> a = reach(given, all), b = reach(kept, all);
      exposed.push_back({g.call, {a.begin(), a.end()}, {b.begin(), b.end()}});
    }
  }
  // The buffers that may be the memory of `n` when `at` runs, as a call before
  // it was given what an older name has.
  std::set<Node> exposedTo(Node n, mlir::Operation *at) {
    std::set<Node> out;
    for (const Exposed &e : exposed) {
      if (e.call == at || !mayPrecede(e.call, at))
        continue;
      if (e.given.contains(n))
        out.insert(e.kept.begin(), e.kept.end());
      if (e.kept.contains(n))
        out.insert(e.given.begin(), e.given.end());
    }
    std::erase_if(out, [&](Node other) {
      return other == n || !mayBeOne(n, other, at, /*given=*/true);
    });
    return out;
  }

  // Whether two parameters may be given views of one memory: values for several
  // tasks at once that only their module makes, as the two halves of
  // Pia.Mem.Shared are. A call may pass them so, and the function is checked as
  // if every call did (#2195).
  bool mayShare(const sema::Param &p, const sema::Param &q) const {
    return gen.isHandle(p.type) && gen.isHandle(q.type) && shareRegion(p, q);
  }
  void shares(const sema::FuncSig &sig, mlir::ValueRange args) {
    for (auto [p, v] : llvm::zip(sig.params, args))
      for (auto [q, w] : llvm::zip(sig.params, args)) {
        if (&p == &q || p.spec || q.spec || !mayShare(p, q))
          continue;
        for (const access::Path &x : in(v.getType()).all)
          for (const access::Path &y : in(w.getType()).all) {
            Node a = nodeOf(v, x), b = nodeOf(w, y);
            if (elements[a] != elements[b])
              continue;
            link(a, b, nullptr, nullptr);
            known[b] = Known::Lent;
          }
      }
  }

  void takesOver(mlir::func::CallOp call) {
    const sema::FuncSig *sig = signature(call);
    if (!sig || call->hasAttr("pia.in_contract"))
      return;
    for (auto [p, v] : llvm::zip(sig->params, call.getOperands())) {
      // Only its module makes a handle, and says who else has the memory.
      if (p.spec || !sema::hasModifier(p.modifiers, "moved") ||
          gen.isHandle(p.type))
        continue;
      const Held &its = in(v.getType());
      for (auto [path, type] : llvm::zip(its.all, its.elements))
        if (type && !gen.anyBytes(type) &&
            gen.mayWriteAt(v.getType(), path, /*changes=*/false))
          takers.push_back({call, v, path, type});
    }
  }

  // The calls that take two arguments that hold buffers, and may write one.
  std::vector<mlir::func::CallOp> calls;
  bool asksApart(mlir::func::CallOp call) {
    const sema::FuncSig *sig = signature(call);
    if (!sig || call->hasAttr("pia.in_contract") ||
        (sig->item &&
         (hasFlag(*sig->item, "spec") || hasFlag(*sig->item, "lemma"))))
      return false;
    unsigned held = 0;
    bool written = false;
    for (auto [p, v] : llvm::zip(sig->params, call.getOperands()))
      if (!p.spec && !gen.isFrame(p.type) && !in(v.getType()).all.empty()) {
        ++held;
        written |= writes(p) || sema::hasModifier(p.modifiers, "mutable") ||
                   sema::hasModifier(p.modifiers, "moved");
      }
    return written && held > 1;
  }

  // Whether checkOwners may have something to ask of `sig`: it leaves two
  // slices, one of them in an owner, or may keep one that it only borrows.
  bool asksOwners(const sema::FuncSig &sig) {
    size_t all = 0, shared = 0;
    if (llvm::any_of(sig.params, inElements))
      return true;
    auto add = [&](Type t) {
      if (t) {
        all += in(t).all.size();
        shared += in(t).shared.size();
      }
    };
    add(sig.result);
    for (size_t i : threaded(sig))
      add(sig.params[i].type);
    return all > 1 && all > shared;
  }

  // Finds the buffers of `body`, where each comes from, and what writes them.
  // Whether there is any that the verifier does not follow.
  bool find(const sema::FuncSig &sig, mlir::Region &body) {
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
    shares(sig, body.getArguments());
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
        if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op)) {
          results(call);
          hands(call);
          if (asksApart(call))
            calls.push_back(call);
          takesOver(call);
        } else if (auto load = mlir::dyn_cast<LoadOp>(op))
          loaded(load);
        else if (!mlir::isa<SliceOp, FieldOp, RecordOp, EmptyOp>(op))
          made(op->getResults());
        if (auto view = mlir::dyn_cast<ViewOp>(op)) {
          const Value v = view.getResult();
          if (op->hasAttr("pia.over_typed"))
            overTyped.push_back(view);
          if (Value from = castSource(v); from && op->hasAttr("pia.typed"))
            typedViews.push_back(
                {op, {v, {}}, from, {}, gen.elementType(v.getType())});
        }
        if (auto store = mlir::dyn_cast<StoreOp>(op))
          element(store.getBuffer(), store.getValue(), store);
        if (auto copy = mlir::dyn_cast<CopyOp>(op))
          copies(copy.getSrc(), copy.getDst(), copy);
      }
    });
    const bool plain = passes.empty() && llvm::all_of(known, [](Known k) {
                         return k == Known::Followed;
                       });
    if (plain && calls.empty() && gives.empty() && !asksOwners(sig) &&
        takers.empty() && overTyped.empty() && typedViews.empty())
      return false;
    // Where slices are kept depends on what each buffer may be, and that on
    // what was read from where they are kept.
    do {
      follow();
      changed = false;
      for (const auto &pass : passes)
        pass();
    } while (changed);
    return true;
  }

  // An element's own slices are new names; those it shares are what was put
  // there, which the verifier does not follow.
  void loaded(LoadOp load) {
    Value v = load.getResult();
    const Held &its = in(v.getType());
    for (const access::Path &path : its.all) {
      Node n = nodeOf(v, path);
      if (llvm::is_contained(its.kept, path))
        known[n] = Known::Lent;
      else
        reaches[n].insert({n});
    }
    element(load.getBuffer(), v, load);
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
        if (next.within &&
            (!keys[e.to].first || !lasts(within(next), keys[e.to].first)))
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
        if (known[e.to] < known[n] && keys[e.to].first &&
            keys[e.to].first.getDefiningOp<mlir::scf::IfOp>()) {
          known[e.to] = known[n];
          chosen.push_back(e.to);
        }
    }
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
    // What the call may write in its own right. It may put a slice that an
    // element shares there first.
    std::set<Type, TypeLess> direct;
    for (auto [p, v] : llvm::zip(sig->params, op->getOperands()))
      if (!p.spec && writes(p) && mlir::isa<RecordType>(v.getType()))
        for (const access::Path &path : in(v.getType()).shared)
          if (gen.mayWriteAt(v.getType(), path, /*changes=*/true))
            direct.insert(gen.elementType(typeAt(v.getType(), path)));
    for (auto [p, v] : llvm::zip(sig->params, op->getOperands())) {
      // A step of a generator writes its frame alone, and nothing it views.
      bool changes = writes(p) || sema::hasModifier(p.modifiers, "mutable");
      if (p.spec || gen.isFrame(p.type) ||
          !(changes || sema::hasModifier(p.modifiers, "moved")))
        continue;
      for (const access::Path &path : in(v.getType()).all)
        if (gen.mayWriteAt(v.getType(), path, changes))
          out.push_back(nodeOf(v, path));
      for (const access::Path &path : in(v.getType()).all)
        writtenIn(nodeOf(v, path), changes, direct, out);
    }
    return out;
  }

  // Adds what the elements of `buffer` hold that a call may write.
  void writtenIn(Node buffer, bool changes,
                 const std::set<Type, TypeLess> &direct,
                 std::vector<Node> &out) {
    Type t = elements[buffer];
    if (!t || in(t).kept.empty())
      return;
    std::set<Node> memories;
    for (const Reach &r : reaches[buffer])
      memories.insert(r.memory);
    for (const access::Path &path : in(t).kept)
      for (Node m : memories)
        if (auto it = contents.find({m, path});
            it != contents.end() && !llvm::is_contained(out, it->second)) {
          // A slice that an element shares is only read, unless its field
          // lends it for writing (readOnlyElement).
          bool within = changes && (mlir::isa<ArrayType>(typeAt(t, path)) ||
                                    direct.contains(elements[it->second]));
          if (gen.mayWriteAt(t, path, within))
            out.push_back(it->second);
          writtenIn(it->second, within, direct, out);
        }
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
    std::set<Node> others;
    if (!exposed.empty())
      for (Node w : isWritten)
        for (Node n : exposedTo(w, op))
          if (!isWritten.contains(n) &&
              (holder.contains(n) ||
               (dominance.properlyDominates(keys[n].first, op) &&
                usedAfter(n, op))))
            others.insert(n);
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
    if (others.empty() && llvm::all_of(isWritten, alone))
      return;
    // The buffers of a record often may be the same memory: each is asked of
    // once. The calls that lent it `out` count where what is written is their
    // result.
    std::set<std::tuple<Reach, Known, const void *, bool>> wrote;
    const std::map<Node, Value> parts = partsOf(op);
    for (Node w : isWritten)
      for (Reach r : reaches[w]) {
        if (r.apart && !isLentOut(w, r.apart))
          r.apart = nullptr;
        // The part of it that `op` is given.
        if (auto part = parts.find(w); part != parts.end() && part->second)
          r.within = part->second.getAsOpaquePointer();
        wrote.insert({r, known[w], keys[w].first.getAsOpaquePointer(),
                      viewsStorage(elements[w])});
      }
    std::map<Node, Saw> saw;
    // The buffers whose elements view what was written, and whether only what
    // the slices in them read has changed, and not the slices.
    std::map<Node, bool> viewers;
    for (const auto &[r, how, whole, slices] : wrote) {
      auto it = views.find(r.memory);
      if (it == views.end())
        continue;
      for (const auto &[n, its] : it->second) {
        if ((known[n] == Known::Followed && how == Known::Followed) ||
            isWritten.contains(n))
          continue;
        if (holder.contains(n)) {
          viewed(n, views, isWritten, !slices, viewers);
          continue;
        }
        // No other field of a record views what one of its fields owns.
        if (const auto &[v, path] = keys[n];
            whole && v.getAsOpaquePointer() == whole &&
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
    for (Node n : others)
      if (holder.contains(n))
        viewed(n, views, isWritten, /*cells=*/false, viewers);
      else
        saw[n].unseen = saw[n].maybe = true;
    std::erase_if(saw, [&](const auto &item) {
      const auto &[n, s] = item;
      return !dominance.properlyDominates(keys[n].first, op) ||
             !usedAfter(n, op) || told(op, n, s.unseen);
    });
    std::erase_if(viewers, [&](const auto &item) {
      Node n = item.first;
      return saw.contains(n) ||
             !dominance.properlyDominates(keys[n].first, op) ||
             !usedAfter(n, op) || told(op, n, /*unseen=*/false, item.second);
    });
    gen.b_.setInsertionPointAfter(op);
    // Whether two parts of one buffer share no element.
    std::map<std::pair<const void *, const void *>, Value> apart;
    mlir::Location l = op->getLoc();
    auto bufferAt = [&](Node n) {
      const auto &[v, path] = keys[n];
      Value x = v;
      for (llvm::StringRef name : path)
        x = gen.create<FieldOp>(l, typeAt(x.getType(), {name}), x, name);
      return x;
    };
    mlir::FlatSymbolRefAttr callee = lentOnlyTo(op);
    for (const auto &[n, cells] : viewers) {
      Value x = bufferAt(n);
      auto h = gen.create<contract::HavocOthersOp>(l, x, x, Value(), Value(),
                                                   Value(), Value());
      h->setAttr("pia.lent", gen.b_.getUnitAttr());
      if (cells)
        h->setAttr("pia.cells", gen.b_.getUnitAttr());
      if (callee)
        h->setAttr("pia.written_by", callee);
    }
    for (const auto &[n, s] : saw) {
      Value x = bufferAt(n);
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
      if (callee)
        h->setAttr("pia.written_by", callee);
      if (unless)
        h->setAttr("pia.unless_apart", gen.b_.getUnitAttr());
    }
  }

  // Adds the buffers whose elements hold `content`, or hold slices whose
  // elements do.
  void viewed(Node content,
              const std::map<Node, std::vector<std::pair<Node, Reach>>> &views,
              const std::set<Node> &isWritten, bool cells,
              std::map<Node, bool> &out) {
    std::vector<Node> work = {content};
    std::set<Node> seen = {content};
    while (!work.empty()) {
      auto it = views.find(holder.at(work.back()));
      work.pop_back();
      if (it == views.end())
        continue;
      for (const auto &[n, its] : it->second) {
        if (holder.contains(n)) {
          if (seen.insert(n).second)
            work.push_back(n);
        } else if (!isWritten.contains(n)) {
          auto [at, added] = out.insert({n, cells});
          at->second &= cells;
        }
      }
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
  // `unseen`, not here. With `cells`, what the slices in it read is enough.
  bool told(mlir::Operation *op, Node n, bool unseen, bool cells = false) {
    for (op = op->getNextNode();
         op && mlir::isa<FieldOp, contract::HavocOthersOp>(op);
         op = op->getNextNode())
      if (auto h = mlir::dyn_cast<contract::HavocOthersOp>(op);
          h && h->hasAttr("pia.lent") && !(unseen && h.getOwner()) &&
          (cells || !h->hasAttr("pia.cells")) &&
          keyOf(h.getBuffer(), {}) == keys[n])
        return true;
    return false;
  }

  // Whether what comes after `at`, before `n` is made again, may read its
  // elements. An `old` reads what they were before the function began, a name
  // kept for a debugger reads nothing, and a caller knows what the contract
  // says of what is handed back.
  enum class Uses {
    Known,  // what the verifier may know of
    Read,   // by code here
    Handed, // the same, or handed back to the caller
  };
  bool usedAfter(Node n, mlir::Operation *at, Uses uses = Uses::Known) {
    return usedAfter(keys[n], at, uses);
  }
  bool usedAfter(const StorageKey &key, mlir::Operation *at, Uses uses) {
    const Value v = key.first;
    std::vector<StorageKey> work = {key};
    std::set<StorageKey, KeyLess> seen = {key};
    // What a branch or a loop hands on is made after `at`, so any use counts.
    std::set<Value, ValueLess> later;
    auto same = [&](Value x, access::Path path) {
      if (seen.insert({x, path}).second)
        work.emplace_back(x, std::move(path));
    };
    while (!work.empty()) {
      auto [x, path] = work.back();
      work.pop_back();
      const bool after = later.contains(x);
      auto on = [&](Value y, bool handed) {
        if (after || handed)
          later.insert(y);
        return y;
      };
      for (mlir::OpOperand &use : x.getUses()) {
        mlir::Operation *op = use.getOwner();
        if (auto f = mlir::dyn_cast<FieldOp>(op); f && !path.empty()) {
          if (f.getField() == path.front())
            same(on(f, false), {path.begin() + 1, path.end()});
        } else if (auto rec = mlir::dyn_cast<RecordOp>(op)) {
          access::Path in = {mlir::cast<RecordType>(rec.getType())
                                 .getFieldNames()[use.getOperandNumber()]};
          in.insert(in.end(), path.begin(), path.end());
          same(on(rec, false), std::move(in));
        } else if (auto s = mlir::dyn_cast<SliceOp>(op)) {
          same(on(s, false), path);
        } else if (auto y = mlir::dyn_cast<mlir::scf::YieldOp>(op);
                   y && mlir::isa<mlir::scf::IfOp, mlir::scf::ForOp>(
                            y->getParentOp())) {
          if (!after && !runsAfter(op, at, v))
            continue;
          const unsigned i = use.getOperandNumber();
          same(on(y->getParentOp()->getResult(i), true), path);
          if (auto loop = mlir::dyn_cast<mlir::scf::ForOp>(y->getParentOp()))
            same(on(loop.getRegionIterArg(i), true), path);
        } else if (!mlir::isa<contract::HavocOthersOp, LenOp, DebugLocalOp>(
                       op) &&
                   (uses == Uses::Handed ||
                    !mlir::isa<mlir::func::ReturnOp>(op)) &&
                   !onlyOld(op) && (after || runsAfter(op, at, v))) {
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
      // `v` is made within another op than `at`, and again when a loop comes
      // round.
      if (mlir::Operation *made =
              b->findAncestorOpInBlock(*v.getParentBlock()->getParentOp()))
        return made != here ? here->isBeforeInBlock(made)
                            : mlir::isa<mlir::LoopLikeOpInterface>(made);
      // A loop that `v` is made outside of comes round to what is before.
      mlir::Operation *parent = b->getParentOp();
      if (mlir::isa<mlir::LoopLikeOpInterface>(parent) &&
          parent->isProperAncestor(use))
        return true;
      b = parent->getBlock();
    }
  }

  // The callee of `call` is proved as if each buffer that it may write were
  // apart from what its other arguments hold (#2195). One that an allocator
  // lent is apart from the allocator, and from what else that lends. Whether
  // that is so, or is a goal.
  bool checkApart(const syntax::Node &code, mlir::func::CallOp call) {
    const sema::FuncSig *sig = signature(call);
    struct Leaf {
      Node node;
      size_t arg;
      Value slice; // null where it is what elements hold
    };
    std::vector<Leaf> written, held;
    for (const auto &[i, p, v] :
         llvm::enumerate(sig->params, call.getOperands())) {
      if (p.spec || gen.isFrame(p.type))
        continue;
      bool changes = writes(p) || sema::hasModifier(p.modifiers, "mutable");
      bool may = changes || sema::hasModifier(p.modifiers, "moved");
      for (const access::Path &path : in(v.getType()).all) {
        Node n = nodeOf(v, path);
        Value slice = path.empty() ? v : sliceAt(v, path);
        if (slice && Gen::noElements(slice))
          continue;
        held.push_back({n, i, slice});
        if (may && gen.mayWriteAt(v.getType(), path, changes))
          written.push_back({n, i, slice});
        std::vector<Node> inside;
        heldIn(n, inside);
        for (Node c : inside)
          held.push_back({c, i, Value()});
        inside.clear();
        if (may)
          writtenIn(n, changes, {}, inside);
        for (Node c : inside)
          written.push_back({c, i, Value()});
      }
    }
    std::set<std::tuple<size_t, size_t, const void *, const void *>> asked;
    for (const Leaf &w : written)
      for (const Leaf &h : held) {
        const sema::Param &p = sig->params[w.arg], &q = sig->params[h.arg];
        if (w.arg == h.arg || mayShare(p, q) || !meet(w.node, h.node, call))
          continue;
        auto pair = std::minmax(w.arg, h.arg);
        if (!asked
                 .insert({pair.first, pair.second,
                          w.arg < h.arg ? w.slice.getAsOpaquePointer()
                                        : h.slice.getAsOpaquePointer(),
                          w.arg < h.arg ? h.slice.getAsOpaquePointer()
                                        : w.slice.getAsOpaquePointer()})
                 .second)
          continue;
        std::string what = cat("the arguments for '", p.name, "' and '", q.name,
                               "' of '", sig->name, "'");
        Value a = w.slice ? Gen::storageBuffer(w.slice) : Value();
        Value b = h.slice ? Gen::storageBuffer(h.slice) : Value();
        if (a && b && Gen::sameStorage(a, b)) {
          // Two views that are arguments themselves were asked of already.
          if (w.slice == call.getOperand(w.arg) &&
              h.slice == call.getOperand(h.arg) && askedApart(call, p, q))
            continue;
          gen.b_.setInsertionPoint(call);
          gen.apartGoal(call.getLoc(), w.slice, h.slice,
                        cat(what, " do not overlap"), sig->name);
          continue;
        }
        gen.failAt(code, call.getLoc(),
                   cat(what, " may share storage, and '", p.name,
                       "' may be written: pass views of one buffer that do not "
                       "overlap, as in 'xs.[0 .. k]' and 'xs.[k .. n]'"));
        return false;
      }
    return true;
  }

  // Whether `v` is `of`, or a part or a cast of it.
  static bool isWithin(Value v, Value of) {
    while (v && v != of) {
      if (auto s = v.getDefiningOp<SliceOp>())
        v = s.getBuffer();
      else
        v = castSource(v);
    }
    return static_cast<bool>(v);
  }

  // A buffer that an operation may write: as what elements, and which slice,
  // or null where that is not seen.
  struct Write {
    Node node;
    Type element;
    Value slice;
  };
  std::vector<Write> writesOf(mlir::Operation *op) {
    std::vector<Write> out;
    std::vector<Node> written = writtenBy(op);
    auto add = [&](Value v, const access::Path &path) {
      Node n = nodeOf(v, path);
      if (llvm::is_contained(written, n))
        out.push_back({n, gen.elementType(typeAt(v.getType(), path)),
                       path.empty() ? v : sliceAt(v, path)});
    };
    if (auto store = mlir::dyn_cast<StoreOp>(op))
      add(store.getBuffer(), {});
    else if (auto copy = mlir::dyn_cast<CopyOp>(op))
      add(copy.getDst(), {});
    else if (auto h = mlir::dyn_cast<contract::HavocOthersOp>(op))
      add(h.getBuffer(), {});
    else if (!written.empty())
      for (Value v : op->getOperands())
        for (const access::Path &path : in(v.getType()).all)
          add(v, path);
    // What the elements of those hold.
    for (Node n : written)
      if (llvm::none_of(out, [&](const Write &w) { return w.node == n; }))
        out.push_back({n, elements[n], Value()});
    return out;
  }

  // The elements of `cast` are values of their type while nothing writes others
  // over them, so `op` may not, by another name of the memory, if they are used
  // after it (#2277). Another part of the memory it may.
  bool checkUntouched(const syntax::Node &code, mlir::Operation *op,
                      const std::vector<Write> &writes, const TypedView &cast) {
    if (op == cast.at || !mayPrecede(cast.at, op))
      return true;
    // Its own fill, in the round of a loop before.
    if (op->hasAttr("pia.filled") && op->getNextNode() == cast.at)
      return true;
    const Type type = cast.type;
    const Value from =
        cast.path.empty() ? cast.from : sliceAt(cast.from, cast.path);
    const Node root = nodeOf(cast.from, cast.path);
    const Node view = nodeOf(cast.view.first, cast.view.second);
    auto shares = [&](Node n) {
      return llvm::any_of(reaches[root], [&](const Reach &a) {
        return llvm::any_of(reaches[n], [&](const Reach &b) {
          return a.memory == b.memory && (!a.apart || a.apart == b.apart);
        });
      });
    };
    for (const Write &w : writes) {
      // What it writes is a value of the type, or goes through the cast, whose
      // own casts are asked of on their own (checkGone).
      if (w.element == type || !shares(w.node) ||
          (cast.view.second.empty() && w.slice &&
           isWithin(w.slice, cast.view.first)))
        continue;
      // The part of the memory under the last cast of it.
      Value part = w.slice;
      bool direct = true;
      for (Value v = part; v;) {
        if (auto s = v.getDefiningOp<SliceOp>()) {
          v = s.getBuffer();
        } else {
          v = castSource(v);
          if (v) {
            part = v;
            direct = false;
          }
        }
      }
      if (from && part && (follows(from, part) || follows(part, from)))
        continue;
      bool used = usedAfter(cast.view, op, Uses::Handed);
      // Another name that has the view by then. One that a branch or a loop
      // around `op` makes gets it at the end of a block, which is a use.
      auto isMade = [&](Node n) {
        mlir::Operation *def =
            keys[n].first ? keys[n].first.getDefiningOp() : nullptr;
        return !def || (!def->isAncestor(op) && mayPrecede(def, op));
      };
      for (Node n = 0; n < reaches.size() && !used; ++n)
        used = isMade(n) && n != root && n != view && elements[n] == type &&
               shares(n) &&
               (!keys[n].first || usedAfter(keys[n], op, Uses::Handed));
      if (!used)
        continue;
      if (from && part &&
          Gen::sameStorage(Gen::storageBuffer(from),
                           Gen::storageBuffer(part))) {
        mlir::OpBuilder::InsertionGuard guard(gen.b_);
        gen.b_.setInsertionPoint(op);
        auto store = mlir::dyn_cast<StoreOp>(op);
        gen.apartGoal(op->getLoc(), from, part,
                      "what is written is apart from the memory of a 'cast' "
                      "that is still used",
                      "", store && direct ? store.getIndex() : Value());
        continue;
      }
      gen.failAt(code, op->getLoc(),
                 cat("this may write what is not a value of ",
                     gen.typeName(type),
                     " over the elements that a 'cast' made, which are used "
                     "after it; write them through the cast's own view, or be "
                     "done with that first"));
      return false;
    }
    return true;
  }

  // Whether what `gone` may be can still be read once `at` has it: by another
  // name made before, here, or by a caller that did not move it here. What a
  // call lent `out` is apart from what its caller holds. With `here`, only what
  // this function reads itself.
  bool isReadAfter(const sema::FuncSig &sig, mlir::Region &body, Node gone,
                   mlir::Operation *at, bool here = false) {
    // What is made later comes from one of those, or from `at`.
    auto isBefore = [&](Node n) {
      mlir::Operation *def = keys[n].first.getDefiningOp();
      return !def || def == at || mayPrecede(def, at);
    };
    for (const Reach &r : reaches[gone]) {
      auto arg =
          mlir::dyn_cast_or_null<mlir::BlockArgument>(keys[r.memory].first);
      if (!here && arg && arg.getOwner() == &body.front() && !r.apart &&
          (arg.getArgNumber() >= sig.params.size() ||
           !sema::hasModifier(sig.params[arg.getArgNumber()].modifiers,
                              "moved")))
        return true;
      for (Node n = 0; n < reaches.size(); ++n)
        for (const Reach &its : reaches[n]) {
          if (its.memory != r.memory || (r.apart && its.apart != r.apart))
            continue;
          // Held by the elements of a buffer, which any may read. A loan that a
          // call made of what is taken over is refused where it is moved.
          if (here && (!keys[n].first || its.lent))
            continue;
          if (!keys[n].first)
            return true;
          if (isBefore(n) && !isResultOf(n, at) &&
              usedAfter(n, at, here ? Uses::Read : Uses::Handed))
            return true;
        }
    }
    return false;
  }
  bool isResultOf(Node n, mlir::Operation *at) const {
    return mlir::isa<mlir::func::CallOp>(at) &&
           keys[n].first.getDefiningOp() == at;
  }

  // `view` may write anything over elements of a type that has not every bit
  // pattern, so nothing may read them as that type once it is made (#2277).
  bool checkGone(const syntax::Node &code, const sema::FuncSig &sig,
                 mlir::Region &body, ViewOp view) {
    Value from = castSource(view.getResult());
    if (from && !isReadAfter(sig, body, nodeOf(from, {}), view))
      return true;
    gen.failAt(code, view.getLoc(),
               cat("this 'cast' lets code write what is not a value of ",
                   gen.typeName(gen.elementType(from.getType())),
                   " over elements of that type, which can be read again "
                   "after it; cast memory that nothing else reads, as an "
                   "allocator does"));
    return false;
  }

  // A call may do so with what it takes over. What is moved out of a caller's
  // is the caller's to replace.
  bool checkTakenOver(const syntax::Node &code, const sema::FuncSig &sig,
                      mlir::Region &body, const Taken &taken) {
    if (!isReadAfter(sig, body, nodeOf(taken.from, taken.path), taken.call,
                     /*here=*/true))
      return true;
    gen.failAt(code, taken.call->getLoc(),
               cat("this call takes over elements of ",
                   gen.typeName(taken.type),
                   " and may write what is not a value of that type over them, "
                   "but another name reads them after it"));
    return false;
  }

  // Whether the goal that these arguments of `call` do not overlap is before
  // it.
  bool askedApart(mlir::func::CallOp call, const sema::Param &p,
                  const sema::Param &q) const {
    for (mlir::Operation *op = call->getPrevNode(); op; op = op->getPrevNode())
      if (auto before = mlir::dyn_cast<mlir::func::CallOp>(op)) {
        if (before.getCallee() == call.getCallee())
          return false;
      } else if (auto goal = mlir::dyn_cast<contract::ObligationOp>(op)) {
        auto of = goal->getAttrOfType<mlir::StringAttr>("pia.apart_of");
        auto claim = goal->getAttrOfType<mlir::StringAttr>("pia.claim");
        if (!of || !claim || of != call.getCallee())
          continue;
        for (auto [x, y] : {std::pair(&p, &q), std::pair(&q, &p)})
          if (claim.getValue().contains(
                  cat("'", x->name, "' and '", y->name, "' of ")))
            return true;
      }
    return false;
  }

  // The slice at `path` of `v`, where that is seen, as it was put there.
  Value sliceAt(Value v, access::Path path) {
    while (!path.empty()) {
      if (auto rec = v.getDefiningOp<RecordOp>()) {
        std::optional<unsigned> i =
            mlir::cast<RecordType>(rec.getType()).fieldIndex(path.front());
        path.erase(path.begin());
        v = rec->getOperand(*i);
      } else if (auto f = v.getDefiningOp<FieldOp>()) {
        path.insert(path.begin(), f.getField());
        v = f->getOperand(0);
      } else {
        return {};
      }
    }
    return v;
  }

  // Adds what the elements of `buffer` hold.
  void heldIn(Node buffer, std::vector<Node> &out) {
    Type t = elements[buffer];
    if (!t || in(t).kept.empty())
      return;
    std::set<Node> memories;
    for (const Reach &r : reaches[buffer])
      memories.insert(r.memory);
    for (const access::Path &path : in(t).kept)
      for (Node m : memories)
        if (auto it = contents.find({m, path});
            it != contents.end() && !llvm::is_contained(out, it->second)) {
          out.push_back(it->second);
          heldIn(it->second, out);
        }
  }

  // Whether two buffers may be one piece of memory when `call` runs, but for
  // what a call lent from memory that it answers for. A buffer of slices is
  // never one of numbers, or of other slices.
  bool meet(Node a, Node b, mlir::Operation *call) {
    const Type x = elements[a], y = elements[b];
    if (x != y && (viewsStorage(x) || viewsStorage(y)))
      return false;
    if (!exposed.empty() && exposedTo(a, call).contains(b))
      return true;
    if (llvm::none_of(reaches[a], [&](const Reach &r) {
          return llvm::any_of(reaches[b], [&](const Reach &its) {
            return its.memory == r.memory;
          });
        }))
      return false;
    const std::set<Node> from = cameFrom(a, call), its = cameFrom(b, call);
    return llvm::any_of(from, [&](Node m) {
      return its.contains(m) && llvm::any_of(reaches[m], [&](const Reach &r) {
               return r.memory == m;
             });
    });
  }

  // The nodes that `n` may have come from by the time `call` runs: what is put
  // in an element later, or by the call, is not there yet.
  std::set<Node> cameFrom(Node n, mlir::Operation *call) {
    if (into.empty()) {
      into.resize(edges.size());
      for (Node from = 0; from < edges.size(); ++from)
        for (const Edge &e : edges[from])
          if (!e.answered)
            into[e.to].emplace_back(from, e.put);
    }
    std::set<Node> seen = {n};
    std::vector<Node> work = {n};
    while (!work.empty()) {
      const Node to = work.back();
      work.pop_back();
      for (const auto &[from, put] : into[to])
        if ((!put || mayPrecede(put, call)) && seen.insert(from).second)
          work.push_back(from);
    }
    return seen;
  }
  std::vector<std::vector<std::pair<Node, mlir::Operation *>>> into;

  // Whether `op` may have run when `at` does.
  static bool mayPrecede(mlir::Operation *op, mlir::Operation *at) {
    for (mlir::Block *b = at->getBlock(); b;) {
      mlir::Operation *here = b->findAncestorOpInBlock(*at);
      if (mlir::Operation *there = b->findAncestorOpInBlock(*op);
          there && there->isBeforeInBlock(here))
        return true;
      mlir::Operation *parent = b->getParentOp();
      if (mlir::isa<mlir::LoopLikeOpInterface>(parent) &&
          parent->isProperAncestor(op))
        return true;
      b = parent->getBlock();
    }
    return false;
  }

  // Whether an owner that this module may make, though others may not, holds
  // the slice at `path` of a `t`: its proofs say what it holds.
  bool sealedHere(Type t, const access::Path &path) {
    for (size_t i = 0; i <= path.size(); ++i) {
      auto rt = mlir::dyn_cast_or_null<RecordType>(
          typeAt(t, {path.begin(), path.begin() + i}));
      if (rt && gen.hasOneOwner(rt) && gen.isSealed(rt) &&
          !gen.sealedElsewhere(rt))
        return true;
    }
    return false;
  }

  // Callers take what one owner holds to be apart from what another does, and
  // from what a parameter holds that keeps nothing of others' (#2291). So what
  // a function hands back is asked to be. What it lends that is new was
  // (checkFreshResult). Whether that is so, or is a goal.
  bool checkOwners(const syntax::Node &code, const sema::FuncSig &sig,
                   mlir::Region &body) {
    auto ret =
        mlir::dyn_cast<mlir::func::ReturnOp>(body.back().getTerminator());
    if (!ret || (sig.item &&
                 (hasFlag(*sig.item, "spec") || hasFlag(*sig.item, "lemma") ||
                  hasFlag(*sig.item, "extern"))))
      return true;
    const std::vector<size_t> through = threaded(sig);
    if (ret.getNumOperands() < through.size())
      return true;
    const size_t first = ret.getNumOperands() - through.size();
    struct Leaf {
      Node node;
      size_t arg;
      const access::Path *path;
      bool owned, lent;
    };
    std::vector<Leaf> leaves;
    for (auto [k, v] : llvm::enumerate(ret.getOperands())) {
      const sema::Param *p =
          k < first ? nullptr : &sig.params[through[k - first]];
      if (p && (p->spec || gen.isFrame(p->type)))
        continue;
      const Held &its = in(v.getType());
      for (const access::Path &path : its.all)
        if (!sealedHere(v.getType(), path))
          leaves.push_back({nodeOf(v, path), k, &path,
                            !llvm::is_contained(its.shared, path),
                            p ? mayKeepOthers(*p) : true});
    }
    // Nor does it keep a slice that it only borrows, unless its type says so.
    for (auto [q, v] : llvm::zip(sig.params, body.getArguments())) {
      if (q.spec || !inElements(q))
        continue;
      const Node given = nodeOf(v, {});
      for (const Leaf &x : leaves) {
        const sema::Param *p =
            x.arg < first ? nullptr : &sig.params[through[x.arg - first]];
        if (p ? p->regions.empty() || p->lender == q.name
              : sig.resultRegions.empty() || sig.resultLender == q.name ||
                    llvm::is_contained(sig.moreLenders, q.name))
          continue;
        if (viewsStorage(elements[x.node]) != viewsStorage(elements[given]) ||
            !mayBeOne(x.node, given, ret, /*given=*/false))
          continue;
        const std::string &region = p ? p->regions[0] : sig.resultRegions[0];
        gen.failAt(code, ret.getLoc(),
                   cat("'", sig.name, "' ",
                       p ? cat("stores in '", p->name, "'") : "returns",
                       " a value borrowed from '", q.name,
                       "', whose elements may borrow from the region '", region,
                       "', but not itself; if it does, say so, as in '(",
                       q.name, " : borrowed(", region, ") ",
                       gen.typeName(q.type), ")'"));
        return false;
      }
    }
    const bool fresh = gen.lendsFresh(sig);
    auto named = [&](size_t k) {
      return k < first ? std::string("its result")
                       : cat("'", sig.params[through[k - first]].name, "'");
    };
    for (size_t i = 0; i < leaves.size(); ++i)
      for (size_t j = i + 1; j < leaves.size(); ++j) {
        const Leaf &x = leaves[i], &y = leaves[j];
        if (!(x.owned || y.owned) || (!x.owned && x.lent) ||
            (!y.owned && y.lent) ||
            (x.arg != y.arg && fresh && (x.arg < first || y.arg < first)) ||
            viewsStorage(elements[x.node]) != viewsStorage(elements[y.node]))
          continue;
        // The fields of one record were asked of where it was made.
        if (x.arg == y.arg && x.path->size() == y.path->size() &&
            std::equal(x.path->begin(), x.path->end() - 1, y.path->begin()))
          continue;
        if (!mayBeOne(x.node, y.node, ret, /*given=*/false))
          continue;
        const std::string what =
            x.arg == y.arg ? cat("two values with one owner in ", named(x.arg))
                           : cat(named(x.arg), " and ", named(y.arg));
        Value s = sliceAt(ret.getOperand(x.arg), *x.path),
              t = sliceAt(ret.getOperand(y.arg), *y.path);
        Value a = s ? Gen::storageBuffer(s) : Value(),
              b = t ? Gen::storageBuffer(t) : Value();
        if (a && b && Gen::sameStorage(a, b)) {
          gen.b_.setInsertionPoint(ret);
          gen.apartGoal(ret.getLoc(), s, t,
                        cat("what '", sig.name, "' leaves in ", what,
                            " does not overlap"),
                        "");
          continue;
        }
        gen.failAt(code, ret.getLoc(),
                   cat("'", sig.name, "' may leave one buffer in ", what,
                       ", and callers take what has one owner to be apart from "
                       "all else: give up one of them"));
        return false;
      }
    return true;
  }

  bool run(const syntax::Node &code, const sema::FuncSig &sig,
           mlir::Region &body) {
    if (!find(sig, body))
      return true;
    std::map<Node, std::vector<std::pair<Node, Reach>>> views;
    for (Node n = 0; n < reaches.size(); ++n)
      for (const Reach &r : reaches[n])
        views[r.memory].emplace_back(n, r);
    trace(body);
    expose();
    mlir::OpBuilder::InsertionGuard asks(gen.b_);
    for (mlir::func::CallOp call : calls)
      if (!checkApart(code, call))
        return false;
    for (const Taken &taken : takers)
      if (!checkTakenOver(code, sig, body, taken))
        return false;
    for (ViewOp view : overTyped)
      if (!checkGone(code, sig, body, view))
        return false;
    if (!checkOwners(code, sig, body))
      return false;
    std::vector<mlir::Operation *> ops;
    body.walk([&](mlir::Operation *op) { ops.push_back(op); });
    mlir::OpBuilder::InsertionGuard guard(gen.b_);
    if (!typedViews.empty())
      for (mlir::Operation *op : ops) {
        const std::vector<Write> writes = writesOf(op);
        for (const TypedView &cast : typedViews)
          if (!checkUntouched(code, op, writes, cast))
            return false;
      }
    for (mlir::Operation *op : ops)
      forget(op, views);
    return true;
  }
};

bool Gen::forgetOtherNames(const Node &code, const sema::FuncSig &sig,
                           mlir::func::FuncOp fn) {
  return Views(*this).run(code, sig, fn.getBody());
}

} // namespace pia::irgen
