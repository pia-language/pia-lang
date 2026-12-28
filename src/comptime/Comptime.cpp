#include "comptime/Comptime.h"

#include <array>
#include <cctype>
#include <chrono>
#include <cstring>
#include <deque>
#include <functional>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <vector>

#include "codegen/Codegen.h"
#include "codegen/Lowerings.h"
#include "comptime/Jit.h"
#include "dialect/PiaDialect.h"
#include "irgen/IRGen.h"
#include "meta/Pure.h"
#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/IR/Diagnostics.h"
#include "mlir/IR/MLIRContext.h"
#include "sema/State.h"
#include "syntax/Interfaces.h"
#include "llvm/Support/Error.h"

#include "support/Cat.h"
#include <sys/mman.h>

namespace pia::comptime {

using meta::Interpreter;
using meta::MetaError;
using meta::MetaInt;
using meta::ValuePtr;
using syntax::Node;
using syntax::NodeKind;
using syntax::NodePtr;
using K = meta::Value::Kind;

namespace {

uint64_t nowNs() {
  return static_cast<uint64_t>(
      std::chrono::duration_cast<std::chrono::nanoseconds>(
          std::chrono::steady_clock::now().time_since_epoch())
          .count());
}

MetaInt toMeta(const llvm::APInt &a) {
  llvm::APInt w = a.sextOrTrunc(128);
  const uint64_t *words = w.getRawData();
  return static_cast<MetaInt>((static_cast<unsigned __int128>(words[1]) << 64) |
                              words[0]);
}

// A value that crosses between a metaprogram and compiled code, and how
// the C entry point takes it (docs/codegen.md, "C ABI"): an integer of a
// range, stored in `bytes` bytes; a bool; a slice (data, length) or an
// array (data) of those, from a list or a string; a record, as its
// fields, from a list of them; or, for a mutable slice, the arena.
struct Shape {
  enum class Kind { Int, Bool, Slice, Array, Record, Arena } kind = Kind::Int;
  MetaInt lo = 0, hi = 0;
  unsigned bytes = 0;
  bool isSigned = false;
  std::vector<Shape> parts;       // the element, or the record's fields
  std::vector<std::string> names; // the record's fields
  std::string record;             // the record's name
  uint64_t length = 0;            // an array's

  bool scalar() const { return kind == Kind::Int || kind == Kind::Bool; }

  // Its size and alignment in C, for a scalar or a record of scalars:
  // each field at its natural offset.
  size_t size() const {
    if (scalar())
      return bytes;
    size_t at = 0;
    for (const Shape &f : parts)
      at = (at + f.align() - 1) / f.align() * f.align() + f.size();
    return (at + align() - 1) / align() * align();
  }
  size_t align() const {
    if (scalar())
      return bytes;
    size_t a = 1;
    for (const Shape &f : parts)
      a = std::max(a, f.align());
    return a;
  }

  std::string spelling() const {
    switch (kind) {
    case Kind::Bool:
      return "bool";
    case Kind::Slice:
      return cat("[", parts[0].spelling(), "]");
    case Kind::Arena:
      return cat("mutable [", parts[0].spelling(), "]");
    case Kind::Array:
      return cat("[", parts[0].spelling(), "; ", length, "]");
    case Kind::Record:
      return record;
    case Kind::Int:
      break;
    }
    for (unsigned bits : {8u, 16u, 32u, 64u}) {
      MetaInt top = (MetaInt(1) << bits) - 1, half = MetaInt(1) << (bits - 1);
      if (lo == 0 && hi == top)
        return cat("u", bits);
      if (lo == -half && hi == half - 1)
        return cat("i", bits);
    }
    return cat("int{", meta::decimal(lo), "..", meta::decimal(hi), "}");
  }
};

std::string typeText(mlir::Type t);

// The shape of a parameter or result of type `t`, or why it cannot cross.
std::optional<Shape> shapeOf(mlir::Type t, bool isMutable, std::string &why) {
  Shape c;
  if (t.isInteger(1)) {
    c.kind = Shape::Kind::Bool;
    c.bytes = 1;
    return c;
  }
  if (auto it = mlir::dyn_cast<IntType>(t)) {
    c.lo = toMeta(it.getLo());
    c.hi = toMeta(it.getHi());
    c.bytes = it.getStorageWidth() / 8;
    c.isSigned = it.isSigned();
    return c;
  }
  if (auto r = mlir::dyn_cast<RecordType>(t)) {
    c.kind = Shape::Kind::Record;
    c.record = r.getName().str();
    for (unsigned i = 0; i < r.getFieldTypes().size(); ++i) {
      if (r.isSpecField(i))
        continue;
      std::optional<Shape> f = shapeOf(r.getFieldTypes()[i], false, why);
      if (!f)
        return std::nullopt;
      if (!f->scalar() && f->kind != Shape::Kind::Record) {
        why = cat("the record ", c.record, " holds ", f->spelling(),
                  ", and only records of integers, bools and records cross");
        return std::nullopt;
      }
      c.parts.push_back(*f);
      c.names.push_back(r.getFieldNames()[i].str());
    }
    return c;
  }
  if (mlir::isa<SliceType, ArrayType>(t)) {
    mlir::Type e = mlir::isa<SliceType>(t)
                       ? mlir::cast<SliceType>(t).getElementType()
                       : mlir::cast<ArrayType>(t).getElementType();
    std::optional<Shape> el = shapeOf(e, false, why);
    if (!el)
      return std::nullopt;
    if (!el->scalar()) {
      why = cat("a buffer of ", el->spelling(),
                " is passed as one buffer per field, which does not cross yet");
      return std::nullopt;
    }
    c.parts.push_back(*el);
    if (auto a = mlir::dyn_cast<ArrayType>(t)) {
      c.kind = Shape::Kind::Array;
      c.length = a.getLength();
    } else {
      c.kind = isMutable ? Shape::Kind::Arena : Shape::Kind::Slice;
    }
    return c;
  }
  why = cat(typeText(t), " does not cross between a metaprogram and compiled "
                         "code: integers, bool, slices, arrays and records of "
                         "them do");
  return std::nullopt;
}

std::string typeText(mlir::Type t) {
  std::string s;
  llvm::raw_string_ostream os(s);
  t.print(os);
  return s;
}

const Node &bodyOf(const Node &item) { return *item.kids[3]; }

// The name codegen gives a function's entry point, as its cName does: an
// imported function's definition, `M.f`, is `M_f`.
std::string entryName(const std::string &name) {
  std::string out;
  bool gap = false;
  for (char c : name) {
    if (c == '\'') {
      out += "_prime";
    } else if (std::isalnum(static_cast<unsigned char>(c)) || c == '_') {
      if (gap)
        out += '_';
      gap = false;
      out += c;
    } else {
      gap = true;
    }
  }
  return out;
}

bool isImported(const Node &item) {
  return item.flags.find("import") != std::string::npos;
}

bool isLemma(const Node &item) {
  return item.flags.find("lemma") != std::string::npos;
}

bool isExtern(const Node &item) {
  const Node &b = bodyOf(item);
  return b.kind == NodeKind::Apply && !b.kids.empty() &&
         b.kids[0]->kind == NodeKind::Name && b.kids[0]->text == "extern";
}

void visit(const Node &n, const std::function<void(const Node &)> &f) {
  f(n);
  for (const NodePtr &k : n.kids)
    visit(*k, f);
}

// What one compiled root reaches, and what it needs before a call.
struct Callee {
  std::string symbol; // the function's C entry point
  std::vector<std::string> params;
  std::vector<Shape> paramTypes;
  // Its result, or none for unit.
  std::optional<Shape> result;
  // The function as expanded, whose contracts are checked at each call.
  NodePtr item;
  // `costs iterations` and `costs calls`, when stated.
  const Node *iterations = nullptr;
  const Node *calls = nullptr;
  // The calls it makes when nothing it reaches loops or recurses, so its
  // cost needs no clause.
  std::optional<uint64_t> staticCalls;
};

struct Compiled {
  std::unique_ptr<mlir::MLIRContext> ctx;
  std::unique_ptr<HostCode> code;
  // The callee's packed entry point, in `code`.
  void (*entry)(void **) = nullptr;
  Callee callee;
  // The spec functions its contract reaches, expanded, by name. Codegen
  // erases them, so a clause that calls one evaluates its body.
  std::multimap<std::string, NodePtr> specs;
};

class Host {
public:
  explicit Host(Options options) : options_(std::move(options)) {
    options_.meta.comptime = {};
    options_.meta.stats = nullptr;
    options_.verify.only.clear();
    arenaBytes_ = static_cast<size_t>(options_.memoryMiB) << 20;
  }

  ValuePtr call(Interpreter &in, const Node &fn,
                const std::vector<ValuePtr> &args, meta::CompileCost &cost) {
    const std::string &name = fn.text;
    auto found = compiled_.find(name);
    if (found == compiled_.end()) {
      if (building_.count(name))
        throw MetaError{in.site(), cat("'", name,
                                       "' is called at compile time while "
                                       "it is being compiled")};
      building_.insert(name);
      uint64_t start = nowNs();
      std::string error;
      bool cached = false;
      std::unique_ptr<Compiled> c = build(in, name, error, cached);
      cost.ns += nowNs() - start;
      cost.built += c != nullptr;
      cost.cached += c && cached;
      building_.erase(name);
      if (!c)
        throw MetaError{in.site(), error};
      found = compiled_.emplace(name, std::move(c)).first;
    }
    return run(in, *found->second, args, cost);
  }

private:
  // The ordinary function `name` of the current pass, or null.
  static const Node *itemNamed(const Interpreter &in, const std::string &name) {
    for (const Node *item : in.listing())
      if (item->kind == NodeKind::LetItem && item->text == name &&
          item->flags.find("meta") == std::string::npos)
        return item;
    return nullptr;
  }

  // The C arguments of one call, each in memory the packed entry point
  // reads it from: scalars in slots, buffers' elements beside them.
  struct CArgs {
    std::deque<std::array<unsigned char, 16>> slots;
    std::deque<std::vector<unsigned char>> buffers;
    std::vector<void *> packed;

    unsigned char *slot() {
      slots.emplace_back();
      slots.back().fill(0);
      packed.push_back(slots.back().data());
      return slots.back().data();
    }
    void pointer(void *p) { std::memcpy(slot(), &p, sizeof p); }
  };

  // Writes the scalar `v` of shape `t` at `at`, or says why it does not
  // fit.
  static bool writeScalar(const Shape &t, const ValuePtr &v,
                          unsigned char *at) {
    if (t.kind == Shape::Kind::Bool) {
      if (v->kind != K::Bool)
        return false;
      at[0] = v->b ? 1 : 0;
      return true;
    }
    if (v->kind != K::Int || v->i < t.lo || v->i > t.hi)
      return false;
    MetaInt x = v->i;
    std::memcpy(at, &x, t.bytes); // little endian, as every target Pia has
    return true;
  }

  static ValuePtr readScalar(const Shape &t, const unsigned char *at) {
    if (t.kind == Shape::Kind::Bool)
      return Interpreter::boolValue((at[0] & 1) != 0);
    uint64_t u = 0;
    std::memcpy(&u, at, t.bytes);
    unsigned bits = t.bytes * 8;
    if (!t.isSigned)
      return Interpreter::intValue(static_cast<MetaInt>(u));
    int64_t v = bits == 64
                    ? static_cast<int64_t>(u)
                    : static_cast<int64_t>(u << (64 - bits)) >> (64 - bits);
    return Interpreter::intValue(v);
  }

  // A string or embedded bytes as the list of their bytes, so a `[u8]`
  // takes either.
  static ValuePtr asList(const ValuePtr &v) {
    if (v->kind != K::Str && v->kind != K::Bytes)
      return v;
    meta::Value l;
    l.kind = K::List;
    if (v->kind == K::Str)
      for (unsigned char c : v->s)
        l.list.push_back(Interpreter::intValue(c));
    else
      for (uint8_t c : *v->bytes)
        l.list.push_back(Interpreter::intValue(c));
    return std::make_shared<const meta::Value>(std::move(l));
  }

  // Lays out a record's fields at their C offsets in `out`.
  static bool writeRecord(const Shape &t, const ValuePtr &v,
                          unsigned char *out) {
    if (v->kind != K::List || v->list.size() != t.parts.size())
      return false;
    size_t at = 0;
    for (size_t i = 0; i < t.parts.size(); ++i) {
      const Shape &f = t.parts[i];
      at = (at + f.align() - 1) / f.align() * f.align();
      bool ok = f.scalar() ? writeScalar(f, v->list[i], out + at)
                           : writeRecord(f, v->list[i], out + at);
      if (!ok)
        return false;
      at += f.size();
    }
    return true;
  }

  static ValuePtr readRecord(const Shape &t, const unsigned char *in) {
    meta::Value l;
    l.kind = K::List;
    size_t at = 0;
    for (const Shape &f : t.parts) {
      at = (at + f.align() - 1) / f.align() * f.align();
      l.list.push_back(f.scalar() ? readScalar(f, in + at)
                                  : readRecord(f, in + at));
      at += f.size();
    }
    return std::make_shared<const meta::Value>(std::move(l));
  }

  // Appends the C arguments for `v`, of shape `t`; false when it does not
  // fit. A record is passed as its fields, a slice as its data and length,
  // an array as its data, and the arena as `arena`'s memory and length.
  bool pass(const Shape &t, const ValuePtr &v, CArgs &c) {
    switch (t.kind) {
    case Shape::Kind::Int:
    case Shape::Kind::Bool:
      return writeScalar(t, v, c.slot());
    case Shape::Kind::Record:
      if (v->kind != K::List || v->list.size() != t.parts.size())
        return false;
      for (size_t i = 0; i < t.parts.size(); ++i)
        if (!pass(t.parts[i], v->list[i], c))
          return false;
      return true;
    case Shape::Kind::Slice:
    case Shape::Kind::Array: {
      ValuePtr l = asList(v);
      if (l->kind != K::List ||
          (t.kind == Shape::Kind::Array && l->list.size() != t.length))
        return false;
      const Shape &e = t.parts[0];
      c.buffers.emplace_back(std::max<size_t>(1, l->list.size() * e.bytes));
      unsigned char *data = c.buffers.back().data();
      for (size_t i = 0; i < l->list.size(); ++i)
        if (!writeScalar(e, l->list[i], data + i * e.bytes))
          return false;
      c.pointer(data);
      if (t.kind == Shape::Kind::Slice) {
        uint64_t n = l->list.size();
        std::memcpy(c.slot(), &n, sizeof n);
      }
      return true;
    }
    case Shape::Kind::Arena: {
      if (v->kind != K::Arena)
        return false;
      c.pointer(arena_);
      uint64_t n = arenaBytes_ / t.parts[0].bytes;
      std::memcpy(c.slot(), &n, sizeof n);
      return true;
    }
    }
    return false;
  }

  // A fresh arena for one call (ADR 0097, section 3): fresh zero pages, so
  // a call cannot see what an earlier one left, and nothing outlives it.
  struct ArenaScope {
    Host &host;
    explicit ArenaScope(Host &h, bool needed) : host(h) {
      if (!needed)
        return;
      void *p = mmap(nullptr, host.arenaBytes_, PROT_READ | PROT_WRITE,
                     MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
      host.arena_ = p == MAP_FAILED ? nullptr : p;
    }
    ~ArenaScope() {
      if (host.arena_)
        munmap(host.arena_, host.arenaBytes_);
      host.arena_ = nullptr;
    }
  };

  // The value of a spec function at known arguments. Each call takes a step
  // of the expansion's budget, so recursion ends.
  static ValuePtr evalSpec(Interpreter &in, const Node &spec,
                           const std::vector<ValuePtr> &args,
                           const meta::PureCall &call, unsigned &depth) {
    constexpr unsigned kMaxDepth = 1000;
    const Node &params = *spec.kids[0];
    if (args.size() != params.kids.size())
      throw meta::PureUnknown{cat("it calls '", spec.text, "' partially")};
    if (depth >= kMaxDepth)
      throw meta::PureUnknown{cat("'", spec.text, "' recurses more than ",
                                  kMaxDepth, " calls deep")};
    in.charge(1, cat("the call of '", spec.text, "' in a contract"));
    std::map<std::string, ValuePtr> vars;
    for (size_t i = 0; i < args.size(); ++i)
      vars[params.kids[i]->text] = args[i];
    struct Deeper {
      unsigned &depth;
      explicit Deeper(unsigned &d) : depth(d) { ++depth; }
      ~Deeper() { --depth; }
    } deeper(depth);
    // Outside its precondition it promises nothing.
    for (const NodePtr &k : spec.kids[2]->kids) {
      if (k->kind != NodeKind::Requires)
        continue;
      ValuePtr holds = meta::evalPure(*k->kids[0], vars, call);
      if (holds->kind != K::Bool || !holds->b)
        throw meta::PureUnknown{
            cat("it calls '", spec.text, "' outside its precondition")};
    }
    return meta::evalPure(bodyOf(spec), vars, call);
  }

  ValuePtr run(Interpreter &in, Compiled &c, const std::vector<ValuePtr> &args,
               meta::CompileCost &cost) {
    const Callee &f = c.callee;
    const std::string &name = f.item->text;
    std::map<std::string, ValuePtr> vars;
    bool usesArena = false;
    for (size_t i = 0; i < args.size(); ++i) {
      const Shape &t = f.paramTypes[i];
      ValuePtr a = asList(args[i]);
      if (t.kind == Shape::Kind::Arena) {
        usesArena = true;
        if (a->kind != K::Arena)
          throw MetaError{in.site(), cat("'", name, "' takes ", f.params[i],
                                         " : ", t.spelling(),
                                         ", which only 'arena', the "
                                         "expansion's memory, is passed for")};
        meta::Value n;
        n.kind = K::Arena;
        n.i = static_cast<MetaInt>(arenaBytes_ / t.parts[0].bytes);
        a = std::make_shared<const meta::Value>(std::move(n));
      }
      vars[f.params[i]] = a;
      if (t.kind == Shape::Kind::Record && a->kind == K::List &&
          a->list.size() == t.parts.size())
        for (size_t k = 0; k < t.parts.size(); ++k)
          vars[cat(f.params[i], ".", t.names[k])] = a->list[k];
    }

    // A call inside a contract runs compiled too, and a spec function,
    // which has no code, is evaluated as the contract is (#2282).
    unsigned depth = 0;
    meta::PureCall nested = [&](const std::string &callee,
                                const std::vector<ValuePtr> &xs) {
      if (auto spec = c.specs.find(callee); spec != c.specs.end()) {
        if (c.specs.count(callee) > 1)
          throw meta::PureUnknown{
              cat("it calls '", callee, "', which is overloaded")};
        return evalSpec(in, *spec->second, xs, nested, depth);
      }
      const Node *item = itemNamed(in, callee);
      if (!item || !Interpreter::isOrdinaryFunction(*item))
        throw meta::PureUnknown{cat("it calls '", callee,
                                    "', which is not an ordinary function of "
                                    "the program")};
      if (xs.size() != item->kids[0]->kids.size())
        throw meta::PureUnknown{cat("it calls '", callee, "' partially")};
      return call(in, *item, xs, cost);
    };
    auto pure = [&](const Node &e, const std::string &what) {
      try {
        return meta::evalPure(e, vars, nested);
      } catch (const meta::PureUnknown &u) {
        throw MetaError{in.site(),
                        cat(what, " of '", name,
                            "' has no value at compile time: ", u.why)};
      }
    };

    // The arguments are converted first, so a type error is reported as
    // one rather than as a precondition that has no value.
    ArenaScope scope(*this, usesArena);
    if (usesArena && !arena_)
      throw MetaError{in.site(),
                      cat("cannot map the arena of ", arenaBytes_ >> 20,
                          " MiB (--meta-memory) for '", name, "'")};
    CArgs cargs;
    for (size_t i = 0; i < args.size(); ++i)
      if (!pass(f.paramTypes[i], args[i], cargs))
        throw MetaError{in.site(),
                        cat("'", name, "' takes ", f.params[i], " : ",
                            f.paramTypes[i].spelling(), ", which ",
                            describe(args[i]), " is not")};

    for (const NodePtr &k : f.item->kids[2]->kids) {
      if (k->kind != NodeKind::Requires)
        continue;
      ValuePtr holds = pure(*k->kids[0], "the precondition");
      if (holds->kind != K::Bool || !holds->b)
        throw MetaError{in.site(),
                        cat("'", name, "' is called with ", listArgs(f, args),
                            ", where its precondition at line ", k->loc.line,
                            " does not hold")};
    }

    // The bound is charged before anything runs, so a call that could
    // exceed the budget fails here, with the bound (ADR 0097, section 2).
    uint64_t charge = 1;
    auto addBound = [&](const Node *bound, const std::string &counter) {
      ValuePtr v = pure(*bound, cat("the bound 'costs ", counter, "'"));
      if (v->kind != K::Int || v->i < 0)
        throw MetaError{in.site(), cat("the bound 'costs ", counter, "' of '",
                                       name, "' is not a count")};
      if (v->i > static_cast<MetaInt>(Interpreter::kStepBudget))
        charge += Interpreter::kStepBudget + 1;
      else
        charge += static_cast<uint64_t>(v->i);
    };
    if (f.iterations)
      addBound(f.iterations, "iterations");
    if (f.calls)
      addBound(f.calls, "calls");
    else if (f.staticCalls)
      charge += *f.staticCalls;
    in.charge(charge, cat("the call of '", name, "' at ", listArgs(f, args),
                          ", by its cost bound,"));

    // A scalar result, or a record that flattens to one, comes back in the
    // result slot; any other record through a pointer, the last argument.
    // An array result is an output buffer after the parameters, which
    // codegen makes of it (src/codegen/ArrayResults.cpp).
    std::vector<unsigned char> out;
    unsigned char *resultSlot = nullptr;
    if (f.result) {
      const Shape &r = *f.result;
      if (r.kind == Shape::Kind::Array) {
        out.assign(std::max<size_t>(1, r.length * r.parts[0].bytes), 0);
        cargs.pointer(out.data());
      } else if (r.scalar() || flatOne(r)) {
        resultSlot = cargs.slot();
      } else {
        out.assign(std::max<size_t>(1, r.size()), 0);
        cargs.pointer(out.data());
      }
    }
    c.entry(cargs.packed.data());
    if (!f.result)
      return std::make_shared<const meta::Value>();
    const Shape &r = *f.result;
    if (r.scalar())
      return readScalar(r, resultSlot);
    if (resultSlot)
      return readScalar(*leafOf(r), resultSlot);
    if (r.kind == Shape::Kind::Array) {
      meta::Value l;
      l.kind = K::List;
      const Shape &e = r.parts[0];
      for (uint64_t i = 0; i < r.length; ++i)
        l.list.push_back(readScalar(e, out.data() + i * e.bytes));
      return std::make_shared<const meta::Value>(std::move(l));
    }
    return readRecord(r, out.data());
  }

  // A record of one scalar, at any depth, is returned as that scalar
  // (docs/codegen.md, "C ABI").
  static const Shape *leafOf(const Shape &t) {
    if (t.scalar())
      return &t;
    if (t.kind == Shape::Kind::Record && t.parts.size() == 1)
      return leafOf(t.parts[0]);
    return nullptr;
  }
  static bool flatOne(const Shape &t) {
    return t.kind == Shape::Kind::Record && leafOf(t);
  }

  static std::string describe(const ValuePtr &v) {
    switch (v->kind) {
    case K::Int:
      return meta::decimal(v->i);
    case K::Bool:
      return v->b ? "true" : "false";
    case K::List: {
      std::string s = "[";
      for (size_t i = 0; i < v->list.size(); ++i) {
        if (i == 8) {
          s += "; ...";
          break;
        }
        s += (i ? "; " : "") + describe(v->list[i]);
      }
      return cat(s, "]");
    }
    case K::Str:
      return cat("\"", v->s, "\"");
    default:
      return Interpreter::kindName(v->kind);
    }
  }

  static std::string listArgs(const Callee &f,
                              const std::vector<ValuePtr> &args) {
    std::string s;
    for (size_t i = 0; i < args.size(); ++i)
      s += cat((i ? ", " : ""), f.params[i], " = ", describe(args[i]));
    return s;
  }

  // Compiles `root` and what it reaches, or says why it cannot be called
  // at compile time.
  std::unique_ptr<Compiled> build(const Interpreter &in,
                                  const std::string &root, std::string &error,
                                  bool &cached) {
    auto fail = [&](std::string why) {
      error = std::move(why);
      return nullptr;
    };
    // An imported function whose module's artifact carries its definition
    // for compile-time calls (`@comptime`) runs that definition, with the
    // module's items it reaches, in place of its declaration.
    std::map<std::string, const Node *> carried;
    std::map<std::string, std::string> moduleOf;
    for (const auto &[module, defs] : syntax::comptimeDefinitions())
      for (const NodePtr &d : defs) {
        carried.emplace(d->text, d.get());
        moduleOf[d->text] = module;
      }
    auto replaced = [&](const Node &item) {
      return item.kind == NodeKind::LetItem && isImported(item) &&
             carried.count(item.text);
    };

    // A name's overloads are all walked.
    std::multimap<std::string, const Node *> lets;
    for (const Node *item : in.listing())
      if (item->kind == NodeKind::LetItem && !replaced(*item))
        lets.emplace(item->text, item);
    for (const auto &[name, d] : carried)
      if (!lets.count(name) || replaced(*lets.find(name)->second))
        lets.emplace(name, d);

    // Everything the root's code and contracts name, transitively: the
    // functions, constants, spec functions and lemmas its proof needs. The
    // imported definitions all stay (below), so what they name does too: an
    // imported type says nothing of where it came from (#1718).
    auto stays = [](const Node &item) {
      return item.kind == NodeKind::LetItem &&
             item.flags.find("from:") != std::string::npos;
    };
    std::set<std::string> keep;
    std::vector<std::string> work = {root};
    for (const auto &[name, item] : lets)
      if (stays(*item)) {
        // A static's type, which only its name may give.
        if (sema::isImportedStatic(*item))
          work.push_back(name.substr(0, name.rfind('.')));
        visit(*item, [&](const Node &x) {
          if (x.kind == NodeKind::TypeName || x.kind == NodeKind::TypeInst)
            for (auto [t, to] = lets.equal_range(x.text); t != to; ++t)
              if (!stays(*t->second))
                work.push_back(x.text);
        });
      }
    // The file's own theories and models stay too, so what they name does,
    // such as the type a model gives a sort (#1847).
    for (const Node *item : in.listing())
      if ((item->kind == NodeKind::Theory && item->flags != "call") ||
          item->kind == NodeKind::Model)
        visit(*item, [&](const Node &x) {
          if ((x.kind == NodeKind::Name || x.kind == NodeKind::TypeName ||
               x.kind == NodeKind::TypeInst) &&
              lets.count(x.text))
            work.push_back(x.text);
        });
    std::multimap<std::string, const Node *> listed;
    for (const Node *item : in.listing())
      if (item->kind == NodeKind::Interface)
        for (const NodePtr &entry : item->kids)
          if (entry->kind == NodeKind::SigVal)
            listed.emplace(entry->text, entry.get());
    while (!work.empty()) {
      std::string n = work.back();
      work.pop_back();
      if (!keep.insert(n).second)
        continue;
      auto reach = [&](const Node &x) {
        if ((x.kind == NodeKind::Name || x.kind == NodeKind::TypeName ||
             x.kind == NodeKind::TypeInst) &&
            lets.contains(x.text) && !keep.contains(x.text))
          work.push_back(x.text);
      };
      auto [from, to] = lets.equal_range(n);
      for (auto it = from; it != to; ++it)
        visit(*it->second, reach);
      // A definition that states no contract takes its interface's (ADR
      // 0077), so what the interface's names is needed too.
      auto [entry, last] = listed.equal_range(n);
      for (; entry != last; ++entry)
        visit(*entry->second, reach);
    }

    // The program without its expansions, and with only the `let`s the
    // root needs, expanded and generated on its own.
    auto program = syntax::makeNode(NodeKind::Program, in.site());
    std::set<std::string> placed;
    for (const Node *item : in.listing()) {
      if (item->kind == NodeKind::ExprItem ||
          (item->kind == NodeKind::Theory && item->flags == "call"))
        continue;
      // A carried definition goes where the declaration it replaces was,
      // and with it the rest of its module's that the root reaches.
      if (replaced(*item)) {
        const std::string &module = moduleOf[item->text];
        if (placed.insert(module).second)
          for (const NodePtr &d : syntax::comptimeDefinitions()[module])
            if (keep.count(d->text))
              program->add(syntax::clone(*d));
        continue;
      }
      // Imported definitions stay: a generic body's concept requirements,
      // such as an allocator's `alloc`, are found by type, not by name.
      if (item->kind == NodeKind::LetItem &&
          item->flags.find("meta") == std::string::npos && !stays(*item) &&
          !keep.count(item->text))
        continue;
      program->add(syntax::clone(*item));
    }
    syntax::Diagnostics diags;
    meta::expand(*program, diags, options_.meta);
    if (!diags.hasErrors())
      syntax::inheritInterfaceContracts(*program, diags);
    if (diags.hasErrors())
      return fail(firstError(root, diags));
    // This program is a part of the module, so it claims no interface: what
    // one lists may not be here, or not be expanded yet (#2275). The whole
    // module is checked against them when it is generated.
    std::erase_if(program->kids, [](const NodePtr &item) {
      return item->kind == NodeKind::Interface;
    });
    for (const NodePtr &item : program->kids)
      if (item->kind == NodeKind::ModuleHeader && item->kids.size() > 1)
        item->kids[1]->kids.clear();

    // The code it runs: its body's calls, transitively, not its contracts'
    // and not a lemma's, which is a fact and compiles to nothing.
    // A call of an overloaded name may run any of its overloads.
    std::multimap<std::string, const Node *> expanded;
    for (const NodePtr &item : program->kids)
      if (item->kind == NodeKind::LetItem)
        expanded.emplace(item->text, item.get());
    auto rootItem = expanded.find(root);
    if (rootItem == expanded.end())
      return fail(cat("'", root, "' is not a function of the program"));
    auto bodies = [&](const std::string &n,
                      const std::function<void(const Node &)> &fn) {
      auto [from, to] = expanded.equal_range(n);
      for (auto it = from; it != to; ++it)
        visit(bodyOf(*it->second), fn);
    };
    std::map<std::string, std::set<std::string>> callsOf;
    std::vector<std::string> code;
    std::set<std::string> seen;
    work = {root};
    while (!work.empty()) {
      std::string n = work.back();
      work.pop_back();
      if (!seen.insert(n).second)
        continue;
      code.push_back(n);
      auto [from, to] = expanded.equal_range(n);
      for (auto it = from; it != to; ++it) {
        // An interface shows a generic function's body, which compiles
        // here; any other imported function is only its signature.
        if (isImported(*it->second))
          return fail(
              reaches(root, n,
                      "imported without its body: its interface shows only its "
                      "signature, and compile-time calls do not link library "
                      "objects yet (ADR 0097)"));
        if (isExtern(*it->second))
          return fail(reaches(root, n,
                              "an extern, and a compile-time call runs only "
                              "proved code (ADR 0097)"));
      }
      std::string bad;
      bodies(n, [&](const Node &x) {
        if (x.kind == NodeKind::Assume && bad.empty())
          bad = cat("an 'assume' at line ", x.loc.line);
        if (x.kind == NodeKind::Apply && x.kids[0]->kind == NodeKind::Name) {
          auto callee = expanded.find(x.kids[0]->text);
          if (callee != expanded.end() && !isLemma(*callee->second) &&
              Interpreter::isOrdinaryFunction(*callee->second)) {
            callsOf[n].insert(callee->first);
            work.push_back(callee->first);
          }
        }
      });
      if (!bad.empty())
        return fail(reaches(root, n,
                            cat("trusted: it has ", bad,
                                ", and a compile-time call runs only proved "
                                "code (ADR 0097)")));
    }

    // Loops and recursion need a stated bound; otherwise the bound is the
    // number of calls, each counted once along every path.
    std::string loopIn, recursive;
    for (const std::string &n : code) {
      bodies(n, [&](const Node &x) {
        if (loopIn.empty() &&
            (x.kind == NodeKind::For || x.kind == NodeKind::While ||
             x.kind == NodeKind::Spread))
          loopIn = n;
      });
      if (recursive.empty() && onCycle(n, callsOf))
        recursive = n;
    }
    Callee f;
    for (const NodePtr &k : rootItem->second->kids[2]->kids)
      if (k->kind == NodeKind::Costs) {
        if (k->text == "iterations")
          f.iterations = k->kids[0].get();
        if (k->text == "calls")
          f.calls = k->kids[0].get();
      }
    bool anyCall = false;
    for (const auto &[n, cs] : callsOf)
      anyCall |= !cs.empty();
    if (!loopIn.empty() && !f.iterations)
      return fail(needsBound(root, loopIn, "loops", "iterations"));
    if (!recursive.empty() && !f.calls)
      return fail(needsBound(root, recursive, "recurses", "calls"));
    if (!loopIn.empty() && anyCall && !f.calls)
      return fail(needsBound(root, loopIn, "loops and calls", "calls"));
    if (loopIn.empty() && recursive.empty()) {
      std::map<std::string, uint64_t> memo;
      std::function<uint64_t(const std::string &)> count =
          [&](const std::string &n) -> uint64_t {
        auto m = memo.find(n);
        if (m != memo.end())
          return m->second;
        uint64_t total = 0;
        bodies(n, [&](const Node &x) {
          if (x.kind == NodeKind::Apply && x.kids[0]->kind == NodeKind::Name &&
              callsOf[n].count(x.kids[0]->text))
            total += 1 + count(x.kids[0]->text);
        });
        return memo[n] = total;
      };
      f.staticCalls = count(root);
    }

    auto c = std::make_unique<Compiled>();
    c->ctx = std::make_unique<mlir::MLIRContext>();
    irgen::loadDialects(*c->ctx);
    codegen::loadDialects(*c->ctx);
    std::string mlirError;
    mlir::ScopedDiagnosticHandler quiet(c->ctx.get(), [&](mlir::Diagnostic &d) {
      if (mlirError.empty())
        mlirError = d.str();
      return mlir::success();
    });
    irgen::Options io;
    io.source = options_.source;
    io.embeds = options_.meta.embeds;
    std::vector<syntax::EmbeddedBlob> embeds;
    io.resolvedEmbeds = &embeds;
    // The imported definitions that stay may use their types' statics (ADR
    // 0120, section 2), such as a heap's, so those are threaded as piac
    // threads them. No compile-time call reaches one: the function that
    // binds it is in the library's object.
    sema::ModuleState state;
    irgen::Options::StaticFootprints footprints;
    if (std::any_of(
            program->kids.begin(), program->kids.end(),
            [](const NodePtr &k) { return sema::isImportedStatic(*k); })) {
      std::vector<std::pair<syntax::SourceLoc, std::string>> errors;
      state = sema::moduleState(*program, {}, /*init=*/nullptr, errors);
      for (auto &[at, message] : errors)
        diags.error(at, message);
      if (diags.hasErrors())
        return fail(firstError(root, diags));
      io.moduleState = &state;
      if (!state.families.empty()) {
        irgen::Options first = io;
        first.collect = &footprints;
        first.resolvedEmbeds = nullptr;
        syntax::Diagnostics ignored;
        irgen::generate(*program, options_.file, *c->ctx, ignored, first);
        footprints.close();
        io.footprints = &footprints;
      }
    }
    mlir::OwningOpRef<mlir::ModuleOp> module =
        irgen::generate(*program, options_.file, *c->ctx, diags, io);
    if (diags.hasErrors())
      return fail(firstError(root, diags));
    if (!module)
      return fail(
          cat("'", root, "' cannot be compiled at compile time: ", mlirError));

    // Its signature, before codegen turns it into machine types.
    auto func = module->lookupSymbol<mlir::func::FuncOp>(root);
    if (!func)
      return fail(cat("'", root,
                      "' is generic or overloaded, and a "
                      "compile-time call takes a function of one signature"));
    f.symbol = root;
    mlir::FunctionType ft = func.getFunctionType();
    const Node &params = *rootItem->second->kids[0];
    if (ft.getNumInputs() != params.kids.size())
      return fail(cat("'", root,
                      "' takes parameters that a compile-time call "
                      "cannot pass yet, such as a function or a type"));
    // A variant is a record of its tag and payloads to codegen, but its
    // tags' numbering is not something a metaprogram should depend on.
    std::set<std::string> variants;
    for (const NodePtr &item : program->kids)
      if (item->kind == NodeKind::LetItem && item->kids.size() > 3 &&
          (item->kids[3]->kind == NodeKind::TypeValue ||
           item->kids[3]->kind == NodeKind::Lambda))
        visit(*item->kids[3], [&](const Node &x) {
          if (x.kind == NodeKind::Variants)
            variants.insert(item->text);
        });
    std::function<const Shape *(const Shape &)> variantIn =
        [&](const Shape &t) -> const Shape * {
      if (t.kind == Shape::Kind::Record &&
          variants.count(t.record.substr(0, t.record.find('<'))))
        return &t;
      for (const Shape &part : t.parts)
        if (const Shape *v = variantIn(part))
          return v;
      return nullptr;
    };
    auto variantWhy = [](const Shape &v) {
      return cat(v.record, " is a variant, and variants do not cross between "
                           "a metaprogram and compiled code yet");
    };
    for (size_t i = 0; i < ft.getNumInputs(); ++i) {
      const Node &p = *params.kids[i];
      // `mutable` among its modifiers: `borrowed mutable [t]`.
      bool isMutable = false;
      if (!p.kids.empty() && p.kids[0]->kind == NodeKind::Annot &&
          !p.kids[0]->kids.empty())
        isMutable =
            p.kids[0]->kids[0]->text.find("mutable") != std::string::npos;
      std::string why;
      std::optional<Shape> t = shapeOf(ft.getInput(i), isMutable, why);
      if (t)
        if (const Shape *v = variantIn(*t)) {
          why = variantWhy(*v);
          t.reset();
        }
      if (!t)
        return fail(cat("'", root, "' takes ", p.text, ", and ", why));
      f.params.push_back(p.text);
      f.paramTypes.push_back(*t);
    }
    if (ft.getNumResults() > 1)
      return fail(cat("'", root, "' returns several values"));
    if (ft.getNumResults() == 1) {
      std::string why;
      std::optional<Shape> result = shapeOf(ft.getResult(0), false, why);
      if (result)
        if (const Shape *v = variantIn(*result)) {
          why = variantWhy(*v);
          result.reset();
        }
      if (result && !result->scalar() && result->kind != Shape::Kind::Record &&
          result->kind != Shape::Kind::Array)
        why = cat("a ", result->spelling(),
                  " result does not cross back to a metaprogram yet: return a "
                  "record, an array or a scalar");
      else if (result)
        f.result = *result;
      if (!f.result)
        return fail(cat("'", root, "' returns a value, and ", why));
    }

    // Proved first: every goal of what it reaches. A carried definition
    // was proved where its module was built, as every import's body is, so
    // only the importer's own functions are proved here.
    verify::Options vo = options_.verify;
    if (mlir::failed(verify::resolveOverloads(*module, vo)))
      return fail(
          cat("'", root, "' cannot be compiled at compile time: ", mlirError));
    std::vector<std::string> own;
    for (const std::string &n : keep)
      if (!carried.count(n) && lets.count(n))
        own.push_back(n);
    // Selecting no function still runs what codegen needs of verifying.
    vo.only = own.empty() ? std::vector<std::string>{" none"} : own;
    for (const verify::Outcome &o : verify::verifyModule(*module, vo)) {
      if (o.status == verify::Status::Proved)
        continue;
      return fail(reaches(
          root, o.function,
          cat(std::string(o.status == verify::Status::Failed
                              ? "not proved"
                              : "not proved (skipped)"),
              ": ", o.where, ": ", o.claim,
              "; a compile-time call runs only proved code (ADR 0097)")));
    }

    // The proved Pia bodies run, never a lowering's MLIR.
    codegen::eraseContracts(*module);
    keepReached(*module, root);
    if (mlir::failed(codegen::lowerToCore(*module)) ||
        mlir::failed(codegen::applyLowerings(*module, /*enabled=*/false)) ||
        mlir::failed(codegen::lowerToLLVM(*module)))
      return fail(
          cat("'", root, "' cannot be compiled at compile time: ", mlirError));
    std::string jitError;
    c->code = cachedHostCode(*module, std::move(embeds),
                             options_.verify.cacheDir, jitError, cached);
    if (!c->code)
      return fail(
          cat("'", root, "' cannot be compiled at compile time: ", jitError));
    // ORC compiles on the first lookup; do it now, so the time counts as
    // compiling.
    llvm::Expected<void (*)(void **)> fn =
        c->code->lookupPacked(entryName(root));
    if (!fn)
      return fail(cat("'", root, "' cannot be compiled at compile time: ",
                      llvm::toString(fn.takeError())));
    c->entry = *fn;
    f.item = syntax::clone(*rootItem->second);
    // The bounds point into the clone.
    f.iterations = f.calls = nullptr;
    for (const NodePtr &k : f.item->kids[2]->kids)
      if (k->kind == NodeKind::Costs) {
        if (k->text == "iterations")
          f.iterations = k->kids[0].get();
        if (k->text == "calls")
          f.calls = k->kids[0].get();
      }
    collectSpecs(*f.item->kids[2], expanded, c->specs);
    c->callee = std::move(f);
    return c;
  }

  // Copies the spec functions with a body that `from` names, transitively.
  static void
  collectSpecs(const Node &from,
               const std::multimap<std::string, const Node *> &expanded,
               std::multimap<std::string, NodePtr> &specs) {
    visit(from, [&](const Node &x) {
      if (x.kind != NodeKind::Name || specs.contains(x.text))
        return;
      std::vector<const Node *> found;
      auto [it, last] = expanded.equal_range(x.text);
      for (; it != last; ++it)
        if (it->second->flags.find("spec") != std::string::npos &&
            it->second->kids.size() > 3)
          found.push_back(it->second);
      for (const Node *spec : found)
        specs.emplace(x.text, syntax::clone(*spec));
      for (const Node *spec : found)
        collectSpecs(*spec, expanded, specs);
    });
  }

  // Drops every function the code of `root` does not reach. An imported
  // generic's instance is generated where a concept needs it, and may call
  // its library's object, which is not linked here.
  static void keepReached(mlir::ModuleOp module, const std::string &root) {
    std::set<std::string> seen;
    std::vector<std::string> work = {root};
    while (!work.empty()) {
      std::string n = work.back();
      work.pop_back();
      if (!seen.insert(n).second)
        continue;
      if (mlir::Operation *op = module.lookupSymbol(n))
        op->walk([&](mlir::Operation *inner) {
          for (mlir::NamedAttribute attr : inner->getAttrs())
            attr.getValue().walk([&](mlir::SymbolRefAttr ref) {
              work.push_back(ref.getRootReference().str());
            });
        });
    }
    for (auto f :
         llvm::make_early_inc_range(module.getOps<mlir::func::FuncOp>()))
      if (!seen.count(f.getSymName().str()))
        f.erase();
  }

  static bool onCycle(const std::string &n,
                      std::map<std::string, std::set<std::string>> &callsOf) {
    std::set<std::string> seen;
    std::vector<std::string> work(callsOf[n].begin(), callsOf[n].end());
    while (!work.empty()) {
      std::string m = work.back();
      work.pop_back();
      if (m == n)
        return true;
      if (!seen.insert(m).second)
        continue;
      for (const std::string &k : callsOf[m])
        work.push_back(k);
    }
    return false;
  }

  // "'f' is called at compile time, but it is <what>", or "but it reaches
  // 'g', which is <what>".
  static std::string reaches(const std::string &root, const std::string &n,
                             const std::string &what) {
    return cat("'", root, "' is called at compile time, but ",
               (n == root ? "it is " : cat("it reaches '", n, "', which is ")),
               what);
  }

  static std::string needsBound(const std::string &root, const std::string &n,
                                const std::string &what,
                                const std::string &counter) {
    return cat("'", root, "' is called at compile time, and ",
               (n == root ? "it " : cat("'", n, "', which it reaches, ")), what,
               ", so it needs a proved bound 'costs ", counter,
               " <= e' to be charged to the expansion's step budget before it "
               "runs (ADR 0097, section 2)");
  }

  static std::string firstError(const std::string &root,
                                const syntax::Diagnostics &diags) {
    const syntax::Diagnostic &d = diags.errors()[0];
    return cat("'", root, "' cannot be compiled at compile time: line ",
               d.loc.line, ": ", d.message);
  }

  Options options_;
  std::map<std::string, std::unique_ptr<Compiled>> compiled_;
  std::set<std::string> building_;
  // The arena of the call running now, mapped for it alone.
  size_t arenaBytes_ = 0;
  void *arena_ = nullptr;
};

} // namespace

meta::ComptimeHost makeHost(Options options) {
  auto host = std::make_shared<Host>(std::move(options));
  meta::ComptimeHost h;
  h.call = [host](Interpreter &in, const Node &fn,
                  const std::vector<ValuePtr> &args, meta::CompileCost &cost) {
    return host->call(in, fn, args, cost);
  };
  return h;
}

} // namespace pia::comptime
