#include "meta/Interpreter.h"

#include "meta/Expand.h"

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <functional>
#include <iterator>
#include <set>
#include <sstream>

#include "meta/Reflect.h"
#include "support/Cat.h"
#include "syntax/Comments.h"

namespace pia::meta {

using syntax::clone;
using syntax::makeNode;
using syntax::Node;
using syntax::NodeKind;
using syntax::NodePtr;
using K = Value::Kind;

namespace {

constexpr uint64_t kFuel = Interpreter::kStepBudget;

ValuePtr make(Value v) { return std::make_shared<const Value>(std::move(v)); }

ValuePtr unitValue() { return make({}); }

// Whether two trees are the same code: kinds, text, flags and children,
// but not where they were written.
bool sameCode(const Node &a, const Node &b) {
  if (a.kind != b.kind || a.text != b.text || a.flags != b.flags ||
      a.kids.size() != b.kids.size())
    return false;
  for (size_t i = 0; i < a.kids.size(); ++i)
    if (!sameCode(*a.kids[i], *b.kids[i]))
      return false;
  return true;
}

uint64_t nowNs() {
  return static_cast<uint64_t>(
      std::chrono::duration_cast<std::chrono::nanoseconds>(
          std::chrono::steady_clock::now().time_since_epoch())
          .count());
}

}  // namespace

bool parseIntLiteral(const std::string &text, MetaInt &v) {
  std::string_view t = text;
  unsigned radix = 10;
  if (t.size() > 2 && t[0] == '0' &&
      (t[1] == 'x' || t[1] == 'X' || t[1] == 'o' || t[1] == 'b')) {
    radix = t[1] == 'o' ? 8 : t[1] == 'b' ? 2 : 16;
    t.remove_prefix(2);
  }
  v = 0;
  for (char c : t) {
    if (syntax::isDigitSeparator(c))
      continue;
    unsigned d;
    if (c >= '0' && c <= '9')
      d = static_cast<unsigned>(c - '0');
    else if (radix == 16 && c >= 'a' && c <= 'f')
      d = static_cast<unsigned>(c - 'a' + 10);
    else if (radix == 16 && c >= 'A' && c <= 'F')
      d = static_cast<unsigned>(c - 'A' + 10);
    else
      break;
    if (d >= radix)
      break;
    if (__builtin_mul_overflow(v, static_cast<MetaInt>(radix), &v) ||
        __builtin_add_overflow(v, static_cast<MetaInt>(d), &v))
      return false;
  }
  return true;
}

std::string decimal(MetaInt v) {
  if (v == 0) return "0";
  bool neg = v < 0;
  // The magnitude, unsigned, so the most negative value has one too.
  unsigned __int128 m = neg ? static_cast<unsigned __int128>(0) - static_cast<unsigned __int128>(v)
                            : static_cast<unsigned __int128>(v);
  std::string s;
  while (m) {
    s.push_back(static_cast<char>('0' + static_cast<int>(m % 10)));
    m /= 10;
  }
  if (neg) s.push_back('-');
  std::reverse(s.begin(), s.end());
  return s;
}

namespace {

ValuePtr strValue(std::string s) {
  Value v;
  v.kind = K::Str;
  v.s = std::move(s);
  return make(std::move(v));
}

ValuePtr listValue(std::vector<ValuePtr> xs) {
  Value v;
  v.kind = K::List;
  v.list = std::move(xs);
  return make(std::move(v));
}

ValuePtr bytesValue(std::shared_ptr<const std::vector<uint8_t>> bs) {
  Value v;
  v.kind = K::Bytes;
  v.bytes = std::move(bs);
  return make(std::move(v));
}

const char *kindName(K k) {
  switch (k) {
    case K::Unit: return "unit";
    case K::Int: return "an integer";
    case K::Bool: return "a bool";
    case K::Str: return "a string";
    case K::Bytes:
      return "an embedded byte array";
    case K::Syntax: return "syntax";
    case K::List: return "a list";
    case K::Closure: case K::Builtin: return "a function";
    case K::Type: return "a type";
    case K::Arena:
      return "the arena";
  }
  return "?";
}

// The builtins metaprograms can call, with their arity (docs/meta.md).
const std::map<std::string, size_t> &metaBuiltins() {
  // A table laid out by hand, in groups.
  // clang-format off
  static const std::map<std::string, size_t> table = {
      {"map", 2},   {"fold", 3},   {"fields", 1},
      {"name", 1},  {"concat", 2}, {"join_literals", 2}, {"length", 1}, {"len", 1},
      {"symbol", 1},
      // Lists, for generators (ADR 0056).
      {"nth", 2},     {"zip", 2},    {"range", 1},
      {"reverse", 1}, {"filter", 2}, {"product", 1},
      // Signatures and substitution, for generators (ADR 0056).
      {"param_types", 1}, {"return_type", 1}, {"range_of", 1},
      {"constructors", 1}, {"subst", 3}, {"subst_after", 3},
      // Theories and concepts, for generators over them (ADR 0093).
      {"members", 1}, {"member_kind", 1}, {"signature", 1}, {"models", 1},
      // Type items, for derives (ADR 0045, step 3).
      {"field_type", 2}, {"variants", 1}, {"attrs", 1},
      {"field_attrs", 2}, {"ctor_attrs", 2}, {"bytes", 1}, {"value", 1},
      // Comments and literate programs (ADR 0029).
      {"listing", 1}, {"comments", 1}, {"doc", 1},   {"text", 1},
      {"style", 1},   {"place", 1},    {"kind", 1},  {"with_doc", 2},
      {"fail", 1}, {"note", 2},
      // `piac --seed=N`, for sampled test cases (ADR 0093, section 4).
      {"test_seed", 1},
      // Tactics (ADR 0036, step 6): a goal and the syntax of its terms.
      {"hypotheses", 1}, {"conclusion", 1}, {"params", 1},
      {"children", 1},   {"op", 1},         {"make_call", 2},
      // A parameter, for a quote to splice into a parameter list (the
      // litmus metaprogram, ADR 0052).
      {"param", 2}, {"access", 1}, {"ownership", 1},
      // Pia.Live, in the REPL only (ADR 0031).
      {"redefine", 1},
      // Types, in type-level metaprograms (ADR 0035).
      {"size_of", 1}, {"type_kind", 1}, {"element", 1}, {"type_named", 1},
      {"field_types", 1}, {"type_args", 1}, {"target_value", 1},
      // The core builtins that operators expand to, so a `where`
      // predicate, which is expanded code, can run (ADR 0035).
      {"eq", 2}, {"ne", 2}, {"lt", 2}, {"gt", 2}, {"le", 2}, {"ge", 2},
      {"add", 2}, {"sub", 2}, {"mul", 2}, {"div", 2}, {"rem", 2},
      {"and", 2}, {"or", 2}, {"implies", 2}, {"iff", 2},
  };
  // clang-format on
  return table;
}

// The type item a `type_decl` value holds: `let name = type ...`.
const Node *typeItem(const Value &v) {
  if (v.kind != K::Syntax || !v.syntax) return nullptr;
  const Node &n = *v.syntax;
  if (n.kind == NodeKind::LetItem && n.kids.size() > 3 &&
      n.kids[3]->kind == NodeKind::TypeValue)
    return &n;
  return nullptr;
}

void collectTypeNames(const Node &n, std::vector<std::string> &out) {
  if (n.kind == NodeKind::TypeName) out.push_back(n.text);
  for (const NodePtr &k : n.kids) collectTypeNames(*k, out);
}

// Whether `n` holds an operator not yet expanded to a builtin call.
bool hasBinary(const Node &n) {
  if (n.kind == NodeKind::Binary)
    return true;
  for (const NodePtr &k : n.kids)
    if (hasBinary(*k))
      return true;
  return false;
}

// Whether `n` holds a call of a core builtin that an operator expanded to.
bool hasPreludeCall(const Node &n) {
  if (n.kind == NodeKind::Apply && !n.kids.empty() &&
      n.kids[0]->kind == NodeKind::Name && n.kids[0]->flags == "prelude")
    return true;
  for (const NodePtr &k : n.kids)
    if (hasPreludeCall(*k))
      return true;
  return false;
}

// Whether the child at `index` of a node of kind `parent` is in a type
// position, where a spliced name becomes a type name.
bool isTypePosition(NodeKind parent, size_t index) {
  switch (parent) {
    case NodeKind::Annot: return index == 1;
    case NodeKind::SliceType: case NodeKind::ArrayType: return index == 0;
    case NodeKind::Domain: return index == 1;
    case NodeKind::ArrowType: return index == 1;
    case NodeKind::PTyped: return index == 1;
    case NodeKind::RefinementType: return index == 0;
    case NodeKind::SortItem: return index == 0;  // `let sort s = $t`
    case NodeKind::TypeApp: case NodeKind::UnionType: case NodeKind::TypeInst:
      return true;
    default: return false;
  }
}

// Kinds whose text is a binder name, which may be spliced (`let $n`).
bool hasBinderText(NodeKind k) {
  switch (k) {
    case NodeKind::LetItem: case NodeKind::LetIn: case NodeKind::Param:
    case NodeKind::PVar: case NodeKind::PAs: case NodeKind::Binder:
    case NodeKind::RangeBinder: case NodeKind::Field: case NodeKind::FieldInit: case NodeKind::PField:
    case NodeKind::QuotedDecl: case NodeKind::Ctor: case NodeKind::PCtor:
    // A theory's, a model's and a sort's names (ADR 0036): `let sort $s`.
    case NodeKind::Theory: case NodeKind::Model: case NodeKind::SortItem:
      return true;
    default:
      return false;
  }
}

}  // namespace

bool isBuiltinName(const std::string &name) {
  static const std::set<std::string> types = {"string", "item", "list",
                                              "syntax", "type_decl"};
  return types.contains(name) || metaBuiltins().contains(name);
}

bool Interpreter::isCoreBuiltin(const std::string &name) {
  return syntax::isCoreBuiltin(name);
}

ValuePtr Interpreter::intValue(MetaInt i) {
  Value v;
  v.kind = K::Int;
  v.i = i;
  return make(std::move(v));
}

ValuePtr Interpreter::boolValue(bool b) {
  Value v;
  v.kind = K::Bool;
  v.b = b;
  return make(std::move(v));
}

ValuePtr Interpreter::syntaxValue(NodePtr node) {
  Value v;
  v.kind = K::Syntax;
  v.syntax = std::shared_ptr<Node>(node.release());
  return make(std::move(v));
}

std::vector<std::string> Interpreter::takeRan() {
  std::vector<std::string> out;
  out.swap(ran_);
  return out;
}

void Interpreter::define(const Node &item) { globals_[item.text] = &item; }

const char *Interpreter::kindName(K k) { return pia::meta::kindName(k); }

ValuePtr Interpreter::typeValue(std::string spelling) {
  Value v;
  v.kind = K::Type;
  v.s = std::move(spelling);
  return make(std::move(v));
}

// The names in `n`, a call the program writes, that the program reads: all
// but those in the code its quotes write, whose splices it reads too. A
// name that a metaprogram's quote wrote, flagged `toplevel`, means what it
// does there.
static void programNames(const Node &n, bool quoted,
                         std::set<const Node *> &out) {
  if (n.kind == NodeKind::Quote)
    quoted = true;
  else if (n.kind == NodeKind::Splice)
    quoted = false;
  else if (!quoted && n.kind == NodeKind::Name && n.flags.empty() &&
           metaBuiltins().count(n.text))
    out.insert(&n);
  for (const NodePtr &k : n.kids)
    programNames(*k, quoted, out);
}

ValuePtr Interpreter::evalCall(
    const Node &call,
    const std::vector<std::pair<std::string, ValuePtr>> &bindings) {
  struct Clear {
    std::set<const Node *> &names;
    ~Clear() { names.clear(); }
  } clear{programNames_};
  programNames(call, /*quoted=*/false, programNames_);
  return evalWith(call, bindings);
}

bool Interpreter::namesItem(const Node &n) const {
  if (!programNames_.count(&n))
    return false;
  for (const Node *item : listing_)
    if (item->text == n.text &&
        (item->kind == NodeKind::LetItem || item->kind == NodeKind::Theory ||
         item->kind == NodeKind::Model))
      return true;
  return false;
}

ValuePtr Interpreter::evalWith(
    const Node &expr,
    const std::vector<std::pair<std::string, ValuePtr>> &bindings) {
  fuel_ = 0;
  EnvPtr env;
  for (auto &[name, value] : bindings) {
    auto e = std::make_shared<Env>();
    e->name = name;
    e->value = value;
    e->parent = env;
    env = e;
  }
  return eval(expr, env);
}

ValuePtr Interpreter::call(const std::string &name,
                           std::vector<ValuePtr> args) {
  fuel_ = 0;
  Node n;
  n.kind = NodeKind::Name;
  n.text = name;
  return apply(lookup(n, nullptr), std::move(args));
}

size_t Interpreter::arity(const std::string &name) const {
  auto g = globals_.find(name);
  return g == globals_.end() ? 0 : g->second->kids[0]->kids.size();
}

void Interpreter::tick(const Node &) {
  if (stats_) {
    ++stats_->steps;
    if (!frames_.empty())
      ++frames_.back().entry->steps;
  }
  if (++fuel_ > kFuel)
    throw MetaError{
        site_, cat("the metaprogram ran out of fuel after ", kFuel, " steps")};
}

bool Interpreter::isOrdinaryFunction(const Node &item) {
  return item.kind == NodeKind::LetItem &&
         item.flags.find("meta") == std::string::npos && !item.kids.empty() &&
         item.kids[0]->kind == NodeKind::Params && !item.kids[0]->kids.empty();
}

void Interpreter::charge(uint64_t steps, const std::string &what) {
  if (steps > kFuel)
    throw MetaError{site_, cat(what, " may take more than the ", kFuel,
                               " steps an expansion may take")};
  if (steps > stepsLeft())
    throw MetaError{site_, cat(what, " may take ", steps, " steps, but only ",
                               stepsLeft(), " of the ", kFuel,
                               " this expansion may take are left")};
  fuel_ += steps;
  if (stats_) {
    stats_->steps += steps;
    if (!frames_.empty())
      frames_.back().entry->steps += steps;
  }
}

ValuePtr Interpreter::compiledCall(const Node &fn,
                                   const std::vector<ValuePtr> &args) {
  if (!comptime_.call)
    throw MetaError{site_, cat("'", fn.text,
                               "' is an ordinary function, and a metaprogram "
                               "that calls one runs it compiled (ADR 0097), "
                               "which needs piac built with MLIR")};
  uint64_t start = nowNs();
  CompileCost cost;
  ValuePtr out = comptime_.call(*this, fn, args, cost);
  if (stats_) {
    MetaStats::Entry &e = frames_.empty() ? stats_->entries["(top level)"]
                                          : *frames_.back().entry;
    uint64_t total = nowNs() - start;
    ++e.compiledCalls;
    if (!frames_.empty())
      stats_->compiledInRunsNs += total;
    e.compileNs += cost.ns;
    e.compiledNs += total > cost.ns ? total - cost.ns : 0;
    stats_->builtFunctions += cost.built;
    stats_->cachedFunctions += cost.cached;
  }
  return out;
}

void Interpreter::enter(const std::string &name) {
  MetaStats::Entry *e = &stats_->entries[name];
  ++e->calls;
  if (frames_.empty())
    ++e->runs;
  ++depth_[e];
  frames_.push_back({e, nowNs()});
}

void Interpreter::leave() {
  Frame f = frames_.back();
  frames_.pop_back();
  uint64_t now = nowNs();
  // Only the outermost frame of a recursive metaprogram counts its time.
  if (--depth_[f.entry] == 0)
    f.entry->ns += now - f.start;
  if (frames_.empty()) {
    stats_->runNs += now - f.start;
    // The run's steps so far, its arguments' included: what counts
    // against the budget.
    f.entry->maxRunSteps = std::max(f.entry->maxRunSteps, fuel_);
  }
}

ValuePtr Interpreter::eval(const Node &expr) {
  fuel_ = 0;
  return eval(expr, nullptr);
}

ValuePtr Interpreter::closure(std::vector<std::string> params,
                              const Node &body, EnvPtr env, std::string name) {
  Value v;
  v.kind = K::Closure;
  v.params = std::move(params);
  v.body = &body;
  v.env = std::move(env);
  v.name = std::move(name);
  return make(std::move(v));
}

static std::vector<std::string> paramNames(const Node &params) {
  std::vector<std::string> out;
  for (const NodePtr &p : params.kids)
    out.push_back(p->kind == NodeKind::Param ? p->text : "");
  return out;
}

std::vector<const Node *>
Interpreter::functionsNamed(const std::string &name) const {
  std::vector<const Node *> out;
  for (const Node *item : listing_)
    if (item->kind == NodeKind::LetItem && item->text == name &&
        item->flags.find("meta") == std::string::npos && !item->kids.empty() &&
        item->kids[0]->kind == NodeKind::Params && !item->kids[0]->kids.empty())
      out.push_back(item);
  return out;
}

ValuePtr Interpreter::lookup(const Node &n, const EnvPtr &env) {
  for (const Env *e = env.get(); e; e = e->parent.get())
    if (e->name == n.text) return e->value;
  auto g = globals_.find(n.text);
  if (g != globals_.end()) {
    const Node &item = *g->second;
    if (item.kids[0]->kids.empty()) return eval(*item.kids[3], nullptr);
    return closure(paramNames(*item.kids[0]), *item.kids[3], nullptr,
                   item.text);
  }
  // The program's own definition comes before a builtin of its name where
  // the program writes the name, and a metaprogram's body still means the
  // builtin (#1829).
  if (metaBuiltins().count(n.text) && !namesItem(n)) {
    Value v;
    v.kind = K::Builtin;
    v.s = n.text;
    return make(std::move(v));
  }
  // In a type-level metaprogram, a type's name is the type (ADR 0035).
  if (host_.named)
    if (std::optional<std::string> t = host_.named(n.text))
      return typeValue(*t);
  // A name Expand pinned to one of its overloads (ADR 0093).
  if (auto p = pins_.find(n.text); p != pins_.end())
    return syntaxValue(clone(*p->second));
  // In a top-level call, the name of one of the program's items is that
  // item, and a variant's constructor is its name, so a call can take a
  // type and its constructors as arguments: `machine conn_state Closed`
  // (ADR 0036, theory-building metaprograms).
  for (const Node *item : listing_) {
    // A theory or a model, for a generator that reads it (ADR 0093). A
    // theory a metaprogram builds (`flags` "call") is not one yet.
    if ((item->kind == NodeKind::Theory || item->kind == NodeKind::Model) &&
        item->text == n.text && item->flags != "call")
      return syntaxValue(clone(*item));
    // One that a later pass has, so what reads it waits.
    if (item->kind == NodeKind::Theory && item->text == n.text)
      throw Deferred{n.text};
    if (item->kind != NodeKind::LetItem) continue;
    if (item->text == n.text && item->flags.find("meta") == std::string::npos) {
      if (const Node *embedAttr = syntax::findEmbedAttr(*item)) {
        auto cached = embedCache_.find(item->text);
        if (cached != embedCache_.end())
          return bytesValue(cached->second);
        if (item->flags.rfind("import", 0) == 0)
          throw MetaError{
              site_, cat("imported @embed binding '", item->text,
                         "' bytes are not available to metaprograms in "
                         "importers; inspect them in the defining module")};
        syntax::Diagnostics d;
        auto spec = syntax::parseEmbedAttr(*embedAttr, d);
        if (!spec)
          throw MetaError{site_, d.hasErrors() ? d.errors()[0].message
                                               : "invalid @embed attribute"};
        syntax::EmbedOptions emptyOpts;
        auto data = syntax::resolveEmbedFile(
            spec->file, embedOptions_ ? *embedOptions_ : emptyOpts,
            embedAttr->loc, d);
        if (!data)
          throw MetaError{site_, d.hasErrors() ? d.errors()[0].message
                                               : "cannot read embedded file"};
        auto ptr =
            std::make_shared<const std::vector<uint8_t>>(std::move(*data));
        embedCache_[item->text] = ptr;
        return bytesValue(std::move(ptr));
      }
      return syntaxValue(clone(*item));
    }
    if (item->kids.size() > 3 && item->kids[3]->kind == NodeKind::TypeValue &&
        !item->kids[3]->kids.empty() &&
        item->kids[3]->kids[0]->kind == NodeKind::Variants)
      for (const syntax::NodePtr &c : item->kids[3]->kids[0]->kids)
        if (c->text == n.text) {
          auto name = makeNode(NodeKind::Name, site_, n.text);
          return syntaxValue(std::move(name));
        }
  }
  // The expansion's memory, for a compile-time call that allocates (ADR
  // 0097, section 3).
  if (n.text == "arena") {
    Value v;
    v.kind = K::Arena;
    return make(std::move(v));
  }
  // Built-in type names (`f32`, `u8`, `i32`, ...), so a theory-building
  // metaprogram can take a type argument such as `lanes_theory f32 4`
  // (ADR 0088, section 3).
  static const std::set<std::string> builtinTypes = {
      "u8",    "u16",   "u32", "u64", "i8",   "i16",  "i32", "i64",
      "usize", "isize", "f32", "f64", "bool", "unit", "int", "real",
  };
  if (builtinTypes.count(n.text))
    return syntaxValue(makeNode(NodeKind::TypeName, site_, n.text));
  throw MetaError{site_, cat("unknown name '", n.text, "' in a metaprogram"),
                  n.text};
}

ValuePtr Interpreter::eval(const Node &n, const EnvPtr &env) {
  tick(n);
  switch (n.kind) {
    case NodeKind::IntLit: {
      // Decimal, or 0x, 0o or 0b, with `_` or `'` between digits; a suffix such
      // as u8 ends the digits.
      MetaInt v = 0;
      if (!parseIntLiteral(n.text, v))
        throw MetaError{site_, cat("the integer ", n.text,
                                   " is too large for a metaprogram")};
      return intValue(v);
    }
    case NodeKind::BoolLit:
      return boolValue(n.text == "true");
    case NodeKind::StringLit:
      return strValue(syntax::stringValue(n.text));
    case NodeKind::Unit:
      return unitValue();
    case NodeKind::Name:
      return lookup(n, env);
    case NodeKind::ListLit: {
      std::vector<ValuePtr> xs;
      for (const NodePtr &k : n.kids) xs.push_back(eval(*k, env));
      return listValue(std::move(xs));
    }
    case NodeKind::Index: {
      ValuePtr obj = eval(*n.kids[0], env);
      ValuePtr idx = eval(*n.kids[1], env);
      if (obj->kind != K::Bytes && obj->kind != K::List)
        throw MetaError{site_, std::string("indexing needs an embedded byte "
                                           "array or list, found ") +
                                   kindName(obj->kind)};
      if (idx->kind != K::Int)
        throw MetaError{site_, std::string("index must be an integer, found ") +
                                   kindName(idx->kind)};
      size_t size =
          obj->kind == K::Bytes ? obj->bytes->size() : obj->list.size();
      if (idx->i < 0 || static_cast<size_t>(idx->i) >= size)
        throw MetaError{
            site_, cat("index ", decimal(idx->i), " is outside a length-", size,
                       " ", (obj->kind == K::Bytes ? "byte array" : "list"))};
      if (obj->kind == K::Bytes)
        return intValue(
            static_cast<MetaInt>((*obj->bytes)[static_cast<size_t>(idx->i)]));
      return obj->list[static_cast<size_t>(idx->i)];
    }
    case NodeKind::Apply: {
      ValuePtr fn = eval(*n.kids[0], env);
      std::vector<ValuePtr> args;
      for (size_t i = 1; i < n.kids.size(); ++i)
        args.push_back(eval(*n.kids[i], env));
      return apply(fn, std::move(args));
    }
    case NodeKind::Lambda: {
      std::vector<std::string> params;
      for (size_t i = 0; i + 1 < n.kids.size(); ++i) {
        if (n.kids[i]->kind != NodeKind::LParam) continue;
        const Node &pat = *n.kids[i]->kids[0];
        params.push_back(pat.kind == NodeKind::PVar ? pat.text : "");
      }
      return closure(std::move(params), *n.kids.back(), env, "");
    }
    case NodeKind::LetIn: {
      auto inner = std::make_shared<Env>();
      inner->name = n.text;
      inner->parent = env;
      if (n.kids[0]->kids.empty()) {
        inner->value = eval(*n.kids[3], env);
      } else {
        // A local function sees itself, so it may recurse.
        inner->value =
            closure(paramNames(*n.kids[0]), *n.kids[3], inner, n.text);
      }
      return eval(*n.kids[4], inner);
    }
    case NodeKind::If: {
      ValuePtr c = eval(*n.kids[0], env);
      if (c->kind != K::Bool)
        throw MetaError{site_, std::string("'if' needs a bool, found ") +
                                   kindName(c->kind)};
      if (c->b) return eval(*n.kids[1], env);
      if (n.kids.size() > 2 && n.kids[2]->kind != NodeKind::None)
        return eval(*n.kids[2], env);
      return unitValue();
    }
    case NodeKind::Reading:
      return eval(*n.kids[1], env);
    case NodeKind::Sequence:
      eval(*n.kids[0], env);
      return eval(*n.kids[1], env);
    case NodeKind::Binary:
      return binary(n, env);
    case NodeKind::Neg: {
      ValuePtr v = eval(*n.kids[0], env);
      if (v->kind != K::Int)
        throw MetaError{site_, std::string("'-' needs an integer, found ") +
                                   kindName(v->kind)};
      MetaInt r = 0;
      if (__builtin_sub_overflow(static_cast<MetaInt>(0), v->i, &r))
        throw MetaError{site_, "'-' overflows a metaprogram integer"};
      return intValue(r);
    }
    case NodeKind::Match:
      return match(n, env);
    case NodeKind::Quote:
      return quote(n, env);
    case NodeKind::Splice:
      throw MetaError{site_, "a splice is only allowed inside a quote"};
    default:
      throw MetaError{site_, cat(std::string("'"), syntax::nodeKindName(n.kind),
                                 "' is not supported in metaprograms yet")};
  }
}

// `match v with | p requires c ensures d -> e ...` (ADR 0035). Arms are
// tried in order; an arm's `requires` must hold for a value that reaches it
// (it is not a guard), and its `ensures` must hold of its value, `result`.
ValuePtr Interpreter::match(const Node &n, const EnvPtr &env) {
  ValuePtr v = eval(*n.kids[0], env);
  auto where = [](const Node &x) { return cat(x.loc.line, ":", x.loc.column); };
  auto describe = [](const ValuePtr &x) -> std::string {
    switch (x->kind) {
      case K::Type: return x->s;
      case K::Int: return decimal(x->i);
      case K::Bool: return x->b ? "true" : "false";
      case K::Str:
        return cat("\"", x->s, "\"");
      default: return std::string("a ") + kindName(x->kind);
    }
  };
  if (v->kind == K::Type) {
    const Node &last = *n.kids.back()->kids[0];
    const Node &core = last.kind == NodeKind::PAs ? *last.kids[0] : last;
    bool catchAll = core.kind == NodeKind::PVar && core.text != "int" &&
                    !(host_.named && host_.named(core.text));
    if (!catchAll)
      throw MetaError{site_,
                      cat("the match at ", where(n),
                          " is on a type, and types are an open set, "
                          "so it must end with a catch-all '| _ -> ...'")};
  }
  for (size_t i = 1; i < n.kids.size(); ++i) {
    const Node &arm = *n.kids[i];
    EnvPtr inner = env;
    if (!matches(*arm.kids[0], v, inner)) continue;
    const Node *contracts = arm.kids.size() > 2 ? arm.kids[2].get() : nullptr;
    auto holds = [&](const Node &c, const EnvPtr &e) {
      ValuePtr ok = eval(*c.kids[0], e);
      if (ok->kind != K::Bool)
        throw MetaError{site_, std::string("an arm's contract must be a "
                                           "bool, found ") +
                                   kindName(ok->kind)};
      return ok->b;
    };
    if (contracts)
      for (const NodePtr &c : contracts->kids)
        if (c->kind == NodeKind::Requires && !holds(*c, inner))
          throw MetaError{site_,
                          cat(describe(v), " reaches the arm at ", where(arm),
                              ", but does not meet its "
                              "'requires' at ",
                              where(*c))};
    ValuePtr out = eval(*arm.kids[1], inner);
    if (contracts) {
      auto withResult = std::make_shared<Env>();
      withResult->name = "result";
      withResult->value = out;
      withResult->parent = inner;
      for (const NodePtr &c : contracts->kids)
        if (c->kind == NodeKind::Ensures && !holds(*c, withResult))
          throw MetaError{site_, cat("the arm at ", where(arm), " gives ",
                                     describe(out),
                                     ", which does not meet "
                                     "its 'ensures' at ",
                                     where(*c))};
    }
    return out;
  }
  throw MetaError{site_, cat("no arm of the match at ", where(n), " matches ",
                             describe(v))};
}

// Whether the pattern `p` matches `v`, binding its names onto `env`.
bool Interpreter::matches(const Node &p, const ValuePtr &v, EnvPtr &env) {
  auto bindName = [&](const std::string &name, ValuePtr value) {
    auto e = std::make_shared<Env>();
    e->name = name;
    e->value = std::move(value);
    e->parent = env;
    env = e;
  };
  bool isType = v->kind == K::Type;
  TypeInfo info;
  if (isType && host_.info) info = host_.info(v->s);
  // `( ... )` as a pattern matches code of that shape. A quote of several
  // items is a pattern for none, since no value is a list of items in that
  // form.
  if (p.kind == NodeKind::Quote)
    return v->kind == K::Syntax && v->syntax && p.kids.size() == 1 &&
           matchesCode(*p.kids[0], *v->syntax, env);
  switch (p.kind) {
    case NodeKind::PAs:
      if (!matches(*p.kids[0], v, env)) return false;
      bindName(p.text, v);
      return true;
    case NodeKind::PTyped:
      return matches(*p.kids[0], v, env);
    case NodeKind::PVar: {
      if (p.text == "_") return true;
      if (isType && p.text == "int") return info.kind == "int";
      if (host_.named)
        if (std::optional<std::string> t = host_.named(p.text))
          return isType && v->s == *t;
      bindName(p.text, v);
      return true;
    }
    case NodeKind::PLit: {
      if (p.text == "()") return v->kind == K::Unit;
      if (p.text == "true" || p.text == "false")
        return v->kind == K::Bool && v->b == (p.text == "true");
      if (!p.text.empty() && p.text[0] == '"')
        return v->kind == K::Str && v->s == syntax::stringValue(p.text);
      Node lit;
      lit.kind = NodeKind::IntLit;
      lit.text = p.text;
      ValuePtr k = eval(lit, nullptr);
      return v->kind == K::Int && v->i == k->i;
    }
    case NodeKind::PSlice:
      if (!isType || info.kind != "slice" || !info.element) return false;
      return matches(*p.kids[0], typeValue(*info.element), env);
    case NodeKind::PArray:
      if (!isType || info.kind != "array" || !info.element || !info.length)
        return false;
      return matches(*p.kids[0], typeValue(*info.element), env) &&
             matches(*p.kids[1], intValue(*info.length), env);
    case NodeKind::PCtor: {
      if (!isType)
        throw MetaError{site_, "a metaprogram matches constructors only of "
                               "types for now"};
      if ((p.text == "record" || p.text == "variant") && p.kids.size() == 1) {
        if (info.kind != p.text) return false;
        std::vector<ValuePtr> fs;
        for (const std::string &f : info.fields) fs.push_back(typeValue(f));
        return matches(*p.kids[0], listValue(std::move(fs)), env);
      }
      if (info.generic != p.text || info.args.size() != p.kids.size())
        return false;
      for (size_t i = 0; i < p.kids.size(); ++i)
        if (!matches(*p.kids[i], typeValue(info.args[i]), env)) return false;
      return true;
    }
    default:
      throw MetaError{site_, std::string("this pattern is not supported in "
                                         "metaprograms yet: ") +
                                 syntax::nodeKindName(p.kind)};
  }
}

// The pattern is the quote as written, not as a quote expression builds it:
// its binders are not renamed, so `let t = ...` in a pattern matches a
// binder named `t`, and a name matches the same name whether or not
// expansion has marked it as a builtin or a top-level definition. Comments
// and locations never count.
bool Interpreter::matchesCode(const Node &p, const Node &v, EnvPtr &env) {
  if (p.kind == NodeKind::Splice) {
    if (!p.kids.empty())
      throw MetaError{site_, "a pattern can splice only a name, as '$x' or "
                             "'$_', not an expression"};
    if (p.text == "$_")
      return true;
    // `$!x` matches the plain name `x`.
    if (p.text.rfind("$!", 0) == 0)
      return v.kind == NodeKind::Name && v.text == p.text.substr(2);
    auto e = std::make_shared<Env>();
    e->name = p.text.substr(1);
    e->value = syntaxValue(clone(v));
    e->parent = env;
    env = e;
    return true;
  }
  // `$a < $b` in a pattern meets code where `<` has become `lt a b`.
  if (p.kind == NodeKind::Binary && v.kind != NodeKind::Binary &&
      expandOperator_)
    if (NodePtr e = expandOperator_(p))
      return matchesCode(*e, v, env);
  if (p.kind != v.kind || p.text != v.text || p.kids.size() != v.kids.size())
    return false;
  if (p.kind != NodeKind::Name && p.flags != v.flags)
    return false;
  for (size_t i = 0; i < p.kids.size(); ++i)
    if (!matchesCode(*p.kids[i], *v.kids[i], env))
      return false;
  return true;
}

ValuePtr Interpreter::binary(const Node &n, const EnvPtr &env) {
  const std::string &op = n.text;
  if (op == "&&" || op == "||") {
    ValuePtr a = eval(*n.kids[0], env);
    if (a->kind != K::Bool)
      throw MetaError{site_, cat("'", op, "' needs bools")};
    if (op == "&&" ? !a->b : a->b) return a;
    ValuePtr b = eval(*n.kids[1], env);
    if (b->kind != K::Bool)
      throw MetaError{site_, cat("'", op, "' needs bools")};
    return b;
  }
  ValuePtr a = eval(*n.kids[0], env);
  ValuePtr b = eval(*n.kids[1], env);
  return binop(op, a, b);
}

ValuePtr Interpreter::binop(const std::string &op, const ValuePtr &a,
                            const ValuePtr &b) {
  if (op == "&&" || op == "||" || op == "==>" || op == "<==>") {
    if (a->kind != K::Bool || b->kind != K::Bool)
      throw MetaError{site_, cat("'", op, "' needs bools")};
    if (op == "&&") return boolValue(a->b && b->b);
    if (op == "||") return boolValue(a->b || b->b);
    if (op == "==>") return boolValue(!a->b || b->b);
    return boolValue(a->b == b->b);
  }
  if (op == "=" || op == "<>") {
    bool eq;
    if (a->kind != b->kind)
      throw MetaError{site_,
                      cat("'", op, "' compares values of one kind, found ",
                          kindName(a->kind), " and ", kindName(b->kind))};
    switch (a->kind) {
      case K::Int: eq = a->i == b->i; break;
      case K::Bool: eq = a->b == b->b; break;
      case K::Str: case K::Type: eq = a->s == b->s; break;
      case K::Unit: eq = true; break;
      // Code as written, wherever it is: a generator dedupes the terms it
      // builds this way (ADR 0093).
      case K::Syntax:
        eq = a->syntax && b->syntax && sameCode(*a->syntax, *b->syntax);
        break;
      default:
        throw MetaError{site_, cat(std::string("'"), op, "' cannot compare ",
                                   kindName(a->kind))};
    }
    return boolValue(op == "=" ? eq : !eq);
  }
  if (a->kind != K::Int || b->kind != K::Int)
    throw MetaError{site_, cat("'", op, "' needs integers in a metaprogram")};
  MetaInt x = a->i, y = b->i, r = 0;
  auto checked = [&](bool overflow) {
    if (overflow)
      throw MetaError{site_, cat("'", op, "' overflows a metaprogram integer")};
    return intValue(r);
  };
  if (op == "+") return checked(__builtin_add_overflow(x, y, &r));
  if (op == "-") return checked(__builtin_sub_overflow(x, y, &r));
  if (op == "*") return checked(__builtin_mul_overflow(x, y, &r));
  if (op == "/" || op == "%" || op == "mod") {
    if (y == 0) throw MetaError{site_, "division by zero in a metaprogram"};
    return intValue(op == "/" ? x / y : x % y);
  }
  if (op == "<") return boolValue(x < y);
  if (op == ">") return boolValue(x > y);
  if (op == "<=") return boolValue(x <= y);
  if (op == ">=") return boolValue(x >= y);
  throw MetaError{site_, cat("the operator '", op,
                             "' is not supported in metaprograms yet")};
}

ValuePtr Interpreter::apply(const ValuePtr &fnIn, std::vector<ValuePtr> args) {
  ValuePtr fn = fnIn;
  size_t next = 0;
  while (next < args.size()) {
    // The name of an ordinary function is its item, as syntax; applied, it
    // is a compile-time call (ADR 0097).
    if (fn->kind == K::Syntax && fn->syntax &&
        isOrdinaryFunction(*fn->syntax)) {
      size_t arity = fn->syntax->kids[0]->kids.size();
      std::vector<ValuePtr> bound = fn->list;
      while (bound.size() < arity && next < args.size())
        bound.push_back(args[next++]);
      if (bound.size() < arity) {
        Value partial = *fn;
        partial.list = std::move(bound);
        return make(std::move(partial));
      }
      fn = compiledCall(*fn->syntax, bound);
      continue;
    }
    if (fn->kind != K::Closure && fn->kind != K::Builtin)
      throw MetaError{site_, cat(std::string("cannot apply "),
                                 kindName(fn->kind), " to arguments")};
    size_t arity = fn->kind == K::Closure ? fn->params.size()
                                          : metaBuiltins().at(fn->s);
    std::vector<ValuePtr> bound = fn->list;
    while (bound.size() < arity && next < args.size())
      bound.push_back(args[next++]);
    if (bound.size() < arity) {
      Value partial = *fn;
      partial.list = std::move(bound);
      return make(std::move(partial));
    }
    if (fn->kind == K::Builtin) {
      fn = callBuiltin(fn->s, bound, nullptr);
      continue;
    }
    EnvPtr env = fn->env;
    for (size_t i = 0; i < arity; ++i) {
      if (fn->params[i].empty()) continue;
      auto e = std::make_shared<Env>();
      e->name = fn->params[i];
      e->value = bound[i];
      e->parent = env;
      env = e;
    }
    if (!fn->name.empty()) ran_.push_back(fn->name);
    if (!stats_ || fn->name.empty()) {
      fn = eval(*fn->body, env);
      continue;
    }
    // Leave the frame on the way out of an error too, so a run that
    // fails (or waits for a type) is still counted.
    enter(fn->name);
    struct Leave {
      Interpreter &in;
      ~Leave() { in.leave(); }
    } leaveFrame{*this};
    fn = eval(*fn->body, env);
  }
  return fn;
}

NodePtr Interpreter::toCode(const ValuePtr &v, const std::string &who) {
  switch (v->kind) {
  case K::Syntax:
    if (v->syntax && v->syntax->kind != NodeKind::Program)
      return clone(*v->syntax);
    break;
  case K::Str:
    return makeNode(NodeKind::Name, site_, v->s);
  case K::Int:
    if (v->i >= 0)
      return makeNode(NodeKind::IntLit, site_, decimal(v->i));
    // A negative integer is the negation of its magnitude, as the
    // parser reads `-5`.
    {
      auto neg = makeNode(NodeKind::Neg, site_);
      neg->add(makeNode(NodeKind::IntLit, site_, decimal(-v->i)));
      return neg;
    }
    break;
  case K::Bool:
    return makeNode(NodeKind::BoolLit, site_, v->b ? "true" : "false");
  default:
    break;
  }
  throw MetaError{site_,
                  cat("'", who, "' cannot make code of ", kindName(v->kind))};
}

const Node *Interpreter::findTypeItem(const ValuePtr &t) {
  if (const Node *item = typeItem(*t))
    return item;
  std::string wanted;
  if (t->kind == K::Str || t->kind == K::Type)
    wanted = t->s;
  else if (t->kind == K::Syntax && t->syntax &&
           (t->syntax->kind == NodeKind::TypeName ||
            t->syntax->kind == NodeKind::Name))
    wanted = t->syntax->text;
  if (wanted.empty())
    return nullptr;
  for (const Node *item : listing_)
    if (item->kind == NodeKind::LetItem && item->text == wanted &&
        item->kids.size() > 3 && item->kids[3]->kind == NodeKind::TypeValue)
      return item;
  return nullptr;
}

ValuePtr Interpreter::rangeOf(const ValuePtr &named) {
  // A name given to a type, `let small = int{0..9}`, has that type's bounds,
  // through any chain of names. A distinct type's bounds are its own to give
  // (ADR 0064), so only an alias is followed. `seen` stops at a name that an
  // erroneous program defines as itself.
  ValuePtr t = named;
  std::set<const Node *> seen;
  for (const Node *item = findTypeItem(t);
       item && item->kids[3]->flags == "alias" && seen.insert(item).second;
       item = findTypeItem(t))
    t = syntaxValue(clone(*item->kids[3]->kids[0]));
  auto bounds = [&](MetaInt lo, MetaInt hi) {
    return listValue({intValue(lo), intValue(hi)});
  };
  auto ofName = [&](const std::string &n) -> ValuePtr {
    static const std::map<std::string, std::pair<MetaInt, MetaInt>> ints = {
        {"u8", {0, UINT8_MAX}},          {"u16", {0, UINT16_MAX}},
        {"u32", {0, UINT32_MAX}},        {"u64", {0, UINT64_MAX}},
        {"usize", {0, UINT64_MAX}},      {"i8", {INT8_MIN, INT8_MAX}},
        {"i16", {INT16_MIN, INT16_MAX}}, {"i32", {INT32_MIN, INT32_MAX}},
        {"i64", {INT64_MIN, INT64_MAX}}, {"isize", {INT64_MIN, INT64_MAX}},
    };
    if (auto it = ints.find(n); it != ints.end())
      return bounds(it->second.first, it->second.second);
    return nullptr;
  };
  // A range type's bound, as written: a literal, or a negated one.
  auto bound = [&](const Node &b) -> MetaInt {
    ValuePtr v = eval(b, nullptr);
    if (v->kind != K::Int)
      throw MetaError{site_, "'range_of' needs a range with integer bounds"};
    return v->i;
  };
  if (t->kind == K::Syntax && t->syntax) {
    const Node &n = *t->syntax;
    if (n.kind == NodeKind::RangeType && n.kids.size() == 2)
      return bounds(bound(*n.kids[0]), bound(*n.kids[1]));
    if (n.kind == NodeKind::TypeName || n.kind == NodeKind::Name)
      if (ValuePtr v = ofName(n.text))
        return v;
  }
  if (t->kind == K::Str || t->kind == K::Type) {
    if (ValuePtr v = ofName(t->s))
      return v;
    // A type value spells a range as `int{lo..hi}`.
    size_t open = t->s.find('{'), dots = t->s.find(".."),
           close = t->s.rfind('}');
    if (open != std::string::npos && dots != std::string::npos &&
        close == t->s.size() - 1 && open < dots) {
      auto parse = [](const std::string &d) -> std::optional<MetaInt> {
        size_t k = 0;
        bool neg = !d.empty() && d[0] == '-';
        if (neg) k = 1;
        if (k == d.size()) return std::nullopt;
        MetaInt v = 0;
        for (; k < d.size(); ++k) {
          if (d[k] < '0' || d[k] > '9') return std::nullopt;
          v = v * 10 + (d[k] - '0');
          if (v > (static_cast<MetaInt>(1) << 100)) return std::nullopt;
        }
        return neg ? -v : v;
      };
      auto lo = parse(t->s.substr(open + 1, dots - open - 1));
      auto hi = parse(t->s.substr(dots + 2, close - dots - 2));
      if (lo && hi) return bounds(*lo, *hi);
    }
  }
  throw MetaError{site_, "'range_of' needs an integer type with bounds"};
}

ValuePtr Interpreter::callBuiltin(const std::string &name,
                                  const std::vector<ValuePtr> &args,
                                  const Node *) {
  auto needList = [&](const ValuePtr &v) -> const std::vector<ValuePtr> & {
    if (v->kind != K::List)
      throw MetaError{
          site_, cat("'", name, "' needs a list, found ", kindName(v->kind))};
    return v->list;
  };
  if (name == "map") {
    std::vector<ValuePtr> out;
    for (const ValuePtr &x : needList(args[1]))
      out.push_back(apply(args[0], {x}));
    return listValue(std::move(out));
  }
  if (name == "fold") {
    ValuePtr acc = args[1];
    for (const ValuePtr &x : needList(args[2])) acc = apply(args[0], {acc, x});
    return acc;
  }
  if (name == "length" || name == "len") {
    if (args[0]->kind == K::Bytes)
      return intValue(static_cast<int64_t>(args[0]->bytes->size()));
    return intValue(static_cast<int64_t>(needList(args[0]).size()));
  }
  if (name == "nth") {
    if (args[0]->kind == K::Bytes) {
      if (args[1]->kind != K::Int)
        throw MetaError{site_, std::string("'nth' needs an integer index, "
                                           "found ") +
                                   kindName(args[1]->kind)};
      const auto &bs = *args[0]->bytes;
      if (args[1]->i < 0 || static_cast<size_t>(args[1]->i) >= bs.size())
        throw MetaError{site_,
                        cat("'nth' index ", decimal(args[1]->i),
                            " is outside a byte array of length ", bs.size())};
      return intValue(
          static_cast<MetaInt>(bs[static_cast<size_t>(args[1]->i)]));
    }
    const std::vector<ValuePtr> &xs = needList(args[0]);
    if (args[1]->kind != K::Int)
      throw MetaError{site_, std::string("'nth' needs an integer index, "
                                         "found ") +
                                 kindName(args[1]->kind)};
    if (args[1]->i < 0 || static_cast<size_t>(args[1]->i) >= xs.size())
      throw MetaError{site_, cat("'nth' index ", decimal(args[1]->i),
                                 " is outside a list of ", xs.size())};
    return xs[static_cast<size_t>(args[1]->i)];
  }
  if (name == "zip") {
    const std::vector<ValuePtr> &xs = needList(args[0]);
    const std::vector<ValuePtr> &ys = needList(args[1]);
    // Unequal lengths are a mistake in a generator, such as a domain list
    // with one entry too few, so they are an error rather than truncated.
    if (xs.size() != ys.size())
      throw MetaError{site_, cat("'zip' needs lists of one length, found ",
                                 xs.size(), " and ", ys.size())};
    std::vector<ValuePtr> out;
    for (size_t i = 0; i < xs.size(); ++i)
      out.push_back(listValue({xs[i], ys[i]}));
    return listValue(std::move(out));
  }
  if (name == "range") {
    if (args[0]->kind != K::Int || args[0]->i < 0)
      throw MetaError{site_, "'range' needs a non-negative integer"};
    std::vector<ValuePtr> out;
    for (MetaInt i = 0; i < args[0]->i; ++i) {
      tick(Node{});
      out.push_back(intValue(i));
    }
    return listValue(std::move(out));
  }
  if (name == "reverse") {
    std::vector<ValuePtr> out = needList(args[0]);
    std::reverse(out.begin(), out.end());
    return listValue(std::move(out));
  }
  if (name == "filter") {
    std::vector<ValuePtr> out;
    for (const ValuePtr &x : needList(args[1])) {
      ValuePtr keep = apply(args[0], {x});
      if (keep->kind != K::Bool)
        throw MetaError{site_, std::string("'filter' needs a function that "
                                           "returns a bool, found ") +
                                   kindName(keep->kind)};
      if (keep->b)
        out.push_back(x);
    }
    return listValue(std::move(out));
  }
  if (name == "product") {
    // The cartesian product of a list of lists, the first list varying
    // slowest: every combination of one element from each.
    std::vector<std::vector<ValuePtr>> rows = {{}};
    for (const ValuePtr &d : needList(args[0])) {
      std::vector<std::vector<ValuePtr>> next;
      for (const std::vector<ValuePtr> &row : rows)
        for (const ValuePtr &x : needList(d)) {
          tick(Node{});
          next.push_back(row);
          next.back().push_back(x);
        }
      rows = std::move(next);
    }
    std::vector<ValuePtr> out;
    for (std::vector<ValuePtr> &row : rows)
      out.push_back(listValue(std::move(row)));
    return listValue(std::move(out));
  }
  if (name == "fields") {
    // A type item, or its name, as the other type builtins take.
    const Node *item = findTypeItem(args[0]);
    const Node *record =
        item ? item->kids[3]->kids[0].get() : nullptr;
    if (!record || record->kind != NodeKind::RecordType)
      throw MetaError{site_, "'fields' needs a record type"};
    // Fields are only visible once every type they mention is defined
    // (design.md, "Stages").
    std::vector<std::string> types;
    collectTypeNames(*record, types);
    for (const std::string &t : types)
      if (!isTypeDefined_(t)) throw Deferred{t};
    std::vector<ValuePtr> out;
    for (const NodePtr &f : record->kids) out.push_back(strValue(f->text));
    return listValue(std::move(out));
  }
  if (name == "range_of")
    return rangeOf(args[0]);
  if (name == "constructors") {
    const Node *item = findTypeItem(args[0]);
    const Node *variants = item && !item->kids[3]->kids.empty()
                               ? item->kids[3]->kids[0].get()
                               : nullptr;
    if (!variants || variants->kind != NodeKind::Variants)
      throw MetaError{site_, "'constructors' needs a variant type"};
    std::vector<ValuePtr> out;
    for (const NodePtr &c : variants->kids)
      out.push_back(strValue(c->text));
    return listValue(std::move(out));
  }
  // The record body of a type item, or an error naming the builtin.
  auto needRecord = [&](const ValuePtr &t) -> const Node & {
    const Node *item = findTypeItem(t);
    const Node *record = item && !item->kids[3]->kids.empty()
                             ? item->kids[3]->kids[0].get()
                             : nullptr;
    if (!record || record->kind != NodeKind::RecordType)
      throw MetaError{site_, cat("'", name, "' needs a record type")};
    return *record;
  };
  auto needVariants = [&](const ValuePtr &t) -> const Node & {
    const Node *item = findTypeItem(t);
    const Node *variants = item && !item->kids[3]->kids.empty()
                               ? item->kids[3]->kids[0].get()
                               : nullptr;
    if (!variants || variants->kind != NodeKind::Variants)
      throw MetaError{site_, cat("'", name, "' needs a variant type")};
    return *variants;
  };
  auto needName = [&](const ValuePtr &v, const char *what) -> const std::string & {
    if (v->kind != K::Str)
      throw MetaError{site_, cat("'", name, "' needs ", what,
                                 " as a string, found ", kindName(v->kind))};
    return v->s;
  };
  // The child of `parent` named n: a field or a constructor.
  auto child = [&](const Node &parent, const std::string &n,
                   const char *what) -> const Node & {
    for (const NodePtr &k : parent.kids)
      if (k->text == n) return *k;
    throw MetaError{site_,
                    cat("'", name, "': there is no ", what, " '", n, "'")};
  };
  // Attributes as values: each is [name; args], and each argument
  // [key; value], with "" as the key of a positional one. A literal is its
  // value and a name its spelling as a string; anything else is syntax.
  auto attrList = [&](const Node *as) {
    std::vector<ValuePtr> out;
    if (!as || as->kind != NodeKind::Attrs) return listValue({});
    for (const NodePtr &a : as->kids) {
      std::vector<ValuePtr> args;
      for (const NodePtr &arg : a->kids) {
        bool named = arg->kind == NodeKind::NamedArg && !arg->kids.empty();
        const Node &v = named ? *arg->kids[0] : *arg;
        ValuePtr value;
        if (v.kind == NodeKind::StringLit)
          value = strValue(syntax::stringValue(v.text));
        else if (v.kind == NodeKind::IntLit || v.kind == NodeKind::BoolLit ||
                 (v.kind == NodeKind::Neg && !v.kids.empty() &&
                  v.kids[0]->kind == NodeKind::IntLit))
          value = eval(v, nullptr);
        else if (v.kind == NodeKind::Name) value = strValue(v.text);
        else value = syntaxValue(clone(v));
        args.push_back(listValue({strValue(named ? arg->text : ""), value}));
      }
      out.push_back(listValue({strValue(a->text), listValue(std::move(args))}));
    }
    return listValue(std::move(out));
  };
  auto attrsOf = [](const Node &n) -> const Node * {
    for (const NodePtr &k : n.kids)
      if (k->kind == NodeKind::Attrs) return k.get();
    return nullptr;
  };
  if (name == "field_type") {
    const Node &f = child(needRecord(args[0]), needName(args[1], "a field name"),
                          "field");
    const Node &annot = *f.kids[0];
    return syntaxValue(clone(*annot.kids[1]));
  }
  // A member's attributes, with those a derive has already read
  // (settleAttr), which come after the ones still on it.
  auto memberAttrs = [&](const Node &member) {
    Node all;
    all.kind = NodeKind::Attrs;
    if (const Node *as = attrsOf(member))
      for (const NodePtr &a : as->kids)
        all.add(clone(*a));
    if (const Node *item = findTypeItem(args[0]))
      if (auto it = settled_.find(cat(item->text, ".", member.text));
          it != settled_.end())
        for (const NodePtr &a : it->second)
          all.add(clone(*a));
    return attrList(&all);
  };
  if (name == "field_attrs")
    return memberAttrs(
        child(needRecord(args[0]), needName(args[1], "a field name"), "field"));
  if (name == "variants") {
    std::vector<ValuePtr> out;
    for (const NodePtr &c : needVariants(args[0]).kids) {
      const Node &payload = *c->kids[0];
      out.push_back(listValue(
          {strValue(c->text), payload.kind == NodeKind::None
                                  ? unitValue()
                                  : syntaxValue(clone(payload))}));
    }
    return listValue(std::move(out));
  }
  if (name == "ctor_attrs")
    return memberAttrs(child(needVariants(args[0]),
                             needName(args[1], "a constructor name"),
                             "constructor"));
  if (name == "attrs") {
    const Node *item = findTypeItem(args[0]);
    if (item) return attrList(item->kids[3]->kids[1].get());
    if (args[0]->kind == K::Syntax && args[0]->syntax &&
        args[0]->syntax->kind == NodeKind::LetItem &&
        args[0]->syntax->kids.size() > 1 &&
        args[0]->syntax->kids[1]->kind == NodeKind::RetAnnot)
      return attrList(attrsOf(*args[0]->syntax->kids[1]));
    throw MetaError{site_, "'attrs' needs a type item or a function"};
  }
  if (name == "value") {
    // A literal's value: an integer, a bool or a string, as an array
    // type's length is written (ADR 0045, step 5).
    if (args[0]->kind != K::Syntax || !args[0]->syntax)
      throw MetaError{site_, std::string("'value' needs a literal, found ") +
                                 kindName(args[0]->kind)};
    const Node &lit = *args[0]->syntax;
    if (lit.kind == NodeKind::IntLit || lit.kind == NodeKind::BoolLit ||
        lit.kind == NodeKind::StringLit ||
        (lit.kind == NodeKind::Neg && !lit.kids.empty() &&
         lit.kids[0]->kind == NodeKind::IntLit))
      return eval(lit, nullptr);
    throw MetaError{site_, std::string("'value' needs a literal, found ") +
                               syntax::nodeKindName(lit.kind)};
  }
  if (name == "bytes") {
    // A string's UTF-8 bytes, as integers: what a derive matches a key
    // against, byte by byte.
    std::vector<ValuePtr> out;
    for (unsigned char c : needName(args[0], "text"))
      out.push_back(intValue(c));
    return listValue(std::move(out));
  }
  // A core builtin, as a `where` predicate's operators expand to.
  static const std::map<std::string, std::string> ops = {
      {"eq", "="},  {"ne", "<>"},  {"lt", "<"},  {"gt", ">"},
      {"le", "<="}, {"ge", ">="},  {"add", "+"}, {"sub", "-"},
      {"mul", "*"}, {"div", "/"},  {"rem", "%"}, {"and", "&&"},
      {"or", "||"}, {"implies", "==>"},          {"iff", "<==>"},
  };
  if (auto op = ops.find(name); op != ops.end())
    return binop(op->second, args[0], args[1]);
  // The type a name names, as a type-level metaprogram builds a derived
  // type's name: `type_named (concat (name t) "_json_error")` (ADR 0045).
  if (name == "type_named") {
    if (args[0]->kind != K::Str)
      throw MetaError{site_, std::string("'type_named' needs a type's name as "
                                         "a string, found ") +
                                 kindName(args[0]->kind)};
    if (!host_.named)
      throw MetaError{site_, "'type_named' is only available in types and "
                             "constraints"};
    if (std::optional<std::string> t = host_.named(args[0]->s))
      return typeValue(*t);
    throw MetaError{site_, cat("there is no type named '", args[0]->s, "'")};
  }
  // A fact of the target being compiled for, as `Pia.Simd`'s `natural`
  // reads its vector width (ADR 0087): what the target's model gives a
  // `Target` spec, so a type-level metaprogram answers for that target.
  if (name == "target_value") {
    if (args[0]->kind != K::Str)
      throw MetaError{site_, std::string("'target_value' needs the name of a "
                                         "'Target' spec as a string, as in "
                                         "'target_value \"vector_bits\"', "
                                         "found ") +
                                 kindName(args[0]->kind)};
    if (!host_.target)
      throw MetaError{site_, "'target_value' needs a target: it is available "
                             "in a compiled program's metaprograms, types "
                             "and constraints"};
    if (std::optional<int64_t> v = host_.target(args[0]->s))
      return intValue(*v);
    throw MetaError{site_, cat("the target's model gives no integer for "
                               "'Target.",
                               args[0]->s, "'")};
  }
  if (name == "size_of" || name == "type_kind" || name == "element" ||
      name == "field_types" || name == "type_args") {
    if (args[0]->kind != K::Type)
      throw MetaError{site_, cat("'", name, "' needs a type, found ",
                                 kindName(args[0]->kind))};
    if (!host_.info)
      throw MetaError{site_, cat("'", name,
                                 "' is only available in types and "
                                 "constraints")};
    const std::string &t = args[0]->s;
    TypeInfo info = host_.info(t);
    auto types = [](const std::vector<std::string> &ts) {
      std::vector<ValuePtr> out;
      for (const std::string &x : ts) out.push_back(typeValue(x));
      return listValue(std::move(out));
    };
    if (name == "type_kind") return strValue(info.kind);
    if (name == "field_types") {
      if (info.kind != "record" && info.kind != "variant")
        throw MetaError{site_, cat("'field_types' needs a record or a variant, "
                                   "found ",
                                   t)};
      return types(info.fields);
    }
    if (name == "type_args") return types(info.args);
    if (name == "element") {
      if (!info.element)
        throw MetaError{site_,
                        cat("'element' needs an array or a slice, found ", t)};
      return typeValue(*info.element);
    }
    if (info.size) return intValue(*info.size);
    throw MetaError{site_, cat("the type ", t, " has no fixed size")};
  }
  if (name == "name") {
    const Value &v = *args[0];
    if (v.kind == K::Str) return args[0];
    if (v.kind == K::Type) return strValue(v.s);
    // A concept, as an argument, is its metaprogram (ADR 0093).
    if (v.kind == K::Closure && !v.name.empty())
      return strValue(v.name);
    if (v.kind == K::Syntax && v.syntax)
      if (std::optional<std::string> n = nodeName(*v.syntax))
        return strValue(*n);
    throw MetaError{site_,
                    std::string("'name' needs an item or a name, found ") +
                        (v.kind == K::Syntax && v.syntax
                             ? syntax::nodeKindName(v.syntax->kind)
                             : kindName(v.kind))};
  }
  // `note at s`: a note the compiler prints, at the syntax `at` or, given
  // unit, at the expansion site, for what a metaprogram reports without
  // failing.
  if (name == "test_seed")
    return intValue(static_cast<MetaInt>(testSeed_));
  if (name == "note") {
    if (args[1]->kind != K::Str)
      throw MetaError{site_, std::string("'note' needs a message, found ") +
                                 kindName(args[1]->kind)};
    syntax::SourceLoc at = site_;
    if (args[0]->kind == K::Syntax && args[0]->syntax)
      at = args[0]->syntax->loc;
    if (notes_)
      notes_->push_back({at, args[1]->s});
    return unitValue();
  }
  if (isReflectBuiltin(name))
    return reflect(name, args, listing_, site_);
  if (name == "concat" || name == "join_literals") {
    const Value &a = *args[0], &b = *args[1];
    if (a.kind == K::List && b.kind == K::List) {
      std::vector<ValuePtr> out = a.list;
      out.insert(out.end(), b.list.begin(), b.list.end());
      return listValue(std::move(out));
    }
    auto str = [&](const Value &v) {
      if (v.kind == K::Str) return v.s;
      if (v.kind == K::Int) return decimal(v.i);
      throw MetaError{site_, std::string("'concat' needs strings or lists, "
                                         "found ") +
                                 kindName(v.kind)};
    };
    return strValue(str(a) + str(b));
  }
  auto needSyntax = [&](const ValuePtr &v) -> const Node & {
    if (v->kind != K::Syntax || !v->syntax)
      throw MetaError{
          site_, cat("'", name, "' needs syntax, found ", kindName(v->kind))};
    return *v->syntax;
  };
  auto needComment = [&](const ValuePtr &v) -> const Node & {
    const Node &n = needSyntax(v);
    if (n.kind != NodeKind::Comment)
      throw MetaError{site_, cat("'", name, "' needs a comment, found ",
                                 syntax::nodeKindName(n.kind))};
    return n;
  };
  if (name == "listing") {
    std::vector<ValuePtr> out;
    for (const Node *item : listing_) out.push_back(syntaxValue(clone(*item)));
    if (program_)
      for (const NodePtr &c : program_->comments)
        out.push_back(syntaxValue(clone(*c)));
    return listValue(std::move(out));
  }
  if (name == "comments") {
    std::vector<ValuePtr> out;
    for (const NodePtr &c : needSyntax(args[0]).comments)
      out.push_back(syntaxValue(clone(*c)));
    return listValue(std::move(out));
  }
  if (name == "doc") return strValue(syntax::docText(needSyntax(args[0])));
  if (name == "text") {
    if (args[0]->kind == K::Str) return args[0];
    const Node &n = needSyntax(args[0]);
    if (n.kind == NodeKind::StringLit)
      return strValue(syntax::stringValue(n.text));
    return strValue(needComment(args[0]).text);
  }
  if (name == "style") return strValue(syntax::commentStyle(needComment(args[0])));
  if (name == "place") return strValue(syntax::commentPlace(needComment(args[0])));
  if (name == "kind") {
    // Unit, as `variants` gives for a constructor with no payload.
    if (args[0]->kind == K::Unit) return strValue("Unit");
    // A value that is not syntax says which kind of value it is, so a
    // generator can tell a list of values from a list of terms (ADR 0093).
    switch (args[0]->kind) {
    case K::Int:
      return strValue("int");
    case K::Bool:
      return strValue("bool");
    case K::Str:
      return strValue("string");
    case K::List:
      return strValue("list");
    case K::Bytes:
      return strValue("bytes");
    case K::Type:
      return strValue("type");
    case K::Closure:
    case K::Builtin:
      return strValue("function");
    default:
      break;
    }
    return strValue(syntax::nodeKindName(needSyntax(args[0]).kind));
  }
  // A goal is the lemma it is the goal of (ADR 0036, step 6): its
  // hypotheses are its `requires`, its conclusion its `ensures`.
  auto needGoal = [&](const ValuePtr &v) -> const Node & {
    const Node &n = needSyntax(v);
    // A concept's law is a goal too: Params, then Contracts (ADR 0093).
    if (n.kind == NodeKind::SigLemma && n.kids.size() >= 2)
      return n;
    if (n.kind != NodeKind::LetItem || n.kids.size() < 3)
      throw MetaError{site_, cat("'", name, "' needs a goal, found ",
                                 syntax::nodeKindName(n.kind))};
    return n;
  };
  auto contractsOf = [](const Node &g) -> const Node & {
    return g.kind == NodeKind::SigLemma ? *g.kids[1] : *g.kids[2];
  };
  if (name == "hypotheses" || name == "conclusion") {
    const Node &g = needGoal(args[0]);
    NodeKind want = name == "hypotheses" ? NodeKind::Requires : NodeKind::Ensures;
    std::vector<ValuePtr> out;
    NodePtr all;
    // Clauses joined in the form they are written in. Before expansion
    // (a tactic's goal) that is the operator `&&`; once operators have
    // expanded (an item from `listing`) it is a call of `and`, so code
    // that walks the conclusion sees one form throughout.
    const Node &contracts = contractsOf(g);
    bool expanded = !hasBinary(contracts) && hasPreludeCall(contracts);
    for (const NodePtr &c : contracts.kids) {
      if (c->kind != want || c->kids.empty()) continue;
      out.push_back(syntaxValue(clone(*c->kids[0])));
      if (!all) {
        all = clone(*c->kids[0]);
      } else if (expanded) {
        auto both = makeNode(NodeKind::Apply, c->loc);
        both->add(makeNode(NodeKind::Name, c->loc, "and"))->flags = "prelude";
        both->add(std::move(all));
        both->add(clone(*c->kids[0]));
        all = std::move(both);
      } else {
        auto both = makeNode(NodeKind::Binary, c->loc, "&&");
        both->add(std::move(all));
        both->add(clone(*c->kids[0]));
        all = std::move(both);
      }
    }
    if (name == "hypotheses") return listValue(std::move(out));
    if (!all) all = makeNode(NodeKind::BoolLit, g.loc, "true");
    return syntaxValue(std::move(all));
  }
  if (name == "params") {
    std::vector<ValuePtr> out;
    // A concept, as an argument, is its metaprogram: its type parameters
    // (ADR 0093).
    if (args[0]->kind == K::Closure) {
      for (const std::string &p : args[0]->params)
        out.push_back(strValue(p));
      return listValue(std::move(out));
    }
    for (const NodePtr &p : needGoal(args[0]).kids[0]->kids)
      if (p->kind == NodeKind::Param) out.push_back(strValue(p->text));
    return listValue(std::move(out));
  }
  // `symbol f`: f's name, with its parameters' types when the name is
  // overloaded (`bit_floor_u16`), so what a generator names after f is
  // distinct for each overload (ADR 0093).
  if (name == "symbol") {
    const Node &f = needGoal(args[0]);
    std::vector<const Node *> all = functionsNamed(f.text);
    if (all.size() < 2)
      return strValue(f.text);
    std::string s = f.text;
    for (const NodePtr &p : f.kids[0]->kids) {
      const Node *annot = p->kids.empty() ? nullptr : p->kids[0].get();
      const Node *t =
          annot && annot->kind == NodeKind::Annot && annot->kids.size() >= 2
              ? annot->kids[1].get()
              : nullptr;
      if (!t || t->kind != NodeKind::TypeName ||
          t->text.find('.') != std::string::npos) {
        // A type with no short spelling: the overload's place instead.
        auto params = [](const Node &g) {
          std::ostringstream os;
          syntax::dump(os, *g.kids[0], false);
          return os.str();
        };
        for (size_t i = 0; i < all.size(); ++i)
          if (params(*all[i]) == params(f))
            return strValue(cat(f.text, "_", i + 1));
        return strValue(f.text);
      }
      s += cat("_", t->text);
    }
    return strValue(s);
  }
  // A function's signature (ADR 0056): the type of each parameter, and
  // the return type, as written.
  if (name == "param_types") {
    std::vector<ValuePtr> out;
    for (const NodePtr &p : needGoal(args[0]).kids[0]->kids) {
      if (p->kind != NodeKind::Param)
        continue;
      const Node *annot = p->kids.empty() ? nullptr : p->kids[0].get();
      if (!annot || annot->kind != NodeKind::Annot || annot->kids.size() < 2)
        throw MetaError{site_, cat("'param_types': the parameter '", p->text,
                                   "' has no type")};
      out.push_back(syntaxValue(clone(*annot->kids[1])));
    }
    return listValue(std::move(out));
  }
  if (name == "return_type") {
    const Node &g = needGoal(args[0]);
    const Node &ret = *g.kids[1];
    if (ret.kind != NodeKind::RetAnnot || ret.kids.empty() ||
        ret.kids[0]->kind != NodeKind::Annot || ret.kids[0]->kids.size() < 2)
      throw MetaError{site_, cat("'return_type': '", g.text,
                                 "' has no return type written")};
    return syntaxValue(clone(*ret.kids[0]->kids[1]));
  }
  if (name == "subst" || name == "subst_after") {
    // No shadowing in Pia (ADR 0022), so every free occurrence of the
    // name is the one meant, and a plain replacement is capture-free.
    const Node &e = needSyntax(args[0]);
    // Or an expression, such as a field `s.view`, wherever it is written.
    const Node *whole = args[1]->kind == K::Syntax && args[1]->syntax
                            ? args[1]->syntax.get()
                            : nullptr;
    if (args[1]->kind != K::Str && !whole)
      throw MetaError{site_, cat("'", name,
                                 "' needs a name as a string, or an "
                                 "expression, found ",
                                 kindName(args[1]->kind))};
    const std::string &from = args[1]->s;
    NodePtr to = toCode(args[2], name);
    // `subst_after` replaces a parameter's value after the call, in an
    // `ensures`: what `old` reads is the value before it.
    const bool after = name == "subst_after";
    const bool isTypeCode =
        to->kind == NodeKind::TypeName || to->kind == NodeKind::TypeApp ||
        to->kind == NodeKind::SliceType || to->kind == NodeKind::ArrayType ||
        to->kind == NodeKind::RangeType;
    NodePtr out = clone(e);
    std::function<void(NodePtr &)> walk = [&](NodePtr &n) {
      if (after && n->kind == NodeKind::Apply && !n->kids.empty() &&
          n->kids[0]->kind == NodeKind::Name && n->kids[0]->text == "old")
        return;
      // A name in a type gives way to a type only, so an expression put in
      // for a value never lands where a type belongs.
      if (whole ? sameCode(*n, *whole)
                : n->text == from &&
                      (n->kind == NodeKind::Name ||
                       (n->kind == NodeKind::TypeName && isTypeCode))) {
        n = clone(*to);
        return;
      }
      for (NodePtr &k : n->kids)
        walk(k);
    };
    walk(out);
    return syntaxValue(std::move(out));
  }
  if (name == "children") {
    std::vector<ValuePtr> out;
    for (const NodePtr &k : needSyntax(args[0]).kids)
      out.push_back(syntaxValue(clone(*k)));
    return listValue(std::move(out));
  }
  if (name == "op") {
    const Node &n = needSyntax(args[0]);
    if (n.kind == NodeKind::Binary || n.kind == NodeKind::Name ||
        n.kind == NodeKind::Modifiers || n.kind == NodeKind::Quantifier ||
        n.kind == NodeKind::Binder || n.kind == NodeKind::RangeBinder)
      return strValue(n.text);
    if (n.kind == NodeKind::Apply && !n.kids.empty() &&
        n.kids[0]->kind == NodeKind::Name)
      return strValue(n.kids[0]->text);
    return strValue("");
  }
  if (name == "make_call") {
    auto code = [&](const ValuePtr &v) { return toCode(v, "make_call"); };
    if (args[1]->kind != K::List)
      throw MetaError{site_, std::string("'make_call' needs a list of "
                                         "arguments, found ") +
                                 kindName(args[1]->kind)};
    NodePtr head = code(args[0]);
    if (args[1]->list.empty()) return syntaxValue(std::move(head));
    auto call = makeNode(NodeKind::Apply, site_);
    call->add(std::move(head));
    for (const ValuePtr &a : args[1]->list) call->add(code(a));
    return syntaxValue(std::move(call));
  }
  if (name == "param") {
    if (args[0]->kind != K::Str)
      throw MetaError{site_, std::string("'param' needs a name, found ") +
                                 kindName(args[0]->kind)};
    NodePtr type;
    if (args[1]->kind == K::Str)
      type = makeNode(NodeKind::TypeName, site_, args[1]->s);
    else if (args[1]->kind == K::Syntax && args[1]->syntax &&
             args[1]->syntax->kind != NodeKind::Program)
      type = clone(*args[1]->syntax);
    else
      throw MetaError{site_, std::string("'param' needs a type, found ") +
                                 kindName(args[1]->kind)};
    auto p = makeNode(NodeKind::Param, site_, args[0]->s);
    auto annot = makeNode(NodeKind::Annot, site_);
    annot->add(makeNode(NodeKind::Modifiers, site_));
    annot->add(std::move(type));
    annot->add(makeNode(NodeKind::None, site_));
    p->add(std::move(annot));
    return syntaxValue(std::move(p));
  }
  if (name == "access" || name == "ownership") {
    // How a call uses a parameter: "in", "out" or "inout" (#1711); and
    // whether it keeps it: "borrowed" or "moved" (#747).
    const Node &p = needSyntax(args[0]);
    if (p.kind != NodeKind::Param || p.kids.empty() || p.kids[0]->kids.empty())
      throw MetaError{site_, cat("'", name, "' needs a parameter, found ",
                                 syntax::nodeKindName(p.kind))};
    const std::string mods = cat(" ", p.kids[0]->kids[0]->text, " ");
    if (name == "ownership")
      return strValue(mods.find(" moved ") != std::string::npos ? "moved"
                                                                : "borrowed");
    for (const char *way : {"inout", "out"})
      if (mods.find(cat(" ", way, " ")) != std::string::npos)
        return strValue(way);
    return strValue("in");
  }
  if (name == "with_doc") {
    if (args[0]->kind != K::Str)
      throw MetaError{site_, std::string("'with_doc' needs a string, found ") +
                                 kindName(args[0]->kind)};
    NodePtr copy = clone(needSyntax(args[1]));
    Node *target = copy.get();
    if (target->kind == NodeKind::Program) {
      if (target->kids.empty())
        throw MetaError{site_, "'with_doc' needs code to document"};
      target = target->kids[0].get();
    }
    if (target->kind == NodeKind::Comment)
      throw MetaError{site_, "'with_doc' needs code to document"};
    target->comments.insert(
        target->comments.begin(),
        syntax::makeComment(site_, args[0]->s, "doc", "leading"));
    return syntaxValue(std::move(copy));
  }
  if (name == "redefine") {
    // Marks each definition in the code as replacing the environment's
    // definition of that name. The REPL verifies the replacement like a
    // :redef cell before it commits it (docs/repl.md).
    if (!live_)
      throw MetaError{site_, "'redefine' is part of Pia.Live, which only the "
                             "REPL provides"};
    NodePtr copy = clone(needSyntax(args[0]));
    std::vector<Node *> items;
    if (copy->kind == NodeKind::Program)
      for (NodePtr &k : copy->kids) items.push_back(k.get());
    else
      items.push_back(copy.get());
    for (Node *item : items) {
      if (item->kind != NodeKind::LetItem)
        throw MetaError{site_,
                        cat("'redefine' needs definitions, found ",
                            std::string(syntax::nodeKindName(item->kind)))};
      item->flags += item->flags.empty() ? "redef" : " redef";
    }
    return syntaxValue(std::move(copy));
  }
  if (name == "fail") {
    if (args[0]->kind != K::Str)
      throw MetaError{site_, std::string("'fail' needs a string, found ") +
                                 kindName(args[0]->kind)};
    throw MetaError{site_, args[0]->s};
  }
  throw MetaError{site_, cat("unknown builtin '", name, "'")};
}

// Builds the code a quote stands for (docs/meta.md, "Quotes and splices").
class QuoteBuilder {
 public:
  QuoteBuilder(Interpreter &in, const EnvPtr &env) : in_(in), env_(env) {}

  NodePtr build(const Node &quote) {
    for (const NodePtr &k : quote.kids) collectBinders(*k, /*top=*/true);
    if (quote.kids.size() == 1) return copy(*quote.kids[0], false);
    auto items = makeNode(NodeKind::Program, in_.site_);
    for (const NodePtr &k : quote.kids) items->add(copy(*k, false));
    return items;
  }

 private:
  // Names the quote binds get fresh names, so they cannot capture names in
  // spliced code. Item names stay, since they are meant to be seen.
  void collectBinders(const Node &n, bool top) {
    if (n.kind == NodeKind::Splice) return;
    bool binds = n.kind == NodeKind::LetIn || n.kind == NodeKind::Param ||
                 n.kind == NodeKind::PVar || n.kind == NodeKind::PAs ||
                 n.kind == NodeKind::Binder ||
                 n.kind == NodeKind::RangeBinder ||
                 (n.kind == NodeKind::LetItem && !top);
    // `| None -> ...`: a constructor with no payload is written as a
    // variable is, and is no name of the quote's own (#1800).
    if (n.kind == NodeKind::PVar && !n.text.empty() && n.text[0] >= 'A' &&
        n.text[0] <= 'Z')
      binds = false;
    if (binds && !n.text.empty() && n.text[0] != '$' &&
        !renamed_.count(n.text))
      renamed_[n.text] = cat(n.text, "#", ++in_.fresh_);
    // `(t : type)` and `(r : region)` are named by types too.
    if (const std::string *type = boundType(n))
      types_.insert(*type);
    // A theory's or model's members are items, meant to be seen, so their
    // names stay; their parameters and binders are renamed (ADR 0036).
    bool members = n.kind == NodeKind::Theory || n.kind == NodeKind::Model;
    for (const NodePtr &k : n.kids) collectBinders(*k, members);
  }

  // The name of the parameter `p`, a function's or a lambda's, if it is a
  // type or a region that the quote names.
  static const std::string *boundType(const Node &p) {
    const Node *annot = nullptr;
    const std::string *name = &p.text;
    if (p.kind == NodeKind::Param && !p.kids.empty()) {
      annot = p.kids[0].get();
    } else if (p.kind == NodeKind::LParam && p.kids.size() > 1 &&
               p.kids[0]->kind == NodeKind::PVar) {
      annot = p.kids[1].get();
      name = &p.kids[0]->text;
    }
    if (!annot || annot->kids.size() < 2 || name->empty() || (*name)[0] == '$')
      return nullptr;
    const Node &t = *annot->kids[1];
    bool type = t.kind == NodeKind::TypeKind ||
                (t.kind == NodeKind::TypeName && t.text == "region");
    return type ? name : nullptr;
  }

  ValuePtr var(const std::string &spliced) {
    syntax::Node name;
    name.kind = NodeKind::Name;
    name.text = spliced.substr(1);
    return in_.lookup(name, env_);
  }

  std::string text(const ValuePtr &v) {
    if (v->kind == K::Str) return v->s;
    if (v->kind == K::Syntax && v->syntax &&
        (v->syntax->kind == NodeKind::Name ||
         v->syntax->kind == NodeKind::TypeName ||
         v->syntax->kind == NodeKind::LetItem ||
         v->syntax->kind == NodeKind::PVar))
      return v->syntax->text;
    throw MetaError{in_.site_, cat(std::string("cannot splice "),
                                   kindName(v->kind), " as a name")};
  }

  NodePtr fromValue(const ValuePtr &v, bool typePos) {
    syntax::SourceLoc site = in_.site_;
    switch (v->kind) {
      case K::Syntax: {
        const Node &n = *v->syntax;
        if (n.kind == NodeKind::Program)
          throw MetaError{site, "a list of items can only be spliced at the "
                                "top level"};
        if (n.kind == NodeKind::Comment)
          throw MetaError{site, "a comment cannot be spliced into code; use "
                                "'with_doc' to document generated code"};
        if (typePos && n.kind == NodeKind::LetItem)
          return makeNode(NodeKind::TypeName, site, n.text);
        return typePos ? asType(n) : clone(n);
      }
      case K::Str:
        return makeNode(typePos ? NodeKind::TypeName : NodeKind::Name, site,
                        v->s);
      case K::Int: {
        if (v->i >= 0)
          return makeNode(NodeKind::IntLit, site, decimal(v->i));
        auto neg = makeNode(NodeKind::Neg, site);
        neg->add(makeNode(NodeKind::IntLit, site, decimal(-v->i)));
        return neg;
      }
      case K::Bool:
        return makeNode(NodeKind::BoolLit, site, v->b ? "true" : "false");
      case K::Unit:
        return makeNode(NodeKind::Unit, site);
      default:
        throw MetaError{site, cat(std::string("cannot splice "),
                                  kindName(v->kind), " into code")};
    }
  }
  // A copy of `n` in the place of a type. What a name for a type stands
  // for, `let ages = map u8 u32`, is written as an expression, so a
  // metaprogram that reads it and splices it writes the type.
  static NodePtr asType(const Node &n) {
    NodePtr out = clone(n);
    std::function<void(Node &)> turn = [&](Node &e) {
      if (e.kind == NodeKind::Name) {
        e.kind = NodeKind::TypeName;
        e.flags.clear();
      } else if (e.kind == NodeKind::Field && e.kids.size() == 1) {
        // `Pia.Mem.Map.flat_map`, a name with its module's path.
        turn(*e.kids[0]);
        if (e.kids[0]->kind != NodeKind::TypeName)
          return;
        e.kind = NodeKind::TypeName;
        e.text = cat(e.kids[0]->text, ".", e.text);
        e.kids.clear();
      } else if (e.kind == NodeKind::Apply) {
        e.kind = NodeKind::TypeApp;
      } else if (e.kind == NodeKind::ListLit && e.kids.size() == 1) {
        e.kind = NodeKind::SliceType;
      } else {
        return;
      }
      for (const NodePtr &k : e.kids)
        turn(*k);
    };
    turn(*out);
    return out;
  }

  // A quote's comments come along, at the expansion site (ADR 0029).
  // Hygiene never looks inside them.
  void copyComments(const Node &from, Node &to, bool front) {
    std::vector<NodePtr> cs;
    for (const NodePtr &c : from.comments) {
      cs.push_back(clone(*c));
      cs.back()->loc = in_.site_;
    }
    to.comments.insert(front ? to.comments.begin() : to.comments.end(),
                       std::make_move_iterator(cs.begin()),
                       std::make_move_iterator(cs.end()));
  }

  // `$ps` with no annotation, standing for parameters.
  static bool splicesParams(const Node &p) {
    return p.kind == NodeKind::Param && p.kids.empty() && p.text.size() > 1 &&
           p.text[0] == '$' && p.text[1] != '!';
  }

  // `typeArg`: `n` is an argument of a type, such as `n` in `grid n`, which
  // may be a value.
  NodePtr copy(const Node &n, bool typePos, bool typeArg = false) {
    syntax::SourceLoc site = in_.site_;
    if (n.kind == NodeKind::Splice) {
      NodePtr out;
      if (n.text.rfind("$!", 0) == 0) {
        out = makeNode(typePos ? NodeKind::TypeName : NodeKind::Name, site,
                       n.text.substr(2));
      } else {
        ValuePtr v = n.text.empty() ? in_.eval(*n.kids[0], env_) : var(n.text);
        out = fromValue(v, typePos);
      }
      // A comment on the splice moves to the code that replaces it.
      copyComments(n, *out, /*front=*/true);
      return out;
    }
    if (n.kind == NodeKind::Quote)
      throw MetaError{site, "nested quotes are not supported yet"};
    auto out = makeNode(n.kind, site, n.text);
    out->flags = n.flags;
    copyComments(n, *out, /*front=*/false);
    if (n.kind == NodeKind::PSplice) {
      out->kind = NodeKind::PVar;
      out->text = n.text.rfind("$!", 0) == 0 ? n.text.substr(2)
                                             : text(var(n.text));
    } else if (hasBinderText(n.kind) && n.text.rfind("$!", 0) == 0) {
      out->text = n.text.substr(2);
    } else if (hasBinderText(n.kind) && !n.text.empty() && n.text[0] == '$') {
      out->text = text(var(n.text));
    } else if (n.kind == NodeKind::TypeName) {
      auto r = renamed_.find(n.text);
      if (r != renamed_.end() && (typeArg || types_.count(n.text)))
        out->text = r->second;
    } else if (n.kind != NodeKind::Field && n.kind != NodeKind::FieldInit &&
               n.kind != NodeKind::PField &&
               (hasBinderText(n.kind) || n.kind == NodeKind::Name)) {
      auto r = renamed_.find(n.text);
      if (r != renamed_.end()) {
        out->text = r->second;
      } else if (n.kind == NodeKind::Name) {
        // A free name means what it means where the metaprogram is defined:
        // a core builtin, or a top-level definition, never a local at the
        // expansion site. A name the parser made a builtin, such as `@wrap
        // e`'s `#overflow`, stays one.
        out->flags = n.flags == "prelude" || Interpreter::isCoreBuiltin(n.text)
                         ? "prelude"
                         : "toplevel";
      }
    }
    bool members = n.kind == NodeKind::Theory || n.kind == NodeKind::Model;
    for (size_t i = 0; i < n.kids.size(); ++i) {
      // `$ps` alone in a parameter list splices a list of parameters,
      // each made by `param`.
      if (n.kind == NodeKind::Params && splicesParams(*n.kids[i])) {
        ValuePtr v = var(n.kids[i]->text);
        std::vector<ValuePtr> parts;
        if (v->kind == K::List)
          parts = v->list;
        else
          parts.push_back(v);
        for (const ValuePtr &part : parts) {
          if (part->kind != K::Syntax || !part->syntax ||
              part->syntax->kind != NodeKind::Param)
            throw MetaError{site, std::string("a spliced parameter list "
                                              "holds parameters made by "
                                              "'param', not ") +
                                      kindName(part->kind)};
          out->add(clone(*part->syntax));
        }
        continue;
      }
      // `$xs` among a theory's or model's members splices a list of them.
      if (members && n.kids[i]->kind == NodeKind::Splice) {
        const Node &sp = *n.kids[i];
        ValuePtr v = sp.text.empty() ? in_.eval(*sp.kids[0], env_)
                                     : var(sp.text);
        std::vector<ValuePtr> parts;
        if (v->kind == K::List)
          parts = v->list;
        else
          parts.push_back(v);
        for (const ValuePtr &part : parts) {
          if (part->kind != K::Syntax || !part->syntax)
            throw MetaError{site, std::string("a theory's or model's members "
                                              "are items, not ") +
                                      kindName(part->kind)};
          const Node &p = *part->syntax;
          if (p.kind == NodeKind::Program)
            for (const NodePtr &k : p.kids) out->add(clone(*k));
          else
            out->add(clone(p));
        }
        continue;
      }
      // `type | $cs`: a variant's constructors, a list whose elements
      // are names, for constructors with no payload, or [name; type]
      // pairs, so a derive can make an error set with one constructor
      // per field it found (ADR 0045). A `$c` bound to a string stays
      // one constructor, which the binder splice above names.
      if (n.kind == NodeKind::Variants && n.kids[i]->kind == NodeKind::Ctor &&
          n.kids[i]->text.size() > 1 && n.kids[i]->text[0] == '$' &&
          n.kids[i]->text[1] != '!' && n.kids[i]->kids.size() == 1 &&
          n.kids[i]->kids[0]->kind == NodeKind::None &&
          var(n.kids[i]->text)->kind == K::List) {
        auto bad = [&] {
          return MetaError{site, "'type | $constructors' needs a list of names "
                                 "or [name; type] pairs"};
        };
        for (const ValuePtr &c : var(n.kids[i]->text)->list) {
          if (c->kind == K::Str) {
            auto ctor = makeNode(NodeKind::Ctor, site, c->s);
            ctor->add(makeNode(NodeKind::None, site));
            out->add(std::move(ctor));
            continue;
          }
          if (c->kind != K::List || c->list.size() != 2 ||
              c->list[0]->kind != K::Str)
            throw bad();
          auto ctor = makeNode(NodeKind::Ctor, site, c->list[0]->s);
          ctor->add(fromValue(c->list[1], /*typePos=*/true));
          out->add(std::move(ctor));
        }
        continue;
      }
      // `type { $fs }`: a record type's fields, a list of [name; type]
      // pairs, the type as syntax or its name.
      if (n.kind == NodeKind::RecordType && n.kids[i]->kind == NodeKind::Splice &&
          n.kids[i]->text.rfind("$!", 0) != 0) {
        ValuePtr v = var(n.kids[i]->text);
        auto bad = [&] {
          return MetaError{site, "'type { $fields }' needs a list of [name; type] "
                                 "pairs"};
        };
        if (v->kind != K::List) throw bad();
        for (const ValuePtr &pair : v->list) {
          if (pair->kind != K::List || pair->list.size() != 2 ||
              pair->list[0]->kind != K::Str)
            throw bad();
          auto f = makeNode(NodeKind::FieldDecl, site, pair->list[0]->s);
          auto annot = makeNode(NodeKind::Annot, site);
          annot->add(makeNode(NodeKind::Modifiers, site));
          annot->add(fromValue(pair->list[1], /*typePos=*/true));
          annot->add(makeNode(NodeKind::None, site));
          f->add(std::move(annot));
          out->add(std::move(f));
        }
        continue;
      }
      // `{ $fs }`: a record literal's fields, a list of [name; value]
      // pairs, so a derive can build a value of the type it was given.
      if (n.kind == NodeKind::RecordLit && n.kids[i]->kind == NodeKind::Splice &&
          n.kids[i]->text.rfind("$!", 0) != 0) {
        ValuePtr v = var(n.kids[i]->text);
        if (v->kind != K::List)
          throw MetaError{site, "'{ $fields }' needs a list of [name; value] "
                                "pairs"};
        for (const ValuePtr &pair : v->list) {
          if (pair->kind != K::List || pair->list.size() != 2 ||
              pair->list[0]->kind != K::Str)
            throw MetaError{site, "'{ $fields }' needs a list of [name; value] "
                                  "pairs"};
          auto f = makeNode(NodeKind::FieldInit, site, pair->list[0]->s);
          f->add(fromValue(pair->list[1], false));
          out->add(std::move(f));
        }
        continue;
      }
      // `[ $xs ]`: a list spliced among a list literal's elements is
      // its elements, so a derive can write a buffer of bytes it computed
      // (ADR 0045, step 4).
      if (n.kind == NodeKind::ListLit && n.kids[i]->kind == NodeKind::Splice &&
          n.kids[i]->text.rfind("$!", 0) != 0) {
        const Node &sp = *n.kids[i];
        ValuePtr v = sp.text.empty() ? in_.eval(*sp.kids[0], env_)
                                     : var(sp.text);
        if (v->kind == K::List) {
          for (const ValuePtr &part : v->list) out->add(fromValue(part, false));
          continue;
        }
        out->add(fromValue(v, false));
        continue;
      }
      bool typeArg = (n.kind == NodeKind::TypeApp && i > 0) ||
                     n.kind == NodeKind::TypeInst;
      out->add(copy(*n.kids[i], isTypePosition(n.kind, i), typeArg));
    }
    return out;
  }

  Interpreter &in_;
  EnvPtr env_;
  std::map<std::string, std::string> renamed_;
  // The renamed names that are types or regions.
  std::set<std::string> types_;
};

ValuePtr Interpreter::quote(const Node &n, const EnvPtr &env) {
  return syntaxValue(QuoteBuilder(*this, env).build(n));
}

}  // namespace pia::meta
