// Test mode: `@test` items and run cases (ADR 0056, ADR 0093). See
// TestMode.h.

#include "TestMode.h"

#include "sema/Sema.h"
#include "support/Cat.h"
#include "syntax/Parser.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/StringExtras.h"
#include <algorithm>
#include <cstdint>
#include <functional>
#include <map>
#include <set>
#include <sstream>
#include <utility>

namespace pia::testmode {
namespace {

using syntax::Node;
using syntax::NodeKind;
using syntax::NodePtr;

// The attributes on a let item's return annotation, where `@case` is.
const Node *attrsOf(const Node &item) {
  if (item.kind != NodeKind::LetItem || item.kids.size() < 2)
    return nullptr;
  const Node &ret = *item.kids[1];
  if (ret.kind != NodeKind::RetAnnot)
    return nullptr;
  for (const NodePtr &k : ret.kids)
    if (k->kind == NodeKind::Attrs)
      return k.get();
  return nullptr;
}

// `@case(run|compiled|example, f, k)`: a case checked by running f, and
// `@case(law_run, T.axiom, k)`: an instance checked by running T's foreign
// model.
Node *runAttribute(const Node &item) {
  const Node *attrs = attrsOf(item);
  if (!attrs)
    return nullptr;
  for (const NodePtr &a : attrs->kids)
    if (a->text == "case" && a->kids.size() >= 3 &&
        a->kids[0]->kind == NodeKind::Name &&
        (a->kids[0]->text == "run" || a->kids[0]->text == "compiled" ||
         a->kids[0]->text == "example" || a->kids[0]->text == "law_run" ||
         a->kids[0]->text == "prop" || a->kids[0]->text == "walk" ||
         a->kids[0]->text == "property" || a->kids[0]->text == "prop_row" ||
         a->kids[0]->text == "prop_plan"))
      return a.get();
  return nullptr;
}

// What the walk an item is calls, from `@case(walk_calls, f, "...")`. Unlike
// a run case, the walk itself is a function that the program keeps.
const Node *walkCalls(const Node &item) {
  if (const Node *attrs = attrsOf(item))
    for (const NodePtr &a : attrs->kids)
      if (a->text == "case" && a->kids.size() == 3 &&
          a->kids[0]->kind == NodeKind::Name &&
          a->kids[0]->text == "walk_calls")
        return a->kids[2].get();
  return nullptr;
}

const Node *typeOf(const Node &param) {
  for (const NodePtr &k : param.kids)
    if (k->kind == NodeKind::Annot && k->kids.size() >= 2)
      return k->kids[1].get();
  return nullptr;
}

bool literal(const Node &n, __int128 &v) {
  if (n.kind == NodeKind::IntLit) {
    v = 0;
    for (char c : n.text) {
      if (c == '_')
        continue;
      if (c < '0' || c > '9')
        return false;
      v = v * 10 + (c - '0');
    }
    return true;
  }
  if (n.kind == NodeKind::Neg && n.kids.size() == 1 && literal(*n.kids[0], v)) {
    v = -v;
    return true;
  }
  return false;
}

std::string text128(__int128 v) {
  if (v == 0)
    return "0";
  bool neg = v < 0;
  unsigned __int128 u = neg ? -static_cast<unsigned __int128>(v)
                            : static_cast<unsigned __int128>(v);
  std::string s;
  while (u) {
    s.insert(s.begin(), char('0' + int(u % 10)));
    u /= 10;
  }
  return neg ? cat("-", s) : s;
}

// The storage of an integer range, as IntType::getStorageWidth chooses it:
// the narrowest of 8, 16, 32 and 64 bits, signed when the range is.
CType storage(__int128 lo, __int128 hi) {
  CType t;
  t.isSigned = lo < 0;
  for (int bits : {8, 16, 32, 64}) {
    __int128 min = t.isSigned ? -(static_cast<__int128>(1) << (bits - 1)) : 0;
    __int128 max = t.isSigned ? (static_cast<__int128>(1) << (bits - 1)) - 1
                              : (static_cast<__int128>(1) << bits) - 1;
    if (min <= lo && hi <= max) {
      t.name = cat(std::string(t.isSigned ? "int" : "uint"), bits, "_t");
      return t;
    }
  }
  t.name = t.isSigned ? "int64_t" : "uint64_t";
  return t;
}

class Types {
public:
  explicit Types(const Node &program) {
    for (const NodePtr &item : program.kids)
      if (item->kind == NodeKind::LetItem && !item->kids.empty() &&
          item->kids.back()->kind == NodeKind::TypeValue)
        aliases_[item->text] = item->kids.back().get();
  }

  bool scalar(const Node *t, CType &out, int depth = 0) const {
    if (!t || depth > 16)
      return false;
    if (t->kind == NodeKind::TypeValue && !t->kids.empty())
      return scalar(t->kids[0].get(), out, depth + 1);
    if (t->kind == NodeKind::RangeType && t->kids.size() == 2) {
      __int128 lo, hi;
      if (!literal(*t->kids[0], lo) || !literal(*t->kids[1], hi))
        return false;
      out = storage(lo, hi);
      return true;
    }
    if (t->kind != NodeKind::TypeName)
      return false;
    static const std::map<std::string, CType> builtins = {
        {"u8", {"uint8_t", false, false, ""}},
        {"u16", {"uint16_t", false, false, ""}},
        {"u32", {"uint32_t", false, false, ""}},
        {"u64", {"uint64_t", false, false, ""}},
        {"usize", {"uint64_t", false, false, ""}},
        {"i8", {"int8_t", true, false, ""}},
        {"i16", {"int16_t", true, false, ""}},
        {"i32", {"int32_t", true, false, ""}},
        {"i64", {"int64_t", true, false, ""}},
        {"isize", {"int64_t", true, false, ""}},
        {"bool", {"bool", false, true, ""}}};
    auto b = builtins.find(t->text);
    if (b != builtins.end()) {
      out = b->second;
      return true;
    }
    auto a = aliases_.find(t->text);
    return a != aliases_.end() && scalar(a->second, out, depth + 1);
  }

private:
  std::map<std::string, const Node *> aliases_;
};

// A parameter's type as written, for the report.
std::string spelling(const Node *t) {
  if (t && t->kind == NodeKind::TypeName)
    return t->text;
  if (t && t->kind == NodeKind::RangeType && t->kids.size() == 2)
    return cat("int{", t->kids[0]->text, "..", t->kids[1]->text, "}");
  // `[u8; 4]`; an array of anything else is left for its value to say.
  if (t && t->kind == NodeKind::ArrayType && t->kids.size() == 2 &&
      t->kids[1]->kind == NodeKind::IntLit)
    if (std::string e = spelling(t->kids[0].get()); e != "?")
      return cat("[", e, "; ", t->kids[1]->text, "]");
  return "?";
}

bool isUnitType(const Node *t) {
  return t && (t->kind == NodeKind::UnitType ||
               (t->kind == NodeKind::TypeName && t->text == "unit"));
}

// Whether a call may write a parameter of integer type, `inout` or `out`.
bool isWritten(const Node &param) {
  if (param.kids.empty() || param.kids[0]->kids.empty())
    return false;
  const std::string &mods = param.kids[0]->kids[0]->text;
  return sema::hasModifier(mods, "inout") || sema::hasModifier(mods, "out");
}

// `p = v` for each parameter p in a requires, after expansion: `eq p v`.
void pins(const Node &e, std::map<std::string, const Node *> &out) {
  if (e.kind == NodeKind::Apply && e.kids.size() == 3 &&
      e.kids[0]->kind == NodeKind::Name && e.kids[0]->text == "eq" &&
      e.kids[1]->kind == NodeKind::Name) {
    out.emplace(e.kids[1]->text, e.kids[2].get());
    return;
  }
  if (e.kind == NodeKind::Apply && !e.kids.empty() &&
      e.kids[0]->kind == NodeKind::Name && e.kids[0]->text == "and")
    for (size_t i = 1; i < e.kids.size(); ++i)
      pins(*e.kids[i], out);
}

// The C literal of a pinned input.
bool cLiteral(const Node &v, const CType &t, std::string &out) {
  if (t.isBool) {
    if (v.kind != NodeKind::BoolLit)
      return false;
    out = v.text == "true" ? "true" : "false";
    return true;
  }
  __int128 x;
  if (!literal(v, x))
    return false;
  if (t.isSigned && x == -(static_cast<__int128>(1) << 63))
    out = "(-9223372036854775807LL - 1)";
  else
    out = cat("(", t.name, ")", text128(x), (t.isSigned ? "LL" : "ULL"));
  return true;
}

// `e` with the name `from` as `to`.
NodePtr renamed(const Node &e, const std::string &from, const std::string &to) {
  NodePtr out = syntax::clone(e);
  if (out->kind == NodeKind::Name && out->text == from)
    out->text = to;
  for (NodePtr &k : out->kids)
    k = renamed(*k, from, to);
  return out;
}

// The foreign models in the program (ADR 0102, section 6): each theory's
// model whose spec functions are `extern`, with its functions and the
// carriers of its sorts.
struct ForeignModel {
  std::string name;
  std::map<std::string, const Node *> functions; // f -> `let spec f ...`
  std::map<std::string, const Node *> carriers;  // sort -> its type
};

bool externBody(const Node &item) {
  if (item.kind != NodeKind::LetItem || item.kids.size() < 4)
    return false;
  const Node &body = *item.kids[3];
  return body.kind == NodeKind::Apply && !body.kids.empty() &&
         body.kids[0]->kind == NodeKind::Name && body.kids[0]->text == "extern";
}

std::map<std::string, ForeignModel> foreignModels(const Node &program) {
  std::map<std::string, ForeignModel> out;
  for (const NodePtr &item : program.kids) {
    if (item->kind != NodeKind::Model || item->kids.empty())
      continue;
    bool foreign = false;
    for (size_t i = 1; i < item->kids.size(); ++i)
      foreign |= externBody(*item->kids[i]);
    if (!foreign)
      continue;
    ForeignModel m;
    m.name = item->text;
    for (size_t i = 1; i < item->kids.size(); ++i) {
      const Node &k = *item->kids[i];
      if (k.kind == NodeKind::SortItem && !k.kids.empty())
        m.carriers[k.text] = k.kids[0].get();
      else if (k.kind == NodeKind::LetItem)
        m.functions[k.text] = &k;
    }
    out[item->kids[0]->text] = std::move(m);
  }
  return out;
}

// The plain function a probe calls in place of the model's `m.f`: the same
// extern, with `ensures true`, since the theory's axioms are its contract
// and they are what the run checks.
std::string externName(const std::string &model, const std::string &f) {
  return cat("pia_test_extern_", model, "_", f);
}

// A type of the model's, with its sorts' names replaced by their carriers.
NodePtr carried(const Node &type, const ForeignModel &m) {
  if (type.kind == NodeKind::TypeName)
    if (auto c = m.carriers.find(type.text); c != m.carriers.end())
      return syntax::clone(*c->second);
  NodePtr out = syntax::clone(type);
  for (NodePtr &k : out->kids)
    k = carried(*k, m);
  return out;
}

const Node *resultType(const Node &item) {
  if (item.kids.size() < 2 || item.kids[1]->kind != NodeKind::RetAnnot ||
      item.kids[1]->kids.empty())
    return nullptr;
  const Node &annot = *item.kids[1]->kids[0];
  return annot.kids.size() >= 2 ? annot.kids[1].get() : nullptr;
}

// The member `f` that `n` calls, when n is `T.f` or `T.f args` for a spec
// function of the model; "" otherwise.
std::string specCalled(const Node &n, const std::string &theory,
                       const ForeignModel &m) {
  const Node *head = &n;
  if (n.kind == NodeKind::Apply && !n.kids.empty())
    head = n.kids[0].get();
  if (head->kind != NodeKind::Name || head->text.size() <= theory.size() + 1 ||
      head->text.compare(0, theory.size() + 1, cat(theory, ".")) != 0)
    return "";
  std::string f = head->text.substr(theory.size() + 1);
  return m.functions.count(f) ? f : "";
}

// `e` with every call of the theory's spec functions calling the model's
// externs instead.
void toExterns(Node &e, const std::string &theory, const ForeignModel &m) {
  if (e.kind == NodeKind::Name) {
    std::string f = specCalled(e, theory, m);
    if (!f.empty()) {
      e.text = externName(m.name, f);
      e.flags.clear();
    }
    return;
  }
  for (NodePtr &k : e.kids)
    toExterns(*k, theory, m);
}

// Replaces each call of the theory's spec functions in `slot` with a
// probe's name, `pia_probe_j`, and records the probe, a call whose result
// the run reads. An extern takes and returns scalars only, so a foreign
// model's sorts are carried by integers, such as a C handle, and every
// call's result is one. Returns false, with the reason, for a call a run
// cannot read.
bool probe(NodePtr &slot, const std::string &theory, const ForeignModel &m,
           const Types &types, RunCase &c, std::string &why) {
  Node &n = *slot;
  auto record = [&](CType t, NodePtr typeNode) {
    // A call the instance makes twice is run once.
    std::string text = syntax::show(n);
    for (size_t j = 0; j < c.probes.size(); ++j)
      if (c.probes[j].text == text) {
        slot =
            syntax::makeNode(NodeKind::Name, n.loc, cat("pia_probe_", j + 1));
        return;
      }
    Probe p;
    p.caller = cat(c.caller, "_", c.probes.size() + 1);
    p.text = syntax::show(n);
    p.type = std::move(t);
    p.typeNode = std::move(typeNode);
    p.body = syntax::clone(n);
    toExterns(*p.body, theory, m);
    std::string local = cat("pia_probe_", c.probes.size() + 1);
    c.probes.push_back(std::move(p));
    slot = syntax::makeNode(NodeKind::Name, n.loc, local);
  };
  std::string f = specCalled(n, theory, m);
  if (!f.empty()) {
    const Node *r = resultType(*m.functions.at(f));
    NodePtr type = r ? carried(*r, m) : nullptr;
    CType t;
    if (!type || !types.scalar(type.get(), t)) {
      why = cat("'", syntax::show(n),
                "' is not an integer or a bool, which is all a run reads yet");
      return false;
    }
    t.pia = spelling(type.get());
    record(std::move(t), std::move(type));
    return true;
  }
  for (NodePtr &k : n.kids)
    if (!probe(k, theory, m, types, c, why))
      return false;
  return true;
}

// A law_run case: the lemma's parameters are the axiom's, other than its
// sorts', each pinned; its ensures is the instance.
void lawCase(const Node &item, RunCase &c, const Types &types,
             const std::map<std::string, ForeignModel> &models,
             syntax::Diagnostics &diags, std::vector<RunCase> &cases) {
  std::string what = cat("case ", c.number, " of '", c.function, "'");
  std::string theory = c.function.substr(0, c.function.rfind('.'));
  auto fm = models.find(theory);
  if (fm == models.end()) {
    diags.error(c.loc, cat(what, " runs the theory '", theory,
                           "' against its foreign model, and there is none "
                           "in this file"));
    return;
  }
  const ForeignModel &m = fm->second;
  c.model = m.name;
  std::map<std::string, const Node *> pinned;
  const Node &contracts = *item.kids[2];
  for (const NodePtr &cl : contracts.kids)
    if (cl->kind == NodeKind::Requires && !cl->kids.empty())
      pins(*cl->kids[0], pinned);
  for (const NodePtr &pp : item.kids[0]->kids) {
    const Node &p = *pp;
    if (p.kind != NodeKind::Param)
      continue;
    CType t;
    if (!types.scalar(typeOf(p), t)) {
      c.unrunnable = cat("the type of '", p.text,
                         "' is not an integer or a bool, which is all a run "
                         "case passes yet");
      break;
    }
    auto v = pinned.find(p.text);
    std::string lit;
    if (v == pinned.end() || !cLiteral(*v->second, t, lit)) {
      diags.error(c.loc, cat(what, " does not pin '", p.text, "' to a value"));
      return;
    }
    t.pia = spelling(typeOf(p));
    c.params.push_back(p.text);
    c.paramTypes.push_back(t);
    c.inputs.push_back(lit);
  }
  c.result.name = "bool";
  c.result.isBool = true;
  if (!c.unrunnable.empty()) {
    cases.push_back(std::move(c));
    return;
  }
  // The instance is the one clause: the axiom's hypotheses imply its
  // conclusion, and only the whole of it says whether the law holds.
  // The probes' callers are named after the case's, which runCases gives
  // once every case is known.
  c.caller = cat("pia_test_law_", cases.size() + 1);
  for (const NodePtr &cl : contracts.kids) {
    if (cl->kind != NodeKind::Ensures || cl->kids.empty())
      continue;
    NodePtr e = syntax::clone(*cl->kids[0]);
    c.instance = syntax::show(*e);
    std::string why;
    if (!probe(e, theory, m, types, c, why)) {
      c.unrunnable = why;
      c.probes.clear();
      break;
    }
    c.check = std::move(e);
  }
  if (c.unrunnable.empty() && !c.check)
    c.unrunnable = "it has no ensures";
  c.lemma = &item;
  cases.push_back(std::move(c));
}

} // namespace

void applyTestItems(Node &program, bool testMode) {
  std::vector<NodePtr> kept;
  for (NodePtr &item : program.kids) {
    if (item->kind == NodeKind::FileAttr && item->text == "test") {
      if (testMode)
        for (NodePtr &k : item->kids)
          kept.push_back(std::move(k));
      continue;
    }
    kept.push_back(std::move(item));
  }
  program.kids = std::move(kept);
}

std::vector<AnyOrder> applyAnyOrder(Node &program, bool testMode) {
  auto marked = [](const Node &item) {
    const Node *attrs = attrsOf(item);
    return attrs && llvm::any_of(attrs->kids, [](const NodePtr &a) {
             return a->kind == NodeKind::Attribute && a->text == "anyorder";
           });
  };
  std::vector<AnyOrder> found;
  for (const NodePtr &item : program.kids)
    if (marked(*item))
      found.push_back({item->text, item->loc});
  // IRGen says what is wrong with a function that takes something.
  bool given = llvm::any_of(program.kids, [&](const NodePtr &item) {
    return marked(*item) && (item->kind != NodeKind::LetItem ||
                             llvm::any_of(item->kids[0]->kids, [](auto &p) {
                               return p->kind != NodeKind::ParamUnit;
                             }));
  });
  if (found.empty())
    return found;
  llvm::erase_if(program.kids, [&](const NodePtr &item) {
    return testMode ? item->kind == NodeKind::LetItem && item->text == "main"
                    : marked(*item);
  });
  if (!testMode || given)
    return {};
  // The search reads each function's name from the one that calls it.
  std::string text = "let pia_orders_case () : u32 @threadsafe\n"
                     "  ensures true\n"
                     "= extern \"pia_orders_case\"\n";
  std::string choose;
  for (const auto &[k, f] : llvm::enumerate(found)) {
    std::string name = cat("pia_anyorder_", k, "_", f.name);
    text += cat("let ", name, " () : i32 = if ", f.name, " () then 0 else 1\n");
    choose += cat("if k = ", k, " then ", name, " () else ");
  }
  text +=
      cat("let main () : i32 = let k = pia_orders_case () in ", choose, "1\n");
  syntax::Diagnostics none; // the text is ours
  NodePtr added = syntax::parseProgram(text, none);
  std::function<void(Node &)> place = [&](Node &n) {
    n.loc = found.front().loc;
    for (NodePtr &k : n.kids)
      place(*k);
  };
  for (NodePtr &item : added->kids) {
    place(*item);
    program.kids.push_back(std::move(item));
  }
  return found;
}

std::vector<RunCase> runCases(const Node &program, syntax::Diagnostics &diags,
                              bool runProved,
                              const std::vector<Replay> &replays) {
  Types types(program);
  std::map<std::string, ForeignModel> models = foreignModels(program);
  std::vector<RunCase> cases;
  std::set<std::string> walks; // the functions whose runs are walks
  std::map<std::string, std::vector<Property::Called>> calls; // by the walk
  for (const NodePtr &item : program.kids) {
    if (const Node *w = walkCalls(*item)) {
      // `Stack.empty=c_new,Stack.push=c_push`, the maker first.
      for (llvm::StringRef call : llvm::split(w->text, ',')) {
        auto [operation, function] = call.split('=');
        std::vector<Property::Called> &all = calls[item->text];
        all.push_back({operation.str(), function.str(),
                       static_cast<int>(all.size()) - 1});
      }
      continue;
    }
    Node *a = runAttribute(*item);
    if (!a)
      continue;
    RunCase c;
    c.loc = item->loc;
    c.kind = a->kids[0]->text;
    c.function = a->kids[1]->text;
    if (c.kind == "walk")
      walks.insert(item->text);
    if ((c.kind == "compiled" && !runProved) || c.kind == "prop" ||
        c.kind == "walk")
      continue;
    if (c.isRow()) {
      __int128 k, built;
      if (a->kids.size() != 5 || a->kids[2]->kind != NodeKind::Name ||
          !literal(*a->kids[3], k) || !literal(*a->kids[4], built)) {
        diags.error(a->loc,
                    "@case(prop_row, f, p, k, built) needs the property's "
                    "function and two numbers");
        continue;
      }
      c.property.built = static_cast<int>(built);
      c.property.prop = a->kids[2]->text;
      c.property.runs = 1;
      c.number = static_cast<int>(k);
      c.caller = item->text;
      cases.push_back(std::move(c));
      continue;
    }
    if (c.isProperty()) {
      __int128 n[5] = {0, 0, 0, 0, 0};
      bool ok = a->kids.size() == 8 && a->kids[2]->kind == NodeKind::Name;
      for (size_t i = 0; ok && i < 5; ++i)
        ok = literal(*a->kids[i + 3], n[i]) && n[i] >= 0;
      if (!ok) {
        diags.error(a->loc,
                    "@case(property, f, p, runs, max_size, seed, "
                    "built, drawn) needs the property's function and five "
                    "numbers");
        continue;
      }
      c.property.prop = a->kids[2]->text;
      c.property.runs = static_cast<unsigned long long>(n[0]);
      c.property.maxSize = static_cast<unsigned long long>(n[1]);
      c.property.seed = static_cast<unsigned long long>(n[2]);
      c.property.built = static_cast<int>(n[3]);
      c.property.drawn = static_cast<unsigned long long>(n[4]);
      c.seed = text128(n[2]);
      c.caller = item->text;
      cases.push_back(std::move(c));
      continue;
    }
    __int128 k;
    if (!literal(*a->kids[2], k)) {
      diags.error(a->loc,
                  cat("@case(", c.kind, ", f, k) needs the case's number"));
      continue;
    }
    c.number = static_cast<int>(k);
    __int128 s;
    if (a->kids.size() >= 4 && literal(*a->kids[3], s))
      c.seed = a->kids[3]->text;
    if (c.law()) {
      lawCase(*item, c, types, models, diags, cases);
      continue;
    }
    std::string what = cat(c.label(), " ", c.number, " of '", c.function, "'");
    // The lemma states the call: f's parameters with their types, then
    // f's result, and a requires that pins each parameter to its input.
    const Node &lps = *item->kids[0];
    if (lps.kids.empty()) {
      diags.error(a->loc, cat(what, " has no parameter for f's result"));
      continue;
    }
    std::map<std::string, const Node *> pinned;
    const Node &contracts = *item->kids[2];
    for (const NodePtr &cl : contracts.kids)
      if (cl->kind == NodeKind::Requires && !cl->kids.empty())
        pins(*cl->kids[0], pinned);
    bool ok = true;
    for (size_t i = 0; i + 1 < lps.kids.size(); ++i) {
      const Node &p = *lps.kids[i];
      CType t;
      if (!types.scalar(typeOf(p), t)) {
        c.unrunnable = cat("the type of '", p.text,
                           "' is not an integer or a bool, which is all a run "
                           "case passes yet");
        break;
      }
      auto v = pinned.find(p.text);
      std::string lit;
      if (v == pinned.end() || !cLiteral(*v->second, t, lit)) {
        diags.error(a->loc,
                    cat(what, " does not pin '", p.text, "' to a value"));
        ok = false;
        break;
      }
      t.pia = spelling(typeOf(p));
      t.written = isWritten(p);
      c.params.push_back(p.text);
      c.paramTypes.push_back(t);
      c.inputs.push_back(lit);
    }
    if (!ok)
      continue;
    if (isUnitType(typeOf(*lps.kids.back())))
      c.result.name = "void";
    else if (c.unrunnable.empty() &&
             !types.scalar(typeOf(*lps.kids.back()), c.result))
      c.unrunnable = "its result is not an integer or a bool, which is all a "
                     "run case reads yet";
    if (!c.unrunnable.empty()) {
      cases.push_back(std::move(c));
      continue;
    }
    bool any = false;
    for (const NodePtr &cl : contracts.kids)
      any |= cl->kind == NodeKind::Ensures && !cl->kids.empty();
    if (!any)
      c.unrunnable = "it has no ensures";
    // An example's ensures is `f_result = v`: the value it expects.
    for (const NodePtr &cl : contracts.kids)
      if (c.kind == "example" && cl->kind == NodeKind::Ensures &&
          !cl->kids.empty()) {
        const Node &e = *cl->kids[0];
        if (e.kind == NodeKind::Apply && e.kids.size() == 3)
          c.expected =
              e.kids[2]->kind == NodeKind::Neg && !e.kids[2]->kids.empty()
                  ? cat("-", e.kids[2]->kids[0]->text)
                  : e.kids[2]->text;
      }
    c.lemma = item.get();
    cases.push_back(std::move(c));
  }
  // What a row that breaks a property is called with.
  std::map<std::string, const Node *> items;
  for (const NodePtr &item : program.kids)
    if (item->kind == NodeKind::LetItem)
      items.emplace(item->text, item.get());
  for (RunCase &c : cases) {
    c.property.walk = walks.count(c.property.prop) != 0;
    auto steps = items.find(cat(c.function, "_step"));
    if (!c.property.walk || steps == items.end())
      continue;
    c.property.calls = calls[c.function];
    const Node &type = *steps->second->kids.back();
    if (!type.kids.empty() && type.kids[0]->kind == NodeKind::Variants)
      for (const NodePtr &k : type.kids[0]->kids)
        c.property.operations.push_back(k->text);
  }
  for (RunCase &c : cases)
    if (auto p = items.find(c.property.prop);
        c.isProperty() && p != items.end())
      for (const NodePtr &q : p->second->kids[0]->kids)
        if (q->kind == NodeKind::Param) {
          c.property.args.push_back(
              {q->text, spelling(typeOf(*q)), isWritten(*q)});
        }
  // A row kept as its choices is drawn by the property that drew it first.
  for (const Replay &r : replays) {
    auto of = std::find_if(cases.begin(), cases.end(), [&](const RunCase &c) {
      return c.kind == "property" && c.function == r.function;
    });
    if (of == cases.end()) {
      diags.error(r.loc, cat("this row is the choices of a property of '",
                             r.function, "', which the file does not check"));
      continue;
    }
    RunCase c;
    c.kind = "prop_row";
    c.function = of->function;
    c.caller = of->caller;
    c.loc = r.loc;
    c.number = r.number;
    c.property = of->property;
    c.property.runs = 1;
    c.property.maxSize = r.size;
    c.property.choices = r.choices;
    c.property.replay = true;
    cases.push_back(std::move(c));
  }
  // Two overloads of f share f's name and their cases' numbers, so each
  // case names its parameters' types too.
  std::map<std::string, std::set<std::string>> shapes;
  auto shape = [](const RunCase &c) {
    std::string s;
    for (const CType &t : c.paramTypes)
      s += (s.empty() ? "" : ", ") + t.pia;
    return s;
  };
  for (const RunCase &c : cases)
    shapes[c.function].insert(shape(c));
  for (size_t i = 0; i < cases.size(); ++i) {
    RunCase &c = cases[i];
    if (c.law() || c.isProperty())
      continue;
    c.caller = cat("pia_test_case_", i + 1);
    if (std::any_of(c.paramTypes.begin(), c.paramTypes.end(),
                    [](const CType &t) { return t.written; }))
      c.checkedBy = cat(c.caller, "_checked");
    if (shapes[c.function].size() > 1)
      c.overload = shape(c);
  }
  return cases;
}

namespace {

// `let name (params) : type requires (the case's pins) = body`.
NodePtr callerItem(const Node &lemma, const std::string &name, NodePtr type,
                   NodePtr body) {
  auto fn = syntax::makeNode(NodeKind::LetItem, lemma.loc, name);
  auto params = syntax::makeNode(NodeKind::Params, lemma.loc);
  for (const NodePtr &p : lemma.kids[0]->kids)
    params->add(syntax::clone(*p));
  if (params->kids.empty())
    params->add(syntax::makeNode(NodeKind::ParamUnit, lemma.loc));
  fn->add(std::move(params));
  auto annot = syntax::makeNode(NodeKind::Annot, lemma.loc);
  annot->add(syntax::makeNode(NodeKind::Modifiers, lemma.loc));
  annot->add(std::move(type));
  annot->add(syntax::makeNode(NodeKind::None, lemma.loc));
  auto ret = syntax::makeNode(NodeKind::RetAnnot, lemma.loc);
  ret->add(std::move(annot));
  ret->add(syntax::makeNode(NodeKind::Attrs, lemma.loc));
  fn->add(std::move(ret));
  auto contracts = syntax::makeNode(NodeKind::Contracts, lemma.loc);
  for (const NodePtr &cl : lemma.kids[2]->kids)
    if (cl->kind == NodeKind::Requires)
      contracts->add(syntax::clone(*cl));
  fn->add(std::move(contracts));
  fn->add(std::move(body));
  return fn;
}

// The foreign model's externs, each as a plain function with `ensures
// true` that a probe can call, and each probe's caller.
void addLawCallers(Node &program, const std::vector<RunCase> &cases) {
  std::map<std::string, ForeignModel> models = foreignModels(program);
  std::set<std::string> declared;
  std::vector<NodePtr> out;
  for (const RunCase &c : cases) {
    if (!c.law() || !c.unrunnable.empty() || !c.lemma)
      continue;
    std::string theory = c.function.substr(0, c.function.rfind('.'));
    const ForeignModel &m = models.at(theory);
    if (declared.insert(m.name).second)
      for (const auto &[f, item] : m.functions) {
        NodePtr decl = syntax::clone(*item);
        decl->text = externName(m.name, f);
        decl->flags.clear();
        for (NodePtr &p : decl->kids[0]->kids)
          p = carried(*p, m);
        decl->kids[1] = carried(*decl->kids[1], m);
        auto ensures = syntax::makeNode(NodeKind::Ensures, item->loc);
        ensures->add(syntax::makeNode(NodeKind::BoolLit, item->loc, "true"));
        decl->kids[2]->add(std::move(ensures));
        out.push_back(std::move(decl));
      }
    for (const Probe &p : c.probes) {
      NodePtr type = syntax::clone(*p.typeNode);
      out.push_back(callerItem(*c.lemma, p.caller, std::move(type),
                               syntax::clone(*p.body)));
    }
    // The instance, checked on what the probes returned.
    const syntax::SourceLoc at = c.lemma->loc;
    NodePtr check =
        callerItem(*c.lemma, c.caller, syntax::makeNode(NodeKind::UnitType, at),
                   syntax::makeNode(NodeKind::Unit, at));
    Node &params = *check->kids[0];
    if (!c.probes.empty() && params.kids[0]->kind == NodeKind::ParamUnit)
      params.kids.clear();
    for (size_t j = 0; j < c.probes.size(); ++j) {
      auto p = syntax::makeNode(NodeKind::Param, at, cat("pia_probe_", j + 1));
      auto annot = syntax::makeNode(NodeKind::Annot, at);
      annot->add(syntax::makeNode(NodeKind::Modifiers, at));
      annot->add(syntax::clone(*c.probes[j].typeNode));
      annot->add(syntax::makeNode(NodeKind::None, at));
      p->add(std::move(annot));
      params.add(std::move(p));
    }
    auto ensures = syntax::makeNode(NodeKind::Ensures, at);
    ensures->add(syntax::clone(*c.check));
    check->kids[2]->add(std::move(ensures));
    out.push_back(std::move(check));
  }
  for (NodePtr &item : out)
    program.kids.push_back(std::move(item));
}

// The caller the harness calls when the function writes a parameter, which
// it hands back beside its result (docs/codegen.md): it takes each input as
// a value, and calls `checked`, whose ensures speaks of the parameters
// after the call and before it, on a variable of its own.
//
//   let pia_test_case_1 (pia_in_n : u8) (d : u8) : unit
//     requires pia_in_n = 5 && d = 2
//   = let n : mutable u8 = pia_in_n in pia_test_case_1_checked n d
NodePtr valueCaller(const RunCase &c, const Node &checked) {
  auto fn = syntax::makeNode(NodeKind::LetItem, checked.loc, c.caller);
  auto params = syntax::makeNode(NodeKind::Params, checked.loc);
  auto contracts = syntax::makeNode(NodeKind::Contracts, checked.loc);
  for (const NodePtr &cl : checked.kids[2]->kids)
    if (cl->kind == NodeKind::Requires)
      contracts->add(syntax::clone(*cl));
  auto body = syntax::makeNode(NodeKind::Apply, checked.loc);
  body->add(syntax::makeNode(NodeKind::Name, checked.loc, c.checkedBy));
  for (const std::string &p : c.params)
    body->add(syntax::makeNode(NodeKind::Name, checked.loc, p));
  for (size_t i = 0; i < c.params.size(); ++i) {
    NodePtr p = syntax::clone(*checked.kids[0]->kids[i]);
    if (c.paramTypes[i].written) {
      const std::string in = cat("pia_in_", p->text);
      for (NodePtr &cl : contracts->kids)
        cl = renamed(*cl, p->text, in);
      auto let = syntax::makeNode(NodeKind::LetIn, checked.loc, p->text);
      let->add(syntax::makeNode(NodeKind::Params, checked.loc));
      auto ret = syntax::makeNode(NodeKind::RetAnnot, checked.loc);
      auto annot = syntax::clone(*p->kids[0]);
      annot->kids[0]->text = "mutable";
      ret->add(std::move(annot));
      ret->add(syntax::makeNode(NodeKind::Attrs, checked.loc));
      let->add(std::move(ret));
      let->add(syntax::makeNode(NodeKind::Contracts, checked.loc));
      let->add(syntax::makeNode(NodeKind::Name, checked.loc, in));
      let->add(std::move(body));
      body = std::move(let);
      p->text = in;
      p->kids[0]->kids[0]->text.clear();
    }
    params->add(std::move(p));
  }
  fn->add(std::move(params));
  fn->add(syntax::clone(*checked.kids[1]));
  fn->add(std::move(contracts));
  fn->add(std::move(body));
  return fn;
}

} // namespace

void addCallers(Node &program, const std::vector<RunCase> &cases) {
  addLawCallers(program, cases);
  // A property's functions stay in the program: without their mark,
  // dropRunCases passes them by.
  std::set<std::string> kept;
  for (const RunCase &c : cases)
    if (c.isProperty())
      kept.insert({c.caller, c.property.prop});
  for (NodePtr &item : program.kids)
    if (Node *a = kept.count(item->text) ? runAttribute(*item) : nullptr) {
      auto *attrs = const_cast<Node *>(attrsOf(*item));
      attrs->kids.erase(
          std::find_if(attrs->kids.begin(), attrs->kids.end(),
                       [&](const NodePtr &k) { return k.get() == a; }));
    }
  for (const RunCase &c : cases) {
    if (!c.unrunnable.empty() || !c.lemma || c.law() || c.isProperty())
      continue;
    const Node &lemma = *c.lemma;
    auto fn = syntax::makeNode(NodeKind::LetItem, lemma.loc,
                               c.checkedBy.empty() ? c.caller : c.checkedBy);
    auto params = syntax::makeNode(NodeKind::Params, lemma.loc);
    const Node &lps = *lemma.kids[0];
    for (size_t i = 0; i + 1 < lps.kids.size(); ++i)
      params->add(syntax::clone(*lps.kids[i]));
    fn->add(std::move(params));
    auto ret = syntax::makeNode(NodeKind::RetAnnot, lemma.loc);
    ret->add(syntax::clone(*lps.kids.back()->kids[0]));
    ret->add(syntax::makeNode(NodeKind::Attrs, lemma.loc));
    fn->add(std::move(ret));
    auto contracts = syntax::makeNode(NodeKind::Contracts, lemma.loc);
    for (const NodePtr &cl : lemma.kids[2]->kids)
      if (cl->kind == NodeKind::Requires)
        contracts->add(syntax::clone(*cl));
      else if (cl->kind == NodeKind::Ensures)
        contracts->add(renamed(*cl, lps.kids.back()->text, "result"));
    fn->add(std::move(contracts));
    auto call = syntax::makeNode(NodeKind::Apply, lemma.loc);
    call->add(syntax::makeNode(NodeKind::Name, lemma.loc, c.function));
    for (const std::string &p : c.params)
      call->add(syntax::makeNode(NodeKind::Name, lemma.loc, p));
    if (c.params.empty())
      call->add(syntax::makeNode(NodeKind::Unit, lemma.loc));
    fn->add(std::move(call));
    if (!c.checkedBy.empty())
      program.kids.push_back(valueCaller(c, *fn));
    program.kids.push_back(std::move(fn));
  }
}

std::vector<std::string> callers(const std::vector<RunCase> &cases) {
  std::vector<std::string> out;
  for (const RunCase &c : cases) {
    if (!c.unrunnable.empty())
      continue;
    out.push_back(c.caller);
    for (const Probe &p : c.probes)
      out.push_back(p.caller);
  }
  return out;
}

std::vector<std::string> checkedProperties(const std::vector<RunCase> &cases) {
  std::vector<std::string> out;
  for (const RunCase &c : cases)
    if (c.isProperty())
      out.push_back(c.property.prop);
    else if (!c.checkedBy.empty() && c.unrunnable.empty())
      out.push_back(c.checkedBy);
  return out;
}

namespace {
// The function whose ensures the case checks.
const std::string &checkedBy(const RunCase &c) {
  return c.isProperty()        ? c.property.prop
         : c.checkedBy.empty() ? c.caller
                               : c.checkedBy;
}
} // namespace

void leaveOut(std::vector<RunCase> &cases, const std::string &caller,
              const std::string &why) {
  for (RunCase &c : cases)
    if (c.isProperty() && c.caller == caller && c.unrunnable.empty()) {
      // Of a property's own function, only its test of a row's requires.
      c.unrunnable = cat("its requires cannot be tested on a row: ", why);
    } else if (c.property.walk && c.function == caller &&
               c.unrunnable.empty()) {
      // A test that has no code never holds, so the walk would skip a call
      // or call it wrong.
      c.unrunnable = cat("a step cannot be compared with the model: ", why);
    } else if (checkedBy(c) == caller && c.unrunnable.empty()) {
      ++c.leftOut;
      if (c.partial.empty())
        c.partial = why;
    }
}

void settleClauses(std::vector<RunCase> &cases, const std::string &caller,
                   size_t clauses) {
  for (RunCase &c : cases)
    if (checkedBy(c) == caller && c.unrunnable.empty() && c.leftOut == clauses)
      c.unrunnable = std::exchange(c.partial, "");
}

size_t dropRunCases(Node &program) {
  size_t before = program.kids.size();
  std::vector<NodePtr> kept;
  for (NodePtr &item : program.kids) {
    if (runAttribute(*item))
      continue;
    // A walk is proved with the rest; its mark has been read.
    if (const Node *w = walkCalls(*item)) {
      auto *attrs = const_cast<Node *>(attrsOf(*item));
      llvm::erase_if(attrs->kids, [&](const NodePtr &a) {
        return !a->kids.empty() && a->kids.back().get() == w;
      });
    }
    kept.push_back(std::move(item));
  }
  program.kids = std::move(kept);
  return before - program.kids.size();
}

namespace {

// The part of the harness that runs properties. A property's function takes
// the log of choices and its length, memory for the values' buffers, four cells
// it reports in (the choices used, the generator's next state, the fallbacks to
// a witness and whether the row met the requires), how many choices to repeat,
// whether to draw after those, the generator's state, the size, and whether to
// print the row. A run that breaks a clause, or that a signal stops, is a
// failure of the choices it drew, and `pia_shrink` looks for simpler ones that
// fail the same way: shorter, then smaller from the first on, since a source
// gives 0 past its choices and 0 is always the simplest draw (ADR 0101, section
// 4). Every candidate is drawn again by the generator, so each is a value its
// type allows, and is tested against the requires. The last is repeated once
// more to print its values.
const char *const kPropertyRuns = R"c(
#include <math.h>
#include <setjmp.h>
#include <signal.h>
#include <string.h>
#define PIA_CHOICES 65536
typedef void (*pia_property)(uint64_t *log, uint64_t choices, uint8_t *mem,
                             uint64_t bytes, uint64_t *out,
                             uint64_t cells, uint64_t given, bool live,
                             uint64_t state, uint32_t size, bool show);
static uint64_t pia_log[PIA_CHOICES], pia_out[4];
/* The buffers the values drawn hold. */
#define PIA_BYTES 8388608
static _Alignas(16) uint8_t pia_mem[PIA_BYTES];
static char pia_text[4096];
static size_t pia_used;
void pia_test_char(int32_t c);
void pia_test_char(int32_t c) {
  if (pia_used + 1 < sizeof pia_text) pia_text[pia_used++] = (char)c;
}
static void pia_write(const char *s) {
  while (*s) pia_test_char(*s++);
}
void pia_test_int(int64_t v, int32_t form);
void pia_test_int(int64_t v, int32_t form) {
  char s[32];
  if (form == 2) snprintf(s, sizeof s, "%s", v ? "true" : "false");
  else if (form == 3 && v < 0) snprintf(s, sizeof s, "(%lld)", (long long)v);
  else if (form == 1 || form == 3) snprintf(s, sizeof s, "%lld", (long long)v);
  else snprintf(s, sizeof s, "%llu", (unsigned long long)v);
  pia_write(s);
}
void pia_test_float(double v, int32_t width);
void pia_test_float(double v, int32_t width) {
  /* What is not a number a literal can write is given by its bits. */
  char s[64];
  bool applied = width < 0, single = width == 32 || width == -32;
  if (!isfinite(v)) {
    float f = (float)v;
    uint32_t half;
    uint64_t bits;
    memcpy(&half, &f, sizeof half);
    memcpy(&bits, &v, sizeof bits);
    snprintf(s, sizeof s, "(from_bits %llu%s)",
             single ? (unsigned long long)half : (unsigned long long)bits,
             single ? "u32" : "u64");
    pia_write(s);
    return;
  }
  applied = applied && signbit(v);
  snprintf(s, sizeof s, single ? "%.9g" : "%.17g", v);
  if (applied) pia_write("(");
  pia_write(s);
  if (!strpbrk(s, ".e")) pia_write(".0");
  if (applied) pia_write(")");
}
static sigjmp_buf pia_stopped;
static const int pia_signals[] = {SIGSEGV, SIGBUS, SIGFPE, SIGILL, SIGABRT,
                                  SIGTRAP};
static void pia_stop(int s) { siglongjmp(pia_stopped, s); }
static void pia_catch(void (*handler)(int)) {
  for (size_t i = 0; i < sizeof pia_signals / sizeof *pia_signals; ++i)
    signal(pia_signals[i], handler);
}
/* The simplest failing choices so far, how many they are, and the next to
   try. */
static uint64_t pia_best[PIA_CHOICES], pia_next[PIA_CHOICES];
static size_t pia_count;
static uint64_t pia_replays, pia_budget;
static uint32_t pia_size;
static bool pia_by_signal, pia_kept;
/* Whether the first n choices of pia_next fail as the run did. If so they
   are the best. */
static bool pia_try(pia_property f, size_t n) {
  static volatile size_t given;
  while (n && !pia_next[n - 1]) --n;
  if (n == pia_count && !memcmp(pia_next, pia_best, n * sizeof *pia_best))
    return false;
  if (pia_replays >= pia_budget) return false;
  ++pia_replays;
  given = n;
  memset(pia_log, 0, sizeof pia_log);
  memcpy(pia_log, pia_next, n * sizeof *pia_log);
  pia_out[3] = 0;
  pia_start();
  if (sigsetjmp(pia_stopped, 1)) {
    if (!pia_by_signal) return false;
  } else {
    f(pia_log, PIA_CHOICES, pia_mem, PIA_BYTES, pia_out, 4, given, 0, 0, pia_size, 0);
    if (pia_by_signal || !pia_out[3] || strcmp(pia_verdict(), "fail"))
      return false;
    /* Choices it did not use say nothing. */
    if (pia_out[0] < given) given = (size_t)pia_out[0];
  }
  pia_count = given;
  memcpy(pia_best, pia_next, given * sizeof *pia_best);
  return true;
}
static void pia_reset(void) {
  memset(pia_next, 0, sizeof pia_next);
  memcpy(pia_next, pia_best, pia_count * sizeof *pia_best);
}
/* The best with choice i as c. */
static bool pia_with(pia_property f, size_t i, uint64_t c) {
  if (i >= pia_count || c >= pia_best[i]) return false;
  pia_reset();
  pia_next[i] = c;
  return pia_try(f, pia_count);
}
static void pia_lower(pia_property f, size_t i) {
  /* An integer's choice is its distance from the simplest value, so 0
     first, and then down by halves. */
  for (uint64_t d = i < pia_count ? pia_best[i] : 0; d;) {
    if (i >= pia_count) return;
    if (d <= pia_best[i] && pia_with(f, i, pia_best[i] - d)) continue;
    d /= 2;
  }
}
/* Lowers every choice equal to the i-th together, as when the requires says
   that two values are the same. */
static void pia_lower_equal(pia_property f, size_t i) {
  for (uint64_t d = i < pia_count ? pia_best[i] : 0; d; d /= 2) {
    bool lower = true;
    while (lower && i < pia_count && d <= pia_best[i]) {
      uint64_t c = pia_best[i];
      size_t same = 0;
      pia_reset();
      for (size_t j = 0; j < pia_count; ++j)
        if (pia_next[j] == c) pia_next[j] = c - d, ++same;
      lower = same > 1 && pia_try(f, pia_count);
    }
  }
}
/* The best without the k choices at i, which draw one element of the list
   whose length is choice j. With `told`, a parameter after the list is its
   length again, as C is given it, so the last choice equal to it is one less
   too. */
static bool pia_drop(pia_property f, size_t j, size_t i, size_t k, bool told) {
  if (j >= pia_count || i + k > pia_count || !pia_best[j]) return false;
  pia_reset();
  if (told) {
    size_t m = pia_count - 1;
    while (m >= i + k && pia_next[m] != pia_best[j]) --m;
    if (m < i + k) return false;
    --pia_next[m];
  }
  --pia_next[j];
  memmove(pia_next + i, pia_next + i + k,
          (pia_count - i - k) * sizeof *pia_next);
  return pia_try(f, pia_count - k);
}
/* Takes from choice i what it can and gives it to choice j. */
static bool pia_shift(pia_property f, size_t i, size_t j) {
  bool better = false;
  for (uint64_t d = i < pia_count ? pia_best[i] : 0; d;) {
    if (j >= pia_count) return better;
    if (d <= pia_best[i] && pia_best[j] <= UINT64_MAX - d) {
      pia_reset();
      pia_next[i] -= d;
      pia_next[j] += d;
      if (pia_try(f, pia_count)) {
        better = true;
        continue;
      }
    }
    d /= 2;
  }
  return better;
}
static void pia_shrink(pia_property f) {
  for (uint64_t before = pia_budget + 1; before != pia_replays;) {
    before = pia_replays;
    size_t was = pia_count;
    bool better = false;
    /* Without a block of choices. */
    for (size_t k = 8; k; k /= 2)
      for (size_t i = pia_count; i-- > 0;) {
        if (i + k > pia_count) continue;
        pia_reset();
        memmove(pia_next + i, pia_next + i + k,
                (pia_count - i - k) * sizeof *pia_next);
        better |= pia_try(f, pia_count - k);
      }
    /* Without one element of a list, whose length is an earlier choice. */
    for (size_t k = 1; k <= 2; ++k)
      for (size_t j = 0; j < pia_count; ++j)
        for (size_t i = j + 1; i + k <= pia_count && pia_best[j] &&
                               pia_best[j] <= PIA_CHOICES && i - j <= pia_best[j] * k;
             i += k) {
          if (pia_drop(f, j, i, k, 0) || pia_drop(f, j, i, k, 1)) better = true;
        }
    /* With a block of them 0. */
    for (size_t k = 8; k > 1; k /= 2)
      for (size_t i = 0; i + k <= pia_count; i += k) {
        pia_reset();
        memset(pia_next + i, 0, k * sizeof *pia_next);
        better |= pia_try(f, pia_count);
      }
    /* Each one lower. */
    for (size_t i = 0; i < pia_count; ++i) {
      uint64_t c = pia_best[i];
      pia_lower(f, i);
      pia_lower_equal(f, i);
      better |= i >= pia_count || pia_best[i] != c;
    }
    /* Neighbours in order. */
    for (size_t i = 0; i + 1 < pia_count; ++i)
      if (pia_best[i] > pia_best[i + 1]) {
        pia_reset();
        pia_next[i] = pia_best[i + 1];
        pia_next[i + 1] = pia_best[i];
        better |= pia_try(f, pia_count);
      }
    /* When nothing else helps, one lower and a later one as much higher, as
       when the row fails for their sum. */
    for (size_t k = 1; !better && k <= 2; ++k)
      for (size_t i = 0; i + k < pia_count; ++i)
        better |= pia_shift(f, i, i + k);
    if (!better && was == pia_count) return;
  }
}
/* Shrinks the run that failed, whose first n choices are in pia_log, and
   prints the row it comes to. */
static void pia_smallest(pia_property f, uint64_t n, uint32_t size,
                         bool by_signal) {
  static volatile bool printed;
  pia_size = size;
  pia_by_signal = by_signal;
  pia_replays = 0;
  pia_count = (size_t)n;
  while (pia_count && !pia_log[pia_count - 1]) --pia_count;
  memcpy(pia_best, pia_log, pia_count * sizeof *pia_best);
  if (!pia_kept) pia_shrink(f);
  memset(pia_log, 0, sizeof pia_log);
  memcpy(pia_log, pia_best, pia_count * sizeof *pia_best);
  /* The row is printed before the property is called, so one that stops the
     program stops here once more, with its row printed. */
  printed = 0;
  if (!sigsetjmp(pia_stopped, 1) && !printed) {
    printed = 1;
    f(pia_log, PIA_CHOICES, pia_mem, PIA_BYTES, pia_out, 4, pia_count, 0, 0, size, 1);
  }
}
/* Rows that meet the requires and that others are changed from: the solver's,
   and what came of them. */
#define PIA_POOL 32
#define PIA_SEED 1024
static uint64_t pia_pool[PIA_POOL][PIA_SEED], pia_dice;
static size_t pia_pool_used[PIA_POOL], pia_pooled;
static uint64_t pia_roll(uint64_t n) {
  /* SplitMix64 (Steele, Lea and Flood 2014). */
  uint64_t z = pia_dice += 0x9e3779b97f4a7c15u;
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9u;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebu;
  return (z ^ (z >> 31)) % n;
}
/* Keeps the first n choices of pia_log, in a new place or a random one. */
static void pia_keep(uint64_t n) {
  if (!n || n > PIA_SEED) return;
  size_t at = pia_pooled < PIA_POOL ? pia_pooled++ : (size_t)pia_roll(PIA_POOL);
  memcpy(pia_pool[at], pia_log, (size_t)n * sizeof *pia_log);
  pia_pool_used[at] = (size_t)n;
}
/* Writes a kept row to pia_log with a few choices changed, and returns how
   many it has. */
static size_t pia_mutant(void) {
  size_t at = (size_t)pia_roll(pia_pooled), n = pia_pool_used[at];
  memcpy(pia_log, pia_pool[at], n * sizeof *pia_log);
  for (uint64_t k = 1 + pia_roll(3); k; --k) {
    size_t i = (size_t)pia_roll(n), j = (size_t)pia_roll(n);
    uint64_t c = pia_log[i];
    switch (pia_roll(7)) {
    case 0: pia_log[i] = c + 1; break;
    case 1: pia_log[i] = c ? c - 1 : 0; break;
    case 2: pia_log[i] = pia_roll(UINT64_MAX) >> pia_roll(64); break;
    case 3: pia_log[i] = pia_log[j]; break;
    /* The largest of most types, since a source takes the remainder. */
    case 5: pia_log[i] = UINT64_MAX; break;
    case 4: pia_log[i] = pia_log[j], pia_log[j] = c; break;
    default:
      /* One element of a list more or less, whose length is an earlier
         choice. */
      if (j >= i) break;
      if (pia_roll(2) && n < PIA_SEED) {
        memmove(pia_log + i + 1, pia_log + i, (n - i) * sizeof *pia_log);
        ++pia_log[j], ++n;
      } else if (pia_log[j]) {
        memmove(pia_log + i, pia_log + i + 1, (n - i - 1) * sizeof *pia_log);
        --pia_log[j], pia_log[--n] = 0;
      }
    }
  }
  return n;
}
/* Checks `runs` rows drawn from the seed, or, with `kept`, the one row drawn
   from its n choices at the size `most`. `found` has the solver's rows, each
   as how many choices it has and then those, and ends with 0. They are run
   first, in at most half of the runs, and once the requires has refused four
   rows in a row, rows changed from them stand in for most drawn ones. */
static int pia_check(pia_property f, int number, const char *name,
                     uint64_t runs, uint64_t most, uint64_t seed,
                     const uint64_t *kept, uint64_t n, const uint64_t *found) {
  const uint64_t *volatile next = found;
  volatile uint64_t given = n, seeded = 0, ran = 0;
  volatile bool from = false;
  pia_dice = seed;
  pia_pooled = 0;
  volatile uint64_t held = 0, undecided = 0, discarded = 0, fell = 0;
  volatile uint64_t called = 0;
  volatile uint64_t state = seed, refused = 0;
  volatile uint32_t size = 0;
  pia_count = 0;
  memset(pia_log, 0, sizeof pia_log);
  pia_out[0] = 0;
  pia_kept = kept != 0;
  const char *volatile why = "unchecked";
  const char *volatile verdict = "";
  pia_used = 0;
  pia_replays = 0;
  if (sigsetjmp(pia_stopped, 1)) {
    /* The cells are written before the property is called. */
    verdict = "stopped";
    pia_smallest(f, pia_out[0], size, 1);
  } else {
    pia_catch(pia_stop);
    while (held + undecided < runs && discarded < (kept ? 1 : 10 * runs)) {
      /* The size grows from 0 to the most over the runs, and while rows are
         refused, which small values may all be. */
      uint64_t done = held + undecided;
      uint64_t s = (runs < 2 ? most : most * done / (runs - 1)) + refused;
      size = (uint32_t)(s < most ? s : most);
      memset(pia_log, 0, sizeof(uint64_t) * (size_t)pia_out[0]);
      from = true;
      if (*next && ran < runs / 2) {
        given = *next;
        memcpy(pia_log, next + 1, (size_t)given * sizeof *pia_log);
        next += given + 1;
      } else if (pia_pooled && refused >= 4 && pia_roll(8)) {
        given = pia_mutant();
      } else {
        from = false;
        given = n;
      }
      if (from) size = (uint32_t)most;
      ++ran;
      pia_out[0] = PIA_CHOICES;
      pia_start();
      if (kept) memcpy(pia_log, kept, (size_t)n * sizeof *kept);
      f(pia_log, PIA_CHOICES, pia_mem, PIA_BYTES, pia_out, 4, given, !kept,
        state, size, 0);
      if (!pia_out[3]) {
        ++discarded;
        ++refused;
        state = pia_out[1];
        continue;
      }
      if (from) ++seeded, pia_keep(pia_out[0]);
      else refused = 0;
      fell += pia_out[2] > 0;
      /* A walk says which operations it called, and whether a comparison
         with its model had no answer. */
      called |= pia_out[3] >> 2;
      const char *v = pia_out[3] & 2 ? "undefined" : pia_verdict();
      if (!strcmp(v, "fail")) {
        verdict = "fail";
        pia_smallest(f, pia_out[0], size, 0);
        break;
      }
      if (strncmp(v, "pass", 4)) ++undecided, why = v;
      else ++held;
      state = pia_out[1];
    }
  }
  pia_catch(SIG_DFL);
  if (!*verdict) verdict = held ? "pass" : undecided ? why : "discarded";
  /* A row too long to print whole says so. */
  if (pia_used + 1 == sizeof pia_text)
    pia_used -= 4, pia_write("...");
  while (pia_used && pia_text[pia_used - 1] == '\n') --pia_used;
  pia_text[pia_used] = 0;
  for (size_t i = 0; i < pia_used; ++i)
    if (pia_text[i] == '\n') pia_text[i] = '\t';
  if (called) printf("called %d %llu\n", number, (unsigned long long)called);
  printf("%d %s %llu %llu %llu %llu %llu %llu %s property %llu", number, verdict,
         (unsigned long long)held, (unsigned long long)undecided,
         (unsigned long long)discarded, (unsigned long long)fell,
         (unsigned long long)pia_replays, (unsigned long long)seeded, name, (unsigned long long)size);
  for (size_t i = 0; i < pia_count; ++i)
    printf(" %llu", (unsigned long long)pia_best[i]);
  printf("\t%s\n", pia_text);
  fflush(stdout);
  return !strcmp(verdict, "fail") || !strcmp(verdict, "stopped");
}
)c";

} // namespace

std::string harness(const std::vector<RunCase> &cases, unsigned long long runs,
                    unsigned long long shrinkBudget) {
  std::ostringstream os;
  os << "/* Generated by piac --test (ADR 0101): calls each run case's\n"
        "   function through its caller in the test file's object, which\n"
        "   checks its ensures in compiled Pia and reports each clause to\n"
        "   pia_test_clause, and prints `i verdict result f case|example k`\n"
        "   for the i-th case. The verdict is pass, fail, or why nothing was\n"
        "   decided: overflow, undefined, unfinished or unchecked, after "
        "`pass-` when\n"
        "   some clause held. It exits 1 when a case failed. */\n"
        "#include <stdbool.h>\n#include <stdint.h>\n#include <stdio.h>\n\n"
        "/* How many clauses were broken, held, overflowed 128 bits, were\n"
        "   undefined and ran out of steps. */\n"
        "static int pia_clauses[5];\n"
        "void pia_test_clause(int32_t clause, int32_t verdict);\n"
        "void pia_test_clause(int32_t clause, int32_t verdict) {\n"
        "  (void)clause;\n  ++pia_clauses[verdict];\n}\n"
        "static void pia_start(void) {\n"
        "  for (int i = 0; i < 5; ++i) pia_clauses[i] = 0;\n}\n"
        "static const char *pia_verdict(void) {\n"
        "  const int *n = pia_clauses;\n"
        "  if (n[0]) return \"fail\";\n"
        "  if (!(n[1] + n[2] + n[3] + n[4])) return \"unchecked\";\n"
        "  if (n[2]) return n[1] ? \"pass-overflow\" : \"overflow\";\n"
        "  if (n[3]) return n[1] ? \"pass-undefined\" : \"undefined\";\n"
        "  if (n[4]) return n[1] ? \"pass-unfinished\" : \"unfinished\";\n"
        "  return \"pass\";\n}\n\n";
  auto runnable = [](const RunCase &c) {
    return c.unrunnable.empty() && (!c.isProperty() || c.property.run);
  };
  // The object calls what these define for a property that codegen found it
  // cannot check too.
  const bool properties =
      std::any_of(cases.begin(), cases.end(), [](const RunCase &c) {
        return c.isProperty() && c.property.run;
      });
  if (properties)
    os << kPropertyRuns << "\n";
  auto declare = [&](const std::string &type, const std::string &caller,
                     std::vector<std::string> params) {
    os << type << " " << caller << "(";
    for (size_t i = 0; i < params.size(); ++i)
      os << (i ? ", " : "") << params[i];
    os << (params.empty() ? "void" : "") << ");\n";
  };
  for (const RunCase &c : cases) {
    if (!runnable(c))
      continue;
    if (c.isProperty()) {
      declare("void", c.caller,
              {"uint64_t *", "uint64_t", "uint8_t *", "uint64_t", "uint64_t *",
               "uint64_t", "uint64_t", "bool", "uint64_t", "uint32_t", "bool"});
      continue;
    }
    std::vector<std::string> params;
    params.reserve(c.paramTypes.size());
    for (const CType &t : c.paramTypes)
      params.push_back(t.name);
    for (const Probe &p : c.probes)
      declare(p.type.name, p.caller, params);
    if (c.law())
      for (const Probe &p : c.probes)
        params.push_back(p.type.name);
    declare(c.law() ? "void" : c.result.name, c.caller, params);
  }
  // `printf` of a value of type t held in v.
  auto print = [&](const CType &t, const std::string &before,
                   const std::string &v) {
    os << "    printf(\"" << before << (t.isSigned ? "%lld" : "%llu") << "\", ("
       << (t.isSigned ? "long long" : "unsigned long long") << ")" << v
       << ");\n";
  };
  os << "\nint main(void) {\n  int failed = 0;\n";
  if (properties)
    os << "  pia_budget = " << shrinkBudget << "u;\n";
  for (size_t n = 0; n < cases.size(); ++n) {
    const RunCase &c = cases[n];
    if (!runnable(c))
      continue;
    if (c.isProperty()) {
      const Property &p = c.property;
      std::string kept = "0";
      if (p.replay) {
        // One more than there are, since C has no empty array.
        kept = cat("kept_", n + 1);
        os << "  static const uint64_t " << kept << "[] = {";
        for (unsigned long long v : p.choices)
          os << v << "ull, ";
        os << "0};\n";
      }
      std::string found = cat("found_", n + 1);
      os << "  static const uint64_t " << found << "[] = {";
      for (const std::vector<unsigned long long> &row : p.seeds) {
        os << row.size() << ", ";
        for (unsigned long long v : row)
          os << v << "ull, ";
      }
      os << "0};\n";
      os << "  failed |= pia_check(" << c.caller << ", " << n + 1 << ", \""
         << c.function << "\", " << (p.runs ? p.runs : runs) << "u, "
         << p.maxSize << "u, " << p.seed << "ull, " << kept << ", "
         << p.choices.size() << "u, " << found << ");\n";
      continue;
    }
    os << "  { /* " << c.label() << " " << c.number << " of " << c.function
       << (c.overload.empty() ? "" : cat(" (", c.overload, ")")) << " */\n";
    for (size_t i = 0; i < c.params.size(); ++i)
      os << "    " << c.paramTypes[i].name << " v_" << c.params[i] << " = "
         << c.inputs[i] << ";\n";
    std::string args;
    for (size_t i = 0; i < c.params.size(); ++i)
      args += cat(i ? ", " : "", "v_", c.params[i]);
    // Each probe calls the model's C, and the instance is checked on what
    // they returned.
    for (size_t j = 0; j < c.probes.size(); ++j)
      os << "    " << c.probes[j].type.name << " v_probe_" << j + 1 << " = "
         << c.probes[j].caller << "(" << args << ");\n";
    for (size_t j = 0; j < c.probes.size(); ++j)
      args += cat(args.empty() ? "" : ", ", "v_probe_", j + 1);
    bool returns = !c.law() && c.result.name != "void";
    os << "    pia_start();\n    "
       << (returns ? cat(c.result.name, " v_result = ") : "") << c.caller << "("
       << args << ");\n"
       << "    failed |= pia_clauses[0] > 0;\n    printf(\"" << n + 1
       << " %s \", pia_verdict());\n";
    if (returns)
      print(c.result, "", "v_result");
    // The line prints what each probe returned, comma-separated.
    for (size_t j = 0; j < c.probes.size(); ++j)
      print(c.probes[j].type, j ? "," : "", cat("v_probe_", j + 1));
    if (!returns && c.probes.empty())
      os << "    printf(\"-\");\n";
    os << "    printf(\" " << c.function << " " << (c.law() ? "law" : c.label())
       << " " << c.number << "\\n\");\n    fflush(stdout);\n  }\n";
  }
  os << "  return failed;\n}\n";
  return os.str();
}

size_t readVerdicts(std::vector<RunCase> &cases, const std::string &output) {
  std::map<size_t, std::pair<std::string, std::string>> seen;
  std::map<size_t, std::string> lines;
  std::istringstream in(output);
  std::string line;
  while (std::getline(in, line)) {
    std::istringstream fields(line);
    std::string verdict, value;
    size_t n;
    if (llvm::StringRef(line).starts_with("called ")) {
      fields >> value >> n;
      if (n > 0 && n <= cases.size())
        fields >> cases[n - 1].property.called;
      continue;
    }
    if (fields >> n >> verdict >> value) {
      seen[n] = {verdict, value};
      lines[n] = line;
    }
  }
  size_t missing = 0;
  for (size_t i = 0; i < cases.size(); ++i) {
    RunCase &c = cases[i];
    if (!c.unrunnable.empty())
      continue;
    auto v = seen.find(i + 1);
    if (v == seen.end()) {
      ++missing;
      continue;
    }
    c.verdict = v->second.first;
    if (c.isProperty()) {
      // `i verdict held undecided discarded fell-back replays seeded f
      // property`,
      // the size and the choices, and the row after tabs.
      const std::string &text = lines[i + 1];
      std::istringstream fields(text);
      std::string skip;
      Property &p = c.property;
      fields >> skip >> skip >> p.held >> p.undecided >> p.discarded >>
          p.fellBack >> p.replays >> p.seeded;
      size_t tab = text.find('\t');
      std::istringstream drawn(text.substr(0, tab));
      for (int i = 0; i < 10; ++i) // up to `f property`
        drawn >> skip;
      drawn >> p.size;
      p.choices.clear();
      for (unsigned long long v; drawn >> v;)
        p.choices.push_back(v);
      c.observed = tab == std::string::npos ? "" : text.substr(tab + 1);
      continue;
    }
    c.observed = v->second.second;
    if (c.law())
      continue;
    if (c.result.name == "void")
      c.observed = "()";
    else if (c.result.isBool)
      c.observed = c.observed == "0" ? "false" : "true";
  }
  return missing;
}

std::string describe(const RunCase &c) {
  std::string s;
  for (size_t i = 0; i < c.params.size(); ++i) {
    std::string v = c.inputs[i];
    // Show the value, not its C spelling.
    if (!v.empty() && v[0] == '(') {
      size_t close = v.find(')');
      v = v.substr(close + 1);
      while (!v.empty() && (v.back() == 'L' || v.back() == 'U'))
        v.pop_back();
    }
    s += cat((i ? ", " : ""), c.params[i], " = ", v);
  }
  return s.empty() ? "no inputs" : s;
}

} // namespace pia::testmode
