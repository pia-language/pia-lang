// Test mode: `@test` items and run cases (ADR 0056, ADR 0093). See
// TestMode.h.

#include "TestMode.h"

#include "support/Cat.h"
#include <cstdint>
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
         a->kids[0]->text == "example" || a->kids[0]->text == "law_run"))
      return a.get();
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
  return "?";
}

bool isUnitType(const Node *t) {
  return t && (t->kind == NodeKind::UnitType ||
               (t->kind == NodeKind::TypeName && t->text == "unit"));
}

// Whether a parameter of integer type is `inout`, which C passes by address.
bool isInout(const Node &param) {
  if (param.kids.empty() || param.kids[0]->kids.empty())
    return false;
  for (const NodePtr &m : param.kids[0]->kids[0]->kids)
    if (m->text == "inout")
      return true;
  return false;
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
NodePtr renamed(const Node &e, const std::string &from, const char *to) {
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

// A term as Pia writes it, for the report: `Stack.depth (Stack.push s 3)`.
std::string show(const Node &e) {
  switch (e.kind) {
  case NodeKind::Name:
  case NodeKind::IntLit:
  case NodeKind::BoolLit:
    return e.text;
  case NodeKind::Neg:
    return e.kids.empty() ? "-?" : cat("-", show(*e.kids[0]));
  case NodeKind::Apply: {
    static const std::map<std::string, std::string> infix = {
        {"eq", "="},  {"ne", "<>"},  {"lt", "<"},  {"le", "<="},
        {"gt", ">"},  {"ge", ">="},  {"add", "+"}, {"sub", "-"},
        {"mul", "*"}, {"and", "&&"}, {"or", "||"}, {"implies", "==>"}};
    // `conj` starts from `true`, which says nothing.
    if (e.kids.size() == 3 && e.kids[0]->kind == NodeKind::Name &&
        (e.kids[0]->text == "and" || e.kids[0]->text == "implies") &&
        e.kids[1]->kind == NodeKind::BoolLit && e.kids[1]->text == "true")
      return show(*e.kids[2]);
    if (e.kids.size() == 3 && e.kids[0]->kind == NodeKind::Name)
      if (auto op = infix.find(e.kids[0]->text); op != infix.end())
        return cat(show(*e.kids[1]), " ", op->second, " ", show(*e.kids[2]));
    std::string out;
    for (size_t i = 0; i < e.kids.size(); ++i) {
      std::string a = show(*e.kids[i]);
      if (i > 0 && e.kids[i]->kind == NodeKind::Apply)
        a = cat("(", a, ")");
      out += (i ? " " : "") + a;
    }
    return out;
  }
  default:
    return "...";
  }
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
    std::string text = show(n);
    for (size_t j = 0; j < c.probes.size(); ++j)
      if (c.probes[j].text == text) {
        slot =
            syntax::makeNode(NodeKind::Name, n.loc, cat("pia_probe_", j + 1));
        return;
      }
    Probe p;
    p.caller = cat(c.caller, "_", c.probes.size() + 1);
    p.text = show(n);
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
      why = cat("'", show(n),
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
    c.instance = show(*e);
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

std::vector<RunCase> runCases(const Node &program, syntax::Diagnostics &diags,
                              bool runProved) {
  Types types(program);
  std::map<std::string, ForeignModel> models = foreignModels(program);
  std::vector<RunCase> cases;
  for (const NodePtr &item : program.kids) {
    Node *a = runAttribute(*item);
    if (!a)
      continue;
    RunCase c;
    c.loc = item->loc;
    c.kind = a->kids[0]->text;
    c.function = a->kids[1]->text;
    if (c.kind == "compiled" && !runProved)
      continue;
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
      t.byAddress = isInout(p);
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
    if (c.law())
      continue;
    c.caller = cat("pia_test_case_", i + 1);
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

} // namespace

void addCallers(Node &program, const std::vector<RunCase> &cases) {
  addLawCallers(program, cases);
  for (const RunCase &c : cases) {
    if (!c.unrunnable.empty() || !c.lemma || c.law())
      continue;
    const Node &lemma = *c.lemma;
    auto fn = syntax::makeNode(NodeKind::LetItem, lemma.loc, c.caller);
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

void leaveOut(std::vector<RunCase> &cases, const std::string &caller,
              const std::string &why) {
  for (RunCase &c : cases)
    if (c.caller == caller && c.unrunnable.empty()) {
      ++c.leftOut;
      if (c.partial.empty())
        c.partial = why;
    }
}

void settleClauses(std::vector<RunCase> &cases, const std::string &caller,
                   size_t clauses) {
  for (RunCase &c : cases)
    if (c.caller == caller && c.unrunnable.empty() && c.leftOut == clauses)
      c.unrunnable = std::exchange(c.partial, "");
}

size_t dropRunCases(Node &program) {
  size_t before = program.kids.size();
  std::vector<NodePtr> kept;
  for (NodePtr &item : program.kids)
    if (!runAttribute(*item))
      kept.push_back(std::move(item));
  program.kids = std::move(kept);
  return before - program.kids.size();
}

std::string harness(const std::vector<RunCase> &cases) {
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
  auto declare = [&](const std::string &type, const std::string &caller,
                     std::vector<std::string> params) {
    os << type << " " << caller << "(";
    for (size_t i = 0; i < params.size(); ++i)
      os << (i ? ", " : "") << params[i];
    os << (params.empty() ? "void" : "") << ");\n";
  };
  for (const RunCase &c : cases) {
    if (!c.unrunnable.empty())
      continue;
    std::vector<std::string> params;
    params.reserve(c.paramTypes.size());
    for (const CType &t : c.paramTypes)
      params.push_back(t.byAddress ? cat(t.name, " *") : t.name);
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
  for (size_t n = 0; n < cases.size(); ++n) {
    const RunCase &c = cases[n];
    if (!c.unrunnable.empty())
      continue;
    os << "  { /* " << c.label() << " " << c.number << " of " << c.function
       << (c.overload.empty() ? "" : cat(" (", c.overload, ")")) << " */\n";
    for (size_t i = 0; i < c.params.size(); ++i)
      os << "    " << c.paramTypes[i].name << " v_" << c.params[i] << " = "
         << c.inputs[i] << ";\n";
    std::string args;
    for (size_t i = 0; i < c.params.size(); ++i)
      args += cat(i ? ", " : "", c.paramTypes[i].byAddress ? "&v_" : "v_",
                  c.params[i]);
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
  std::istringstream in(output);
  std::string line;
  while (std::getline(in, line)) {
    std::istringstream fields(line);
    std::string verdict, value;
    size_t n;
    if (fields >> n >> verdict >> value)
      seen[n] = {verdict, value};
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
