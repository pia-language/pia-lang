#include "irgen/Refinements.h"

#include <algorithm>
#include <map>
#include <set>
#include <utility>

#include "sema/Sema.h"
#include "support/Cat.h"

namespace pia::irgen {

namespace {

using syntax::makeNode;
using syntax::Node;
using syntax::NodeKind;
using syntax::NodePtr;

bool hasFlag(const Node &n, std::string_view flag) {
  return cat(" ", n.flags, " ").find(cat(" ", flag, " ")) != std::string::npos;
}

// `A.B.c` as text, whether a path of fields or one name; empty for anything
// else.
std::string dotted(const Node &e) {
  if (e.kind == NodeKind::Name || e.kind == NodeKind::TypeName)
    return e.text;
  if (e.kind == NodeKind::Field && e.kids.size() == 1) {
    std::string base = dotted(*e.kids[0]);
    return base.empty() ? "" : cat(base, ".", e.text);
  }
  return "";
}

// The attributes of a type item, `let t = type ... @a` or `let t = let (k :
// type) => type ... @a`, or null.
Node *typeAttrs(Node &item) {
  if (item.kind != NodeKind::LetItem || item.kids.size() < 4)
    return nullptr;
  Node *v = item.kids[3].get();
  if (v->kind == NodeKind::Lambda && !v->kids.empty())
    v = v->kids.back().get();
  return v->kind == NodeKind::TypeValue && v->kids.size() > 1 ? v->kids[1].get()
                                                              : nullptr;
}

// The attributes after a function's result type, or null.
Node *resultAttrs(Node &item) {
  if (item.kind != NodeKind::LetItem || item.kids.size() < 4 ||
      item.kids[1]->kind != NodeKind::RetAnnot || item.kids[1]->kids.size() < 2)
    return nullptr;
  return item.kids[1]->kids[1].get();
}

// Takes the attributes named `name` out of `attrs`.
std::vector<NodePtr> takeAttrs(Node *attrs, std::string_view name) {
  std::vector<NodePtr> out;
  if (!attrs)
    return out;
  for (size_t i = 0; i < attrs->kids.size();)
    if (attrs->kids[i]->text == name) {
      out.push_back(std::move(attrs->kids[i]));
      attrs->kids.erase(attrs->kids.begin() + i);
    } else {
      ++i;
    }
  return out;
}

// A type argument of `@refines(S.set t, view)`, parsed as an expression, as
// a type.
NodePtr asType(const Node &e) {
  if (std::string name = dotted(e); !name.empty())
    return makeNode(NodeKind::TypeName, e.loc, name);
  if (e.kind != NodeKind::Apply)
    return nullptr;
  auto app = makeNode(NodeKind::TypeApp, e.loc);
  for (const NodePtr &k : e.kids) {
    NodePtr t = asType(*k);
    if (!t)
      return nullptr;
    app->add(std::move(t));
  }
  return app;
}

// `t` with each type parameter in `args` as what it stands for.
NodePtr instantiated(const Node &t,
                     const std::map<std::string, NodePtr> &args) {
  if (t.kind == NodeKind::TypeName)
    if (auto it = args.find(t.text); it != args.end())
      return syntax::clone(*it->second);
  NodePtr out = syntax::clone(t);
  for (size_t i = 0; i < t.kids.size(); ++i)
    out->kids[i] = instantiated(*t.kids[i], args);
  return out;
}

// One type's `@refines`.
struct Claim {
  Node *item; // the type
  const Node *theory;
  NodePtr theoryName; // as the source names it, `Hpack`
  std::string sort;   // the sort's own name, `table`
  NodePtr view;
  std::vector<std::string> params; // the type's own parameters
  std::vector<NodePtr> args;       // the sort's arguments, over them
  Refinement report;
};

// A theory function's shape: its parameters' names and types, and result.
struct Operation {
  const Node *item;
  std::vector<std::pair<std::string, const Node *>> params;
  const Node *result;
  bool uses(const std::string &sort) const {
    auto is = [&](const Node &t) {
      const Node &head = t.kind == NodeKind::TypeApp ? *t.kids[0] : t;
      return head.kind == NodeKind::TypeName && head.text == sort;
    };
    return is(*result) || std::any_of(params.begin(), params.end(),
                                      [&](auto &p) { return is(*p.second); });
  }
};

std::string headOf(const Node &t) {
  const Node &head = t.kind == NodeKind::TypeApp ? *t.kids[0] : t;
  return head.kind == NodeKind::TypeName ? head.text : "";
}

Operation shapeOf(const Node &item) {
  Operation op{&item, {}, nullptr};
  const Node *t = item.kids[1]->kids[0]->kids[1].get();
  while (t->kind == NodeKind::ArrowType) {
    const Node &d = *t->kids[0];
    op.params.emplace_back(d.text, d.kids.size() > 1 ? d.kids[1].get() : &d);
    t = t->kids[1].get();
  }
  op.result = t;
  return op;
}

class Expander {
public:
  Expander(Node &program, syntax::Diagnostics &diags)
      : program_(program), diags_(diags) {}

  std::vector<Refinement> run() {
    for (const NodePtr &item : program_.kids)
      if (item->kind == NodeKind::Theory && item->flags != "alias")
        theories_[item->text] = item.get();
    for (const NodePtr &item : program_.kids)
      if (item->kind == NodeKind::Theory && item->flags == "alias" &&
          !item->kids.empty())
        if (auto t = theories_.find(item->kids[0]->text); t != theories_.end())
          theories_.emplace(item->text, t->second);
    for (NodePtr &item : program_.kids)
      readClaims(*item);
    // A type whose claim is wrong would make each of its functions wrong.
    if (diags_.hasErrors())
      return {};
    for (NodePtr &item : program_.kids)
      readImplements(*item);
    if (diags_.hasErrors())
      return {};
    for (Claim &c : claims_)
      check(c);
    // The square is added once every claim is known to have its functions,
    // so that none of them is read with another's.
    for (auto &[item, square] : squares_)
      item->kids[2]->add(std::move(square));
    std::vector<Refinement> out;
    out.reserve(claims_.size());
    for (Claim &c : claims_)
      out.push_back(std::move(c.report));
    return out;
  }

private:
  void readClaims(Node &item) {
    Node *attrs = typeAttrs(item);
    for (NodePtr &a : takeAttrs(attrs, "refines")) {
      if (hasFlag(item, "import"))
        continue;
      NodePtr sort = a->kids.size() == 2 ? asType(*a->kids[0]) : nullptr;
      if (!sort || dotted(*a->kids[1]).empty()) {
        diags_.error(a->loc, "@refines takes a theory's sort and the function "
                             "that gives the value of it a value of this type "
                             "stands for, as in '@refines(Stack.stack, view)'");
        continue;
      }
      const bool applied = a->kids[0]->kind == NodeKind::Apply;
      Node &path = applied ? *a->kids[0]->kids[0] : *a->kids[0];
      Claim c;
      c.item = &item;
      std::string name = dotted(path);
      // `Stack` alone names the one sort of `Stack`.
      auto t = theories_.find(name);
      if (t != theories_.end()) {
        std::vector<std::string> sorts;
        for (const NodePtr &m : t->second->kids)
          if (m->kind == NodeKind::SortItem)
            sorts.push_back(m->text);
        if (sorts.size() != 1) {
          diags_.error(a->loc, cat("the theory '", name, "' has ", sorts.size(),
                                   " sorts, so say which one '", item.text,
                                   "' refines, as in '@refines(", name, ".",
                                   sorts.empty() ? "s" : sorts[0], ", ...)'"));
          continue;
        }
        c.sort = sorts[0];
        c.theoryName = syntax::clone(path);
      } else if (size_t dot = name.rfind('.'); dot != std::string::npos) {
        t = theories_.find(name.substr(0, dot));
        c.sort = name.substr(dot + 1);
        c.theoryName =
            path.kind == NodeKind::Field
                ? syntax::clone(*path.kids[0])
                : makeNode(NodeKind::Name, path.loc, name.substr(0, dot));
      }
      if (t == theories_.end()) {
        diags_.error(
            a->loc,
            cat("'", name, "' is not a sort of a theory in this program"));
        continue;
      }
      c.theory = t->second;
      if (std::none_of(c.theory->kids.begin(), c.theory->kids.end(),
                       [&](const NodePtr &m) {
                         return m->kind == NodeKind::SortItem &&
                                m->text == c.sort;
                       })) {
        diags_.error(a->loc, cat("the theory '", c.theory->text,
                                 "' has no sort '", c.sort, "'"));
        continue;
      }
      const std::string view = dotted(*a->kids[1]);
      if (view.find('.') == std::string::npos &&
          std::none_of(program_.kids.begin(), program_.kids.end(),
                       [&](const NodePtr &m) { return m->text == view; })) {
        diags_.error(a->kids[1]->loc,
                     cat("there is no function '", view, "': write '", view,
                         " (x : ", item.text, ") : ", c.theory->text, ".",
                         c.sort, "', the value that x stands for"));
        continue;
      }
      c.view = std::move(a->kids[1]);
      if (applied)
        for (size_t i = 1; i < sort->kids.size(); ++i)
          c.args.push_back(std::move(sort->kids[i]));
      if (item.kids[3]->kind == NodeKind::Lambda)
        for (const NodePtr &p : item.kids[3]->kids)
          if (p->kind == NodeKind::LParam && !p->kids.empty())
            c.params.push_back(p->kids[0]->text);
      c.report.type = item.text;
      c.report.sort = cat(c.theory->text, ".", c.sort);
      c.report.loc = a->loc;
      claims_.push_back(std::move(c));
    }
  }

  void readImplements(Node &item) {
    for (NodePtr &a : takeAttrs(resultAttrs(item), "implements")) {
      if (hasFlag(item, "import"))
        continue;
      std::string name = a->kids.size() == 1 ? dotted(*a->kids[0]) : "";
      size_t dot = name.rfind('.');
      if (dot == std::string::npos) {
        diags_.error(a->loc, "@implements takes a theory's function, as in "
                             "'@implements(Stack.push)'");
        continue;
      }
      auto t = theories_.find(name.substr(0, dot));
      const std::string member = name.substr(dot + 1);
      const Node *op = nullptr;
      if (t != theories_.end())
        for (const NodePtr &m : t->second->kids)
          if (m->text == member && hasFlag(*m, "abstract"))
            op = m.get();
      if (!op) {
        diags_.error(a->loc, cat("'", name,
                                 "' is not an abstract function of a theory "
                                 "in this program"));
        continue;
      }
      if (hasFlag(item, "spec") || hasFlag(item, "lemma") ||
          hasFlag(item, "meta")) {
        diags_.error(a->loc, cat("'", item.text,
                                 "' does not run, so it cannot implement '",
                                 name, "'"));
        continue;
      }
      // A type of its signature refines a sort the function is about.
      Operation shape = shapeOf(*op);
      if (std::none_of(claims_.begin(), claims_.end(), [&](const Claim &c) {
            return c.theory == t->second && shape.uses(c.sort) &&
                   mentions(item, c);
          })) {
        std::string sort = "s";
        for (const NodePtr &m : t->second->kids)
          if (m->kind == NodeKind::SortItem && shape.uses(m->text)) {
            sort = m->text;
            break;
          }
        diags_.error(a->loc,
                     cat("'", item.text, "' cannot implement '", name,
                         "', since it takes and returns no type that refines "
                         "a sort of it; mark the type, as in '@refines(",
                         name.substr(0, dot), ".", sort, ", view)'"));
        continue;
      }
      implements_[op].emplace_back(&item, a->loc);
    }
  }

  // The type of a parameter or result, `Annot`, without its modes.
  static const Node *typeOf(const Node &annotated) {
    if (annotated.kids.empty())
      return nullptr;
    const Node &a = *annotated.kids[0];
    return a.kind == NodeKind::Annot && a.kids.size() > 1 ? a.kids[1].get()
                                                          : nullptr;
  }
  static bool hasMode(const Node &param, std::string_view mode) {
    return !param.kids.empty() && !param.kids[0]->kids.empty() &&
           cat(" ", param.kids[0]->kids[0]->text, " ")
                   .find(cat(" ", mode, " ")) != std::string::npos;
  }
  // `t`, or the `t` of `result t e`.
  static const Node *payloadOf(const Node *t, bool &fallible) {
    fallible = t && t->kind == NodeKind::TypeApp && t->kids.size() == 3 &&
               headOf(*t) == "result";
    return fallible ? t->kids[1].get() : t;
  }

  bool mentions(const Node &fn, const Claim &c) const {
    bool fallible = false;
    if (const Node *r = payloadOf(typeOf(*fn.kids[1]), fallible);
        r && headOf(*r) == c.item->text)
      return true;
    for (const NodePtr &p : fn.kids[0]->kids)
      if (p->kind == NodeKind::Param)
        if (const Node *t = typeOf(*p); t && headOf(*t) == c.item->text)
          return true;
    return false;
  }

  void check(Claim &c) {
    std::vector<std::string> missing;
    for (const NodePtr &m : c.theory->kids) {
      if (m->kind != NodeKind::LetItem || !hasFlag(*m, "abstract"))
        continue;
      Operation op = shapeOf(*m);
      if (!op.uses(c.sort))
        continue;
      std::vector<std::pair<Node *, syntax::SourceLoc>> by;
      if (auto it = implements_.find(m.get()); it != implements_.end())
        for (auto &[fn, at] : it->second)
          if (mentions(*fn, c))
            by.emplace_back(fn, at);
      if (by.empty())
        for (NodePtr &item : program_.kids)
          if (item->kind == NodeKind::LetItem && item->text == m->text &&
              item->kids.size() > 3 && item->flags.empty() &&
              item->kids[1]->kind == NodeKind::RetAnnot && mentions(*item, c))
            by.emplace_back(item.get(), item->loc);
      const std::string name = cat(c.theory->text, ".", m->text);
      if (by.empty()) {
        if (hasSpecOnly(*m))
          c.report.specOnly.push_back(name);
        else
          missing.push_back(name);
        continue;
      }
      for (auto &[fn, at] : by) {
        const Node &body = *fn->kids[3];
        bool foreign = body.kind == NodeKind::Apply && !body.kids.empty() &&
                       body.kids[0]->kind == NodeKind::Name &&
                       body.kids[0]->text == "extern";
        c.report.operations.push_back({name, fn->text, foreign});
        // A function over two refining types is one square, not two.
        if (!squared_.insert({fn, m.get()}).second)
          continue;
        if (NodePtr s = square(c, op, *fn, name, at))
          squares_.emplace_back(fn, std::move(s));
      }
    }
    if (missing.empty())
      return;
    std::string list;
    for (size_t i = 0; i < missing.size(); ++i)
      list += cat(i == 0                    ? ""
                  : i + 1 == missing.size() ? " and "
                                            : ", ",
                  "'", missing[i], "'");
    diags_.error(c.report.loc,
                 cat("'", c.item->text, "' refines '", c.report.sort,
                     "', and nothing implements ", list,
                     ": write a function of that name, mark one with "
                     "'@implements(",
                     missing[0],
                     ")', or, if it is there only to specify, mark it "
                     "'@spec_only' in the theory"));
  }

  static bool hasSpecOnly(const Node &op) {
    const Node &ret = *op.kids[1];
    if (ret.kids.size() < 2)
      return false;
    return std::any_of(ret.kids[1]->kids.begin(), ret.kids[1]->kids.end(),
                       [](const NodePtr &a) { return a->text == "spec_only"; });
  }

  // The claim whose type `t` is, for a value of the sort `sort`.
  const Claim *refining(const Claim &c, const Node *t, const Node &sort) const {
    if (!t)
      return nullptr;
    for (const Claim &o : claims_)
      if (o.theory == c.theory && o.sort == headOf(sort) &&
          headOf(*t) == o.item->text)
        return &o;
    return nullptr;
  }

  static NodePtr name(syntax::SourceLoc at, std::string text) {
    return makeNode(NodeKind::Name, at, std::move(text));
  }
  static NodePtr apply(syntax::SourceLoc at, NodePtr f, NodePtr x) {
    auto a = makeNode(NodeKind::Apply, at);
    a->add(std::move(f));
    a->add(std::move(x));
    return a;
  }

  // `value`, of the code's type `t`, as the theory's `sort`.
  NodePtr viewed(const Claim &c, NodePtr value, const Node *t,
                 const Node &sort) const {
    syntax::SourceLoc at = value->loc;
    if (const Claim *r = refining(c, t, sort)) {
      NodePtr view = syntax::clone(*r->view);
      syntax::preorder(*view, [&](Node &n) {
        n.loc = at;
        return true;
      });
      return apply(at, std::move(view), std::move(value));
    }
    // A machine integer stands for the `int` it is.
    if (headOf(sort) == "int" && t && headOf(*t) != "int")
      return apply(at, name(at, "int"), std::move(value));
    return value;
  }

  // The postcondition that `fn` does what `op` says, or null after an
  // error.
  NodePtr square(const Claim &c, const Operation &op, const Node &fn,
                 const std::string &opName, syntax::SourceLoc at) {
    auto fail = [&](const std::string &why) -> NodePtr {
      diags_.error(
          at, cat("'", fn.text, "' cannot implement '", opName, "': ", why));
      return nullptr;
    };
    std::vector<const Node *> inputs;
    std::vector<const Node *> updated; // `inout` and `out` ones
    for (const NodePtr &p : fn.kids[0]->kids) {
      if (p->kind != NodeKind::Param || sema::isTypeParam(*p))
        continue;
      if (hasMode(*p, "out") || hasMode(*p, "inout"))
        updated.push_back(p.get());
      if (!hasMode(*p, "out"))
        inputs.push_back(p.get());
    }
    // By name where it has every name the theory does, so that swapping two
    // of one type is no silent change of meaning; else in order when there
    // are as many. One that takes more, such as an allocator, needs the names.
    auto named = [&](const std::string &n) {
      return std::any_of(inputs.begin(), inputs.end(),
                         [&](const Node *p) { return p->text == n; });
    };
    const bool inOrder = inputs.size() == op.params.size() &&
                         !std::all_of(op.params.begin(), op.params.end(),
                                      [&](auto &p) { return named(p.first); });
    std::vector<const Node *> matched;
    for (size_t i = 0; i < op.params.size(); ++i) {
      if (inOrder) {
        matched.push_back(inputs[i]);
        continue;
      }
      auto it = std::find_if(inputs.begin(), inputs.end(), [&](const Node *p) {
        return p->text == op.params[i].first;
      });
      if (it == inputs.end())
        return fail(cat("it takes ", inputs.size(),
                        " parameters where the "
                        "theory's takes ",
                        op.params.size(),
                        ", so each of the theory's is matched by name, and "
                        "it has no '",
                        op.params[i].first, "'"));
      matched.push_back(*it);
    }

    // The theory's function, at the type arguments of this function's type.
    auto field = makeNode(NodeKind::Field, at, op.item->text);
    field->add(syntax::clone(*c.theoryName));
    NodePtr call = std::move(field);
    if (!c.args.empty()) {
      std::map<std::string, NodePtr> args;
      if (const Node *t = appliedType(fn, c); t && t->kind == NodeKind::TypeApp)
        for (size_t i = 0; i < c.params.size() && i + 1 < t->kids.size(); ++i)
          args[c.params[i]] = syntax::clone(*t->kids[i + 1]);
      auto inst = makeNode(NodeKind::Instantiate, at);
      inst->add(std::move(call));
      for (const NodePtr &a : c.args)
        inst->add(instantiated(*a, args));
      call = std::move(inst);
    }
    if (!op.params.empty()) {
      auto app = makeNode(NodeKind::Apply, at);
      app->add(std::move(call));
      for (size_t i = 0; i < op.params.size(); ++i) {
        const Node &p = *matched[i];
        NodePtr v = name(at, p.text);
        if (hasMode(p, "inout"))
          v = apply(at, name(at, "old"), std::move(v));
        app->add(viewed(c, std::move(v), typeOf(p), *op.params[i].second));
      }
      call = std::move(app);
    }

    // Where the function leaves the result: what it returns, or, for a
    // sort, the value of its type that it writes.
    bool fallible = false;
    const Node *ret = payloadOf(typeOf(*fn.kids[1]), fallible);
    const bool unit = !ret || headOf(*ret) == "unit";
    NodePtr left;
    bool ofPayload = false;
    if (refining(c, ret, *op.result)) {
      ofPayload = true;
    } else {
      const Node *into = nullptr;
      for (const Node *p : updated)
        if (refining(c, typeOf(*p), *op.result)) {
          if (into)
            return fail(cat("it writes both '", into->text, "' and '", p->text,
                            "', and only one can hold the result"));
          into = p;
        }
      if (into)
        left = viewed(c, name(at, into->text), typeOf(*into), *op.result);
      else if (unit)
        return fail(
            cat("it neither returns nor writes a '", headOf(*op.result), "'"));
      else
        ofPayload = true;
    }
    const std::string payload = "done#";
    if (ofPayload)
      left =
          viewed(c, name(at, fallible ? payload : "result"), ret, *op.result);
    auto same = makeNode(NodeKind::Binary, at, "=");
    same->add(std::move(left));
    same->add(std::move(call));

    // Nothing was done where the function failed.
    NodePtr holds = std::move(same);
    if (fallible) {
      auto match = makeNode(NodeKind::Match, at);
      match->add(name(at, "result"));
      const Node *type = typeOf(*fn.kids[1]);
      const llvm::StringRef ok = "Ok";
      auto arm = [&](llvm::StringRef ctor, const std::string &binds,
                     NodePtr body) {
        auto a = makeNode(NodeKind::Arm, at);
        auto p = makeNode(NodeKind::PCtor, at, ctor.str());
        // A unit payload is no payload, and its constructor takes no pattern.
        if (const Node *t = type->kids[ctor == ok ? 1 : 2].get();
            headOf(*t) != "unit")
          p->add(makeNode(NodeKind::PVar, at, binds));
        a->add(std::move(p));
        a->add(std::move(body));
        match->add(std::move(a));
      };
      arm(ok, ofPayload ? payload : "_", std::move(holds));
      arm("Err", "_", makeNode(NodeKind::BoolLit, at, "true"));
      holds = std::move(match);
    }
    auto ensures = makeNode(NodeKind::Ensures, at);
    ensures->text = implementsClaim(fn.text, opName);
    ensures->add(std::move(holds));
    return ensures;
  }

  // The first use of the claim's type in the function's signature.
  static const Node *appliedType(const Node &fn, const Claim &c) {
    for (const NodePtr &p : fn.kids[0]->kids)
      if (p->kind == NodeKind::Param)
        if (const Node *t = typeOf(*p); t && headOf(*t) == c.item->text)
          return t;
    bool fallible = false;
    return payloadOf(typeOf(*fn.kids[1]), fallible);
  }

  Node &program_;
  syntax::Diagnostics &diags_;
  std::map<std::string, const Node *> theories_;
  std::vector<Claim> claims_;
  // A theory's function -> those marked with it, and where.
  std::map<const Node *, std::vector<std::pair<Node *, syntax::SourceLoc>>>
      implements_;
  std::set<std::pair<const Node *, const Node *>> squared_;
  std::vector<std::pair<Node *, NodePtr>> squares_;
};

} // namespace

std::string implementsClaim(const std::string &function,
                            const std::string &operation) {
  return cat("'", function, "' implements '", operation, "'");
}

bool hasRefinements(const Node &program) {
  auto has = [](const Node *attrs, std::string_view name) {
    return attrs &&
           std::any_of(attrs->kids.begin(), attrs->kids.end(),
                       [&](const NodePtr &a) { return a->text == name; });
  };
  for (const NodePtr &item : program.kids)
    if (has(typeAttrs(*item), "refines") ||
        has(resultAttrs(*item), "implements"))
      return true;
  return false;
}

std::vector<Refinement> expandRefinements(Node &program,
                                          syntax::Diagnostics &diags) {
  std::vector<Refinement> out;
  if (hasRefinements(program))
    out = Expander(program, diags).run();
  // `@spec_only` is about code that implements the theory, and says nothing
  // about its function.
  for (const NodePtr &t : program.kids)
    if (t->kind == NodeKind::Theory)
      for (const NodePtr &m : t->kids)
        if (hasFlag(*m, "abstract"))
          takeAttrs(resultAttrs(*m), "spec_only");
  return out;
}

} // namespace pia::irgen
