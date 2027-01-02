#include "syntax/Print.h"

#include <cctype>
#include <map>

#include "support/Cat.h"

namespace pia::syntax {
namespace {

using N = NodeKind;

// The name in the program of `x#3`, which a quote binds, or of `#each7`,
// which the parser makes: `x` and `each7`. None for any other name, such as
// the builtin `#overflow`.
std::optional<std::string> boundBase(const std::string &name) {
  size_t hash = name.rfind('#');
  if (hash == std::string::npos)
    return std::nullopt;
  if (name.rfind("#each", 0) == 0)
    return name.substr(1);
  if (hash == 0 || hash + 1 == name.size() ||
      name.find_first_not_of("0123456789", hash + 1) != std::string::npos)
    return std::nullopt;
  std::string base = name.substr(0, hash);
  for (char &c : base)
    if (c == '#')
      c = '_';
  // A pattern `| None -> e` in a quote binds a fresh name, and written with
  // a capital it would be the constructor.
  base[0] =
      static_cast<char>(std::tolower(static_cast<unsigned char>(base[0])));
  return base;
}

// Whether a node of kind `k` binds its text as a name of a value or a type.
bool bindsText(const Node &n) {
  switch (n.kind) {
  case N::Param:
  case N::LetIn:
  case N::PVar:
  case N::PAs:
  case N::Binder:
  case N::RangeBinder:
  case N::ArrayFor:
  case N::RefinementType:
  case N::Domain:
    return true;
  case N::PField: // `{ at }` binds the field's name
    return n.kids.empty() || n.kids[0]->kind == N::None;
  default:
    return false;
  }
}

// `{ at }`, which the parser reads as `{ at = at }`.
bool namesField(const Node &f) {
  const Node &to = *f.kids[0];
  return to.kind == N::PVar && to.flags.empty() && to.text == f.text;
}

// Something with no spelling.
struct Unprintable {
  std::string why;
};

class Printer {
public:
  std::string item(const Node &n) {
    if (n.kind != N::LetItem || n.kids.size() != 4)
      refuse(n);
    return cat(let(n), body(*n.kids[3]), "\n");
  }

private:
  [[noreturn]] static void refuse(const Node &n) {
    throw Unprintable{nodeKindName(n.kind)};
  }
  static const Node &kid(const Node &n, size_t i) {
    if (i >= n.kids.size())
      refuse(n);
    return *n.kids[i];
  }

  // `let f params : t contracts` and the `=` before the value. After a
  // contract the `=` starts a line, which ends it (#259), as it does in
  // every item of an artifact.
  std::string let(const Node &n) {
    std::string clauses = contracts(kid(n, 2));
    const Node &r = kid(n, 1);
    // A local's function type has its contracts on its arrow (ADR 0071).
    bool own =
        n.kind == N::LetIn && clauses.empty() &&
        !containsNode(r, [](const Node &k) { return k.kind == N::Contracts; });
    return cat("let ", n.flags, n.flags.empty() ? "" : " ", n.text,
               params(kid(n, 0)), result(r), clauses, own ? " = " : "\n= ");
  }

  std::string body(const Node &n) {
    return n.kind == N::ByLean ? cat("by lean ", n.text) : expr(n);
  }

  std::string params(const Node &ps) {
    std::string out;
    for (const NodePtr &p : ps.kids) {
      if (p->kind == N::ParamUnit)
        out += " ()";
      else if (p->kind == N::ParamHole)
        out += " (_)";
      else if (p->kind != N::Param)
        refuse(*p);
      else if (p->kids.empty())
        out += cat(" ", p->text);
      else
        out +=
            cat(" (", mark(p->flags), p->text, " : ", annot(*p->kids[0]), ")");
    }
    return out;
  }

  // What opens a parameter's parentheses: `spec ` or `@keeps `.
  static std::string mark(const std::string &flags) {
    // Expansion marks it again, from the function's `@lower`.
    if (flags.empty() || flags == kByReference)
      return "";
    if (flags != "spec" && flags != "keeps" && flags != "unsized")
      throw Unprintable{cat("a parameter marked '", flags, "'")};
    return cat(flags == "spec" ? "" : "@", flags, " ");
  }

  std::string result(const Node &r) {
    if (r.kind == N::None)
      return "";
    std::string out;
    if (kid(r, 0).kind != N::None)
      out += cat(" : ", annot(*r.kids[0]));
    return cat(out, attrs(kid(r, 1)));
  }

  std::string attrs(const Node &as) {
    std::string out;
    for (const NodePtr &a : as.kids) {
      out += cat(" @", a->text);
      for (size_t i = 0; i < a->kids.size(); ++i)
        out += cat(i ? ", " : "(", argument(*a->kids[i]));
      if (!a->kids.empty())
        out += ")";
    }
    return out;
  }

  // An attribute's argument.
  std::string argument(const Node &a) {
    return a.kind == N::NamedArg ? cat(a.text, " = ", atom(kid(a, 0)))
                                 : atom(a);
  }

  std::string contracts(const Node &cs) {
    std::string out;
    for (const NodePtr &c : cs.kids) {
      if (c->kind == N::Reveal) {
        out += cat(" with ", names(*c, c->kids.size()));
        continue;
      }
      const Node &e = kid(*c, 0);
      switch (c->kind) {
      case N::Requires:
        out += cat(" requires ", atom(e));
        break;
      case N::Ensures:
        out += cat(" ensures ", atom(e));
        break;
      case N::Decreases:
        out += cat(" decreases ", atom(e));
        break;
      case N::Invariant:
        out += cat(" invariant ", atom(e));
        break;
      case N::Costs:
        out += cat(" costs ", c->text, " <= ", atom(e));
        break;
      case N::Tells:
        out += cat(" tells ", atom(e));
        break;
      case N::Reads: // a keyword only first on its line (ADR 0060)
        out += cat("\n  reads ", atom(e));
        if (c->kids.size() > 1)
          out += cat(" where ", atom(*c->kids[1]));
        break;
      default:
        refuse(*c);
      }
    }
    return out;
  }

  // The first `count` children of a Reveal, the functions it names.
  std::string names(const Node &reveal, size_t count) {
    std::string out;
    for (size_t i = 0; i < count; ++i)
      out += cat(i ? ", " : "", expr(*reveal.kids[i]));
    return out;
  }

  // ---------------------------------------------------------------- types

  std::string modifiers(const Node &m) {
    if (m.kids.empty())
      return m.text.empty() ? "" : cat(m.text, " ");
    // `borrowed(m) mutable`: the lender follows its word with no space.
    const std::string word = "borrowed";
    if (m.text.compare(0, word.size(), word) != 0)
      refuse(m);
    return cat(word, "(", m.kids[0]->text, ")", m.text.substr(word.size()),
               " ");
  }

  std::string annot(const Node &a) {
    if (a.kind != N::Annot)
      refuse(a);
    std::string mods = modifiers(kid(a, 0));
    const Node &t = kid(a, 1);
    if (t.kind == N::None)
      return mods;
    // Modifiers before a bare function type are its first parameter's.
    std::string out =
        mods.empty()
            ? type(t)
            : cat(mods, t.kind == N::ArrowType ? typeAtom(t) : type(t));
    if (a.kids.size() > 2 && a.kids[2]->kind != N::None)
      out += cat(" where ", atom(*a.kids[2]));
    return out;
  }

  std::string typeAtom(const Node &t) {
    switch (t.kind) {
    case N::ArrowType:
    case N::UnionType:
    case N::Annot:
      return cat("(", type(t), ")");
    case N::TypeApp:
      return tuple(t) ? type(t) : cat("(", type(t), ")");
    default:
      return type(t);
    }
  }

  static bool tuple(const Node &app) {
    return !app.kids.empty() && app.kids[0]->kind == N::TypeName &&
           app.kids[0]->text == cat("__pia_tuple", app.kids.size() - 1);
  }

  // The names a tuple type gives its elements, `names:q,r`, each empty for
  // an element with none.
  static std::vector<std::string> elementNames(const Node &app) {
    std::vector<std::string> out(app.kids.size() - 1);
    if (app.flags.rfind("names:", 0) != 0)
      return out;
    size_t i = 0;
    for (char c : app.flags.substr(6)) {
      if (c == ',')
        ++i;
      else if (i < out.size())
        out[i] += c;
    }
    return out;
  }

  std::string type(const Node &t) {
    switch (t.kind) {
    case N::TypeName:
      return t.text;
    case N::TypeKind:
      return "type";
    case N::UnitType:
      return "()";
    case N::Annot:
      return annot(t);
    case N::SliceType:
      return cat("[", type(kid(t, 0)), "]");
    case N::ArrayType:
      return cat("[", type(kid(t, 0)), "; ", atom(kid(t, 1)), "]");
    case N::TypeInst:
      return cat(t.text, typeArgs(t, 0));
    case N::Field: // a sort of a theory's instance, `lanes<f32, 4>.vec`
      if (kid(t, 0).kind != N::TypeInst)
        refuse(t);
      return cat(type(*t.kids[0]), ".", t.text);
    case N::RangeType: {
      // A side left open, as in `u32{1..}`, was filled in by the parser.
      auto side = [&](const Node &e) {
        return e.flags == "open" ? std::string() : atom(e);
      };
      return cat(t.flags.empty() ? t.text : t.flags, "{", side(kid(t, 0)),
                 " .. ", side(kid(t, 1)), "}");
    }
    case N::RefinementType:
      return cat("{ ", t.text, " : ", typeAtom(kid(t, 0)), " | ",
                 atom(kid(t, 1)), " }");
    case N::RecordType: {
      std::string out = "{ ";
      for (const NodePtr &f : t.kids) {
        if (f->kind != N::FieldDecl)
          refuse(*f);
        out += cat(mark(f->flags), f->text, " : ", annot(kid(*f, 0)),
                   f->kids.size() > 1 ? attrs(*f->kids[1]) : "", "; ");
      }
      return out + "}";
    }
    case N::UnionType: {
      std::string out;
      for (const NodePtr &k : t.kids)
        out += cat(out.empty() ? "" : " | ", typeAtom(*k));
      return out;
    }
    case N::TypeApp: {
      if (!tuple(t)) {
        std::string out = typeAtom(kid(t, 0));
        for (size_t i = 1; i < t.kids.size(); ++i)
          out += cat(" ", typeOrValue(*t.kids[i]));
        return out;
      }
      std::vector<std::string> named = elementNames(t);
      std::string out = "(";
      for (size_t i = 1; i < t.kids.size(); ++i)
        out += cat(i > 1 ? ", " : "", named[i - 1],
                   named[i - 1].empty() ? "" : " : ", type(*t.kids[i]));
      return out + ")";
    }
    case N::ArrowType: {
      const Node &d = kid(t, 0);
      std::string mods = modifiers(kid(d, 0)), out;
      if (d.text.empty()) {
        out = cat(mods, typeAtom(kid(d, 1)));
      } else {
        const Node &dt = kid(d, 1);
        out = cat("(", mark(d.flags), d.text, " : ", mods,
                  !mods.empty() && dt.kind == N::ArrowType ? typeAtom(dt)
                                                           : type(dt));
        if (d.kids.size() > 2 && d.kids[2]->kind != N::None)
          out += cat(" where ", atom(*d.kids[2]));
        out += ")";
      }
      out += cat(" -> ", type(kid(t, 1)));
      return t.kids.size() > 2 ? cat(out, contracts(*t.kids[2])) : out;
    }
    default:
      refuse(t);
    }
  }

  static bool isType(const Node &n) {
    switch (n.kind) {
    case N::TypeName:
    case N::TypeKind:
    case N::TypeInst:
    case N::RangeType:
    case N::SliceType:
    case N::ArrayType:
    case N::RecordType:
    case N::RefinementType:
    case N::UnitType:
    case N::UnionType:
    case N::ArrowType:
    case N::TypeApp:
    case N::Annot:
      return true;
    case N::Field:
      return !n.kids.empty() && n.kids[0]->kind == N::TypeInst;
    default:
      return false;
    }
  }

  std::string typeOrValue(const Node &n) {
    return isType(n) ? typeAtom(n) : atom(n);
  }

  // `<a, b>`, the children of `n` from `from` on.
  std::string typeArgs(const Node &n, size_t from) {
    std::string out;
    for (size_t i = from; i < n.kids.size(); ++i) {
      const Node &a = *n.kids[i];
      out +=
          cat(i > from ? ", " : "<",
              a.kind == N::NamedArg ? cat(a.text, " = ", typeOrValue(kid(a, 0)))
                                    : typeOrValue(a));
    }
    return out + ">";
  }

  // ---------------------------------------------------------- expressions

  // `e` where only an atom may stand, in parentheses if it is not one.
  // They leave no trace in the tree.
  std::string atom(const Node &e) {
    switch (e.kind) {
    case N::Name:
    case N::IntLit:
    case N::FloatLit:
    case N::StringLit:
    case N::BoolLit:
    case N::QuotedIdent:
    case N::Hole:
    case N::Unit:
    case N::OperatorValue:
    case N::ListLit:
    case N::ArrayFor:
    case N::RecordLit:
    case N::RecordUpdate:
    case N::Field:
    case N::Index:
    case N::Instantiate:
      return expr(e);
    default:
      return cat("(", expr(e), ")");
    }
  }

  std::string fields(const Node &n, size_t from) {
    std::string out;
    for (size_t i = from; i < n.kids.size(); ++i)
      out += cat(i > from ? "; " : "", n.kids[i]->text, " = ",
                 atom(kid(*n.kids[i], 0)));
    return out;
  }

  std::string arms(const Node &n) {
    std::string out;
    for (size_t i = 1; i < n.kids.size(); ++i) {
      const Node &arm = *n.kids[i];
      out += cat(" | ", pattern(kid(arm, 0)),
                 arm.kids.size() > 2 ? contracts(*arm.kids[2]) : "", " -> ",
                 atom(kid(arm, 1)));
    }
    return out;
  }

  std::string expr(const Node &e) {
    switch (e.kind) {
    case N::Name:
      if (e.text.find('#') != std::string::npos || !e.flags.empty())
        throw Unprintable{cat("the name '", e.text, "'")};
      return e.text;
    case N::IntLit:
    case N::FloatLit:
    case N::StringLit:
    case N::BoolLit:
      return e.text;
    case N::QuotedIdent:
      return cat("'", e.text);
    case N::Hole:
      return "_";
    case N::Unit:
      return "()";
    case N::OperatorValue:
      return cat("(", e.text, ")");
    case N::ListLit: {
      std::string out;
      for (const NodePtr &k : e.kids)
        out += cat(out.empty() ? "" : "; ", atom(*k));
      return cat("[", out, "]");
    }
    case N::ArrayFor:
      return cat("[", atom(kid(e, 0)), " for ", e.text, " < ", atom(kid(e, 1)),
                 "]");
    case N::RecordLit: {
      if (e.kids.empty())
        refuse(e);
      if (e.flags != "tuple")
        return cat("{ ", fields(e, 0), " }");
      std::string out;
      for (const NodePtr &f : e.kids)
        out += cat(out.empty() ? "" : ", ", atom(kid(*f, 0)));
      return cat("(", out, ")");
    }
    case N::RecordUpdate:
      return cat("{ ", atom(kid(e, 0)), " with ", fields(e, 1), " }");
    case N::Field:
      // `t.0`, a tuple's element, is its field `_0`.
      return cat(atom(kid(e, 0)), ".",
                 e.text.size() > 1 && e.text[0] == '_' &&
                         std::isdigit(static_cast<unsigned char>(e.text[1]))
                     ? e.text.substr(1)
                     : e.text);
    case N::Index:
      return cat(atom(kid(e, 0)), ".[", expr(kid(e, 1)), "]");
    case N::Range: {
      auto side = [&](const Node &s) {
        return s.kind == N::None ? std::string() : atom(s);
      };
      return cat(side(kid(e, 0)), " .. ", side(kid(e, 1)));
    }
    case N::Instantiate:
      return cat(atom(kid(e, 0)), typeArgs(e, 1));
    case N::Apply:
      return application(e);
    case N::Binary:
      return binary(e);
    case N::Neg:
      return cat("- ", atom(kid(e, 0)));
    case N::Try:
      return cat(atom(kid(e, 0)), " ?");
    case N::Assign:
      return cat(kid(e, 0).kind == N::Apply ? expr(*e.kids[0])
                                            : atom(*e.kids[0]),
                 " <- ", atom(kid(e, 1)));
    case N::If:
      return cat("if ", atom(kid(e, 0)), " then ", atom(kid(e, 1)),
                 e.kids.size() > 2 && e.kids[2]->kind != N::None
                     ? cat(" else ", atom(*e.kids[2]))
                     : "");
    case N::For:
      return cat("for ", pattern(kid(e, 0)), " in ", atom(kid(e, 1)),
                 kid(e, 2).kind != N::None ? cat(" step ", atom(*e.kids[2]))
                                           : "",
                 e.kids.size() > 5 ? attrs(*e.kids[5]) : "",
                 contracts(kid(e, 3)), " do ", atom(kid(e, 4)), " done");
    case N::Spread:
      return cat("spread ", pattern(kid(e, 0)), " in ", atom(kid(e, 1)),
                 attrs(kid(e, 2)), contracts(kid(e, 3)), " do ",
                 atom(kid(e, 4)), " done");
    case N::Reading:
      return cat("read ", atom(kid(e, 0)), " do ", atom(kid(e, 1)), " done");
    case N::While:
      return cat("while ", atom(kid(e, 0)), contracts(kid(e, 1)), " do ",
                 atom(kid(e, 2)), " done");
    case N::Quantifier: {
      std::string out = e.text;
      for (size_t i = 0; i + 1 < e.kids.size(); ++i) {
        const Node &b = *e.kids[i];
        if (b.kind == N::RangeBinder)
          out += cat(" (", b.text, " in ", atom(kid(b, 0)), ")");
        else if (b.kind == N::Binder && kid(b, 0).kind == N::None)
          out += cat(" ", b.text);
        else if (b.kind == N::Binder)
          out += cat(" (", b.text, " : ", type(*b.kids[0]), ")");
        else
          refuse(b);
      }
      return cat(out, ". ", atom(*e.kids.back()));
    }
    case N::Assert:
      return cat("assert ", atom(kid(e, 0)));
    case N::Assume:
      return cat("assume ", atom(kid(e, 0)));
    case N::Defer:
      return cat("defer ", atom(kid(e, 0)));
    case N::Reveal:
      if (e.kids.size() < 2)
        refuse(e);
      return cat("with ", names(e, e.kids.size() - 1), " in ",
                 atom(*e.kids.back()));
    case N::Handle:
      return cat(atom(kid(e, 0)), " handle", arms(e));
    case N::Sequence: {
      // A long one is as deep as it has statements (#642).
      std::string out;
      const Node *s = &e;
      for (; s->kind == N::Sequence; s = &kid(*s, 1))
        out += cat(atom(kid(*s, 0)), "; ");
      return cat(out, atom(*s));
    }
    case N::LetIn:
      if (e.kids.size() != 5)
        refuse(e);
      return cat(let(e), atom(*e.kids[3]), " in ", atom(*e.kids[4]));
    case N::Match:
      if (e.flags != "let")
        return cat("match ", atom(kid(e, 0)), " with", arms(e));
      return cat("let ", pattern(kid(kid(e, 1), 0)), " = ", atom(kid(e, 0)),
                 " in ", atom(kid(*e.kids[1], 1)));
    case N::Lambda:
      return lambda(e);
    default:
      refuse(e);
    }
  }

  std::string application(const Node &e) {
    const Node &head = kid(e, 0);
    // The builtins the parser makes from a prefix.
    if (head.kind == N::Name && head.flags == "prelude") {
      if (head.text == "#overflow" && e.kids.size() == 3)
        return cat("@", e.kids[1]->text, " ", atom(*e.kids[2]));
      if (head.text == "#moved" && e.kids.size() == 2)
        return cat("moved ", atom(*e.kids[1]));
      if (head.text == "#ordered" && e.kids.size() == 2)
        return cat("@ordered ", atom(*e.kids[1]));
    }
    if (head.kind == N::Name && head.text == "cost of" && e.kids.size() == 2)
      return cat("cost of ", atom(*e.kids[1]));
    std::string out = cat(
        e.flags == "unsafe_hazard" ? "@allow(unsafe_hazard) " : "", atom(head));
    for (size_t i = 1; i < e.kids.size(); ++i)
      out += cat(" ", atom(*e.kids[i]));
    return out;
  }

  // A chain of operators is one node deeper per link, on either side, so it
  // is walked with its own stack (#642).
  std::string binary(const Node &e) {
    std::string out;
    struct Step {
      const Node *node; // or null, for `text`
      std::string text;
    };
    std::vector<Step> todo{{&e, ""}};
    while (!todo.empty()) {
      Step s = std::move(todo.back());
      todo.pop_back();
      if (!s.node) {
        out += s.text;
        continue;
      }
      if (s.node->kind != N::Binary) {
        out += atom(*s.node);
        continue;
      }
      bool outer = s.node == &e;
      if (!outer)
        out += "(";
      todo.push_back({nullptr, outer ? "" : ")"});
      todo.push_back({&kid(*s.node, 1), ""});
      todo.push_back({nullptr, cat(" ", s.node->text, " ")});
      todo.push_back({&kid(*s.node, 0), ""});
    }
    return out;
  }

  std::string lambda(const Node &e) {
    std::string out = "let";
    for (const NodePtr &k : e.kids) {
      if (k == e.kids.back()) {
        out += cat(" => ", atom(*k));
      } else if (k->kind == N::Captures) {
        out += " [";
        for (size_t i = 0; i < k->kids.size(); ++i) {
          const Node &c = *k->kids[i];
          out +=
              cat(i ? ", " : "", c.flags, c.flags.empty() ? "" : " ", c.text);
        }
        out += "]";
      } else if (k->kind == N::LParam) {
        if (kid(*k, 0).kind == N::Unit)
          out += " ()";
        else
          out += cat(" (", mark(k->flags), pattern(*k->kids[0]),
                     kid(*k, 1).kind != N::None ? cat(" : ", annot(*k->kids[1]))
                                                : "",
                     ")");
      } else if (k->kind == N::RetAnnot) {
        out += result(*k);
      } else if (k->kind == N::Contracts) {
        out += contracts(*k);
      } else {
        refuse(*k);
      }
    }
    return out;
  }

  // ------------------------------------------------------------- patterns

  std::string patternAtom(const Node &p) {
    bool open = p.kind == N::PCtor || p.kind == N::PAs ||
                (p.kind == N::PVar && !p.flags.empty());
    return open ? cat("(", pattern(p), ")") : pattern(p);
  }

  std::string pattern(const Node &p) {
    switch (p.kind) {
    case N::PVar:
      return cat(p.flags, p.flags.empty() ? "" : " ", p.text);
    case N::PLit:
      return p.text;
    case N::PCtor: {
      std::string out = p.text;
      for (const NodePtr &k : p.kids)
        out += cat(" ", patternAtom(*k));
      return out;
    }
    case N::PTyped:
      return cat("(", patternAtom(kid(p, 0)), " : ", type(kid(p, 1)), ")");
    case N::PAs:
      return cat(patternAtom(kid(p, 0)), " as ", p.text);
    case N::PSlice:
      return cat("[", patternAtom(kid(p, 0)), "]");
    case N::PArray:
      return cat("[", patternAtom(kid(p, 0)), "; ", patternAtom(kid(p, 1)),
                 "]");
    case N::PRecord: {
      std::string out;
      for (const NodePtr &f : p.kids) {
        const Node &sub = kid(*f, 0);
        out += out.empty() ? "" : p.flags == "tuple" ? ", " : "; ";
        if (p.flags == "tuple")
          out += patternAtom(sub);
        else
          out += cat(f->text, sub.kind == N::None || namesField(*f)
                                  ? ""
                                  : cat(" = ", patternAtom(sub)));
      }
      if (p.flags == "tuple")
        return cat("(", out, ")");
      return cat("{ ", out, p.flags == "rest" ? "; _" : "", " }");
    }
    default:
      refuse(p);
    }
  }
};

} // namespace

std::optional<std::string> plainNames(Node &item,
                                      const std::set<std::string> &taken) {
  std::set<std::string> used = taken, bound, free;
  preorder(item, [&](const Node &n) {
    used.insert(n.text);
    if (bindsText(n))
      bound.insert(n.text);
    if (n.kind == N::Name && !n.flags.empty())
      free.insert(n.text);
    return true;
  });
  for (const std::string &f : free)
    if (bound.count(f))
      return f;
  std::map<std::string, std::string> plain;
  preorder(item, [&](Node &n) {
    if (std::optional<std::string> base = boundBase(n.text)) {
      auto [at, first] = plain.emplace(n.text, "");
      if (first) {
        std::string name = *base;
        for (size_t i = 2; used.count(name) || isCoreBuiltin(name); ++i)
          name = cat(*base, "_", i);
        used.insert(name);
        at->second = name;
      }
      n.text = at->second;
    }
    if (n.kind == N::Name && n.text.find('#') == std::string::npos)
      n.flags.clear();
    return true;
  });
  return std::nullopt;
}

std::optional<std::string> printItem(const Node &item, std::string &why) {
  try {
    return Printer().item(item);
  } catch (const Unprintable &u) {
    why = u.why;
    return std::nullopt;
  }
}

} // namespace pia::syntax
