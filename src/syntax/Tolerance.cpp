// The tolerance form and derived bounds (ADR 0038, section 1 and step 6).
//
// `a ~= e within b` is a comparison the parser rewrites at once. `a ~= e`
// alone asks for the bound the function's body has: this pass follows the
// body forward, one rounding per operation, as the verifier's rounding
// facts state them, and writes the bound in terms of the parameters' real
// values. The verifier then proves the filled-in clause like any other, so
// a bound derived wrongly fails rather than being trusted, and
// `piac --emit=interface` publishes the same text (Interfaces.cpp).

#include "syntax/Tolerance.h"
#include "support/Cat.h"

#include "syntax/Parser.h"

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <functional>
#include <map>
#include <vector>

namespace pia::syntax {

namespace {
using N = NodeKind;

bool isApproxNode(const Node &n) {
  return n.kind == N::Binary && n.kids.size() == 2 &&
         (n.text == "~=" || n.text == "\xE2\x89\x88");
}

// What the pass knows of a float of the body: its exact value is at most
// `m` in magnitude, and the computed float is within `b` of it.
struct Term {
  long double m = 0, b = 0;
};

// Rounds `v` up a little, so that bounds computed in long double stay
// above the exact ones.
long double up(long double v) { return v * (1 + 0x1p-50L); }

// Whether the decimal literal `s` is exactly a float of `bits` mantissa
// bits: its digits D over 10^k reduce to an odd numerator over a power of
// two when 5^k divides D, and that numerator must fit the mantissa.
bool exactLiteral(std::string s, int bits) {
  std::string digits;
  int frac = -1, exp = 0;
  size_t e = s.find_first_of("eE");
  if (e != std::string::npos) {
    exp = std::stoi(s.substr(e + 1));
    s = s.substr(0, e);
  }
  for (char c : s) {
    if (c == '\'')
      continue;
    if (c == '.') {
      frac = 0;
      continue;
    }
    digits += c;
    if (frac >= 0)
      ++frac;
  }
  int k = (frac < 0 ? 0 : frac) - exp;
  while (!digits.empty() && digits.size() > 1 && digits[0] == '0')
    digits.erase(0, 1);
  if (digits.size() > 18)
    return false;
  uint64_t d = std::stoull(digits);
  if (d == 0)
    return true;
  if (k < 0) {
    for (int i = 0; i < -k; ++i) {
      if (d > UINT64_MAX / 10)
        return false;
      d *= 10;
    }
    k = 0;
  }
  for (int i = 0; i < k; ++i) {
    if (d % 5)
      return false;
    d /= 5;
  }
  while (d % 2 == 0)
    d /= 2;
  return d < (uint64_t(1) << bits);
}

class Deriver {
public:
  Deriver(const std::string &width,
          std::map<std::string, std::optional<long double>> params)
      : eps_(width == "f32" ? 0x1p-24L : 0x1p-53L),
        // 2^-1074 for f64, above its 2^-1075, since a long double may be a
        // double (arm64 macOS), which cannot hold 2^-1075.
        tiny_(width == "f32" ? 0x1p-150L : 0x1p-1074L),
        bits_(width == "f32" ? 24 : 53), params_(std::move(params)) {}

  std::optional<Term> term(const Node &n, std::string &why) {
    switch (n.kind) {
    case N::Name: {
      if (auto it = lets_.find(n.text); it != lets_.end())
        return it->second;
      auto it = params_.find(n.text);
      if (it == params_.end()) {
        why = cat("it names '", n.text, "', which is not a parameter");
        return std::nullopt;
      }
      if (!it->second) {
        why = cat("the parameter '", n.text,
                  "' has no bound; give it one in "
                  "a precondition, '",
                  n.text, " ~= c within r'");
        return std::nullopt;
      }
      return Term{*it->second, 0};
    }
    case N::FloatLit: {
      std::string s = n.text;
      for (const char *suffix : {"f32", "f64"})
        if (s.size() > 3 && s.substr(s.size() - 3) == suffix)
          s = s.substr(0, s.size() - 3);
      std::string digits;
      for (char c : s)
        if (c != '\'')
          digits += c;
      long double v = std::strtold(digits.c_str(), nullptr);
      return Term{up(v), exactLiteral(s, bits_) ? 0 : up(eps_ * v)};
    }
    case N::Neg:
      return term(*n.kids[0], why);
    case N::Binary: {
      const std::string &op = n.text;
      if (op != "+" && op != "-" && op != "*")
        break;
      auto a = term(*n.kids[0], why);
      if (!a)
        return std::nullopt;
      auto c = term(*n.kids[1], why);
      if (!c)
        return std::nullopt;
      Term r;
      long double in;
      if (op == "*") {
        r.m = up(a->m * c->m);
        in = up(a->m * c->b + c->m * a->b + a->b * c->b);
      } else {
        r.m = up(a->m + c->m);
        in = up(a->b + c->b);
      }
      // One rounding of what was computed, which is within `in` of the
      // exact value, so at most `m + in` in magnitude.
      r.b = up(in + eps_ * (r.m + in) + tiny_);
      return r;
    }
    case N::LetIn: {
      if (n.kids.size() < 5 || !n.kids[0]->kids.empty())
        break;
      auto v = term(*n.kids[3], why);
      if (!v)
        return std::nullopt;
      lets_[n.text] = *v;
      return term(*n.kids[4], why);
    }
    default:
      break;
    }
    if (why.empty())
      why = "only '+', '-', '*', negation, literals, parameters and 'let ... "
            "in' are followed so far";
    return std::nullopt;
  }

private:
  long double eps_, tiny_;
  int bits_;
  std::map<std::string, std::optional<long double>> params_;
  std::map<std::string, Term> lets_;
};

// `v` with three significant digits, rounded up, as a Pia literal.
std::string literalAbove(long double v) {
  if (v <= 0)
    return "0.0";
  int e = static_cast<int>(std::floor(std::log10(static_cast<double>(v)))) - 2;
  long double scale = std::pow(10.0L, e);
  long long digits = static_cast<long long>(std::ceil(up(v) / scale));
  if (digits >= 1000) {
    digits = (digits + 9) / 10;
    ++e;
  }
  std::string d = std::to_string(digits);
  return cat(d.substr(0, 1), ".", d.substr(1), "e", e + 2);
}

// A numeric literal's value: `0.5`, `-2.0`, `3`.
std::optional<long double> number(const Node &n) {
  if (n.kind == N::Neg && n.kids.size() == 1) {
    auto v = number(*n.kids[0]);
    if (v)
      return -*v;
    return std::nullopt;
  }
  if (n.kind != N::FloatLit && n.kind != N::IntLit)
    return std::nullopt;
  std::string digits;
  for (char c : n.text)
    if (c != '\'')
      digits += c;
  for (const char *suffix : {"f32", "f64"})
    if (digits.size() > 3 && digits.substr(digits.size() - 3) == suffix)
      digits = digits.substr(0, digits.size() - 3);
  return std::strtold(digits.c_str(), nullptr);
}

bool isCall(const Node &n, const char *f, std::string &arg) {
  if (n.kind != N::Apply || n.kids.size() != 2 || n.kids[0]->kind != N::Name ||
      n.kids[0]->text != f || n.kids[1]->kind != N::Name)
    return false;
  arg = n.kids[1]->text;
  return true;
}

// The magnitudes a precondition gives its parameters: each tolerance
// `p ~= c within r`, as the parser wrote it, bounds |p| by |c| + r.
void magnitudes(const Node &root, std::map<std::string, long double> &out) {
  // Its own stack: a precondition can be a chain of thousands of `&&`.
  std::vector<const Node *> todo{&root};
  while (!todo.empty()) {
    const Node &n = *todo.back();
    todo.pop_back();
    if (n.kind != N::Binary || n.text != "&&" || n.kids.size() != 2)
      continue;
    std::string p, q;
    const Node &rest = *n.kids[1];
    if (isCall(*n.kids[0], "finite", p) && rest.kind == N::Binary &&
        rest.text == "&&" && rest.kids.size() == 2) {
      const Node &above = *rest.kids[0];
      if (above.kind == N::Binary && above.text == "<=" &&
          above.kids[0]->kind == N::Binary && above.kids[0]->text == "-" &&
          isCall(*above.kids[0]->kids[0], "to_real", q) && q == p) {
        auto c = number(*above.kids[0]->kids[1]);
        auto r = number(*above.kids[1]);
        if (c && r) {
          long double m = up(std::fabs(*c) + *r);
          auto it = out.find(p);
          out[p] = it == out.end() ? m : std::min(it->second, m);
          continue;
        }
      }
    }
    todo.push_back(n.kids[1].get());
    todo.push_back(n.kids[0].get());
  }
}

// The float width a function returns, "f32" or "f64", or "".
std::string resultWidth(const Node &fn) {
  if (fn.kids.size() < 2 || fn.kids[1]->kind != N::RetAnnot)
    return "";
  const Node &ret = *fn.kids[1];
  if (ret.kids.empty() || ret.kids[0]->kind != N::Annot)
    return "";
  const Node &annot = *ret.kids[0];
  for (const NodePtr &k : annot.kids)
    if (k->kind == N::TypeName && (k->text == "f32" || k->text == "f64"))
      return k->text;
  return "";
}

NodePtr parseBound(const std::string &text, SourceLoc at, Diagnostics &diags) {
  Diagnostics local;
  NodePtr c = parseContractFragment(cat("ensures ", text), local);
  if (local.hasErrors() || c->kids.empty() || c->kids[0]->kids.empty()) {
    diags.error(at, cat("internal error: the derived bound '", text,
                        "' does not parse"));
    return nullptr;
  }
  NodePtr b = std::move(c->kids[0]->kids[0]);
  std::function<void(Node &)> relocate = [&](Node &n) {
    n.loc = at;
    for (NodePtr &k : n.kids)
      relocate(*k);
  };
  relocate(*b);
  return b;
}

// Replaces the pending tolerances under `slot`; `fn` gives the bound, and
// `names` the parameters' names as the clause sees them.
void fill(NodePtr &root, const Node *fn, const std::vector<std::string> &names,
          const Node *sig, const std::string &where, Diagnostics &diags) {
  // Its own stack: a postcondition can be a chain of thousands of operators.
  std::vector<NodePtr *> todo{&root};
  while (!todo.empty()) {
    NodePtr &slot = *todo.back();
    todo.pop_back();
    if (!slot)
      continue;
    if (!isApproxNode(*slot)) {
      for (auto k = slot->kids.rbegin(); k != slot->kids.rend(); ++k)
        todo.push_back(&*k);
      continue;
    }
    std::string why;
    std::optional<std::string> bound;
    if (!fn)
      why = where;
    else
      bound = deriveBound(*fn, names, sig, why);
    if (!bound) {
      diags.error(slot->loc, cat("cannot derive a bound for '~=': ", why,
                                 "; write 'within' and a bound (ADR 0038)"));
      continue;
    }
    NodePtr b = parseBound(*bound, slot->loc, diags);
    if (!b)
      continue;
    slot =
        toleranceNode(slot->loc, *slot->kids[0], *slot->kids[1], std::move(b));
  }
}

// A walk with its own stack, not a recursion: a body can be a chain of
// thousands of operators, one node deep each (#642).
void reportPending(const Node &root, Diagnostics &diags) {
  std::vector<const Node *> todo{&root};
  while (!todo.empty()) {
    const Node &n = *todo.back();
    todo.pop_back();
    if (isApproxNode(n)) {
      diags.error(n.loc, "'~=' without 'within' asks for a derived bound, "
                         "which only a function's 'ensures' can have; write "
                         "'within' and a bound (ADR 0038)");
      continue;
    }
    // In reverse, so the errors come out in source order.
    for (auto k = n.kids.rbegin(); k != n.kids.rend(); ++k)
      if (*k)
        todo.push_back(k->get());
  }
}

void fillContracts(Node &contracts, const Node *fn,
                   const std::vector<std::string> &names, bool isSig,
                   const std::string &where, Diagnostics &diags) {
  for (NodePtr &c : contracts.kids) {
    if (c->kind == N::Ensures)
      for (NodePtr &k : c->kids)
        fill(k, fn, names, isSig ? &contracts : nullptr, where, diags);
    else
      reportPending(*c, diags);
  }
}

} // namespace

NodePtr toleranceNode(SourceLoc at, const Node &a, const Node &e, NodePtr b) {
  auto call = [&](const char *f, const Node &x) {
    auto n = makeNode(N::Apply, at);
    n->add(makeNode(N::Name, at, f));
    n->add(clone(x));
    return n;
  };
  auto bin = [&](const char *o, NodePtr l, NodePtr r) {
    auto n = makeNode(N::Binary, at, o);
    n->add(std::move(l));
    n->add(std::move(r));
    return n;
  };
  NodePtr above = bin("<=", bin("-", call("to_real", a), clone(e)), clone(*b));
  NodePtr below =
      bin("<=", bin("-", clone(e), call("to_real", a)), std::move(b));
  return bin("&&", call("finite", a),
             bin("&&", std::move(above), std::move(below)));
}

std::vector<std::string> sigParamNames(const Node &sigVal) {
  std::vector<std::string> out;
  if (sigVal.kids.empty() || sigVal.kids[0]->kind != N::Annot)
    return out;
  const Node *t = nullptr;
  for (const NodePtr &k : sigVal.kids[0]->kids)
    if (k->kind == N::ArrowType)
      t = k.get();
  while (t && t->kind == N::ArrowType && t->kids.size() >= 2) {
    out.push_back(t->kids[0]->text);
    t = t->kids[1].get();
  }
  return out;
}

std::optional<std::string> deriveBound(const Node &fn,
                                       const std::vector<std::string> &names,
                                       const Node *sigContracts,
                                       std::string &why) {
  std::string width = resultWidth(fn);
  if (width.empty()) {
    why = cat("'", fn.text, "' does not return f32 or f64");
    return std::nullopt;
  }
  if (fn.kids.size() < 4 || fn.kids[0]->kind != N::Params) {
    why = cat("'", fn.text, "' has no body to follow");
    return std::nullopt;
  }
  // The bounds the clause's preconditions give, by the clause's names.
  std::map<std::string, long double> mags;
  auto read = [&](const Node &contracts) {
    for (const NodePtr &c : contracts.kids)
      if (c->kind == N::Requires && !c->kids.empty())
        magnitudes(*c->kids[0], mags);
  };
  std::map<std::string, std::string> rename;
  size_t i = 0;
  for (const NodePtr &p : fn.kids[0]->kids) {
    if (p->kind != N::Param)
      continue;
    rename[p->text] =
        i < names.size() && !names[i].empty() ? names[i] : p->text;
    ++i;
  }
  if (sigContracts)
    read(*sigContracts);
  if (fn.kids[2]->kind == N::Contracts) {
    std::map<std::string, long double> own;
    for (const NodePtr &c : fn.kids[2]->kids)
      if (c->kind == N::Requires && !c->kids.empty())
        magnitudes(*c->kids[0], own);
    for (auto &[p, m] : own) {
      auto it = mags.find(rename.count(p) ? rename[p] : p);
      if (it == mags.end() || m < it->second)
        mags[rename.count(p) ? rename[p] : p] = m;
    }
  }
  std::map<std::string, std::optional<long double>> params;
  for (auto &[def, shown] : rename) {
    auto it = mags.find(shown);
    params[def] = it == mags.end() ? std::nullopt
                                   : std::optional<long double>(it->second);
  }
  Deriver d(width, std::move(params));
  auto t = d.term(*fn.kids[3], why);
  if (!t)
    return std::nullopt;
  return literalAbove(t->b);
}

void deriveTolerances(Node &program, Diagnostics &diags) {
  std::map<std::string, const Node *> functions;
  for (const NodePtr &item : program.kids)
    if (item->kind == N::LetItem && item->kids.size() >= 4 &&
        item->kids[0]->kind == N::Params && !item->kids[0]->kids.empty())
      functions[item->text] = item.get();
  for (NodePtr &item : program.kids) {
    if (item->kind == N::LetItem && item->kids.size() >= 3 &&
        item->kids[2]->kind == N::Contracts) {
      auto f = functions.find(item->text);
      fillContracts(
          *item->kids[2],
          f != functions.end() && f->second == item.get() ? f->second : nullptr,
          {}, false, cat("'", item->text, "' has no body to follow"), diags);
      for (size_t k = 3; k < item->kids.size(); ++k)
        reportPending(*item->kids[k], diags);
      continue;
    }
    if (item->kind == N::Interface) {
      for (NodePtr &k : item->kids) {
        if (k->kind != N::SigVal)
          continue;
        auto f = functions.find(k->text);
        const Node *fn = f != functions.end() ? f->second : nullptr;
        std::vector<std::string> names = sigParamNames(*k);
        for (NodePtr &part : k->kids)
          if (part->kind == N::Contracts)
            fillContracts(*part, fn, names, true,
                          cat("this module does not define '", k->text, "'"),
                          diags);
      }
      continue;
    }
  }
}

} // namespace pia::syntax
