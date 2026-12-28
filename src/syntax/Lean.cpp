// The Lean 4 translation of a program's specification (ADR 0061). See
// Lean.h for what is translated and why.

#include "syntax/Lean.h"
#include "support/Cat.h"

#include <algorithm>
#include <cctype>
#include <map>
#include <optional>
#include <set>
#include <sstream>

namespace pia::syntax {
namespace {

using N = NodeKind;

// Lean's keywords and the names its prelude makes awkward to shadow. A Pia
// name that is one of these, or is not a plain Lean identifier, is written
// in guillemets, which make any text a name.
const std::set<std::string> &leanReserved() {
  static const std::set<std::string> words = [] {
    std::istringstream list(
        "abbrev at axiom by calc class def deriving do else end example "
        "exists for from fun have if import in inductive instance let local "
        "match mut namespace noncomputable open opaque partial private "
        "protected Prop return section show Sort structure suffices then "
        "theorem termination_by decreasing_by Type universe unsafe variable "
        "where with default true false True False Int Bool Nat");
    std::set<std::string> out;
    for (std::string w; list >> w;)
      out.insert(w);
    return out;
  }();
  return words;
}

std::string ident(const std::string &name) {
  bool plain =
      !name.empty() &&
      (std::isalpha(static_cast<unsigned char>(name[0])) || name[0] == '_');
  for (char c : name)
    if (!std::isalnum(static_cast<unsigned char>(c)) && c != '_' && c != '\'')
      plain = false;
  if (plain && !leanReserved().count(name))
    return name;
  return cat("«", name, "»");
}

bool hasWord(const std::string &flags, const std::string &word) {
  std::istringstream words(flags);
  std::string w;
  while (words >> w)
    if (w == word)
      return true;
  return false;
}

bool isByLean(const Node &item) {
  return item.kind == N::LetItem && hasWord(item.flags, "lemma") &&
         item.kids.size() > 3 && item.kids[3]->kind == N::ByLean;
}

// `let model m : T = by lean N` (ADR 0061, section 2).
bool isLeanModel(const Node &item) {
  return item.kind == N::Model && hasWord(item.flags, "lean") &&
         item.kids.size() == 2 && item.kids[1]->kind == N::ByLean;
}

bool isRecordType(const Node &item) {
  return item.kind == N::LetItem && item.kids.size() > 3 &&
         item.kids[0]->kids.empty() && item.kids[3]->kind == N::TypeValue &&
         !item.kids[3]->kids.empty() &&
         item.kids[3]->kids[0]->kind == N::RecordType;
}

bool isVariantType(const Node &item) {
  return item.kind == N::LetItem && item.kids.size() > 3 &&
         item.kids[0]->kids.empty() && item.kids[3]->kind == N::TypeValue &&
         !item.kids[3]->kids.empty() &&
         item.kids[3]->kids[0]->kind == N::Variants;
}

// The payload type of a constructor, or null when it has none.
const Node *payload(const Node &ctor) {
  if (ctor.kids.empty() || ctor.kids[0]->kind == N::None)
    return nullptr;
  return ctor.kids[0].get();
}

// Where an expression sits: in a statement, where `&&` is `∧` and a
// comparison is a `Prop`, or in a value, where they are `Bool`.
enum class Mode { Prop, Value };

class Emitter {
public:
  Emitter(const Node &program, Diagnostics &diags) : diags_(diags) {
    for (const NodePtr &k : program.kids) {
      if (k->kind == N::Theory)
        theories_.emplace(k->text, k.get());
      if (isLeanModel(*k))
        items_.emplace(k->text, k.get());
      if (k->kind != N::LetItem)
        continue;
      items_.emplace(k->text, k.get());
      if (isVariantType(*k))
        for (const NodePtr &c : k->kids[3]->kids[0]->kids)
          ctors_.emplace(c->text, std::make_pair(k.get(), c.get()));
    }
  }

  // Emits the definition of `name` and everything it uses, once. False
  // when it has no translation, which is reported.
  bool need(const std::string &name, SourceLoc at) {
    if (text_.count(name) || failed_.count(name))
      return !failed_.count(name);
    if (std::find(visiting_.begin(), visiting_.end(), name) !=
        visiting_.end()) {
      if (name == visiting_.back())
        return true; // its own recursion
      return fail(at, cat("'", name, "' and '", visiting_.back(),
                          "' call each other, which the Lean translation "
                          "does not support yet (ADR 0061)"));
    }
    auto it = items_.find(name);
    if (it == items_.end())
      return fail(at, cat("'", name,
                          "' has no Lean translation: only spec "
                          "functions, record types and lemmas of "
                          "this file are translated (ADR 0061)"));
    const Node &item = *it->second;
    visiting_.push_back(name);
    deps_[name];
    // A definition it uses is emitted in the middle of this one.
    bool saved = ok_;
    std::map<std::string, std::string> savedLocals;
    std::swap(savedLocals, locals_);
    std::set<std::string> savedReals;
    std::swap(savedReals, realLocals_);
    std::vector<std::string> savedRanges, savedGuards;
    std::swap(savedRanges, ranges_);
    std::swap(savedGuards, guards_);
    unsigned savedHyps = hyps_;
    ok_ = true;
    std::string text;
    if (isRecordType(item))
      text = structure(item);
    else if (isVariantType(item))
      text = variant(item);
    else if (isByLean(item))
      text = statement(item);
    else if (isLeanModel(item))
      text = model(item);
    else if (hasWord(item.flags, "spec") && !hasWord(item.flags, "abstract"))
      text = definition(item);
    else
      fail(item.loc, cat("'", name,
                         "' has no Lean translation: only spec "
                         "functions, record types and lemmas are "
                         "translated (ADR 0061)"));
    bool good = ok_;
    ok_ = saved && good;
    locals_ = std::move(savedLocals);
    realLocals_ = std::move(savedReals);
    ranges_ = std::move(savedRanges);
    guards_ = std::move(savedGuards);
    hyps_ = savedHyps;
    visiting_.pop_back();
    if (!good) {
      failed_.insert(name);
      return false;
    }
    text_[name] = text;
    order_.push_back(name);
    return true;
  }

  // The text of `name` and of every definition it uses, in file order.
  std::string closure(const std::string &name) {
    std::set<std::string> seen;
    std::vector<std::string> todo{name};
    while (!todo.empty()) {
      std::string n = todo.back();
      todo.pop_back();
      if (!seen.insert(n).second)
        continue;
      for (const std::string &d : deps_[n])
        todo.push_back(d);
    }
    std::string out;
    for (const std::string &n : order_)
      if (seen.count(n))
        out += text_[n];
    return out;
  }

  std::string text() {
    std::string out;
    for (const std::string &n : order_)
      out += text_[n];
    return out;
  }

private:
  bool fail(SourceLoc at, std::string message) {
    if (ok_)
      diags_.error(at, std::move(message));
    ok_ = false;
    return false;
  }

  void use(const std::string &name) {
    if (!visiting_.empty() && name != visiting_.back())
      deps_[visiting_.back()].insert(name);
  }

  // A slice or fixed array is a `Slice'`, its length and its elements by
  // index, as the verifier encodes both. It is a definition like any other,
  // emitted once, first, and part of the hash of every statement that uses it.
  void useSlice() {
    static const char *kSlice = "Slice'";
    if (!text_.count(kSlice)) {
      text_[kSlice] =
          "/-- A Pia slice or fixed array: its length, and its "
          "elements by index. -/\nstructure Slice' (α : Type) where\n"
          "  len : Int\n  get : Int → α\n\n";
      order_.insert(order_.begin(), kSlice);
    }
    use(kSlice);
  }

  // --- types ---------------------------------------------------------

  // The range of a machine integer type. The verifier's integers are exact
  // and never wrap (docs/verifier.md), so in Lean each is an `Int` of
  // which its range is a hypothesis.
  static std::optional<std::pair<std::string, std::string>>
  machineRange(const std::string &name) {
    auto b = syntax::machineBounds(name);
    if (!b)
      return std::nullopt;
    return std::make_pair(b->lo, b->hi);
  }

  // The width of a machine integer type, and whether it is signed.
  static std::optional<std::pair<int, bool>>
  machineWidth(const std::string &name) {
    static const std::map<std::string, std::pair<int, bool>> widths = {
        {"u8", {8, false}},    {"u16", {16, false}},   {"u32", {32, false}},
        {"u64", {64, false}},  {"usize", {64, false}}, {"i8", {8, true}},
        {"i16", {16, true}},   {"i32", {32, true}},    {"i64", {64, true}},
        {"isize", {64, true}},
    };
    auto it = widths.find(name);
    if (it == widths.end())
      return std::nullopt;
    return it->second;
  }

  // The @overflow mode on a function's result, "proof" when none is given.
  static std::string overflowMode(const Node &ret) {
    if (ret.kind != N::RetAnnot || ret.kids.size() < 2)
      return "proof";
    for (const NodePtr &a : ret.kids[1]->kids)
      if (a->text == "overflow" && a->kids.size() == 1)
        return a->kids[0]->text;
    return "proof";
  }

  // Whether `n` is built of names, integer literals, negation and + - *
  // alone, so that wrapping each operation is wrapping the whole once.
  static bool ringOnly(const Node &n) {
    switch (n.kind) {
    case N::Name:
    case N::IntLit:
      return true;
    case N::Neg:
      return n.kids.size() == 1 && ringOnly(*n.kids[0]);
    case N::Apply: {
      const Node &head = *n.kids[0];
      if (head.kind != N::Name || !hasWord(head.flags, "prelude") ||
          n.kids.size() != 3)
        return false;
      if (head.text != "add" && head.text != "sub" && head.text != "mul")
        return false;
      return ringOnly(*n.kids[1]) && ringOnly(*n.kids[2]);
    }
    default:
      return false;
    }
  }

  static std::string intLit(const std::string &digits) {
    return cat("(", digits, " : Int)");
  }

  // The hypothesis that `x` has the type `t`, or "" when every value of
  // its Lean type has it. With `decidable`, only the part an `if` can
  // test: a slice's length, not the range of each element.
  std::string range(const Node &t, const std::string &x,
                    bool decidable = false) {
    if (t.kind == N::Annot)
      return range(*t.kids[1], x, decidable);
    if ((t.kind == N::SliceType && !t.kids.empty()) ||
        (t.kind == N::ArrayType && t.kids.size() == 2)) {
      // A fixed array's length is its type's.
      std::string out =
          t.kind == N::ArrayType
              ? cat("(", x, ".len = ", expr(*t.kids[1], Mode::Value), ")")
              : cat("(", intLit("0"), " ≤ ", x, ".len ∧ ", x, ".len ≤ ",
                    intLit("18446744073709551615"), ")");
      if (decidable)
        return out;
      // `i'` is a name no program writes, so it captures none of `x`.
      std::string elem = range(*t.kids[0], cat("(", x, ".get i')"));
      if (!elem.empty())
        out += cat(" ∧ (∀ (i' : Int), ", intLit("0"), " ≤ i' ∧ i' < ", x,
                   ".len → ", elem, ")");
      return out;
    }
    if (t.kind == N::TypeName && machineRange(t.text)) {
      auto r = machineRange(t.text);
      return cat("(", intLit(r->first), " ≤ ", x, " ∧ ", x, " ≤ ",
                 intLit(r->second), ")");
    }
    if (t.kind == N::TypeName) {
      auto it = items_.find(t.text);
      if (decidable)
        return "";
      if (it == items_.end() || !isVariantType(*it->second) ||
          !ranged(*it->second))
        return "";
      // The payload's range, for the constructor that built `x`. `p'` is
      // a name no program writes.
      std::string out = cat("(match ", x, " with");
      for (const NodePtr &c : it->second->kids[3]->kids[0]->kids) {
        const Node *pay = payload(*c);
        std::string r = pay ? range(*pay, "p'") : "";
        if (r.empty())
          continue;
        out += cat(" | ", ident(t.text), ".", ident(c->text), " p' => ", r);
      }
      return cat(out, " | _ => True)");
    }
    if (t.kind == N::RangeType && t.kids.size() == 2)
      return cat("(", expr(*t.kids[0], Mode::Value), " ≤ ", x, " ∧ ", x, " ≤ ",
                 expr(*t.kids[1], Mode::Value), ")");
    return "";
  }

  // `field` is set for a record's field, which has no hypothesis to carry
  // its range, so only a type all of whose Lean values it has may be one.
  std::string type(const Node &t, bool field = false) {
    if (t.kind == N::Annot) {
      if (t.kids.size() > 2 && t.kids[2]->kind != N::None)
        fail(t.kids[2]->loc, "a 'where' type has no Lean translation yet "
                             "(ADR 0061, step 3)");
      return type(*t.kids[1], field);
    }
    if (t.kind == N::TypeName) {
      if (auto it = sorts_.find(t.text); it != sorts_.end())
        return it->second;
      if (t.text == "int")
        return "Int";
      // Pia's spec-only `real` is exact (ADR 0036), as Mathlib's ℝ is.
      if (t.text == "real") {
        real_ = true;
        return "ℝ";
      }
      if (t.text == "bool")
        return "Bool";
      if (machineRange(t.text) && !field)
        return "Int";
      auto it = items_.find(t.text);
      if (it != items_.end() && isVariantType(*it->second)) {
        if (field && ranged(*it->second)) {
          fail(t.loc, "a record field or payload of a variant with machine "
                      "integer payloads has no Lean translation yet (ADR "
                      "0061, step 3)");
          return "Int";
        }
        if (!need(t.text, t.loc))
          return "Int";
        use(t.text);
        return ident(t.text);
      }
      if (it != items_.end() && isRecordType(*it->second)) {
        if (!need(t.text, t.loc))
          return "Int";
        use(t.text);
        return ident(t.text);
      }
    }
    if (((t.kind == N::SliceType && !t.kids.empty()) ||
         (t.kind == N::ArrayType && t.kids.size() == 2)) &&
        !field) {
      auto buffer = [](const Node &e) {
        return e.kind == N::SliceType || e.kind == N::ArrayType;
      };
      if (buffer(*t.kids[0]) ||
          (t.kids[0]->kind == N::Annot && t.kids[0]->kids.size() > 1 &&
           buffer(*t.kids[0]->kids[1]))) {
        fail(t.loc, "a slice or array of slices or arrays has no Lean "
                    "translation yet (ADR 0061, step 3)");
        return "Int";
      }
      std::string elem = type(*t.kids[0]);
      useSlice();
      return cat("(Slice' ", elem, ")");
    }
    if (t.kind == N::RangeType && !field && t.kids.size() == 2 &&
        (t.text == "int" || machineRange(t.text)))
      return "Int";
    if (field && (t.kind == N::SliceType || t.kind == N::ArrayType)) {
      fail(t.loc, "a record field that is a slice or array has no Lean "
                  "translation yet (ADR 0061, step 3)");
      return "Int";
    }
    if (field && (t.kind == N::RangeType ||
                  (t.kind == N::TypeName && machineRange(t.text)))) {
      fail(t.loc, "a record field of a machine integer or range type has no "
                  "Lean translation yet (ADR 0061, step 3)");
      return "Int";
    }
    std::string what = t.kind == N::TypeName ? cat("'", t.text, "'")
                                             : std::string("this type");
    fail(t.loc, cat("the Lean translation supports int, bool, machine integers "
                    "and records of int and bool, not ",
                    what, " yet (ADR 0061, step 3)"));
    return "Int";
  }

  // The parameters as binders, with the hypotheses of their ranges in
  // `ranges_`.
  std::string params(const Node &ps, bool binders) {
    std::string out;
    ranges_.clear();
    guards_.clear();
    for (const NodePtr &p : ps.kids) {
      if (p->kind != N::Param || p->kids.empty() ||
          p->kids[0]->kind == N::None) {
        fail(p->loc, "a parameter needs a type for the Lean translation");
        continue;
      }
      locals_[p->text] = ident(p->text);
      if (isRealType(*p->kids[0]))
        realLocals_.insert(p->text);
      out += cat((binders ? "" : " "), std::string("("), ident(p->text), " : ",
                 type(*p->kids[0]), ")");
      if (binders)
        out += " ";
      if (std::string r = range(*p->kids[0], ident(p->text)); !r.empty())
        ranges_.push_back(r);
      if (std::string r = range(*p->kids[0], ident(p->text), true); !r.empty())
        guards_.push_back(r);
    }
    return out;
  }

  // --- items ---------------------------------------------------------

  std::string structure(const Node &item) {
    // Without it `∃ v : span` would range over values that `span` does not
    // have (#2210).
    const Node &value = *item.kids[3];
    if (value.kids.size() > 2 && value.kids[2]->kind != N::None)
      fail(value.kids[2]->loc, "a record's 'where' has no Lean translation "
                               "yet (ADR 0061, step 3)");
    std::string out = cat("structure ", ident(item.text), " where\n");
    for (const NodePtr &f : item.kids[3]->kids[0]->kids)
      out += cat("  ", ident(f->text), " : ", type(*f->kids[0], true), "\n");
    return cat(out, "  deriving DecidableEq, Inhabited\n\n");
  }

  // Whether a payload has a range, which only a hypothesis can carry.
  bool ranged(const Node &item) {
    for (const NodePtr &c : item.kids[3]->kids[0]->kids) {
      const Node *pay = payload(*c);
      if (!pay)
        continue;
      const Node &t = pay->kind == N::Annot ? *pay->kids[1] : *pay;
      if (t.kind == N::RangeType ||
          (t.kind == N::TypeName && machineRange(t.text)))
        return true;
    }
    return false;
  }

  // `let t = type | A of p | B`, as an inductive type. Its payload of a
  // machine integer is an `Int`, whose range is the hypothesis range()
  // writes for each value of the type.
  std::string variant(const Node &item) {
    std::string name = ident(item.text);
    std::string out = cat("inductive ", name, " where\n");
    for (const NodePtr &c : item.kids[3]->kids[0]->kids) {
      const Node *pay = payload(*c);
      out += cat("  | ", ident(c->text), " : ");
      if (pay) {
        const Node &t = pay->kind == N::Annot ? *pay->kids[1] : *pay;
        if (t.kind == N::TypeName && t.text == item.text) {
          fail(pay->loc, "a recursive variant has no Lean translation yet "
                         "(ADR 0061, step 3)");
          return "";
        }
        bool machine = t.kind == N::RangeType ||
                       (t.kind == N::TypeName && machineRange(t.text));
        out += cat((machine ? std::string("Int") : type(*pay, true)), " → ");
      }
      out += cat(name, "\n");
    }
    return cat(out, "  deriving DecidableEq, Inhabited\n\n");
  }

  // `let spec f (a : t) : r requires p decreases m = e`. Lean functions are
  // total, so outside its precondition, where the Pia function says
  // nothing, it is an opaque constant `f'outside`, of which Lean can prove
  // nothing either. A recursive one ends because its measure does, as the
  // verifier proved.
  std::string definition(const Node &item) {
    locals_.clear();
    hyps_ = 0;
    std::string ps = params(*item.kids[0], false);
    const Node &ret = *item.kids[1];
    if (ret.kind != N::RetAnnot || ret.kids.empty() ||
        ret.kids[0]->kind == N::None) {
      fail(item.loc, cat("'", item.text,
                         "' needs a result type for the Lean "
                         "translation"));
      return "";
    }
    std::string result = type(*ret.kids[0]);
    // Outside its parameters' ranges, which no call reaches, the function
    // is `f'outside` too. The ranges of a slice's elements are left out,
    // since an `if` cannot test a `∀`. A statement applies the function
    // only to slices whose elements are in range, so its value elsewhere
    // decides nothing.
    std::vector<std::string> pre = guards_;
    const Node *measure = nullptr;
    for (const NodePtr &c : item.kids[2]->kids)
      if (c->kind == N::Requires)
        pre.push_back(expr(*c->kids[0], Mode::Prop));
      else if (c->kind == N::Decreases)
        measure = c->kids[0].get();
    // Ensures and reads clauses are proved facts about the function, not
    // its definition.
    std::string body = expr(*item.kids[3], Mode::Value);
    // Under @overflow(wrap), each operation wraps. For a body of + - *
    // alone, that is the exact value reduced once, since reducing modulo
    // 2^n is a ring homomorphism: `Int.bmod` for a signed result, which
    // lands in [-2^(n-1), 2^(n-1)) as Pia's does, and `%` for an unsigned
    // one. Any other body, or another mode, would be translated as if it
    // never wrapped, so it is refused.
    if (std::string mode = overflowMode(ret); mode != "proof") {
      const Node *rt = ret.kids[0].get();
      while (rt->kind == N::Annot && rt->kids.size() > 1)
        rt = rt->kids[1].get();
      auto width =
          rt->kind == N::TypeName ? machineWidth(rt->text) : std::nullopt;
      if (mode != "wrap" || !width || !ringOnly(*item.kids[3])) {
        fail(item.loc, cat("'", item.text, "' is @overflow(", mode,
                           "); only a body of + - * on a machine integer "
                           "under @overflow(wrap) has a Lean translation "
                           "yet (ADR 0061, step 3)"));
        return "";
      }
      std::string pow = cat("(2 ^ ", width->first);
      body = width->second ? cat("Int.bmod ", body, " ", pow, ")")
                           : cat("(", body, " % ", pow, " : Int))");
    }
    std::string out;
    if (!pre.empty()) {
      // No name a program writes has a `'`, so this one is free.
      std::string outside = ident(cat(item.text, "'outside")), arrow, args;
      for (const NodePtr &p : item.kids[0]->kids)
        if (p->kind == N::Param && !p->kids.empty() &&
            p->kids[0]->kind != N::None) {
          arrow += cat(type(*p->kids[0]), " → ");
          args += cat(" ", ident(p->text));
        }
      out = cat("opaque ", outside, " : ", arrow, result, "\n\n");
      body = cat("if h_req : ", conj(pre), " then\n    ", body, "\n  else ",
                 outside, args);
    }
    out +=
        cat("def ", ident(item.text), ps, " : ", result, " :=\n  ", body, "\n");
    bool recursive = hasWord(item.flags, "rec");
    if (recursive && !measure)
      fail(item.loc, cat("the recursive '", item.text,
                         "' needs a 'decreases' "
                         "measure for the Lean translation"));
    if (recursive && measure)
      out += cat("termination_by (", expr(*measure, Mode::Value),
                 ").toNat\ndecreasing_by all_goals first | omega | "
                 "(simp_wf; omega)\n");
    return cat(out, "\n");
  }

  // `let lemma l (a : t) requires p ensures q = by lean T`, as the
  // proposition `∀ a, p → q`.
  std::string statement(const Node &item) {
    locals_.clear();
    hyps_ = 0;
    std::string binders = params(*item.kids[0], true);
    std::vector<std::string> pre = ranges_, ensures;
    for (const NodePtr &c : item.kids[2]->kids)
      if (c->kind == N::Requires)
        pre.push_back(expr(*c->kids[0], Mode::Prop));
      else if (c->kind == N::Ensures)
        ensures.push_back(expr(*c->kids[0], Mode::Prop));
      else
        fail(c->loc, "a lemma proved in Lean states only 'requires' and "
                     "'ensures'");
    if (ensures.empty())
      fail(item.loc, cat("the lemma '", item.text,
                         "' states nothing: give it "
                         "an 'ensures'"));
    std::string prop = conj(ensures);
    if (!pre.empty())
      prop = cat(conj(pre), " → ", prop);
    if (!binders.empty())
      prop = cat("∀ ", binders.substr(0, binders.size() - 1), ",\n    ", prop);
    return cat("/-- The Pia lemma `", item.text, "`, proved by `",
               item.kids[3]->text, "`. -/\n@[reducible] def ", ident(item.text),
               " : Prop :=\n  ", prop, "\n\n");
  }

  // `let model m : T = by lean N`, as a structure with a field for each
  // of T's sorts, abstract functions and axioms, and the proposition that
  // it has a value: a Lean proof gives the sorts and functions and proves
  // every axiom of them. T's lemmas are proved in Pia from its axioms, so
  // they are not fields.
  std::string model(const Node &item) {
    const std::string &name = item.kids[0]->text;
    auto it = theories_.find(name);
    if (it == theories_.end()) {
      fail(item.loc, cat("the theory '", name,
                         "' of a Lean model must be in "
                         "the same file (ADR 0061)"));
      return "";
    }
    const Node &theory = *it->second;
    sorts_.clear();
    fields_.clear();
    realFns_.clear();
    // A function's types are the theory's sorts, int, real and bool. It
    // may also take a machine integer, as an Int: a model defined on every
    // Int is defined on the range, and the axioms' binders carry their
    // ranges. Giving one back would need the range of each value as a
    // field too.
    auto plain = [&](const Node &t, bool param) {
      const Node *n = &t;
      if (n->kind == N::Annot && n->kids.size() > 1)
        n = n->kids[1].get();
      if (n->kind == N::TypeName &&
          (sorts_.count(n->text) || n->text == "int" || n->text == "real" ||
           n->text == "bool" || (param && machineRange(n->text))))
        return type(*n);
      fail(t.loc, "a function of a theory modelled in Lean takes its sorts, "
                  "int, real, bool and machine integers, and gives its "
                  "sorts, int, real and bool, not this type yet (ADR 0061, "
                  "section 2)");
      return std::string("Int");
    };
    // A theory over types (#1404) is a structure over its parameters, and
    // over `same` for a parameter that is `Eq`, and `less` too for one that
    // is `Ord`: the model gives a value for every type, and every
    // equivalence `same` and strict weak order `less` on it.
    std::string binders, args, laws, inhabited;
    if (!theory.kids.empty() && theory.kids[0]->kind == N::Params)
      for (const NodePtr &p : theory.kids[0]->kids) {
        std::string t = ident(p->text);
        sorts_[p->text] = t;
        binders += cat(" (", t, " : Type)");
        args += cat(" ", t);
        // Every SMT sort has a value, so the model need only exist for
        // types that do: a spec function into a parameter, such as a map's
        // `get`, has no value at an empty type.
        inhabited += " [Inhabited ";
        inhabited += t;
        inhabited += "]";
        const Node &annot = *p->kids[0];
        if (annot.kids.size() < 3 || annot.kids[2]->kind == N::None)
          continue;
        const Node &c = *annot.kids[2];
        // Pia.Core.Order's Eq and Ord state exactly these laws, so a model
        // is proved for every relation that meets them. Another concept of
        // the same name may state fewer, and the model must not assume
        // what its instances need not meet (#1445).
        std::string conceptName =
            c.kind == N::Apply && c.kids.size() == 2 ? c.kids[0]->text : "";
        if ((conceptName != "Pia.Core.Order.Eq" &&
             conceptName != "Pia.Core.Order.Ord") ||
            fields_.count("same")) {
          fail(c.loc, "a theory over types modelled in Lean takes at most "
                      "one 'Pia.Core.Order.Eq' or 'Pia.Core.Order.Ord' "
                      "parameter and no other concept yet (#1405)");
          continue;
        }
        conceptName = conceptName.substr(std::string("Pia.Core.Order.").size());
        std::vector<const char *> rels = {"same"};
        std::vector<const char *> lawText = {
            "(∀ a : T, same a a = true)",
            "(∀ a b : T, same a b = true → same b a = true)",
            "(∀ a b c : T, same a b = true → same b c = true → same a c = "
            "true)"};
        if (conceptName == "Ord") {
          rels.push_back("less");
          lawText.insert(
              lawText.end(),
              {"(∀ a b : T, less a b = true → less b a = false)",
               "(∀ a : T, less a a = false)",
               "(∀ a b c : T, less a b = true → less b c = true → less a c "
               "= true)",
               "(∀ a b c : T, less a b = false → less b a = false → "
               "less b c = false → less c b = false → less a c = false ∧ "
               "less c a = false)",
               "(∀ a b : T, less a b = true → same a b = false)"});
        }
        for (const char *r : rels) {
          binders += " (";
          binders += r;
          binders += " : ";
          binders += t;
          binders += " → ";
          binders += t;
          binders += " → Bool)";
          args += " ";
          args += r;
          fields_[r] = r;
        }
        for (const char *law : lawText) {
          std::string l = law;
          for (size_t at = l.find('T'); at != std::string::npos;
               at = l.find('T', at + t.size()))
            l.replace(at, 1, t);
          laws += l;
          laws += " →\n    ";
        }
      }
    // Each sort and function, in order, with its Lean type, for the terms
    // the model pins.
    struct Member {
      std::string name, type;
      bool sort = false, dependent = false;
      std::vector<std::string> sorts;
    };
    std::vector<Member> members;
    std::set<std::string> ownSorts;
    std::string out = cat("/-- The Pia theory `", theory.text,
                          "`: its sorts, functions and axioms. -/\nstructure ",
                          ident(theory.text), binders, " where\n");
    for (const NodePtr &k : theory.kids) {
      if (k->kind == N::Params)
        continue;
      if (k->kind == N::SortItem) {
        if (!k->kids.empty())
          fail(k->loc, "a sort abbreviation in a theory modelled in Lean has "
                       "no translation yet (ADR 0061, section 2)");
        sorts_[k->text] = ident(k->text);
        ownSorts.insert(k->text);
        members.push_back({k->text, "Type", true, false, {}});
        out += cat("  ", ident(k->text), " : Type\n");
        continue;
      }
      if (k->kind != N::LetItem) {
        fail(k->loc, "this item of a theory modelled in Lean has no "
                     "translation yet (ADR 0061, section 2)");
        continue;
      }
      if (hasWord(k->flags, "lemma"))
        continue;
      if (hasWord(k->flags, "abstract")) {
        const Node &ret = *k->kids[1];
        const Node *t = ret.kids[0].get();
        if (t->kind == N::Annot && t->kids.size() > 1)
          t = t->kids[1].get();
        std::string arrow;
        Member member{k->text, "", false, false, {}};
        auto mentions = [&](const Node &type) {
          const Node *n = &type;
          if (n->kind == N::Annot && n->kids.size() > 1)
            n = n->kids[1].get();
          if (n->kind == N::TypeName && ownSorts.count(n->text)) {
            member.dependent = true;
            member.sorts.push_back(n->text);
          }
        };
        while (t->kind == N::ArrowType) {
          mentions(*t->kids[0]->kids[1]);
          arrow += cat(plain(*t->kids[0]->kids[1], true), " → ");
          t = t->kids[1].get();
        }
        mentions(*t);
        member.type = arrow + plain(*t, false);
        members.push_back(member);
        if (isRealType(*t))
          realFns_.insert(k->text);
        out += cat("  ", ident(k->text), " : ", arrow, plain(*t, false), "\n");
        fields_[k->text] = ident(k->text);
        continue;
      }
      if (hasWord(k->flags, "axiom")) {
        locals_.clear();
        realLocals_.clear();
        std::string binders = params(*k->kids[0], true);
        std::vector<std::string> pre = ranges_, ensures;
        for (const NodePtr &c : k->kids[2]->kids)
          if (c->kind == N::Requires)
            pre.push_back(expr(*c->kids[0], Mode::Prop));
          else if (c->kind == N::Ensures)
            ensures.push_back(expr(*c->kids[0], Mode::Prop));
        std::string prop = ensures.empty() ? "True" : conj(ensures);
        if (!pre.empty())
          prop = cat(conj(pre), " → ", prop);
        if (!binders.empty())
          prop = cat("∀ ", binders.substr(0, binders.size() - 1), ", ", prop);
        out += cat("  ", ident(k->text), " : ", prop, "\n");
        continue;
      }
      fail(k->loc, "a spec function with a body in a theory modelled in Lean "
                   "has no translation yet (ADR 0061, section 2)");
    }
    sorts_.clear();
    fields_.clear();
    realFns_.clear();
    const std::string applied = args.empty()
                                    ? ident(theory.text)
                                    : cat("(", ident(theory.text), args, ")");
    std::string states = cat("Nonempty ", applied);
    // `with rsin = "Real.sin"` (ADR 0102, section 4): the statement is that
    // the theory holds of the terms the model pins, `T.holds Real.sin ...`,
    // with the rest of its sorts and functions left to the proof.
    if (!item.kids[1]->kids.empty()) {
      std::map<std::string, std::string> pinned;
      for (const NodePtr &p : item.kids[1]->kids) {
        std::string term = pinnedTerm(*p);
        if (std::none_of(members.begin(), members.end(),
                         [&](const Member &m) { return m.name == p->text; }))
          fail(p->loc,
               cat("the theory '", theory.text,
                   "' has no sort or abstract function '", p->text, "'"));
        else if (!pinned.emplace(p->text, term).second)
          fail(p->loc, cat("'", p->text, "' is pinned twice"));
      }
      // A field `holds` would make `T.holds` its projection.
      std::string holds = "holds", takes, equal, terms;
      for (const NodePtr &k : theory.kids)
        if (k->text == "holds")
          holds = "holds'";
      for (const Member &m : members) {
        auto pin = pinned.find(m.name);
        if (pin == pinned.end())
          continue;
        for (const std::string &s : m.sorts)
          if (!pinned.count(s))
            fail(item.kids[1]->loc,
                 cat("the type of '", m.name, "' names the sort '", s,
                     "', so pin '", s, "' too, as in 'with ", s,
                     " = \"Nat\"'"));
        const std::string field = ident(m.name);
        takes += cat(" (", field, " : ", m.type, ")");
        // The type of a function over a sort is the model's own until the
        // sort is known, hence HEq.
        equal += m.dependent ? cat(" ∧ HEq m'.", field, " ", field)
                             : cat(" ∧ m'.", field, " = ", field);
        terms += cat(" (", pin->second, ")");
      }
      const std::string name = cat(ident(theory.text), ".", holds);
      out += cat("\n/-- `", theory.text,
                 "` holds of these: they, with some value for the rest of "
                 "its sorts and\nfunctions, meet every axiom. -/\n"
                 "@[reducible] def ",
                 name, binders, takes, " : Prop :=\n  ∃ m' : ", applied, ", ",
                 (equal.empty() ? std::string("True") : equal.substr(5)), "\n");
      states = cat(name, args, terms);
    }
    return cat(out, "\n/-- The Pia model `", item.text, "` of `", theory.text,
               "`, proved by `", item.kids[1]->text, "`. -/\n@[reducible] def ",
               ident(item.text), " : Prop :=\n  ",
               (binders.empty()
                    ? std::string()
                    : cat("∀", binders, inhabited, ",\n    ", laws)),
               states, "\n\n");
  }

  // The Lean term of `rsin = "Real.sin"`. It goes into the statement in
  // parentheses, so it must close what it opens, or it could end them and
  // state something else, and it may hold no comment, string or command.
  std::string pinnedTerm(const Node &pin) {
    std::string text = pin.kids[0]->text;
    if (text.size() >= 2)
      text = text.substr(1, text.size() - 2);
    auto bad = [&](const std::string &why) {
      fail(pin.kids[0]->loc, cat("the Lean term of '", pin.text, "' ", why));
      return std::string("default");
    };
    if (text.find_first_not_of(' ') == std::string::npos)
      return bad("is empty");
    std::string open;
    for (size_t i = 0; i < text.size(); ++i) {
      char c = text[i];
      if (c == '"' || c == '\\' || c == '\n' || c == '\r' ||
          text.compare(i, 2, "--") == 0 || text.compare(i, 2, "/-") == 0)
        return bad("holds a string, an escape, a comment or a line break; "
                   "write one plain term");
      if (c == '(' || c == '[' || c == '{')
        open += c;
      if (c == ')' || c == ']' || c == '}') {
        char want = c == ')' ? '(' : c == ']' ? '[' : '{';
        if (open.empty() || open.back() != want)
          return bad("closes a bracket it does not open");
        open.pop_back();
      }
    }
    if (!open.empty())
      return bad("opens a bracket it does not close");
    pinned = true;
    return text;
  }

  static std::string conj(const std::vector<std::string> &ps) {
    std::string out;
    for (const std::string &p : ps)
      out += (out.empty() ? "" : " ∧ ") + p;
    return out;
  }

  // --- expressions ---------------------------------------------------

  // A `Bool` in a statement is the proposition that it is true.
  static std::string asProp(const std::string &value, Mode m) {
    return m == Mode::Prop ? cat("(", value, " = true)") : value;
  }

  std::string unsupported(const Node &n, const std::string &what) {
    fail(n.loc, cat(what, " has no Lean translation yet (ADR 0061, step 3)"));
    return "default";
  }

  std::string expr(const Node &n, Mode m) {
    switch (n.kind) {
    case N::IntLit: {
      std::string digits;
      for (char c : n.text)
        if (c != '\'' && c != '_')
          digits += c;
      bool hex = digits.size() > 2 && digits[0] == '0' &&
                 (digits[1] == 'x' || digits[1] == 'X');
      size_t end = hex ? 2 : 0;
      while (end < digits.size() &&
             (hex ? std::isxdigit(static_cast<unsigned char>(digits[end]))
                  : std::isdigit(static_cast<unsigned char>(digits[end]))))
        ++end;
      // A suffix such as `u8` names the literal's type, and the checker
      // has made sure the value fits it, so the value is the same `Int`.
      if (end < digits.size() && !machineRange(digits.substr(end)))
        return unsupported(
            n, cat("a literal with the suffix '", digits.substr(end), "'"));
      // Typed, since a term of literals alone would otherwise be a `Nat`,
      // where `0 - 1 = 0` holds and Pia's `int` says it does not.
      return intLit(digits.substr(0, end));
    }
    case N::FloatLit:
      return realLit(n);
    case N::BoolLit:
      if (m == Mode::Prop)
        return n.text == "true" ? "True" : "False";
      return n.text;
    case N::Name:
      return asProp(name(n), m);
    case N::Neg:
      return cat("(-", expr(*n.kids[0], Mode::Value), ")");
    case N::Apply:
      return apply(n, m);
    case N::If: {
      if (n.kids.size() < 3 || n.kids[2]->kind == N::None)
        return unsupported(n, "an 'if' with no 'else'");
      std::string h = cat("h_", ++hyps_);
      return cat("(if ", h, " : ", expr(*n.kids[0], Mode::Prop), " then ",
                 expr(*n.kids[1], m), " else ", expr(*n.kids[2], m), ")");
    }
    case N::LetIn: {
      if (!n.kids[0]->kids.empty() || hasWord(n.flags, "rec") ||
          !n.kids[2]->kids.empty())
        return unsupported(n, "a local function");
      std::string t;
      const Node &ret = *n.kids[1];
      if (ret.kind == N::RetAnnot && !ret.kids.empty() &&
          ret.kids[0]->kind != N::None)
        t = cat(" : ", type(*ret.kids[0]));
      // The value is put in place of the name, which keeps it in sight of
      // `omega` when it proves that a recursion ends. Hygiene means no
      // name is shadowed (ADR 0022), so the substitution captures nothing.
      std::string value = expr(*n.kids[3], Mode::Value);
      if (!t.empty())
        value = cat("(", value, t, ")");
      auto saved = locals_.find(n.text) == locals_.end()
                       ? std::optional<std::string>()
                       : std::optional<std::string>(locals_[n.text]);
      locals_[n.text] = value;
      std::string body = expr(*n.kids[4], m);
      if (saved)
        locals_[n.text] = *saved;
      else
        locals_.erase(n.text);
      return body;
    }
    case N::Index:
      if (n.kids.size() != 2)
        return unsupported(n, "this index");
      return asProp(cat("((", expr(*n.kids[0], Mode::Value), ").get ",
                        expr(*n.kids[1], Mode::Value), ")"),
                    m);
    case N::Field:
      if (!n.text.empty() && n.text[0] == '$')
        return unsupported(n, "a spliced field");
      return asProp(
          cat("(", expr(*n.kids[0], Mode::Value), ").", ident(n.text)), m);
    case N::RecordLit:
      return cat("{ ", fields(n, 0), " }");
    case N::RecordUpdate:
      return cat("{ ", expr(*n.kids[0], Mode::Value), " with ", fields(n, 1),
                 " }");
    case N::Quantifier:
      return quantifier(n, m);
    case N::Match:
      return match(n, m);
    default:
      return unsupported(n, cat(std::string("'"), nodeKindName(n.kind), "'"));
    }
  }

  std::string fields(const Node &n, size_t from) {
    std::string out;
    for (size_t i = from; i < n.kids.size(); ++i) {
      const Node &f = *n.kids[i];
      out += cat((out.empty() ? "" : ", "), ident(f.text),
                 " := ", expr(*f.kids[0], Mode::Value));
    }
    return out;
  }

  std::string name(const Node &n) {
    if (auto it = locals_.find(n.text); it != locals_.end())
      return it->second;
    // A constant of the theory a Lean model gives, such as an empty heap:
    // the structure's field of that name, as a call of a function is.
    if (auto it = fields_.find(n.text); it != fields_.end())
      return it->second;
    if (auto c = ctor(n.text, n.loc))
      return *c;
    if (n.text == "result")
      return unsupported(n, "'result'");
    if (!need(n.text, n.loc))
      return "default";
    use(n.text);
    return ident(n.text);
  }

  std::string apply(const Node &n, Mode m) {
    const Node &head = *n.kids[0];
    if (head.kind != N::Name)
      return unsupported(n, "a call of a computed function");
    // The prelude's operators, as the meta engine expands them.
    if (hasWord(head.flags, "prelude") && n.kids.size() == 3) {
      static const std::map<std::string, std::string> arith = {
          {"add", "+"}, {"sub", "-"}, {"mul", "*"}};
      static const std::map<std::string, std::string> cmp = {
          {"eq", "="}, {"ne", "≠"}, {"lt", "<"},
          {"le", "≤"}, {"gt", ">"}, {"ge", "≥"}};
      const std::string &op = head.text;
      const Node &a = *n.kids[1], &b = *n.kids[2];
      if (auto it = arith.find(op); it != arith.end())
        return cat("(", expr(a, Mode::Value), " ", it->second, " ",
                   expr(b, Mode::Value), ")");
      // Division is exact on reals, as ℝ's is; on integers Pia truncates
      // and Lean's `Int` division floors, so it is not translated yet.
      if (op == "div" && (isReal(a) || isReal(b)))
        return cat("(", expr(a, Mode::Value), " / ", expr(b, Mode::Value), ")");
      if (auto it = cmp.find(op); it != cmp.end()) {
        std::string p = cat("(", expr(a, Mode::Value), " ", it->second, " ",
                            expr(b, Mode::Value), ")");
        return m == Mode::Prop ? p : cat("(decide ", p, ")");
      }
      if (op == "and" || op == "or" || op == "implies" || op == "iff") {
        std::string x = expr(a, m), y = expr(b, m);
        if (m == Mode::Prop) {
          const char *sym = op == "and"       ? " ∧ "
                            : op == "or"      ? " ∨ "
                            : op == "implies" ? " → "
                                              : " ↔ ";
          return cat("(", x, sym, y, ")");
        }
        if (op == "and")
          return cat("(", x, " && ", y, ")");
        if (op == "or")
          return cat("(", x, " || ", y, ")");
        if (op == "implies")
          return cat("(!", x, " || ", y, ")");
        return cat("(", x, " == ", y, ")");
      }
      return unsupported(n, cat("the operator '", op, "'"));
    }
    if (locals_.count(head.text))
      return unsupported(n, "a call of a parameter");
    // A function of the theory a Lean model gives, which is the
    // structure's field of that name.
    if (auto it = fields_.find(head.text); it != fields_.end()) {
      std::string call = cat("(", it->second);
      for (size_t i = 1; i < n.kids.size(); ++i)
        call += cat(" ", expr(*n.kids[i], Mode::Value));
      return asProp(cat(call, ")"), m);
    }
    if (n.kids.size() == 2 && ctors_.count(head.text)) {
      auto c = ctor(head.text, head.loc);
      if (!c)
        return "default";
      return cat("(", *c, " ", expr(*n.kids[1], Mode::Value), ")");
    }
    // A conversion to `int` is exact (docs/verifier.md), so it is its
    // operand. An integer meets a machine type without one, where the
    // verifier proves it fits; `u8 x` converts a float, which has no
    // translation yet.
    if (!items_.count(head.text) && n.kids.size() == 2) {
      if (head.text == "int")
        return expr(*n.kids[1], Mode::Value);
      // `real n` of an integer is exact.
      if (head.text == "real" && !isReal(*n.kids[1])) {
        real_ = true;
        return cat("((", expr(*n.kids[1], Mode::Value), " : Int) : ℝ)");
      }
      if (head.text == "real")
        return expr(*n.kids[1], Mode::Value);
      if (head.text == "len")
        return cat("(", expr(*n.kids[1], Mode::Value), ").len");
      if (machineRange(head.text))
        return unsupported(n, cat("a conversion to '", head.text, "'"));
    }
    std::string call = cat("(", name(head));
    for (size_t i = 1; i < n.kids.size(); ++i)
      call += cat(" ", expr(*n.kids[i], Mode::Value));
    return asProp(cat(call, ")"), m);
  }

  static bool isRealType(const Node &t) {
    if (t.kind == N::Annot && t.kids.size() > 1)
      return isRealType(*t.kids[1]);
    return t.kind == N::TypeName && t.text == "real";
  }

  // Whether `n` is a real, so that `/` divides exactly. The translation
  // has no types of its own, so this follows what names a real: a real
  // literal, `real n`, a real parameter or bound variable, a spec
  // function whose result is real, and arithmetic over them.
  bool isReal(const Node &n) {
    switch (n.kind) {
    case N::FloatLit:
      return true;
    case N::Name:
      return realLocals_.count(n.text) > 0;
    case N::Neg:
      return isReal(*n.kids[0]);
    case N::If:
      return n.kids.size() > 2 && (isReal(*n.kids[1]) || isReal(*n.kids[2]));
    case N::LetIn:
      return n.kids.size() > 4 && isReal(*n.kids[4]);
    case N::Apply: {
      const Node &head = *n.kids[0];
      if (head.kind != N::Name)
        return false;
      if (hasWord(head.flags, "prelude"))
        return (head.text == "add" || head.text == "sub" ||
                head.text == "mul" || head.text == "div") &&
               n.kids.size() == 3 && (isReal(*n.kids[1]) || isReal(*n.kids[2]));
      if (head.text == "real" && !items_.count(head.text))
        return true;
      if (fields_.count(head.text))
        return realFns_.count(head.text) > 0;
      auto it = items_.find(head.text);
      if (it == items_.end())
        return false;
      const Node &item = *it->second;
      return item.kids.size() > 1 && item.kids[1]->kind == N::RetAnnot &&
             !item.kids[1]->kids.empty() && isRealType(*item.kids[1]->kids[0]);
    }
    default:
      return false;
    }
  }

  // A decimal literal as the exact rational it spells, `(3/2 : ℝ)`.
  std::string realLit(const Node &n) {
    std::string digits, exponent;
    bool afterPoint = false, inExponent = false;
    long scale = 0;
    for (char c : n.text) {
      if (c == '\'' || c == '_')
        continue;
      if (inExponent) {
        exponent += c;
      } else if (c == 'e' || c == 'E') {
        inExponent = true;
      } else if (c == '.') {
        afterPoint = true;
      } else if (std::isdigit(static_cast<unsigned char>(c))) {
        digits += c;
        if (afterPoint)
          --scale;
      } else {
        return unsupported(n, cat("the literal '", n.text, "'"));
      }
    }
    if (!exponent.empty())
      scale += std::stol(exponent);
    while (digits.size() > 1 && digits[0] == '0')
      digits.erase(0, 1);
    if (digits.empty())
      digits = "0";
    while (scale < 0 && digits.size() > 1 && digits.back() == '0') {
      digits.pop_back();
      ++scale;
    }
    if (digits == "0")
      scale = 0;
    real_ = true;
    if (scale >= 0)
      return cat("(", digits, std::string(scale, '0'), " : ℝ)");
    return cat("(", digits, "/1", std::string(-scale, '0'), " : ℝ)");
  }

  // A constructor of a variant type, by its full Lean name.
  std::optional<std::string> ctor(const std::string &name, SourceLoc at) {
    auto it = ctors_.find(name);
    if (it == ctors_.end())
      return std::nullopt;
    const Node &type = *it->second.first;
    if (!need(type.text, at))
      return std::string("default");
    use(type.text);
    return cat(ident(type.text), ".", ident(name));
  }

  // `match e with | C x -> a | _ -> b`. The verifier has proved it
  // exhaustive, and Lean checks it is too.
  std::string match(const Node &n, Mode m) {
    std::string out = cat("(match ", expr(*n.kids[0], Mode::Value), " with");
    for (size_t i = 1; i < n.kids.size(); ++i) {
      const Node &arm = *n.kids[i];
      if (arm.kind != N::Arm || arm.kids.size() < 2)
        return unsupported(arm, "this match arm");
      if (arm.kids.size() > 2 && arm.kids[2]->kind != N::None &&
          !arm.kids[2]->kids.empty())
        return unsupported(arm, "a match arm with a contract");
      const Node &p = *arm.kids[0];
      std::vector<std::string> bound;
      std::string pat;
      auto bind = [&](const Node &v) -> std::string {
        if (v.kind != N::PVar)
          return "";
        if (v.text == "_")
          return "_";
        if (ctors_.count(v.text) || locals_.count(v.text))
          return "";
        locals_[v.text] = ident(v.text);
        bound.push_back(v.text);
        return ident(v.text);
      };
      if (p.kind == N::PVar && ctors_.count(p.text)) {
        auto c = ctor(p.text, p.loc);
        pat = c ? *c : "_";
      } else if (p.kind == N::PVar) {
        pat = bind(p);
      } else if (p.kind == N::PCtor && ctors_.count(p.text)) {
        auto c = ctor(p.text, p.loc);
        pat = c ? *c : "_";
        for (const NodePtr &k : p.kids) {
          std::string x = bind(*k);
          if (x.empty())
            return unsupported(*k, "a nested pattern");
          pat += cat(" ", x);
        }
      }
      if (pat.empty())
        return unsupported(p, "this pattern");
      out += cat(" | ", pat, " => ", expr(*arm.kids[1], m));
      for (const std::string &x : bound)
        locals_.erase(x);
    }
    return cat(out, ")");
  }

  std::string quantifier(const Node &n, Mode m) {
    if (m != Mode::Prop)
      return unsupported(n, "a quantifier in a spec function's body");
    bool all = n.text == "forall";
    std::vector<std::string> added;
    std::string out = "(";
    for (size_t i = 0; i + 1 < n.kids.size(); ++i) {
      const Node &b = *n.kids[i];
      std::string x = ident(b.text);
      if (b.kind == N::Binder) {
        if (b.kids.empty() || b.kids[0]->kind == N::None) {
          unsupported(b, "a bound variable with no type");
          continue;
        }
        out += cat((all ? "∀ (" : "∃ ("), x, " : ", type(*b.kids[0]), "), ");
        if (isRealType(*b.kids[0]))
          realLocals_.insert(b.text);
        if (std::string r = range(*b.kids[0], x); !r.empty())
          out += r + (all ? " → " : " ∧ ");
      } else if (b.kind == N::RangeBinder && b.kids[0]->kind == N::Range) {
        std::string lo = expr(*b.kids[0]->kids[0], Mode::Value);
        std::string hi = expr(*b.kids[0]->kids[1], Mode::Value);
        out += cat((all ? "∀ (" : "∃ ("), x, " : Int), ", lo, " ≤ ", x,
                   (all ? " → " : " ∧ "), x, " < ", hi, (all ? " → " : " ∧ "));
      } else {
        unsupported(b, "this bound variable");
        continue;
      }
      if (locals_.emplace(b.text, x).second)
        added.push_back(b.text);
    }
    out += cat(expr(*n.kids.back(), Mode::Prop), ")");
    for (const std::string &x : added)
      locals_.erase(x);
    return out;
  }

  Diagnostics &diags_;
  std::map<std::string, const Node *> items_;
  // Each constructor's variant type and its `Ctor` node.
  std::map<std::string, std::pair<const Node *, const Node *>> ctors_;
  std::map<std::string, std::string> text_;
  std::map<std::string, std::set<std::string>> deps_;
  std::set<std::string> failed_;
  std::vector<std::string> order_, visiting_;
  // What each parameter, bound variable and local stands for.
  std::map<std::string, std::string> locals_;
  // The ranges of the parameters that params() last translated.
  std::vector<std::string> ranges_, guards_;
  unsigned hyps_ = 0;
  bool ok_ = true;

public:
  // Whether a translated item uses ℝ, which needs Mathlib.
  bool real_ = false;
  bool pinned = false;

private:
  std::set<std::string> realLocals_;
  std::map<std::string, const Node *> theories_;
  // While a Lean model's theory is translated: its sorts and functions, by
  // the names of the structure's fields, and the functions with real
  // results.
  std::map<std::string, std::string> sorts_, fields_;
  std::set<std::string> realFns_;
};

} // namespace

std::vector<std::pair<std::string, std::string>>
leanLemmas(const Node &program) {
  std::vector<std::pair<std::string, std::string>> out;
  for (const NodePtr &k : program.kids)
    if (isByLean(*k))
      out.emplace_back(k->text, k->kids[3]->text);
    else if (isLeanModel(*k))
      out.emplace_back(k->text, k->kids[1]->text);
  return out;
}

LeanFile emitLean(const Node &program, const std::string &ns,
                  Diagnostics &diags) {
  LeanFile file;
  Emitter e(program, diags);
  for (const NodePtr &k : program.kids) {
    bool model = isLeanModel(*k);
    if ((!isByLean(*k) && !model) || !e.need(k->text, k->loc))
      continue;
    file.statements.push_back({k->text,
                               k->kids[model ? 1 : 3]->text,
                               e.closure(k->text),
                               k->loc,
                               {},
                               model ? k->kids[0]->text : std::string()});
    if (model)
      for (const NodePtr &p : k->kids[1]->kids)
        file.statements.back().pins.emplace_back(
            p->text, p->kids[0]->text.substr(1, p->kids[0]->text.size() - 2));
  }
  if (!file.statements.empty()) {
    file.real = e.real_;
    file.pinned = e.pinned;
    // ℝ's operations are not computable, so neither are definitions over
    // it; the statements are only checked, never run.
    std::string body = e.text();
    if (file.real)
      body = cat("noncomputable section\n\n", body, "end\n\n");
    file.text = cat("namespace ", ns, "\n\n", body, "end ", ns, "\n");
  }
  return file;
}

} // namespace pia::syntax
