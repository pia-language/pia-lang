#include "meta/Expand.h"

#include <algorithm>
#include <functional>
#include <iterator>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <vector>

#include "meta/Interpreter.h"
#include "meta/Totality.h"
#include "support/Cat.h"
#include "syntax/Interfaces.h"
#include "syntax/Parser.h"

namespace pia::meta {

using syntax::clone;
using syntax::Diagnostics;
using syntax::makeNode;
using syntax::Node;
using syntax::NodeKind;
using syntax::NodePtr;
using syntax::SourceLoc;

namespace {

bool isMetaItem(const Node &item) {
  return item.kind == NodeKind::MetaOperator ||
         (item.kind == NodeKind::LetItem &&
          item.flags.find("meta") != std::string::npos);
}

bool isTypeItem(const Node &item) {
  return item.kind == NodeKind::LetItem && item.kids.size() > 3 &&
         item.kids[3]->kind == NodeKind::TypeValue;
}

const Node &preludeProgram() {
  static const NodePtr prelude = [] {
    Diagnostics diags;
    return syntax::parseProgram(syntax::preludeSource(), diags,
                                syntax::preludeOperators());
  }();
  return *prelude;
}

const Node &litmusProgram() {
  static const NodePtr litmus = [] {
    Diagnostics diags;
    return syntax::parseProgram(syntax::litmusPreludeSource(), diags,
                                syntax::preludeOperators());
  }();
  return *litmus;
}

// Whether `program` calls the prelude's `litmus`, which is declared only
// then.
bool callsLitmus(const Node &program) {
  return syntax::containsNode(program, [](const Node &n) {
    return n.kind == NodeKind::Name && n.text == "litmus";
  });
}

// The type names that resolve without a definition (docs/irgen.md, "Types").
bool isBuiltinType(const std::string &name) {
  static const std::set<std::string> names = {
      "u8",  "u16",   "u32",   "u64", "i8",  "i16",  "i32",
      "i64", "usize", "isize", "f32", "f64", "bool", "unit",
  };
  return names.count(name);
}

// `let name = let (t : type) ... => type ...`: a generic type.
bool isGenericTypeItem(const Node &item) {
  return item.kind == NodeKind::LetItem && item.kids.size() > 3 &&
         item.kids[0]->kids.empty() && item.kids[3]->kind == NodeKind::Lambda &&
         !item.kids[3]->kids.empty() &&
         item.kids[3]->kids.back()->kind == NodeKind::TypeValue;
}

// The dotted name of `a.b.c`, or "" when `e` is not a chain of names.
std::string dottedName(const Node &e) {
  if (e.kind == NodeKind::Name)
    return e.text;
  if (e.kind != NodeKind::Field || e.kids.size() != 1)
    return "";
  std::string base = dottedName(*e.kids[0]);
  return base.empty() ? "" : cat(base, ".", e.text);
}

// The type that the expression `e` names, written as a type, or null when
// it names none of `types` (ADR 0064, section 1): `u8`, `byte`,
// `option u8`, `Pia.Core.Option.option u8`, `[u8; 4]` and `[u8]`. A type
// is a value, so `let byte = u8` is another name for `u8`, while
// `let length = type u32` makes a new type.
//
// `values`, when given, names the value parameters of a type family in
// scope (#1265), which may stand for an array's length, `[u8; n]`.
NodePtr asType(const Node &e, const std::set<std::string> &types,
               const std::set<std::string> &generics,
               const std::set<std::string> *values = nullptr) {
  if (e.kind == NodeKind::TypeValue && e.flags == "alias")
    return clone(*e.kids[0]);
  std::string name = dottedName(e);
  if (!name.empty()) {
    if (!isBuiltinType(name) && !types.count(name))
      return nullptr;
    return makeNode(NodeKind::TypeName, e.loc, name);
  }
  // `(a | b)`, which an expression reads as `bor a b`: the error set of
  // both (ADR 0028), so `let e = (a | b)` names a union.
  if (e.kind == NodeKind::Apply && e.kids.size() == 3 &&
      e.kids[0]->kind == NodeKind::Name && e.kids[0]->text == "bor" &&
      e.kids[0]->flags == "prelude") {
    auto u = makeNode(NodeKind::UnionType, e.loc);
    for (size_t i = 1; i < 3; ++i) {
      NodePtr t = asType(*e.kids[i], types, generics, values);
      if (!t)
        return nullptr;
      // `a | b | c` is `bor (bor a b) c`: one union of all three.
      if (t->kind == NodeKind::UnionType) {
        for (NodePtr &k : t->kids)
          u->add(std::move(k));
        continue;
      }
      u->add(std::move(t));
    }
    return u;
  }
  if (e.kind == NodeKind::Apply && e.kids.size() > 1) {
    std::string head = dottedName(*e.kids[0]);
    if (head.empty() || !generics.count(head))
      return nullptr;
    auto app = makeNode(NodeKind::TypeApp, e.loc);
    app->add(makeNode(NodeKind::TypeName, e.kids[0]->loc, head));
    for (size_t i = 1; i < e.kids.size(); ++i) {
      const Node &a = *e.kids[i];
      if (a.kind == NodeKind::IntLit) {
        app->add(clone(a));
        continue;
      }
      // The region of what lives as long as the program (ADR 0120).
      NodePtr t = a.kind == NodeKind::Name && a.text == "program"
                      ? makeNode(NodeKind::TypeName, a.loc, a.text)
                      : asType(a, types, generics, values);
      if (!t)
        return nullptr;
      app->add(std::move(t));
    }
    return app;
  }
  if (e.kind == NodeKind::ListLit &&
      (e.kids.size() == 1 || e.kids.size() == 2)) {
    NodePtr elem = asType(*e.kids[0], types, generics, values);
    if (!elem)
      return nullptr;
    if (e.kids.size() == 1) {
      auto slice = makeNode(NodeKind::SliceType, e.loc);
      slice->add(std::move(elem));
      return slice;
    }
    bool length = e.kids[1]->kind == NodeKind::IntLit ||
                  (values && e.kids[1]->kind == NodeKind::Name &&
                   values->count(e.kids[1]->text));
    if (!length)
      return nullptr;
    auto array = makeNode(NodeKind::ArrayType, e.loc);
    array->add(std::move(elem));
    array->add(clone(*e.kids[1]));
    return array;
  }
  return nullptr;
}

// A metaprogram that asked for a type that is not defined yet.
struct Waiting {
  std::string what;  // "@derive(eq) on 'pixel'" or "the call of 'gen'"
  std::string type;
  SourceLoc loc;
  // What to say instead, if it is never defined. The initializer lets the
  // others be given alone (-Wmissing-field-initializers).
  std::string error = {}; // NOLINT(readability-redundant-member-init)
};

class Expander {
 public:
  Expander(Node &program, Diagnostics &diags, const Options &options)
      : program_(program),
        diags_(diags),
        options_(options),
        interp_([this](const std::string &t) {
          // A qualified name is an imported type, which the import has
          // already resolved: it is defined before expansion starts.
          return isBuiltinType(t) || types_.count(t) ||
                 t.find('.') != std::string::npos;
        }) {
    interp_.setLive(options.live);
    interp_.setStats(options.stats);
    interp_.setNotes(options.notes);
    interp_.setTestSeed(options.testSeed);
    interp_.setComptime(options.comptime);
    interp_.setEmbedOptions(&options_.embeds);
    interp_.setOperatorExpander(
        [this](const Node &binary) { return expandPattern(binary); });
    if (options_.target) {
      TypeHost host;
      host.target = options_.target;
      interp_.setTypeHost(std::move(host));
    }
  }

  // Reports each escape in a string literal that Pia does not have. The
  // parser keeps them, so that `piac migrate` can read a program with one.
  void checkEscapes(const Node &n) {
    if (n.kind == NodeKind::StringLit)
      if (size_t at = syntax::badEscape(n.text); at != std::string::npos) {
        syntax::SourceLoc l = n.loc;
        l.offset += at;
        l.column += at;
        const bool hex = n.text[at + 1] == 'x';
        diags_.error(l, hex ? "'\\x' takes two hex digits, as in '\\x41'"
                            : cat("there is no escape '\\",
                                  n.text.substr(at + 1, 1),
                                  "'; a string has \\n, \\t, \\r, \\0, \\\", "
                                  "\\\\ and \\x41, and a backslash is '\\\\'"));
      }
    for (const NodePtr &k : n.kids)
      checkEscapes(*k);
  }

  void run() {
    for (const NodePtr &item : program_.kids) {
      if (item->kind == NodeKind::ModuleHeader)
        moduleName_ = item->text;
      if (item->kind == NodeKind::Theory && item->flags != "call" &&
          item->flags != "alias")
        instances_[item->text] = item->text;
    }
    declare(preludeProgram(), /*isPrelude=*/true);
    if (callsLitmus(program_))
      declare(litmusProgram(), /*isPrelude=*/true);
    checkEscapes(program_);
    declare(program_, /*isPrelude=*/false);
    if (!options_.reexpand)
      checkListedMetaprograms();
    for (unsigned pass = 1;; ++pass) {
      size_t errors = diags_.errors().size();
      producers_.clear();
      producerLoc_ = program_.loc;
      waiting_.clear();
      types_.clear();
      nameAliases();
      makeDistinct();
      convertCalls();
      for (const NodePtr &item : program_.kids)
        if (isTypeItem(*item) || isGenericTypeItem(*item))
          types_.insert(item->text);
      bool changed = runPass();
      if (diags_.errors().size() != errors) break;
      if (!changed) {
        // Bring in transparent types shown in claimed interfaces once
        // metaprograms have generated any types of their own (#602). If any
        // were added, run another pass so aliases, distinct types and waiting
        // metaprograms (such as @derive) see them.
        bool added = syntax::inheritInterfaceTypes(program_, diags_);
        if (diags_.errors().size() != errors)
          break;
        if (added)
          continue;
        for (const Waiting &w : waiting_)
          diags_.error(w.loc, w.error.empty()
                                  ? cat(w.what, " needs the type '", w.type,
                                        "', which is never defined")
                                  : w.error);
        break;
      }
      if (pass > options_.maxCycles) {
        std::string names;
        for (const std::string &p : producers_)
          names += (names.empty() ? "" : ", ") + p;
        diags_.error(
            producerLoc_,
            cat("metaprograms did not reach a fixed point within ",
                options_.maxCycles,
                " passes (--meta-cycles); still producing code: ", names));
        break;
      }
    }
    // Keep metaprograms named by generic types' `with` clauses (and any
    // helper metaprograms they call), so IRGen can instantiate a type's
    // theory at each concrete type instance (ADR 0088, section 3).
    std::set<std::string> keepTheoryGens;
    std::function<void(const Node &)> collectMetaRefs = [&](const Node &n) {
      if (n.kind == NodeKind::Name && metaItems_.count(n.text) &&
          !preludeMeta_.count(n.text))
        keepTheoryGens.insert(n.text);
      for (const NodePtr &k : n.kids)
        collectMetaRefs(*k);
    };
    for (const NodePtr &item : program_.kids) {
      if (!isGenericTypeItem(*item))
        continue;
      const Node &tv = *item->kids[3]->kids.back();
      if (tv.kind == NodeKind::TypeValue && tv.kids.size() > 3)
        collectMetaRefs(*tv.kids[3]);
    }
    for (bool more = true; more;) {
      more = false;
      std::vector<std::string> cur(keepTheoryGens.begin(),
                                   keepTheoryGens.end());
      for (const std::string &name : cur) {
        auto it = metaItems_.find(name);
        if (it == metaItems_.end())
          continue;
        size_t before = keepTheoryGens.size();
        collectMetaRefs(*it->second);
        if (keepTheoryGens.size() != before)
          more = true;
      }
    }
    std::vector<NodePtr> kept;
    for (NodePtr &item : program_.kids) {
      bool theoryGen = isMetaItem(*item) &&
                       (keepTheoryGens.count(item->text) ||
                        item->flags.find("theory_gen") != std::string::npos);
      if (theoryGen && item->flags.find("theory_gen") == std::string::npos)
        item->flags += item->flags.empty() ? "theory_gen" : " theory_gen";
      // A concept stays: the compiler checks types against it (ADR 0034).
      // So does a type-level metaprogram, which types and `where`
      // predicates call (ADR 0035), and a theory generator a generic type's
      // `with` clause names (ADR 0088).
      if (!isMetaItem(*item) || syntax::isConceptItem(*item) ||
          syntax::isTypeLevelMetaItem(*item) || theoryGen)
        kept.push_back(std::move(item));
    }
    program_.kids = std::move(kept);
  }

 private:
   // `let byte = u8`, and `let buf = option byte` after it: a `let` with
   // no parameters, annotation or contracts whose value names a type is
   // another name for that type, the type item `let byte = type u8` marked
   // "alias" (ADR 0064, section 1). Repeated until nothing changes, so a
   // chain of aliases resolves in any order.
   void nameAliases() {
     std::set<std::string> types, generics;
     for (const Node *program :
          {&preludeProgram(), static_cast<const Node *>(&program_)})
       for (const NodePtr &item : program->kids) {
         if (isTypeItem(*item))
           types.insert(item->text);
         if (isGenericTypeItem(*item))
           generics.insert(item->text);
       }
     for (bool changed = true; changed;) {
       changed = false;
       for (NodePtr &item : program_.kids) {
         if (item->kind != NodeKind::LetItem || item->kids.size() != 4 ||
             isTypeItem(*item) || isMetaItem(*item) ||
             !item->kids[0]->kids.empty() ||
             item->kids[1]->kind != NodeKind::None ||
             !item->kids[2]->kids.empty())
           continue;
         NodePtr t = asType(*item->kids[3], types, generics);
         if (!t)
           continue;
         auto value = makeNode(NodeKind::TypeValue, item->kids[3]->loc);
         value->flags = "alias";
         value->add(std::move(t));
         value->add(makeNode(NodeKind::Attrs, item->kids[3]->loc));
         value->add(makeNode(NodeKind::None, item->kids[3]->loc));
         item->kids[3] = std::move(value);
         types.insert(item->text);
         changed = true;
       }
       for (NodePtr &item : program_.kids)
         if (nameFamily(*item, types, generics)) {
           generics.insert(item->text);
           changed = true;
         }
       // An interface shows an alias family as its module defines it, so
       // its lambda becomes the same type item for the definitions to be
       // compared (#1291).
       for (NodePtr &item : program_.kids) {
         if (item->kind != NodeKind::Interface)
           continue;
         for (NodePtr &shown : item->kids) {
           if (shown->kind != NodeKind::SigType || shown->kids.empty() ||
               shown->kids[0]->kind != NodeKind::Lambda ||
               shown->kids[0]->kids.back()->kind == NodeKind::TypeValue)
             continue;
           auto let = makeNode(NodeKind::LetItem, shown->loc, shown->text);
           let->add(makeNode(NodeKind::Params, shown->loc));
           let->add(makeNode(NodeKind::None, shown->loc));
           let->add(makeNode(NodeKind::Contracts, shown->loc));
           let->add(std::move(shown->kids[0]));
           changed |= nameFamily(*let, types, generics);
           shown->kids[0] = std::move(let->kids[3]);
         }
       }
     }
   }

   // The name a parameter of a type family binds, `(t : type)`, `(r :
   // region)`, or a value `(n : usize)` or `(s : shape)` (ADR 0074), or ""
   // for any other parameter. `p` is a lambda's LParam or a function's Param.
   static std::string familyParam(const Node &p) {
     const Node *annot = nullptr;
     std::string name;
     if (p.kind == NodeKind::LParam && p.kids.size() == 2 &&
         p.kids[0]->kind == NodeKind::PVar) {
       name = p.kids[0]->text;
       annot = p.kids[1].get();
     } else if (p.kind == NodeKind::Param && p.kids.size() == 1) {
       name = p.text;
       annot = p.kids[0].get();
     }
     if (!annot || annot->kind != NodeKind::Annot || annot->kids.size() < 2 ||
         !annot->kids[0]->kids.empty())
       return "";
     const Node &t = *annot->kids[1];
     if (t.kind == NodeKind::TypeKind)
       return name;
     if (t.kind != NodeKind::TypeName)
       return "";
     static const std::set<std::string> kinds = {
         "region", "shape", "u8",  "u16", "u32",   "u64",
         "i8",     "i16",   "i32", "i64", "usize", "isize"};
     return kinds.count(t.text) ? name : "";
   }

   // A type family that names types rather than making them (#1265):
   //
   //   let log_map = let (r : region) => btree u16 u8 r
   //   let log_map (r : region) = btree u16 u8 r          (the same)
   //
   // A `let` of a lambda whose parameters are types, regions or values and
   // whose body names a type becomes the generic type item whose body is
   // that type marked "alias", as `let byte = u8` becomes `type u8` marked
   // "alias": `log_map r` is the type it stands for, with nothing new made,
   // and is never a distinct type, which only `type` makes. The function
   // spelling is rewritten to the lambda one, and so is a generic type
   // written that way, `let pair (t : type) = type { a : t; b : t }`.
   // True when `item` changed.
   // Whether `name` is declared among `declared` as a value, `(n : usize)`,
   // rather than a region.
   static bool isValueParam(const std::vector<const Node *> &declared,
                            const std::string &name) {
     for (const Node *p : declared) {
       if (familyParam(*p) != name)
         continue;
       const Node &annot =
           p->kind == NodeKind::LParam ? *p->kids[1] : *p->kids[0];
       return annot.kids[1]->kind == NodeKind::TypeName &&
              annot.kids[1]->text != "region";
     }
     return false;
   }

   bool nameFamily(Node &item, const std::set<std::string> &types,
                   const std::set<std::string> &generics) {
     if (item.kind != NodeKind::LetItem || item.kids.size() != 4 ||
         isMetaItem(item) || item.kids[1]->kind != NodeKind::None ||
         !item.kids[2]->kids.empty())
       return false;
     const Node &params = *item.kids[0];
     bool spelledAsFunction = !params.kids.empty();
     if (!spelledAsFunction &&
         (item.kids[3]->kind != NodeKind::Lambda || isGenericTypeItem(item)))
       return false;
     const Node &value = *item.kids[3];
     std::vector<const Node *> declared;
     if (spelledAsFunction) {
       for (const NodePtr &p : params.kids)
         declared.push_back(p.get());
     } else {
       for (size_t i = 0; i + 1 < value.kids.size(); ++i)
         declared.push_back(value.kids[i].get());
     }
     if (declared.empty())
       return false;
     std::set<std::string> inScope = types;
     std::set<std::string> names, notTypes;
     for (const Node *p : declared) {
       std::string n = familyParam(*p);
       if (n.empty() || !names.insert(n).second)
         return false;
       inScope.insert(n);
       const Node &annot =
           p->kind == NodeKind::LParam ? *p->kids[1] : *p->kids[0];
       if (annot.kids[1]->kind != NodeKind::TypeKind)
         notTypes.insert(n);
     }
     const Node &body = spelledAsFunction ? value : *value.kids.back();
     NodePtr type;
     if (!(spelledAsFunction && body.kind == NodeKind::TypeValue)) {
       // A lone parameter that is not a type, `let id (n : usize) = n`, is
       // a function of a value: a family's body names a type.
       if (body.kind == NodeKind::Name && notTypes.count(body.text)) {
         if (!isValueParam(declared, body.text) &&
             familyErrors_.insert(item.text).second)
           diags_.error(body.loc, cat("'", item.text,
                                      "' would name a type, but its body is "
                                      "the region '",
                                      body.text, "', which is not a type"));
         return false;
       }
       std::set<std::string> values;
       for (const std::string &n : notTypes)
         values.insert(n);
       type = asType(body, inScope, generics, &values);
       if (!type) {
         // `let loop = let (t : type) => pair t (loop t)`: it would name a
         // type if it could name itself, which an alias cannot.
         std::set<std::string> withSelf = generics;
         withSelf.insert(item.text);
         if (asType(body, inScope, withSelf, &values) &&
             familyErrors_.insert(item.text).second)
           diags_.error(
               item.loc,
               cat("the type alias '", item.text,
                   "' names itself: an alias cannot be recursive; "
                   "write 'type' to make a recursive type (ADR 0047)"));
         return false;
       }
     }
     NodePtr typeValue;
     if (type) {
       typeValue = makeNode(NodeKind::TypeValue, body.loc);
       typeValue->flags = "alias";
       typeValue->add(std::move(type));
       typeValue->add(makeNode(NodeKind::Attrs, body.loc));
       typeValue->add(makeNode(NodeKind::None, body.loc));
     } else {
       typeValue = std::move(item.kids[3]);
     }
     if (!spelledAsFunction) {
       item.kids[3]->kids.back() = std::move(typeValue);
       return true;
     }
     auto lambda = makeNode(NodeKind::Lambda, item.loc);
     for (const NodePtr &p : params.kids) {
       auto lp = makeNode(NodeKind::LParam, p->loc);
       lp->add(makeNode(NodeKind::PVar, p->loc, p->text));
       lp->add(clone(*p->kids[0]));
       lambda->add(std::move(lp));
     }
     lambda->add(std::move(typeValue));
     item.kids[0]->kids.clear();
     item.kids[3] = std::move(lambda);
     return true;
   }

   // An interface's `let meta m : item` (any result but `concept`) lists a
   // metaprogram, which the module must define (ADR 0039).
   void checkListedMetaprograms() {
     for (const NodePtr &item : program_.kids) {
       if (item->kind != NodeKind::Interface)
         continue;
       for (const NodePtr &r : item->kids) {
         if (r->kind != NodeKind::SigVal || r->flags != "meta")
           continue;
         const Node &t = *r->kids[0]->kids[1];
         if (t.kind != NodeKind::TypeName || t.text == "concept")
           continue;
         if (!metaItems_.count(r->text))
           diags_.error(r->loc, cat("the interface '", item->text,
                                    "' lists the metaprogram '", r->text,
                                    "', which the module does not define"));
       }
     }
   }

   // `let length = type u32`: a new type, distinct from u32 (ADR 0064,
   // section 2). It becomes a record of one field that no source can name,
   // since its name holds a `#`, and two conversions:
   //
   //   let length = type { raw#length : u32 }          (flagged "distinct")
   //   let length#of (x : u32) : length  ensures result.raw#length = x
   //   let u32#of (x : length) : u32     ensures result = x.raw#length
   //
   // `length 5` calls the first and `u32 l` the second (convertCalls), so
   // every conversion is written, and a distinct type over a record or
   // scalar costs nothing once records are scalarized.
   //
   // A generic one, `let fast = let (t : type) => type t`, is a generic
   // record, and its conversion is generic too, `fast#of (t : type) (x :
   // t) : fast t`, deduced from its argument.
   //
   // Applying a built-in integer or float type unwraps without a function
   // of its own: IRGen reads the field when `u32` or `f32` is applied to a
   // distinct type over it, and converts as before otherwise, so `let
   // length = type u32` leaves `u32 x` of a u8 alone.
   void makeDistinct() {
     std::vector<NodePtr> out;
     for (NodePtr &item : program_.kids) {
       bool generic = isGenericTypeItem(*item);
       if ((!isTypeItem(*item) && !generic) ||
           (!generic && item->kids[3]->flags == "alias") ||
           (generic && item->kids[3]->kids.back()->flags == "alias") ||
           item->flags.find("distinct") != std::string::npos) {
         out.push_back(std::move(item));
         continue;
       }
       Node &value = generic ? *item->kids[3]->kids.back() : *item->kids[3];
       NodeKind body = value.kids[0]->kind;
       // A refinement type, `type { n : u32 | n <= 64 }`, names a subset
       // of its base rather than a new type (ADR 0006).
       if (body == NodeKind::RecordType || body == NodeKind::Variants ||
           body == NodeKind::RefinementType ||
           (body == NodeKind::TypeName && value.kids[0]->text == "#sort")) {
         out.push_back(std::move(item));
         continue;
       }
       const std::string n = item->text;
       if (n.find('.') != std::string::npos) {
         diags_.error(item->loc, cat("importing the distinct type '", n,
                                     "' is not supported yet (ADR 0064)"));
         out.push_back(std::move(item));
         continue;
       }
       if (value.kids.size() > 2 && value.kids[2]->kind != NodeKind::None) {
         diags_.error(value.kids[2]->loc,
                      "a distinct type with a 'where' refinement is not "
                      "supported yet (ADR 0064, section 6)");
         out.push_back(std::move(item));
         continue;
       }
       SourceLoc at = item->loc;
       // A generic distinct type's parameters, as a function's: `(t :
       // type)`. A value parameter is not built yet.
       std::vector<NodePtr> typeParams;
       if (generic) {
         bool types = true;
         for (size_t i = 0; i + 1 < item->kids[3]->kids.size(); ++i) {
           const Node &lp = *item->kids[3]->kids[i];
           if (lp.kind != NodeKind::LParam || lp.kids.size() < 2 ||
               lp.kids[0]->kind != NodeKind::PVar ||
               lp.kids[1]->kids.size() < 2 ||
               lp.kids[1]->kids[1]->kind != NodeKind::TypeKind) {
             types = false;
             break;
           }
           auto p = makeNode(NodeKind::Param, lp.loc, lp.kids[0]->text);
           p->add(clone(*lp.kids[1]));
           typeParams.push_back(std::move(p));
         }
         if (!types) {
           diags_.error(item->loc, "a generic distinct type takes only type "
                                   "parameters for now, as in 'let fast = "
                                   "let (t : type) => type t' (ADR 0064)");
           out.push_back(std::move(item));
           continue;
         }
       }
       const std::string field = cat("raw#", n);
       NodePtr under = std::move(value.kids[0]);
       auto annot = [&](NodePtr type) {
         auto a = makeNode(NodeKind::Annot, at);
         a->add(makeNode(NodeKind::Modifiers, at));
         a->add(std::move(type));
         a->add(makeNode(NodeKind::None, at));
         return a;
       };
       auto record = makeNode(NodeKind::RecordType, at);
       auto decl = makeNode(NodeKind::FieldDecl, at, field);
       decl->add(annot(clone(*under)));
       record->add(std::move(decl));
       value.kids[0] = std::move(record);
       item->flags += item->flags.empty() ? "distinct" : " distinct";
       distinct_[n] = clone(*under);
       // A distinct arrow type (ADR 0071, amendment of 2026-11-28) holds a
       // function reference: `op succ` stores `succ` in the field, where it
       // is checked against the arrow, and nothing converts an `op` back,
       // since an `op` is called as it is.
       if (under->kind == NodeKind::ArrowType) {
         arrowTypes_.insert(n);
         out.push_back(std::move(item));
         continue;
       }

       auto fn = [&](const std::string &name, NodePtr param, NodePtr result,
                     NodePtr ensures, NodePtr body) {
         auto f = makeNode(NodeKind::LetItem, at, name);
         auto ps = makeNode(NodeKind::Params, at);
         for (const NodePtr &tp : typeParams)
           ps->add(clone(*tp));
         auto x = makeNode(NodeKind::Param, at, "x");
         x->add(annot(std::move(param)));
         ps->add(std::move(x));
         f->add(std::move(ps));
         auto ret = makeNode(NodeKind::RetAnnot, at);
         ret->add(annot(std::move(result)));
         ret->add(makeNode(NodeKind::Attrs, at));
         f->add(std::move(ret));
         auto cs = makeNode(NodeKind::Contracts, at);
         auto e = makeNode(NodeKind::Ensures, at);
         e->add(std::move(ensures));
         cs->add(std::move(e));
         f->add(std::move(cs));
         f->add(std::move(body));
         return f;
       };
       auto name = [&](const std::string &t) {
         return makeNode(NodeKind::Name, at, t);
       };
       auto rawOf = [&](const std::string &v) {
         auto f = makeNode(NodeKind::Field, at, field);
         f->add(name(v));
         return f;
       };
       auto equals = [&](NodePtr a, NodePtr b) {
         auto eq = makeNode(NodeKind::Binary, at, "=");
         eq->add(std::move(a));
         eq->add(std::move(b));
         return eq;
       };
       auto lit = makeNode(NodeKind::RecordLit, at);
       auto init = makeNode(NodeKind::FieldInit, at, field);
       init->add(name("x"));
       lit->add(std::move(init));
       // `length`, or `fast t` for a generic one.
       NodePtr self = makeNode(NodeKind::TypeName, at, n);
       if (generic) {
         auto app = makeNode(NodeKind::TypeApp, at);
         app->add(std::move(self));
         for (const NodePtr &tp : typeParams)
           app->add(makeNode(NodeKind::TypeName, at, tp->text));
         self = std::move(app);
       }
       // A float is not equal to itself when it is a NaN, so over a float,
       // or a type parameter that may be one, the conversion's contract
       // says `result.raw#n = x || x <> x`: still exact for every value it
       // can state.
       NodePtr made = equals(rawOf("result"), name("x"));
       if (generic || (under->kind == NodeKind::TypeName &&
                       (under->text == "f32" || under->text == "f64"))) {
         auto ne = makeNode(NodeKind::Binary, at, "<>");
         ne->add(name("x"));
         ne->add(name("x"));
         auto either = makeNode(NodeKind::Binary, at, "||");
         either->add(std::move(made));
         either->add(std::move(ne));
         made = std::move(either);
       }
       NodePtr make = fn(cat(n, "#of"), clone(*under), clone(*self),
                         std::move(made), std::move(lit));
       std::string head = unwrapName(*under);
       // A type parameter names no type to apply; a built-in number type
       // unwraps in IRGen (above).
       if (generic || (isBuiltinType(head) && head != "bool" && head != "unit"))
         head.clear();
       NodePtr raw;
       if (!head.empty())
         raw =
             fn(cat(head, "#of"), makeNode(NodeKind::TypeName, at, n),
                clone(*under), equals(name("result"), rawOf("x")), rawOf("x"));
       out.push_back(std::move(item));
       out.push_back(std::move(make));
       if (raw) {
         unwrapHeads_.insert(head);
         out.push_back(std::move(raw));
       }
     }
     program_.kids = std::move(out);
   }

   // The name that unwraps a distinct type over `t` when applied: `u32` for
   // u32, `byte` for an alias, `int` for `int{0..100}`, `option` for
   // `option u8`. Empty for a type no name can be applied for, such as an
   // array.
   static std::string unwrapName(const Node &t) {
     if (t.kind == NodeKind::TypeName || t.kind == NodeKind::RangeType)
       return t.text;
     if (t.kind == NodeKind::TypeApp && !t.kids.empty() &&
         t.kids[0]->kind == NodeKind::TypeName)
       return t.kids[0]->text;
     return "";
   }

   // `length 5` and `u32 l`: a type applied to one value converts it
   // (ADR 0064, section 2). Both are calls of `<type>#of`, whose overloads
   // are told apart by their argument's type: with `let pixels = type
   // length`, `length#of` takes a u32 and makes a length, or takes a pixels
   // and unwraps it.
   void convertCalls() {
     if (distinct_.empty())
       return;
     std::function<void(Node &)> walk = [&](Node &e) {
       for (NodePtr &k : e.kids)
         walk(*k);
       if (e.kind != NodeKind::Apply || e.kids.size() != 2 ||
           e.kids[0]->kind != NodeKind::Name ||
           (!e.kids[0]->flags.empty() && e.kids[0]->flags != "toplevel"))
         return;
       std::string &head = e.kids[0]->text;
       if (arrowTypes_.count(head)) {
         // `op succ` is the record `{ raw#op = succ }`.
         auto init = makeNode(NodeKind::FieldInit, e.loc, cat("raw#", head));
         init->add(std::move(e.kids[1]));
         e.kind = NodeKind::RecordLit;
         e.text.clear();
         e.kids.clear();
         e.add(std::move(init));
         return;
       }
       if (distinct_.count(head) || unwrapHeads_.count(head))
         head += "#of";
     };
     for (NodePtr &item : program_.kids)
       if (!isMetaItem(*item))
         walk(*item);
   }

   void declare(const Node &program, bool isPrelude) {
     for (const NodePtr &item : program.kids) {
       if (item->kind == NodeKind::MetaOperator) {
         if (item->kids[1]->kind != NodeKind::None) {
           diags_.error(item->loc, "operators declared for a type are not "
                                   "supported yet");
           continue;
         }
         operators_[item->text] = item.get();
         closures_.erase(item->text);
       } else if (isMetaItem(*item)) {
         interp_.define(*item);
         metaItems_[item->text] = item.get();
         if (isPrelude)
           preludeMeta_.insert(item->text);
       }
     }
   }

  void produced(const std::string &who, SourceLoc at) {
    if (producers_.empty()) producerLoc_ = at;
    producers_.insert(who);
  }

  // One pass over the items that exist when it starts. Code a metaprogram
  // generates is expanded in the next pass.
  bool runPass() {
    bool changed = false;
    std::vector<NodePtr> out;
    std::vector<NodePtr> items = std::move(program_.kids);
    program_.kids.clear();
    // `listing ()` sees the items as this pass found them. They stay alive
    // until the pass ends.
    std::vector<const Node *> listing;
    for (const NodePtr &item : items) listing.push_back(item.get());
    interp_.setListing(std::move(listing), &program_);
    for (NodePtr &item : items) {
      if (isMetaItem(*item)) {
        // A concept's laws and contracts are code the compiler checks, so
        // their operators expand like any other code's.
        if (syntax::isConceptItem(*item)) changed |= expandOperators(item);
        out.push_back(std::move(item));
        continue;
      }
      // `let theory T = gen args` (ADR 0036, step 5).
      if (item->kind == NodeKind::Theory && item->flags == "call") {
        std::vector<NodePtr> generated;
        if (runTheoryCall(*item, generated)) {
          changed = true;
          keepGenerated(generated);
          for (NodePtr &g : generated) out.push_back(std::move(g));
        } else {
          out.push_back(std::move(item));
        }
        continue;
      }
      if (const Node *callee = metaCall(*item)) {
        std::vector<NodePtr> generated;
        if (runCall(*item, *callee, generated)) {
          changed = true;
          keepGenerated(generated);
          // The call's comments move to the first item it made.
          if (!generated.empty()) moveComments(*item, *generated[0]);
          for (NodePtr &g : generated) out.push_back(std::move(g));
        } else {
          out.push_back(std::move(item));
        }
        continue;
      }
      std::vector<NodePtr> generated;
      if (isTypeItem(*item)) changed |= liftPayloads(*item, out);
      if (isTypeItem(*item)) changed |= runDerives(*item, generated);
      keepGenerated(generated);
      // `@by(t)` on a lemma, at the top level or in a theory (ADR 0036,
      // step 6), before its operators expand, so the tactic sees the goal
      // as written.
      if (item->kind == NodeKind::LetItem) changed |= runTactic(*item);
      // `@lower(gen args)` computes the function's MLIR (ADR 0065, step 2).
      if (item->kind == NodeKind::LetItem)
        changed |= runLowering(*item);
      if (item->kind == NodeKind::Theory && item->flags != "call")
        for (NodePtr &m : item->kids)
          if (m->kind == NodeKind::LetItem) changed |= runTactic(*m);
      changed |= expandOperators(item);
      out.push_back(std::move(item));
      for (NodePtr &g : generated) out.push_back(std::move(g));
    }
    program_.kids = std::move(out);
    interp_.setListing({}, &program_);
    return changed;
  }

  // Copies the definitions a metaprogram wrote for Options::generated.
  void keepGenerated(const std::vector<NodePtr> &items) {
    if (!options_.generated)
      return;
    for (const NodePtr &item : items)
      if (item->kind == NodeKind::LetItem)
        options_.generated->push_back(clone(*item));
  }

  // Comments survive the code they were attached to being replaced
  // (ADR 0029).
  static void moveComments(Node &from, Node &to) {
    to.comments.insert(to.comments.begin(),
                       std::make_move_iterator(from.comments.begin()),
                       std::make_move_iterator(from.comments.end()));
    from.comments.clear();
  }

  // The callee of a top-level metaprogram call such as `gen 4`, or null.
  const Node *metaCall(const Node &item) {
    if (item.kind != NodeKind::ExprItem) return nullptr;
    const Node &e = *item.kids[0];
    const Node &head = e.kind == NodeKind::Apply ? *e.kids[0] : e;
    if (head.kind == NodeKind::Name && interp_.isMeta(head.text)) return &head;
    return nullptr;
  }

  // Adds the items a metaprogram produced to `out`.
  bool takeItems(const ValuePtr &v, SourceLoc at, const std::string &who,
                 std::vector<NodePtr> &out) {
    if (v->kind == Value::Kind::Unit) return true;
    // A list of items, such as one test per generated case (ADR 0056).
    if (v->kind == Value::Kind::List) {
      for (const ValuePtr &x : v->list)
        if (!takeItems(x, at, who, out))
          return false;
      return true;
    }
    if (v->kind == Value::Kind::Syntax && v->syntax) {
      const Node &n = *v->syntax;
      if (n.kind == NodeKind::Program) {
        for (const NodePtr &k : n.kids) out.push_back(clone(*k));
        return true;
      }
      if (n.kind == NodeKind::LetItem || n.kind == NodeKind::Theory ||
          n.kind == NodeKind::Model) {
        out.push_back(clone(n));
        return true;
      }
      // A call of another metaprogram runs in the next pass.
      auto call = makeNode(NodeKind::ExprItem, at);
      call->add(clone(n));
      if (metaCall(*call)) {
        out.push_back(std::move(call));
        return true;
      }
    }
    diags_.error(at, cat(who, " must produce items"));
    return false;
  }

  bool runCall(const Node &item, const Node &callee,
               std::vector<NodePtr> &out) {
    std::string who = cat("the metaprogram '", callee.text, "'");
    // An argument naming an overloaded function, as `G.cases
    // Pia.Core.Bit.bit_floor` names one for each width, runs the call once
    // for each overload, with the name standing for that one (ADR 0093).
    const Node &e = *item.kids[0];
    std::string overloaded;
    std::vector<const Node *> overloads;
    if (e.kind == NodeKind::Apply)
      for (size_t i = 1; i < e.kids.size() && overloaded.empty(); ++i)
        if (e.kids[i]->kind == NodeKind::Name) {
          overloads = interp_.functionsNamed(e.kids[i]->text);
          if (overloads.size() > 1)
            overloaded = e.kids[i]->text;
        }
    if (overloaded.empty())
      overloads = {nullptr};
    try {
      interp_.setSite(item.loc);
      // Every overload's values first, so a call that waits for a type
      // runs again whole.
      std::vector<ValuePtr> values;
      for (const Node *o : overloads) {
        if (o)
          interp_.pin(overloaded, o);
        values.push_back(interp_.evalCall(e));
      }
      if (!overloaded.empty())
        interp_.pin(overloaded, nullptr);
      produced(callee.text, item.loc);
      bool ok = true;
      for (const ValuePtr &v : values)
        ok &= takeItems(v, item.loc, who, out);
      return ok;
    } catch (const Deferred &d) {
      if (!overloaded.empty())
        interp_.pin(overloaded, nullptr);
      waiting_.push_back(
          {cat("the call of '", callee.text, "'"), d.type, item.loc});
    } catch (const MetaError &err) {
      if (!overloaded.empty())
        interp_.pin(overloaded, nullptr);
      std::string message = cat(who, " failed: ", err.message);
      // An argument that nothing defines yet may be the name of something
      // that another metaprogram writes, as a case file's row calls the
      // function that `G.walk` writes.
      bool argument = false;
      for (size_t i = 1; e.kind == NodeKind::Apply && i < e.kids.size(); ++i)
        argument |=
            e.kids[i]->kind == NodeKind::Name && e.kids[i]->text == err.unknown;
      if (argument)
        waiting_.push_back({who, err.unknown, err.loc, message});
      else
        diags_.error(err.loc, message);
    }
    return false;
  }

  // `let theory T = gen args`: runs the metaprogram `gen`, which must be
  // total and pure, since what it returns becomes hypotheses of proofs
  // (ADR 0035, ADR 0036). It returns one theory, under any name, and any
  // number of models of it and other items. The instance is named after
  // the metaprogram and its arguments, `gen<args>` (or `M.gen<args>` for
  // a module's metaprogram), wherever it is built, so two modules that
  // build the same instance agree on its items and SMT symbols (ADR 0088).
  // `T` aliases that canonical name.
  bool runTheoryCall(const Node &item, std::vector<NodePtr> &out) {
    const Node &call = *item.kids[0];
    const Node &head = call.kind == NodeKind::Apply ? *call.kids[0] : call;
    if (head.kind != NodeKind::Name || !interp_.isMeta(head.text)) {
      diags_.error(call.loc, "a theory is a 'sig ... end', or a call of a "
                             "metaprogram that builds one");
      return false;
    }
    std::string who = cat("the metaprogram '", head.text, "'");
    if (std::optional<std::string> why = notTotal(head.text)) {
      diags_.error(call.loc, cat("'", head.text,
                                 "' builds a theory, so it must "
                                 "terminate and be pure, but ",
                                 *why));
      return false;
    }
    bool simpleArgs = true;
    std::string canonical = canonicalTheoryName(call, simpleArgs);
    bool isAnonymous = item.text == "#type_theory";
    if (auto it = instances_.find(canonical); it != instances_.end()) {
      if (!isAnonymous && item.text != it->second) {
        auto alias = makeNode(NodeKind::Theory, item.loc, item.text);
        alias->flags = "alias";
        alias->add(makeNode(NodeKind::TypeName, item.loc, it->second));
        out.push_back(std::move(alias));
      }
      produced(who, item.loc);
      return true;
    }
    std::vector<NodePtr> items;
    try {
      interp_.setSite(item.loc);
      ValuePtr v = interp_.evalCall(call);
      produced(head.text, item.loc);
      if (v->kind == Value::Kind::List) {
        for (const ValuePtr &e : v->list)
          if (!takeItems(e, item.loc, who, items)) return false;
      } else if (!takeItems(v, item.loc, who, items)) {
        return false;
      }
    } catch (const Deferred &d) {
      waiting_.push_back(
          {cat("the theory '", item.text, "'"), d.type, item.loc});
      return false;
    } catch (const MetaError &e) {
      diags_.error(e.loc, cat(who, " failed: ", e.message));
      return false;
    }
    std::string built;
    for (NodePtr &g : items)
      if (g->kind == NodeKind::Theory) {
        if (!built.empty()) {
          diags_.error(item.loc, cat(who,
                                     " must build one theory, and it "
                                     "built '",
                                     built, "' and '", g->text, "'"));
          return false;
        }
        built = g->text;
        g->text = canonical;
        g->loc = item.loc;
        if (g->flags.find("generated") == std::string::npos)
          g->flags += g->flags.empty() ? "generated" : " generated";
        // `let theory T @solver(...) = gen args` (ADR 0036, step 6).
        if (item.kids.size() > 1 && item.kids[1]->kind == NodeKind::Attrs)
          syntax::applyTheoryAttrs(*g, *item.kids[1]);
      }
    if (built.empty()) {
      diags_.error(item.loc, cat(who, " must build a theory, a 'let theory ... "
                                      "= sig ... end'"));
      return false;
    }
    std::string argsSuffix;
    if (simpleArgs) {
      size_t lt = canonical.find('<');
      if (lt != std::string::npos)
        argsSuffix = canonical.substr(lt);
    }
    for (NodePtr &g : items)
      if (g->kind == NodeKind::Model && !g->kids.empty() &&
          g->kids[0]->text == built) {
        g->kids[0]->text = canonical;
        // Disambiguate a generated model's name by its instance's arguments
        // so multiple instances of one generator can live in the same module.
        if (!argsSuffix.empty() && g->text.find('<') == std::string::npos)
          g->text += argsSuffix;
      }
    instances_[canonical] = canonical;
    for (NodePtr &g : items) out.push_back(std::move(g));
    if (!isAnonymous && item.text != canonical) {
      auto alias = makeNode(NodeKind::Theory, item.loc, item.text);
      alias->flags = "alias";
      alias->add(makeNode(NodeKind::TypeName, item.loc, canonical));
      out.push_back(std::move(alias));
    }
    return true;
  }

  static std::string fnv1aHex(const std::string &s) {
    uint64_t h = 14695981039346656037ULL;
    for (unsigned char c : s) {
      h ^= c;
      h *= 1099511628211ULL;
    }
    static const char kHex[] = "0123456789abcdef";
    std::string out(8, '0');
    for (int i = 7; i >= 0; --i) {
      out[i] = kHex[h & 0xf];
      h >>= 4;
    }
    return out;
  }

  static std::string formatTheoryArg(const Node &n, bool &simpleArgs) {
    switch (n.kind) {
    case NodeKind::Name:
    case NodeKind::TypeName:
    case NodeKind::IntLit:
    case NodeKind::FloatLit:
    case NodeKind::BoolLit:
    case NodeKind::StringLit:
      return n.text;
    case NodeKind::TypeInst: {
      std::string out = cat(n.text, "<");
      for (size_t i = 0; i < n.kids.size(); ++i)
        out += (i ? ", " : "") + formatTheoryArg(*n.kids[i], simpleArgs);
      return cat(out, ">");
    }
    case NodeKind::TypeApp: {
      std::string out;
      for (size_t i = 0; i < n.kids.size(); ++i)
        out += (i ? " " : "") + formatTheoryArg(*n.kids[i], simpleArgs);
      return out;
    }
    default:
      simpleArgs = false;
      return cat("#", fnv1aHex(instanceKey(n)));
    }
  }

  std::string canonicalTheoryName(const Node &call, bool &simpleArgs) const {
    const Node &head = call.kind == NodeKind::Apply ? *call.kids[0] : call;
    std::string gen = head.text;
    // Qualify a module's own theory generator with its module name so the
    // defining module and every importer agree on the same instance name.
    if (gen.find('.') == std::string::npos && !moduleName_.empty() &&
        !preludeMeta_.count(gen))
      gen = cat(moduleName_, ".", gen);
    if (call.kind != NodeKind::Apply || call.kids.size() <= 1)
      return gen;
    std::string out = cat(gen, "<");
    for (size_t i = 1; i < call.kids.size(); ++i)
      out += (i > 1 ? ", " : "") + formatTheoryArg(*call.kids[i], simpleArgs);
    return cat(out, ">");
  }

  static std::string instanceKey(const Node &n) {
    std::string out = syntax::nodeKindName(n.kind);
    out += cat("(", n.text);
    for (const NodePtr &k : n.kids)
      out += cat(" ", instanceKey(*k));
    return cat(out, ")");
  }

  // Why the metaprogram `name` may not terminate or is impure, through the
  // metaprograms it calls; nothing when it is total.
  std::optional<std::string> notTotal(const std::string &name) {
    std::map<std::string, int> state;  // 1 visiting, 2 done
    std::function<std::optional<std::string>(const std::string &)> visit =
        [&](const std::string &n) -> std::optional<std::string> {
      auto it = metaItems_.find(n);
      if (it == metaItems_.end()) return std::nullopt;
      state[n] = 1;
      std::set<std::string> callees;
      if (std::optional<std::string> why = checkOwnTotality(
              *it->second,
              [&](const std::string &c) { return metaItems_.count(c) > 0; },
              callees)) {
        if (n == name) return why;
        return cat("it calls '", n, "', which may not terminate: ", *why);
      }
      for (const std::string &c : callees) {
        if (state[c] == 1)
          return cat(std::string("it is mutually recursive with '"), c,
                     "', which is not supported yet");
        if (state[c] == 0)
          if (std::optional<std::string> why = visit(c)) return why;
      }
      state[n] = 2;
      return std::nullopt;
    };
    return visit(name);
  }

  static bool hasWord(const std::string &flags, const char *word) {
    size_t pos = 0;
    std::string w = word;
    while (pos <= flags.size()) {
      size_t end = flags.find(' ', pos);
      if (end == std::string::npos) end = flags.size();
      if (flags.compare(pos, end - pos, w) == 0) return true;
      pos = end + 1;
    }
    return false;
  }

  // `@by(t args)` on a lemma runs the tactic `t`, a metaprogram, on the
  // lemma's goal and the arguments (ADR 0036, step 6). The goal is the
  // lemma itself, read with `hypotheses`, `conclusion` and `params`; in
  // the arguments, the lemma's parameters stand for themselves. The
  // tactic returns proof steps, which go before the lemma's body and are
  // proved like hand-written ones: lemma calls, `assert`s, case splits
  // (`if`), quantifier instances, and `fuel n`, which is not code but
  // asks for `@fuel(n)` on the lemma. So a tactic can make a proof
  // possible, or faster, but never wrong. It must be total and pure, by
  // the rules for type-level metaprograms (ADR 0035).
  bool runTactic(Node &item) {
    if (item.kids.size() < 4 || item.kids[1]->kind != NodeKind::RetAnnot ||
        item.kids[1]->kids.size() < 2)
      return false;
    Node &attrs = *item.kids[1]->kids[1];
    NodePtr by;
    for (auto it = attrs.kids.begin(); it != attrs.kids.end(); ++it)
      if ((*it)->text == "by") {
        by = std::move(*it);
        attrs.kids.erase(it);
        break;
      }
    if (!by) return false;
    if (!hasWord(item.flags, "lemma")) {
      diags_.error(by->loc, "@by applies only to a lemma: a tactic writes "
                            "the steps of a proof");
      return true;
    }
    if (by->kids.size() != 1) {
      diags_.error(by->loc, "@by takes one tactic, applied to its "
                            "arguments, as in @by(induction n)");
      return true;
    }
    const Node &e = *by->kids[0];
    const Node &head = e.kind == NodeKind::Apply ? *e.kids[0] : e;
    if (head.kind != NodeKind::Name || !interp_.isMeta(head.text)) {
      diags_.error(
          by->loc,
          cat("a tactic is a 'let meta' that takes a goal and "
              "returns proof steps, and '",
              (head.kind == NodeKind::Name ? head.text : std::string("this")),
              "' is not one"));
      return true;
    }
    std::string who = cat("the tactic '", head.text, "'");
    if (std::optional<std::string> why = notTotal(head.text)) {
      diags_.error(by->loc, cat("'", head.text,
                                "' is a tactic, so it must "
                                "terminate and be pure, but ",
                                *why));
      return true;
    }
    std::vector<std::pair<std::string, ValuePtr>> bindings;
    bindings.emplace_back("goal#", Interpreter::syntaxValue(clone(item)));
    for (const NodePtr &p : item.kids[0]->kids)
      if (p->kind == NodeKind::Param)
        bindings.emplace_back(p->text, Interpreter::syntaxValue(
                                           makeNode(NodeKind::Name, p->loc, p->text)));
    auto call = makeNode(NodeKind::Apply, by->loc);
    call->add(clone(head));
    call->add(makeNode(NodeKind::Name, by->loc, "goal#"));
    if (e.kind == NodeKind::Apply)
      for (size_t i = 1; i < e.kids.size(); ++i) call->add(clone(*e.kids[i]));
    ValuePtr v;
    try {
      interp_.setSite(by->loc);
      v = interp_.evalCall(*call, bindings);
      produced(head.text, by->loc);
    } catch (const Deferred &d) {
      diags_.error(by->loc, cat(who, " needs the type '", d.type, "'"));
      return true;
    } catch (const MetaError &err) {
      diags_.error(err.loc, cat(who, " failed: ", err.message));
      return true;
    }
    std::vector<ValuePtr> steps;
    if (v->kind == Value::Kind::List)
      steps = v->list;
    else if (v->kind != Value::Kind::Unit)
      steps.push_back(v);
    std::vector<NodePtr> code;
    for (const ValuePtr &step : steps) {
      if (step->kind != Value::Kind::Syntax || !step->syntax ||
          step->syntax->kind == NodeKind::Program ||
          step->syntax->kind == NodeKind::LetItem) {
        diags_.error(
            by->loc,
            cat(who,
                " must return proof steps, which are "
                "expressions, not ",
                std::string(step->kind == Value::Kind::Syntax && step->syntax
                                ? syntax::nodeKindName(step->syntax->kind)
                                : Interpreter::kindName(step->kind))));
        return true;
      }
      const Node &n = *step->syntax;
      // `fuel n`: a hint, not code.
      if (n.kind == NodeKind::Apply && n.kids.size() == 2 &&
          n.kids[0]->kind == NodeKind::Name && n.kids[0]->text == "fuel" &&
          n.kids[1]->kind == NodeKind::IntLit) {
        NodePtr fuel;
        for (NodePtr &a : attrs.kids)
          if (a->text == "fuel") fuel = clone(*a);
        attrs.kids.erase(std::remove_if(attrs.kids.begin(), attrs.kids.end(),
                                        [](const NodePtr &a) { return a->text == "fuel"; }),
                         attrs.kids.end());
        auto hint = makeNode(NodeKind::Attribute, by->loc, "fuel");
        const Node *keep = n.kids[1].get();
        if (fuel && fuel->kids.size() == 1 &&
            fuel->kids[0]->kind == NodeKind::IntLit &&
            std::stoll(fuel->kids[0]->text) > std::stoll(keep->text))
          keep = fuel->kids[0].get();
        hint->add(clone(*keep));
        attrs.add(std::move(hint));
        continue;
      }
      code.push_back(clone(n));
    }
    NodePtr body = std::move(item.kids[3]);
    for (auto it = code.rbegin(); it != code.rend(); ++it) {
      auto seq = makeNode(NodeKind::Sequence, (*it)->loc);
      seq->add(std::move(*it));
      seq->add(std::move(body));
      body = std::move(seq);
    }
    item.kids[3] = std::move(body);
    return true;
  }

  // `@lower(gen args)` on a function runs the metaprogram `gen` on the
  // arguments, and the string it returns becomes the attribute's MLIR, as
  // if written there (ADR 0065, step 2). In the arguments, the function's
  // parameters stand for themselves, as names, as in a tactic's. So a
  // lowering can depend on a shape, an element type or a target that its
  // author passes. `@lower("text")` is left as it is; IRGen checks both
  // the same way, and the MLIR is parsed before anything is proved.
  bool runLowering(Node &item) {
    if (item.kids.size() < 4 || item.kids[1]->kind != NodeKind::RetAnnot ||
        item.kids[1]->kids.size() < 2)
      return false;
    Node &attrs = *item.kids[1]->kids[1];
    Node *lower = nullptr;
    for (NodePtr &a : attrs.kids)
      if (a->text == "lower")
        lower = a.get();
    if (!lower || lower->kids.size() != 1)
      return false;
    const Node &e = *lower->kids[0];
    const Node &head = e.kind == NodeKind::Apply ? *e.kids[0] : e;
    // A string, or anything that is not a metaprogram's call, is for IRGen
    // to accept or explain.
    if (head.kind != NodeKind::Name || !interp_.isMeta(head.text))
      return false;
    std::string who = cat("the metaprogram '", head.text, "'");
    std::vector<std::pair<std::string, ValuePtr>> bindings;
    for (const NodePtr &p : item.kids[0]->kids)
      if (p->kind == NodeKind::Param)
        bindings.emplace_back(p->text, Interpreter::syntaxValue(makeNode(
                                           NodeKind::Name, p->loc, p->text)));
    ValuePtr v;
    try {
      interp_.setSite(lower->loc);
      v = interp_.evalCall(e, bindings);
      produced(head.text, lower->loc);
    } catch (const Deferred &d) {
      diags_.error(lower->loc, cat(who, " needs the type '", d.type, "'"));
      lower->kids.clear();
      return true;
    } catch (const MetaError &err) {
      diags_.error(err.loc, cat(who, " failed: ", err.message));
      lower->kids.clear();
      return true;
    }
    if (v->kind != Value::Kind::Str) {
      diags_.error(lower->loc,
                   cat("@lower(", head.text,
                       " ...) must compute a string of "
                       "MLIR, but ",
                       who, " returned ", Interpreter::kindName(v->kind)));
      lower->kids.clear();
      return true;
    }
    // The string as a literal's spelling, which IRGen decodes.
    std::string spelling = syntax::stringSpelling(v->s);
    lower->kids[0] = makeNode(NodeKind::StringLit, lower->loc, spelling);
    return true;
  }

  // `| Circle of { r : u16 }`: a constructor's record payload becomes a
  // record type of its own, `shape_Circle`, defined just before the
  // variant, and the payload names it. Its fields keep their attributes,
  // for the variant's derives to read (ADR 0045, step 5).
  bool liftPayloads(Node &item, std::vector<NodePtr> &out) {
    Node &body = *item.kids[3]->kids[0];
    if (body.kind != NodeKind::Variants) return false;
    bool changed = false;
    for (NodePtr &c : body.kids) {
      if (c->kids.empty() || c->kids[0]->kind != NodeKind::RecordType)
        continue;
      std::string name = cat(item.text, "_", c->text);
      auto rec = makeNode(NodeKind::LetItem, c->kids[0]->loc, name);
      // A recursive variant's payload is in its cycle, and `rec` too
      // (ADR 0047).
      rec->flags = item.flags.find("rec") != std::string::npos ? "rec payload"
                                                               : "payload";
      rec->add(makeNode(NodeKind::Params, c->loc));
      rec->add(makeNode(NodeKind::None, c->loc));
      rec->add(makeNode(NodeKind::Contracts, c->loc));
      auto value = makeNode(NodeKind::TypeValue, c->loc);
      value->add(std::move(c->kids[0]));
      // The record derives what its variant derives, so a variant's
      // codec can build on its payloads' (ADR 0045, step 5).
      auto attrs = makeNode(NodeKind::Attrs, c->loc);
      for (const NodePtr &a : item.kids[3]->kids[1]->kids)
        if (a->text == "derive") attrs->add(clone(*a));
      value->add(std::move(attrs));
      value->add(makeNode(NodeKind::None, c->loc));
      rec->add(std::move(value));
      c->kids[0] = makeNode(NodeKind::TypeName, c->loc, name);
      payloadOf_[name] = item.text;
      lifted_[name] = rec.get();
      types_.insert(name);
      // The variant's derives, later in this pass, read it.
      interp_.addToListing(rec.get());
      out.push_back(std::move(rec));
      changed = true;
    }
    return changed;
  }

  // Runs each `@derive(x)` on a type item through `derive_x`.
  bool runDerives(Node &item, std::vector<NodePtr> &out) {
    Node &attrs = *item.kids[3]->kids[1];
    // What each derive is given: the item as written, taken before the
    // loop below moves its attributes, so an attribute before @derive is
    // still there for the derive to read.
    NodePtr given = clone(item);
    bool changed = false;
    std::vector<NodePtr> keptAttrs;
    for (NodePtr &attr : attrs.kids) {
      if (attr->text != "derive") {
        keptAttrs.push_back(std::move(attr));
        continue;
      }
      std::vector<NodePtr> keptArgs;
      for (NodePtr &arg : attr->kids) {
        if (arg->kind != NodeKind::Name) {
          diags_.error(arg->loc, "@derive takes the names of derives");
          continue;
        }
        std::string fn = cat("derive_", arg->text);
        std::string what = cat("@derive(", arg->text, ") on '", item.text, "'");
        // A derive of the program's own, or one an imported interface
        // exports, as Pia.Text.Json.Derive's derive_json (ADR 0039).
        if (!interp_.isMeta(fn)) {
          std::vector<std::string> found = interp_.importedMetas(fn);
          if (found.size() > 1) {
            std::string names;
            for (const std::string &f : found)
              names += cat((names.empty() ? "'" : ", '"), f, "'");
            diags_.error(arg->loc,
                         cat("more than one imported metaprogram is '", fn,
                             "' for ", what, ": ", names));
            continue;
          }
          if (found.empty()) {
            diags_.error(arg->loc,
                         cat("there is no metaprogram '", fn, "' for ", what));
            continue;
          }
          fn = found[0];
        }
        try {
          interp_.setSite(attr->loc);
          Node callee;
          callee.kind = NodeKind::Name;
          callee.text = fn;
          ValuePtr f = interp_.eval(callee);
          ValuePtr v = interp_.apply(f, {Interpreter::syntaxValue(clone(*given))});
          produced(fn, attr->loc);
          takeItems(v, attr->loc, what, out);
          derived_[item.text].insert(arg->text);
          changed = true;
        } catch (const Deferred &d) {
          waiting_.push_back({what, d.type, arg->loc});
          keptArgs.push_back(std::move(arg));
        } catch (const MetaError &e) {
          diags_.error(e.loc, cat(what, " failed: ", e.message));
          // Its attributes were for it, so they are not reported again.
          derived_[item.text].insert(arg->text);
        }
      }
      if (!keptArgs.empty()) {
        attr->kids = std::move(keptArgs);
        keptAttrs.push_back(std::move(attr));
      }
    }
    attrs.kids = std::move(keptAttrs);
    changed |= settleAttrs(item);
    return changed;
  }

  // A derive's own attributes, such as @json(name = "x") on a field, are
  // for it to read (ADR 0045, step 3). Once it has run they leave the
  // type, its fields and its constructors, so that nothing else sees
  // them, and an attribute on a field or a constructor that no derive of
  // the type reads is an error rather than silently ignored. @witness(e)
  // is @derive(arbitrary)'s: a value of the type (ADR 0101, section 2),
  // which the generator it writes proves is one.
  // Whether a type item derives anything: an @derive left, or one run.
  bool derives(const Node &item) {
    for (const NodePtr &a : item.kids[3]->kids[1]->kids)
      if (a->text == "derive") return true;
    return !derived_[item.text].empty();
  }

  bool settleAttrs(Node &item) {
    std::set<std::string> pending;
    for (const NodePtr &attr : item.kids[3]->kids[1]->kids)
      if (attr->text == "derive")
        for (const NodePtr &arg : attr->kids) pending.insert(arg->text);
    // A lifted payload record that derives nothing of its own has
    // attributes for its variant's derives, which settle them with the
    // variant's own; one that derives settles them itself.
    if (payloadOf_.count(item.text) && pending.empty() &&
        derived_[item.text].empty())
      return false;
    const std::set<std::string> &done = derived_[item.text];
    bool changed = false;
    auto settle = [&](Node &attrs, const std::string *member,
                      const std::string &owner) {
      std::vector<NodePtr> kept;
      for (NodePtr &a : attrs.kids) {
        if (a->text == "derive" || pending.count(a->text) ||
            (a->text == "witness" && pending.count("arbitrary"))) {
          kept.push_back(std::move(a));
        } else if (done.count(a->text) ||
                   (a->text == "witness" && done.count("arbitrary"))) {
          // Another type's derive may still read it, as a variant's
          // reads its record payload's member names, so it is kept
          // aside where field_attrs and ctor_attrs find it.
          if (member)
            interp_.settleAttr(owner, *member, std::move(a));
          changed = true;
        } else if (member) {
          diags_.error(a->loc, cat("the attribute @", a->text, " on '", *member,
                                   "' is read by no derive of '", item.text,
                                   "'; add @derive(", a->text,
                                   ") to the type, or remove it"));
          changed = true;
        } else {
          kept.push_back(std::move(a));
        }
      }
      attrs.kids = std::move(kept);
    };
    settle(*item.kids[3]->kids[1], nullptr, item.text);
    Node &body = *item.kids[3]->kids[0];
    if (body.kind == NodeKind::RecordType || body.kind == NodeKind::Variants)
      for (NodePtr &m : body.kids)
        for (NodePtr &k : m->kids)
          if (k->kind == NodeKind::Attrs)
            settle(*k, &m->text, item.text);
    if (body.kind == NodeKind::Variants)
      for (NodePtr &c : body.kids)
        if (auto r = lifted_.find(cat(item.text, "_", c->text));
            r != lifted_.end() && !derives(*r->second))
          for (NodePtr &f : r->second->kids[3]->kids[0]->kids)
            for (NodePtr &k : f->kids)
              if (k->kind == NodeKind::Attrs)
                settle(*k, &f->text, r->second->text);
    return changed;
  }

  // Replaces each binary operator by its expansion, innermost first. The
  // walk keeps its own stack: a chain of thousands of operators is one node
  // deeper per link, and a recursion overflowed the stack (#642).
  bool expandOperators(NodePtr &root) {
    bool changed = false;
    std::vector<std::pair<NodePtr *, bool>> todo{{&root, false}};
    while (!todo.empty()) {
      auto [slot, kidsDone] = todo.back();
      todo.pop_back();
      if (kidsDone) {
        changed |= expandOperator(*slot);
        continue;
      }
      if ((*slot)->kind == NodeKind::Quote)
        continue;
      todo.push_back({slot, true});
      for (auto k = (*slot)->kids.rbegin(); k != (*slot)->kids.rend(); ++k)
        todo.push_back({&*k, false});
    }
    return changed;
  }

  // Whether operator `op`'s expansion uses its operands only by splicing
  // each once into a quote, as every prelude operator does: `let (a) (b)
  // => `( and $a $b )`. Its result then does not depend on what they are.
  bool placesOperands(const std::string &op, const Node &decl) {
    auto known = places_.find(op);
    if (known != places_.end())
      return known->second;
    bool &places = places_[op];
    const Node &fn = *decl.kids[2];
    if (fn.kind != NodeKind::Lambda || fn.kids.size() != 3)
      return places = false;
    std::string names[2];
    for (int i = 0; i < 2; ++i) {
      const Node &p = *fn.kids[i];
      if (p.kind != NodeKind::LParam || p.kids.size() != 2 ||
          p.kids[0]->kind != NodeKind::PVar ||
          p.kids[1]->kind != NodeKind::None)
        return places = false;
      names[i] = cat("$", p.kids[0]->text);
    }
    const Node &quote = *fn.kids[2];
    if (quote.kind != NodeKind::Quote || quote.kids.size() != 1)
      return places = false;
    int uses[2] = {0, 0};
    std::vector<const Node *> todo{quote.kids[0].get()};
    while (!todo.empty()) {
      const Node &n = *todo.back();
      todo.pop_back();
      if (n.kind == NodeKind::Quote || n.kind == NodeKind::PSplice)
        return places = false;
      if (n.kind == NodeKind::Splice) {
        if (!n.kids.empty() || (n.text != names[0] && n.text != names[1]))
          return places = false;
        ++uses[n.text == names[0] ? 0 : 1];
        continue;
      }
      // Any other splice, such as a binder's `$x`, reads a value.
      if (!n.text.empty() && n.text[0] == '$')
        return places = false;
      for (const NodePtr &k : n.kids)
        todo.push_back(k.get());
    }
    return places = uses[0] == 1 && uses[1] == 1;
  }

  // The stand-in for operand `i`, a name no source can spell.
  static NodePtr standIn(int i, syntax::SourceLoc loc) {
    return makeNode(NodeKind::Name, loc, i == 0 ? "#operand-0" : "#operand-1");
  }

  // Replaces the stand-ins in `out` by `from`'s operands, moved, each
  // keeping the comments its splice brought.
  static void placeOperands(NodePtr &out, Node &from) {
    std::vector<NodePtr *> todo{&out};
    while (!todo.empty()) {
      NodePtr &n = *todo.back();
      todo.pop_back();
      if (n->kind == NodeKind::Name &&
          (n->text == "#operand-0" || n->text == "#operand-1")) {
        NodePtr operand = std::move(from.kids[n->text == "#operand-0" ? 0 : 1]);
        moveComments(*n, *operand);
        n = std::move(operand);
        continue;
      }
      for (NodePtr &k : n->kids)
        todo.push_back(&k);
    }
  }

  // A binary operator in a quoted pattern, expanded as code would be, with
  // the pattern's own operands (splices included) put in place. Null when
  // the operator is undeclared or does not make an expression; the pattern
  // then matches only an unexpanded operator.
  NodePtr expandPattern(const Node &binary) {
    auto decl = operators_.find(binary.text);
    if (decl == operators_.end())
      return nullptr;
    ValuePtr &fn = closures_[binary.text];
    if (!fn)
      fn = interp_.eval(*decl->second->kids[2]);
    ValuePtr v =
        interp_.apply(fn, {Interpreter::syntaxValue(clone(*binary.kids[0])),
                           Interpreter::syntaxValue(clone(*binary.kids[1]))});
    if (v->kind != Value::Kind::Syntax || !v->syntax ||
        v->syntax->kind == NodeKind::Program)
      return nullptr;
    return clone(*v->syntax);
  }

  // Replaces `slot`, if it is a binary operator, by its expansion.
  bool expandOperator(NodePtr &slot) {
    bool changed = false;
    if (slot->kind != NodeKind::Binary) return changed;
    const std::string &op = slot->text;
    auto decl = operators_.find(op);
    if (decl == operators_.end()) {
      diags_.error(slot->loc, cat("the operator '", op,
                                  "' is not declared; declare it with "
                                  "'let meta operator ( ",
                                  op, " )'"));
      return changed;
    }
    std::string who = cat("operator ( ", op, " )");
    try {
      interp_.setSite(slot->loc);
      ValuePtr &fn = closures_[op];
      if (!fn) fn = interp_.eval(*decl->second->kids[2]);
      // An operator that only places its operands sees stand-ins, which
      // are then replaced by the operands themselves, moved: copying them
      // in and out made a chain of n operators cost n^2 (#642).
      bool places = placesOperands(op, *decl->second);
      ValuePtr v = interp_.apply(
          fn, {Interpreter::syntaxValue(places ? standIn(0, slot->loc)
                                               : clone(*slot->kids[0])),
               Interpreter::syntaxValue(places ? standIn(1, slot->loc)
                                               : clone(*slot->kids[1]))});
      if (v->kind != Value::Kind::Syntax || !v->syntax ||
          v->syntax->kind == NodeKind::Program) {
        diags_.error(slot->loc, cat(who, " must produce an expression"));
        return changed;
      }
      NodePtr replacement = clone(*v->syntax);
      if (places)
        placeOperands(replacement, *slot);
      moveComments(*slot, *replacement);
      slot = std::move(replacement);
      produced(who, slot->loc);
      return true;
    } catch (const MetaError &e) {
      diags_.error(e.loc, cat(who, " failed: ", e.message));
    } catch (const Deferred &d) {
      diags_.error(slot->loc, cat(who, " needs the type '", d.type, "'"));
    }
    return changed;
  }

  Node &program_;
  Diagnostics &diags_;
  Options options_;
  Interpreter interp_;
  std::map<std::string, const Node *> operators_;
  std::map<std::string, ValuePtr> closures_;
  // Whether each operator only places its operands (placesOperands).
  std::map<std::string, bool> places_;
  std::set<std::string> types_;
  // The distinct types made so far, each with its underlying type, and
  // the names that unwrap one (makeDistinct).
  std::map<std::string, NodePtr> distinct_;
  std::set<std::string> unwrapHeads_;
  // Type aliases already reported as malformed, so each is reported once
  // across expansion passes (#1265).
  std::set<std::string> familyErrors_;
  std::set<std::string> arrowTypes_; // distinct arrow types
  std::set<std::string> producers_;
  SourceLoc producerLoc_;  // where the first of them ran in the last pass
  std::vector<Waiting> waiting_;
  // The derives that have run on each type item, by its name.
  std::map<std::string, std::set<std::string>> derived_;
  // A lifted payload record's variant, by the record's name.
  std::map<std::string, std::string> payloadOf_;
  // Each lifted payload record, by its name; the program owns it.
  std::map<std::string, Node *> lifted_;
  // Theory-building metaprograms (ADR 0036): every `let meta`, for the
  // totality check, and each instance built, by its canonical name.
  std::string moduleName_;
  std::set<std::string> preludeMeta_;
  std::map<std::string, const Node *> metaItems_;
  std::map<std::string, std::string> instances_;
};

}  // namespace

// --- frame lemmas (ADR 0060, section 3) -----------------------------------

// `f'frame`, the frame lemma of a spec function `f` that says
// `reads xs.[a .. b]`: for xs and xs' that agree on xs.[a .. b], f gives the
// same result. It is proved by induction on f's own `decreases`: its body
// follows f's, calling itself where f calls f, and asserting that each
// element f reads is in the footprint.
namespace frames {

NodePtr name(const std::string &n, SourceLoc l) {
  return makeNode(NodeKind::Name, l, n);
}

NodePtr binary(const std::string &op, NodePtr a, NodePtr b, SourceLoc l) {
  NodePtr n = makeNode(NodeKind::Binary, l, op);
  n->add(std::move(a));
  n->add(std::move(b));
  return n;
}

NodePtr apply(NodePtr f, std::vector<NodePtr> args, SourceLoc l) {
  NodePtr n = makeNode(NodeKind::Apply, l);
  n->add(std::move(f));
  for (NodePtr &a : args)
    n->add(std::move(a));
  return n;
}

// A copy of `n` with the name `from` renamed `to`.
NodePtr renamed(const Node &n, const std::string &from, const std::string &to) {
  NodePtr c = clone(n);
  std::function<void(Node &)> walk = [&](Node &m) {
    if (m.kind == NodeKind::Name && m.text == from)
      m.text = to;
    for (NodePtr &k : m.kids)
      if (k)
        walk(*k);
  };
  walk(*c);
  return c;
}

// Whether any node of `n` is spelled `text`.
bool spells(const Node &n, const std::string &text) {
  return n.text == text ||
         std::any_of(n.kids.begin(), n.kids.end(),
                     [&](const NodePtr &k) { return k && spells(*k, text); });
}

NodePtr sequence(std::vector<NodePtr> stmts, SourceLoc l) {
  NodePtr tail = makeNode(NodeKind::Unit, l);
  for (auto it = stmts.rbegin(); it != stmts.rend(); ++it) {
    NodePtr s = makeNode(NodeKind::Sequence, l);
    s->add(std::move(*it));
    s->add(std::move(tail));
    tail = std::move(s);
  }
  return tail;
}

struct Builder {
  const Node &fn;
  std::string xs, ys, lemma;
  size_t at; // xs's position among the parameters
  Diagnostics &diags;
  // The spec functions that say what they read, and which argument that is.
  const std::map<std::string, size_t> &framed;
  bool ok = true;

  // Adds `if cond then a else b`, unless both are empty.
  static void guard(const Node &cond, std::vector<NodePtr> a,
                    std::vector<NodePtr> b, SourceLoc l,
                    std::vector<NodePtr> &out) {
    if (a.empty() && b.empty())
      return;
    NodePtr n = makeNode(NodeKind::If, l);
    n->add(clone(cond));
    n->add(sequence(std::move(a), l));
    n->add(sequence(std::move(b), l));
    out.push_back(std::move(n));
  }

  // Whether `f` names `&&`, `||` or `==>`, which read their right side only
  // when the left one does not decide.
  static bool isPreludeGuard(std::string_view f) {
    return f == "and" || f == "or" || f == "implies";
  }

  // Whether `e` is `let x = v in b`, and not a local function.
  static bool isLocalValue(const Node &e) {
    return e.kind == NodeKind::LetIn && e.kids.size() >= 2 &&
           e.kids[0]->kind == NodeKind::Params && e.kids[0]->kids.empty();
  }

  // The `let` `e` with `proof` for its body.
  static NodePtr within(const Node &e, NodePtr proof) {
    NodePtr n = clone(e);
    n->kids.back() = std::move(proof);
    return n;
  }

  // The lemma calls and element assertions for `e`, an expression of f's
  // body that is not an `if`.
  void collect(const Node &e, std::vector<NodePtr> &out) {
    if (e.kind == NodeKind::Apply && e.kids[0]->kind == NodeKind::Name &&
        e.kids[0]->text == fn.text) {
      std::vector<NodePtr> args;
      for (size_t k = 1; k < e.kids.size(); ++k) {
        args.push_back(clone(*e.kids[k]));
        if (k - 1 == at) {
          if (e.kids[k]->kind != NodeKind::Name || e.kids[k]->text != xs) {
            diags.error(
                e.kids[k]->loc,
                cat("a spec function that says what it reads must pass '", xs,
                    "' itself to its recursive calls"));
            ok = false;
          }
          args.push_back(name(ys, e.loc));
        }
      }
      out.push_back(apply(name(lemma, e.loc), std::move(args), e.loc));
      for (size_t k = 1; k < e.kids.size(); ++k)
        collect(*e.kids[k], out);
      return;
    }
    // A call of another function that says what it reads of xs: its own frame
    // lemma, since its definition may be @opaque.
    if (e.kind == NodeKind::Apply && e.kids[0]->kind == NodeKind::Name) {
      auto g = framed.find(e.kids[0]->text);
      if (g != framed.end() && g->second + 1 < e.kids.size() &&
          e.kids[g->second + 1]->kind == NodeKind::Name &&
          e.kids[g->second + 1]->text == xs) {
        std::vector<NodePtr> args;
        for (size_t k = 1; k < e.kids.size(); ++k) {
          args.push_back(clone(*e.kids[k]));
          if (k - 1 == g->second)
            args.push_back(name(ys, e.loc));
        }
        out.push_back(apply(name(cat(g->first, "'frame"), e.loc),
                            std::move(args), e.loc));
      }
    }
    // An `if` inside an expression guards what its branches read.
    if (e.kind == NodeKind::If && e.kids.size() >= 3 && e.kids[2] &&
        e.kids[2]->kind != NodeKind::None) {
      std::vector<NodePtr> a, b;
      collect(*e.kids[1], a);
      collect(*e.kids[2], b);
      collect(*e.kids[0], out);
      guard(*e.kids[0], std::move(a), std::move(b), e.loc, out);
      return;
    }
    // So does the left of `&&`, `||` and `==>` what its right reads. Expansion
    // has made them calls of the prelude's functions by now.
    if (e.kind == NodeKind::Apply && e.kids.size() == 3 &&
        e.kids[0]->kind == NodeKind::Name && isPreludeGuard(e.kids[0]->text)) {
      std::vector<NodePtr> right, none;
      collect(*e.kids[2], right);
      collect(*e.kids[1], out);
      if (e.kids[0]->text == "or")
        std::swap(right, none);
      guard(*e.kids[1], std::move(right), std::move(none), e.loc, out);
      return;
    }
    // What a `let`'s body reads may be said in the name it binds (#2603).
    if (isLocalValue(e)) {
      std::vector<NodePtr> inner;
      collect(*e.kids[e.kids.size() - 2], out);
      collect(*e.kids.back(), inner);
      if (!inner.empty())
        out.push_back(within(e, sequence(std::move(inner), e.loc)));
      return;
    }
    // And what an arm reads, in the names its pattern binds.
    if (e.kind == NodeKind::Match) {
      collect(*e.kids[0], out);
      NodePtr same = clone(e);
      bool reads = false;
      for (size_t k = 1; k < e.kids.size(); ++k) {
        std::vector<NodePtr> arm;
        collect(*e.kids[k]->kids[1], arm);
        reads |= !arm.empty();
        same->kids[k]->kids[1] = sequence(std::move(arm), e.loc);
      }
      if (reads)
        out.push_back(std::move(same));
      return;
    }
    if (e.kind == NodeKind::Quantifier) {
      quantified(e, 0, out);
      return;
    }
    if (e.kind == NodeKind::Index && e.kids[0]->kind == NodeKind::Name &&
        e.kids[0]->text == xs && e.kids[1]->kind != NodeKind::Range) {
      NodePtr a = makeNode(NodeKind::Assert, e.loc);
      NodePtr l = makeNode(NodeKind::Index, e.loc);
      l->add(name(ys, e.loc));
      l->add(clone(*e.kids[1]));
      a->add(binary("=", std::move(l), clone(e), e.loc));
      out.push_back(std::move(a));
    }
    for (const NodePtr &k : e.kids)
      if (k)
        collect(*k, out);
  }

  // Whether the proof step `n` calls a lemma.
  static bool hasCall(const Node &n) {
    if (n.kind == NodeKind::Apply && n.kids[0]->kind == NodeKind::Name &&
        n.kids[0]->text.ends_with("'frame"))
      return true;
    return std::any_of(n.kids.begin(), n.kids.end(),
                       [](const NodePtr &k) { return k && hasCall(*k); });
  }

  // `forall (k in a .. b). p` from its binder `at` on: a loop over k that
  // proves p the same of both buffers for one k after another, since a lemma
  // call cannot stand under a binder.
  void quantified(const Node &e, size_t at, std::vector<NodePtr> &out) {
    if (at + 1 == e.kids.size()) {
      collect(*e.kids.back(), out);
      return;
    }
    const Node &binder = *e.kids[at];
    std::vector<NodePtr> inner;
    quantified(e, at + 1, inner);
    // Elements read under a binder need no help: the solver has that the
    // buffers agree at every index.
    if (std::none_of(inner.begin(), inner.end(),
                     [](const NodePtr &n) { return hasCall(*n); }))
      return;
    if (binder.kind != NodeKind::RangeBinder) {
      diags.error(binder.loc,
                  cat("a spec function that says what it reads must give '",
                      binder.text, "' a range, as in '", binder.text,
                      " in 0 .. n', where what it quantifies reads '", xs,
                      "'"));
      ok = false;
      return;
    }
    const Node &range = *binder.kids[0];
    collect(range, out);
    // For each k before this one, p is the same for all of the binders inside.
    const std::string before = cat(binder.text, "'before");
    NodePtr done = makeNode(NodeKind::RangeBinder, e.loc, before);
    NodePtr upTo = makeNode(NodeKind::Range, e.loc);
    upTo->add(clone(*range.kids[0]));
    upTo->add(name(binder.text, e.loc));
    done->add(std::move(upTo));
    NodePtr same = makeNode(NodeKind::Quantifier, e.loc, "forall");
    same->add(std::move(done));
    for (size_t k = at + 1; k + 1 < e.kids.size(); ++k)
      same->add(renamed(*e.kids[k], binder.text, before));
    NodePtr one = renamed(*e.kids.back(), binder.text, before);
    NodePtr other = renamed(*one, xs, ys);
    same->add(binary("=", std::move(one), std::move(other), e.loc));
    NodePtr invariant = makeNode(NodeKind::Invariant, e.loc);
    invariant->add(std::move(same));
    NodePtr annots = makeNode(NodeKind::LoopAnnots, e.loc);
    annots->add(std::move(invariant));
    NodePtr loop = makeNode(NodeKind::For, e.loc);
    loop->add(makeNode(NodeKind::PVar, e.loc, binder.text));
    loop->add(clone(range));
    loop->add(makeNode(NodeKind::None, e.loc));
    loop->add(std::move(annots));
    loop->add(sequence(std::move(inner), e.loc));
    out.push_back(std::move(loop));
  }

  NodePtr body(const Node &e) {
    if (e.kind == NodeKind::If && e.kids.size() >= 3 && e.kids[2] &&
        e.kids[2]->kind != NodeKind::None) {
      NodePtr n = makeNode(NodeKind::If, e.loc);
      n->add(clone(*e.kids[0]));
      n->add(body(*e.kids[1]));
      n->add(body(*e.kids[2]));
      // The condition reads too, before either branch.
      std::vector<NodePtr> first;
      collect(*e.kids[0], first);
      if (first.empty())
        return n;
      first.push_back(std::move(n));
      return sequence(std::move(first), e.loc);
    }
    std::vector<NodePtr> stmts;
    if (isLocalValue(e)) {
      collect(*e.kids[e.kids.size() - 2], stmts);
      stmts.push_back(within(e, body(*e.kids.back())));
      return sequence(std::move(stmts), e.loc);
    }
    collect(e, stmts);
    return sequence(std::move(stmts), e.loc);
  }
};

} // namespace frames

// The spec functions of the program that say which cells they read of a
// parameter, and that parameter's position. A name with several definitions
// is left out: which one a call means is not known here.
std::map<std::string, size_t> framedFunctions(const Node &program) {
  std::map<std::string, size_t> out;
  std::set<std::string> seen;
  for (const NodePtr &item : program.kids) {
    if (item->kind != NodeKind::LetItem || item->kids.size() < 4)
      continue;
    bool again = !seen.insert(item->text).second;
    if (again)
      out.erase(item->text);
    if (again || item->flags.find("spec") == std::string::npos)
      continue;
    for (const NodePtr &c : item->kids[2]->kids) {
      if (c->kind != NodeKind::Reads || c->kids[0]->kind != NodeKind::Index ||
          c->kids[0]->kids[0]->kind != NodeKind::Name)
        continue;
      const std::vector<NodePtr> &params = item->kids[0]->kids;
      for (size_t k = 0; k < params.size(); ++k)
        if (params[k]->text == c->kids[0]->kids[0]->text)
          out[item->text] = k;
    }
  }
  return out;
}

void addFrameLemmas(Node &program, Diagnostics &diags) {
  using namespace frames;
  const std::map<std::string, size_t> framed = framedFunctions(program);
  // The names a lemma's own may not take: the program's, and the lemmas'.
  std::set<std::string> items;
  for (const NodePtr &item : program.kids) {
    items.insert(item->text);
    if (item->kind == NodeKind::LetItem)
      items.insert(cat(item->text, "'frame"));
  }
  for (size_t i = 0; i < program.kids.size(); ++i) {
    const Node &fn = *program.kids[i];
    if (fn.kind != NodeKind::LetItem || fn.kids.size() < 4)
      continue;
    if (fn.flags.find("spec") == std::string::npos)
      continue;
    const Node &params = *fn.kids[0], &ret = *fn.kids[1];
    const Node &contracts = *fn.kids[2], &value = *fn.kids[3];
    const Node *reads = nullptr, *measure = nullptr;
    for (const NodePtr &c : contracts.kids) {
      if (c->kind == NodeKind::Reads)
        reads = c.get();
      if (c->kind == NodeKind::Decreases)
        measure = c.get();
    }
    if (!reads)
      continue;
    const Node &view = *reads->kids[0];
    bool byOwner = reads->kids.size() == 2;
    if (view.kind != NodeKind::Index || view.kids[0]->kind != NodeKind::Name ||
        (!byOwner && view.kids[1]->kind != NodeKind::Range) ||
        (byOwner && view.kids[1]->kind != NodeKind::Name))
      continue; // IRGen reports it
    // A name for the lemma alone, which the program may have taken: a spec
    // function `c` has the lemma `c'frame` (#2606).
    auto fresh = [&](std::string n) {
      while (items.contains(n) || spells(fn, n))
        n += '\'';
      return n;
    };
    Builder b{fn,
              view.kids[0]->text,
              fresh(cat(view.kids[0]->text, "'")),
              cat(fn.text, "'frame"),
              0,
              diags,
              framed};
    bool found = false;
    for (size_t k = 0; k < params.kids.size(); ++k)
      if (params.kids[k]->text == b.xs)
        b.at = k, found = true;
    if (!found)
      continue; // IRGen reports it
    SourceLoc l = reads->loc;
    NodePtr item = makeNode(NodeKind::LetItem, l, b.lemma);
    item->flags = "lemma";
    NodePtr ps = makeNode(NodeKind::Params, params.loc);
    for (size_t k = 0; k < params.kids.size(); ++k) {
      ps->add(clone(*params.kids[k]));
      if (k == b.at) {
        NodePtr p = clone(*params.kids[k]);
        p->text = b.ys;
        ps->add(std::move(p));
      }
    }
    item->add(std::move(ps));
    NodePtr r = makeNode(NodeKind::RetAnnot, ret.loc);
    NodePtr annot = makeNode(NodeKind::Annot, ret.loc);
    annot->add(makeNode(NodeKind::Modifiers, ret.loc));
    annot->add(makeNode(NodeKind::TypeName, ret.loc, "unit"));
    annot->add(makeNode(NodeKind::None, ret.loc));
    r->add(std::move(annot));
    r->add(makeNode(NodeKind::Attrs, ret.loc));
    item->add(std::move(r));
    NodePtr cs = makeNode(NodeKind::Contracts, contracts.loc);
    for (const NodePtr &c : contracts.kids)
      if (c->kind == NodeKind::Requires) {
        cs->add(clone(*c));
        cs->add(renamed(*c, b.xs, b.ys));
      }
    auto lenOf = [&](const std::string &x) {
      std::vector<NodePtr> a;
      a.push_back(name(x, l));
      return apply(name("len", l), std::move(a), l);
    };
    NodePtr sameLen = makeNode(NodeKind::Requires, l);
    sameLen->add(binary("=", lenOf(b.ys), lenOf(b.xs), l));
    cs->add(std::move(sameLen));
    // forall (c in a .. b). xs'.[c] = xs.[c], or with an owner,
    // forall (c in 0 .. len xs). owner.[c] = v ==> xs'.[c] = xs.[c]
    std::string c = fresh("c'frame");
    NodePtr q = makeNode(NodeKind::Quantifier, l, "forall");
    NodePtr binder = makeNode(NodeKind::RangeBinder, l, c);
    if (byOwner) {
      NodePtr r = makeNode(NodeKind::Range, l);
      r->add(makeNode(NodeKind::IntLit, l, "0"));
      r->add(lenOf(b.xs));
      binder->add(std::move(r));
    } else {
      binder->add(clone(*view.kids[1]));
    }
    q->add(std::move(binder));
    NodePtr lhs = makeNode(NodeKind::Index, l);
    lhs->add(name(b.ys, l));
    lhs->add(name(c, l));
    NodePtr rhs = makeNode(NodeKind::Index, l);
    rhs->add(name(b.xs, l));
    rhs->add(name(c, l));
    NodePtr agreeAt = binary("=", std::move(lhs), std::move(rhs), l);
    if (byOwner)
      agreeAt = binary("==>", renamed(*reads->kids[1], view.kids[1]->text, c),
                       std::move(agreeAt), l);
    q->add(std::move(agreeAt));
    NodePtr agree = makeNode(NodeKind::Requires, l);
    agree->add(std::move(q));
    cs->add(std::move(agree));
    auto call = [&](const std::string &x) {
      std::vector<NodePtr> a;
      for (const NodePtr &p : params.kids)
        a.push_back(name(p->text == b.xs ? x : p->text, l));
      return apply(name(fn.text, l), std::move(a), l);
    };
    NodePtr same = makeNode(NodeKind::Ensures, l);
    same->add(binary("=", call(b.ys), call(b.xs), l));
    cs->add(std::move(same));
    if (measure)
      cs->add(clone(*measure));
    // The lemma's proof is f's definition, which an opaque f keeps to itself.
    const std::vector<NodePtr> &attrs = ret.kids.back()->kids;
    bool opaque = std::any_of(attrs.begin(), attrs.end(), [](const NodePtr &a) {
      return a->text == "opaque";
    });
    if (opaque) {
      NodePtr with = makeNode(NodeKind::Reveal, l);
      with->flags = "clause";
      with->add(name(fn.text, l));
      cs->add(std::move(with));
    }
    item->add(std::move(cs));
    // An imported spec function's frame lemma was proved in its module, so
    // here it is an import: its contract, a fact at each use, and no body
    // to prove again.
    size_t from = fn.flags.find("from:");
    if (from != std::string::npos) {
      item->flags = cat("lemma import ", fn.flags.substr(from));
      item->add(makeNode(NodeKind::None, l));
    } else {
      item->add(b.body(value));
    }
    if (!b.ok)
      continue;
    program.kids.insert(program.kids.begin() + i + 1, std::move(item));
    ++i;
  }
}

// A function's parameter of function type is replaced by the function it is
// given, in a copy of the callee for each (ADR 0044). A lowering's text names
// the parameter, `$go`, so where `@lower` splices one the callee keeps it: it
// takes the function by reference (ADR 0071), an address (#2187).
void markSplicedFunctions(Node &program) {
  for (NodePtr &item : program.kids) {
    if (item->kind != NodeKind::LetItem || item->kids.size() < 4 ||
        item->kids[1]->kind != NodeKind::RetAnnot ||
        item->kids[1]->kids.size() < 2)
      continue;
    for (const NodePtr &a : item->kids[1]->kids[1]->kids) {
      if (a->text != "lower" || a->kids.size() != 1 ||
          a->kids[0]->kind != NodeKind::StringLit)
        continue;
      const std::string &text = a->kids[0]->text;
      for (NodePtr &p : item->kids[0]->kids) {
        if (p->kind != NodeKind::Param || !p->flags.empty())
          continue;
        const std::string splice = cat("$", p->text);
        for (size_t at = text.find(splice); at != std::string::npos;
             at = text.find(splice, at + 1)) {
          size_t end = at + splice.size();
          char c = end < text.size() ? text[end] : ' ';
          if (std::isalnum(static_cast<unsigned char>(c)) || c == '_' ||
              c == '\'')
            continue;
          p->flags = syntax::kByReference;
          break;
        }
      }
    }
  }
}

bool expand(Node &program, Diagnostics &diags, const Options &options) {
  size_t before = diags.errors().size();
  Expander(program, diags, options).run();
  if (diags.errors().size() == before) {
    addFrameLemmas(program, diags);
    markSplicedFunctions(program);
  }
  return diags.errors().size() == before;
}

}  // namespace pia::meta
