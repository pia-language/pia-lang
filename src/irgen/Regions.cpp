#include "irgen/Regions.h"

#include <algorithm>
#include <map>
#include <set>
#include <vector>

#include "support/Cat.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/ADT/StringRef.h"

namespace pia::irgen {

using syntax::Node;
using syntax::NodeKind;
using syntax::NodePtr;

namespace {

// The region of module state, which outlives every other (ADR 0120,
// section 3). It needs no parameter.
constexpr const char kProgram[] = "program";

// `(r : region)`: a parameter whose annotation is the word `region`.
bool isRegionAnnot(const Node &annot) {
  return annot.kind == NodeKind::Annot && annot.kids.size() > 1 &&
         annot.kids[0]->kind == NodeKind::Modifiers &&
         annot.kids[0]->text.empty() && annot.kids[0]->kids.empty() &&
         annot.kids[1]->kind == NodeKind::TypeName &&
         annot.kids[1]->text == "region";
}

bool isRegionParam(const Node &p) {
  if (p.kind == NodeKind::Param)
    return !p.kids.empty() && isRegionAnnot(*p.kids[0]);
  if (p.kind == NodeKind::LParam)
    return p.kids.size() > 1 && p.kids[0]->kind == NodeKind::PVar &&
           isRegionAnnot(*p.kids[1]);
  return false;
}

std::string paramName(const Node &p) {
  return p.kind == NodeKind::LParam ? p.kids[0]->text : p.text;
}

// Whether `n` says `borrowed(program)` anywhere.
bool lentFromProgram(const Node &n) {
  if (n.kind == NodeKind::Modifiers && !n.kids.empty() &&
      n.kids[0]->text == kProgram)
    return true;
  return std::any_of(n.kids.begin(), n.kids.end(),
                     [](const NodePtr &k) { return lentFromProgram(*k); });
}

// A generic type's parameters: which of them are regions.
struct Shape {
  std::vector<bool> region;
  // For a concept, which of its type parameters its values can carry
  // storage of its regions in (Eraser::conceptShapeOf); false at a region.
  std::vector<bool> holds;
  size_t regions() const {
    return std::count(region.begin(), region.end(), true);
  }
};

bool isGenericType(const Node &item) {
  if (item.kind != NodeKind::LetItem || item.kids.size() < 4 ||
      !item.kids[0]->kids.empty())
    return false;
  const Node &v = *item.kids[3];
  return v.kind == NodeKind::Lambda && !v.kids.empty() &&
         v.kids.back()->kind == NodeKind::TypeValue;
}

// `let meta C (t : type) (r : region) : concept = sig ... end`.
bool isConcept(const Node &item) {
  return item.kind == NodeKind::LetItem && item.kids.size() >= 4 &&
         item.kids[0]->kind == NodeKind::Params &&
         item.kids[3]->kind == NodeKind::Sig;
}

bool isFunction(const Node &item) {
  return item.kind == NodeKind::LetItem && item.kids.size() >= 4 &&
         item.kids[0]->kind == NodeKind::Params &&
         !item.kids[0]->kids.empty() && !isGenericType(item);
}

std::string join(const std::vector<std::string> &xs) {
  std::string out;
  for (const std::string &x : xs) out += (out.empty() ? "" : ",") + x;
  return out;
}

void addUnique(std::vector<std::string> &to, const std::string &x) {
  if (std::find(to.begin(), to.end(), x) == to.end()) to.push_back(x);
}

class Eraser {
 public:
  Eraser(syntax::Diagnostics &diags, RegionInfo &info)
      : diags_(diags), info_(info) {}

  void run(Node &program) {
    std::vector<Node *> items;
    for (NodePtr &item : program.kids) {
      if (item->kind == NodeKind::Adapter) {
        for (size_t i = 1; i < item->kids.size(); ++i)
          items.push_back(item->kids[i].get());
        continue;
      }
      items.push_back(item.get());
    }
    // First the generic types, whose shapes the rest need, including
    // those an interface shows.
    for (Node *item : items) {
      if (isGenericType(*item))
        shapeOf(item->text, *item->kids[3]);
      else if (isConcept(*item)) conceptShapeOf(*item);
      else if (item->kind == NodeKind::Interface)
        for (NodePtr &r : item->kids)
          if (isGenericSigType(*r))
            shapeOf(r->text, *r->kids[0]);
    }
    for (Node *item : items) {
      if (item->kind == NodeKind::Interface) {
        for (NodePtr &r : item->kids)
          if (r->kind == NodeKind::SigType)
            noteFields(r->text, *r);
      } else if (item->kind != NodeKind::LetItem || !isFunction(*item)) {
        noteFields(item->text, *item);
      }
    }
    for (Node *item : items) {
      if (item->kind == NodeKind::Interface) {
        eraseInInterface(*item);
      } else if (isGenericType(*item)) {
        eraseInType(item->text, item->kids[3], *item);
      } else if (isConcept(*item)) {
        eraseInConcept(*item);
      } else if (isFunction(*item)) {
        eraseInFunction(*item);
      } else {
        strip(*item, {});
      }
    }
  }

 private:
   void shapeOf(const std::string &name, const Node &value) {
     Shape s;
     for (size_t i = 0; i + 1 < value.kids.size(); ++i)
       s.region.push_back(isRegionParam(*value.kids[i]));
     if (s.regions())
       shapes_[name] = std::move(s);
   }

   // `let t = let (u : type) (r : region) => type ...` in an interface.
   static bool isGenericSigType(const Node &r) {
     if (r.kind != NodeKind::SigType || r.kids.empty())
       return false;
     const Node &v = *r.kids[0];
     return v.kind == NodeKind::Lambda && !v.kids.empty() &&
            v.kids.back()->kind == NodeKind::TypeValue;
   }

   // An interface shows types and signatures as the module defines them,
   // so they lose their regions the same way, and an interface's copy
   // still matches the definition's (ADR 0042, step 2).
   void eraseInInterface(Node &iface) {
     for (NodePtr &r : iface.kids) {
       if (isGenericSigType(*r)) {
         eraseInType(r->text, r->kids[0], *r);
       } else if (r->kind == NodeKind::SigVal && !r->kids.empty() &&
                  r->kids[0]->kids.size() > 1) {
         eraseInSignature(*r);
       } else {
         strip(*r, {});
       }
     }
   }

   // `let f : (t : type) -> (r : region) -> (m : inout bump t r) -> ...`:
   // the region domains go, a domain whose type mentions a region is
   // flagged with it, and `borrowed(r)` naming one is flagged "region", as
   // a function's own parameters are.
   void eraseInSignature(Node &sigVal) {
     std::vector<std::string> regions;
     NodePtr *slot = &sigVal.kids[0]->kids[1];
     while ((*slot)->kind == NodeKind::ArrowType && (*slot)->kids.size() == 2) {
       Node &dom = *(*slot)->kids[0];
       if (dom.kids.size() > 1 && dom.kids[1]->kind == NodeKind::TypeName &&
           dom.kids[1]->text == "region") {
         addUnique(regions, dom.text);
         NodePtr rest = std::move((*slot)->kids[1]);
         *slot = std::move(rest);
         continue;
       }
       slot = &(*slot)->kids[1];
     }
     Node *cur = sigVal.kids[0]->kids[1].get();
     bool program = true;
     for (const Node *d = cur; d->kind == NodeKind::ArrowType;
          d = d->kids[1].get())
       program &= d->kids[0]->text != kProgram;
     if (regions.empty() && !(program && namesProgram(sigVal))) {
       strip(sigVal, {});
       return;
     }
     auto isRegion = [&](const std::string &n) {
       return (program && n == kProgram) ||
              std::find(regions.begin(), regions.end(), n) != regions.end();
     };
     for (; cur->kind == NodeKind::ArrowType; cur = cur->kids[1].get()) {
       Node &dom = *cur->kids[0];
       // A spec parameter is erased, as in a definition: it keeps its
       // "spec" flag so the entry still matches the definition (ADR 0058).
       if (dom.flags == "spec")
         continue;
       std::vector<std::string> m;
       if (dom.kids.size() > 1)
         mentionsOf(*dom.kids[1], m);
       auto lent = [&](Node &lender) {
         if (!isRegion(lender.text))
           return;
         lender.flags = "region";
         addUnique(m, lender.text);
       };
       forEachLender(dom, lent);
       // The parameter's own, before `moved`.
       if (dom.kids[0]->text.compare(0, 14, "borrowed moved") == 0)
         lent(*dom.kids[0]->kids[0]);
       movedFrom(dom);
       // Kept after `keeps;`, as a definition's parameter is, so the
       // interface still says the parameter is `@keeps` (ADR 0103).
       if (!m.empty())
         dom.flags =
             (llvm::StringRef(dom.flags).starts_with("keeps") ? "keeps;" : "") +
             std::string("regions:") + join(m);
     }
     forEachLender(*cur, [&](Node &lender) {
       if (isRegion(lender.text))
         lender.flags = "region";
     });
     strip(sigVal, regions);
   }

   // A concept's shape: which parameters are regions, and which type
   // parameters its values can carry storage of those regions in. That is
   // one a requirement writes (`inout`, `out`), takes `mutable` or `moved`,
   // takes with `borrowed(r)`, or returns, or one an included concept's
   // requirements so take. A type parameter the requirements only read,
   // as `Make`'s borrowed key `b` that `make` copies from, can lend nothing
   // to the regions: its arguments stay out of them (#1454).
   void conceptShapeOf(Node &item) {
     Shape s;
     std::vector<std::string> typeParams;
     for (const NodePtr &p : item.kids[0]->kids)
       if (p->kind == NodeKind::Param) {
         s.region.push_back(isRegionParam(*p));
         typeParams.push_back(s.region.back() ? std::string() : p->text);
       }
     std::set<std::string> holding;
     auto hold = [&](const Node &type) {
       for (const std::string &t : typeParams)
         if (!t.empty() && namesAny(type, {t}))
           holding.insert(t);
     };
     for (const NodePtr &r : item.kids[3]->kids) {
       if (r->kind == NodeKind::SigInclude) {
         includeHolds(*r, holding);
         continue;
       }
       if (r->kind != NodeKind::SigVal || r->kids.empty() ||
           r->kids[0]->kids.size() < 2)
         continue;
       const Node *cur = r->kids[0]->kids[1].get();
       for (; cur->kind == NodeKind::ArrowType; cur = cur->kids[1].get()) {
         const Node &d = *cur->kids[0];
         if (d.flags == "spec" || d.kids.size() < 2)
           continue;
         if (!readOnly(d))
           hold(*d.kids[1]);
       }
       hold(*cur);
     }
     for (const std::string &t : typeParams)
       s.holds.push_back(!t.empty() && holding.count(t));
     conceptHolds_[item.text] = s;
     if (s.regions())
       concepts_[item.text] = std::move(s);
   }

   // Whether a requirement's parameter `d` only reads its argument: it is
   // taken plainly or `borrowed`, with no lender named.
   static bool readOnly(const Node &d) {
     llvm::StringRef mods = d.kids[0]->text;
     if (!mods.empty() && mods != "borrowed")
       return false;
     bool lends = false;
     forEachLender(const_cast<Node &>(d), [&](Node &) { lends = true; });
     return !lends;
   }

   // The type parameters that `include C a b` passes where C's values hold
   // storage of C's regions; all of them for a concept not seen yet.
   void includeHolds(const Node &inc, std::set<std::string> &holding) {
     std::vector<const Node *> args;
     args.reserve(inc.kids.size());
     for (const NodePtr &a : inc.kids)
       args.push_back(a.get());
     auto it = conceptHolds_.find(inc.text);
     auto all = [&] {
       for (const Node *a : args)
         if (a->kind == NodeKind::TypeName || a->kind == NodeKind::Name)
           holding.insert(a->text);
     };
     if (it == conceptHolds_.end()) {
       all();
       return;
     }
     const Shape &c = it->second;
     // The regions may be passed or left out, as in `include (Freeing a
     // u8)` within a concept over the same region.
     std::vector<bool> holds;
     for (size_t i = 0; i < c.region.size(); ++i)
       if (args.size() == c.region.size() || !c.region[i])
         holds.push_back(!c.region[i] && c.holds[i]);
     if (holds.size() != args.size()) {
       all();
       return;
     }
     // A concept with no regions lends to none of this one's.
     if (!c.regions())
       return;
     for (size_t i = 0; i < args.size(); ++i)
       if (holds[i] && (args[i]->kind == NodeKind::TypeName ||
                        args[i]->kind == NodeKind::Name))
         holding.insert(args[i]->text);
   }

  // A concept's regions are where the values of its types borrow from: a
  // requirement's parameter whose type mentions one of the concept's type
  // parameters is in every region of the concept, and `borrowed(r)` in a
  // requirement names one of them.
  void eraseInConcept(Node &item) {
    Node &params = *item.kids[0];
    std::vector<std::string> typeParams;
    for (const NodePtr &p : params.kids)
      if (p->kind == NodeKind::Param && !p->kids.empty() &&
          p->kids[0]->kind == NodeKind::Annot &&
          p->kids[0]->kids[1]->kind == NodeKind::TypeKind)
        typeParams.push_back(p->text);
    std::vector<std::string> regions =
        takeRegions(params, 0, params.kids.size());
    if (regions.empty()) {
      strip(item, {});
      return;
    }
    std::vector<std::string> holding;
    if (auto c = concepts_.find(item.text); c != concepts_.end()) {
      size_t i = 0;
      for (const NodePtr &p : params.kids)
        if (p->kind == NodeKind::Param && i < c->second.holds.size())
          if (c->second.holds[i++])
            holding.push_back(p->text);
    } else {
      holding = typeParams;
    }
    for (NodePtr &r : item.kids[3]->kids) {
      if (r->kind != NodeKind::SigVal || r->kids.empty()) continue;
      Node *cur = r->kids[0]->kids.size() > 1 ? r->kids[0]->kids[1].get()
                                              : nullptr;
      bool any = false;
      for (; cur && cur->kind == NodeKind::ArrowType;
           cur = cur->kids[1].get()) {
        Node &d = *cur->kids[0];
        // A spec parameter is erased and keeps its flag (ADR 0058).
        if (d.flags == "spec")
          continue;
        if (d.kids.size() > 1 && namesAny(*d.kids[1], holding)) {
          d.flags = cat("regions:", join(regions));
          any = true;
        } else if (d.kids.size() > 1 && namesAny(*d.kids[1], typeParams)) {
          // Of type parameters the requirements only read: an instance
          // whose parameter is in a region does not meet it (#1454).
          d.flags = "unlent";
        }
      }
      forEachLender(*r->kids[0], [&](Node &lender) {
        if (std::find(regions.begin(), regions.end(), lender.text) ==
            regions.end())
          return;
        lender.flags = "region";
        if (!any)
          diags_.error(lender.loc,
                       cat("'borrowed(", lender.text, ")': no parameter of '",
                           r->text, "' has a type of '", item.text,
                           "', so nothing can lend from the region '",
                           lender.text, "'"));
      });
    }
    strip(item, regions);
  }

  static bool namesAny(const Node &n, const std::vector<std::string> &names) {
    if (n.kind == NodeKind::TypeName &&
        std::find(names.begin(), names.end(), n.text) != names.end())
      return true;
    for (const NodePtr &k : n.kids)
      if (namesAny(*k, names)) return true;
    return false;
  }

  // Removes the region parameters of `params`, from `first` on, and
  // returns their names.
  std::vector<std::string> takeRegions(Node &params, size_t first,
                                       size_t end) {
    std::vector<std::string> names, others;
    for (size_t i = first; i < end; ++i) {
      const Node &p = *params.kids[i];
      if (isRegionParam(p)) {
        if (std::find(names.begin(), names.end(), paramName(p)) !=
            names.end())
          diags_.error(
              p.loc, cat("the region '", paramName(p), "' is declared twice"));
        names.push_back(paramName(p));
      } else if (p.kind == NodeKind::Param || p.kind == NodeKind::LParam) {
        others.push_back(paramName(p));
      }
    }
    for (size_t i = first; i < end; ++i) {
      const Node &p = *params.kids[i];
      if (isRegionParam(p) &&
          std::find(others.begin(), others.end(), paramName(p)) !=
              others.end())
        diags_.error(p.loc, cat("the region '", paramName(p),
                                "' has the name of another parameter"));
    }
    auto &k = params.kids;
    k.erase(std::remove_if(k.begin() + first, k.begin() + end,
                           [](const NodePtr &p) { return isRegionParam(*p); }),
            k.begin() + end);
    return names;
  }

  // A generic type's definition, `slot` in `item`: a type item's value,
  // or an interface's copy of it.
  void eraseInType(const std::string &name, NodePtr &slot, Node &item) {
    Node &value = *slot;
    std::vector<std::string> regions =
        takeRegions(value, 0, value.kids.size() - 1);
    if (regions.empty()) {
      strip(item, {});
      return;
    }
    Node &tv = *value.kids.back();
    // Fields `borrowed(r) mutable [t]` borrow from the region: a value of
    // the type may hold a loan.
    if (!tv.kids.empty() && tv.kids[0]->kind == NodeKind::RecordType)
      for (NodePtr &f : tv.kids[0]->kids) {
        if (f->kids.empty() || f->kids[0]->kind != NodeKind::Annot) continue;
        Node &mods = *f->kids[0]->kids[0];
        if (mods.kids.empty()) continue;
        const std::string &lender = mods.kids[0]->text;
        if (std::find(regions.begin(), regions.end(), lender) ==
            regions.end()) {
          diags_.error(mods.kids[0]->loc,
                       cat("'borrowed(", lender,
                           ")' on a field names a region "
                           "parameter of its type, and '",
                           name, "' has no region '", lender, "'"));
          continue;
        }
        llvm::SmallVector<llvm::StringRef> words;
        llvm::StringRef(mods.text).split(words, ' ', -1, false);
        bool ok = true;
        for (llvm::StringRef w : words)
          ok &= w == "borrowed" || w == "mutable";
        if (!ok) {
          diags_.error(f->loc, cat("a field that borrows from a region may be "
                                   "'borrowed(",
                                   lender, ")' or 'borrowed(", lender,
                                   ") mutable', and nothing else"));
          continue;
        }
        info_.lentFields.insert(cat(name, ".", f->text));
        if (!llvm::is_contained(words, "mutable"))
          info_.readFields.insert(cat(name, ".", f->text));
        mods.text.clear();
        mods.kids.clear();
      }
    // A type of regions only is a plain type.
    if (value.kids.size() == 1) {
      NodePtr tvp = std::move(value.kids.back());
      slot = std::move(tvp);
    }
    strip(item, regions);
  }

  void eraseInFunction(Node &item) {
    Node &params = *item.kids[0];
    std::vector<std::string> regions =
        takeRegions(params, 0, params.kids.size());
    // `program` is a region of every function, unless a parameter has its
    // name: what a parameter or the result says of it is checked too (#1941).
    const bool program =
        std::none_of(params.kids.begin(), params.kids.end(),
                     [](const NodePtr &p) { return p->text == kProgram; });
    if (regions.empty() && !(program && namesProgram(item))) {
      strip(item, {});
      return;
    }
    auto isRegion = [&](const std::string &n) {
      return (program && n == kProgram) ||
             std::find(regions.begin(), regions.end(), n) != regions.end();
    };
    // A type parameter constrained by a concept with regions, as `a` in
    // `(a : type where Allocator a t r)`, is in those regions, as the
    // concept's requirements are (conceptShapeOf).
    std::map<std::string, std::vector<std::string>> constrained;
    for (NodePtr &p : params.kids)
      if (p->kind == NodeKind::Param)
        constraintRegions(*p, constrained);
    // Only the function's own type parameters: the `u8` of `Freeing a u8
    // r` is a type, not a parameter, so `(w : [u8])` is in no region
    // (#1454).
    for (auto it = constrained.begin(); it != constrained.end();)
      it = llvm::any_of(params.kids,
                        [&](const NodePtr &p) {
                          return p->kind == NodeKind::Param &&
                                 p->text == it->first;
                        })
               ? std::next(it)
               : constrained.erase(it);
    // Which regions each parameter's type mentions, before the arguments
    // go.
    std::map<std::string, std::vector<std::string>> mentions;
    for (NodePtr &p : params.kids) {
      if (p->kind != NodeKind::Param || p->kids.empty()) continue;
      std::vector<std::string> m;
      mentionsOf(*p->kids[0], m);
      typeNamesIn(*p->kids[0], [&](const std::string &t) {
        if (auto c = constrained.find(t); c != constrained.end())
          for (const std::string &r : c->second)
            addUnique(m, r);
      });
      mentions[p->text] = m;
    }
    auto from = [&](const std::string &r) {
      std::vector<std::string> out;
      for (NodePtr &p : params.kids)
        if (p->kind == NodeKind::Param) {
          const auto &m = mentions[p->text];
          if (std::find(m.begin(), m.end(), r) != m.end())
            out.push_back(p->text);
        }
      return out;
    };
    // `borrowed(r)` on a parameter or in the result.
    auto markLenders = [&](Node &annot, std::vector<std::string> &m) {
      forEachLender(annot, [&](Node &lender) {
        if (!isRegion(lender.text)) return;
        lender.flags = "region";
        addUnique(m, lender.text);
        if (lender.text != kProgram && from(lender.text).empty())
          diags_.error(lender.loc, cat("'borrowed(", lender.text,
                                       ")': no parameter of '", item.text,
                                       "' has a type that mentions the "
                                       "region '",
                                       lender.text,
                                       "', so nothing can "
                                       "lend from it"));
      });
    };
    for (NodePtr &p : params.kids) {
      if (p->kind != NodeKind::Param || p->kids.empty()) continue;
      // A spec parameter is erased, so it holds no loan and lends none;
      // its flag must stay "spec", or code could read it (ADR 0058).
      if (p->flags == "spec")
        continue;
      std::vector<std::string> m = mentions[p->text];
      markLenders(*p->kids[0], m);
      movedFrom(*p->kids[0]);
      // `@keeps` stays in front of the regions (ADR 0103).
      if (!m.empty())
        p->flags =
            (llvm::StringRef(p->flags).starts_with("keeps") ? "keeps;" : "") +
            std::string("regions:") + join(m);
    }
    Node &ret = *item.kids[1];
    if (ret.kind == NodeKind::RetAnnot && !ret.kids.empty()) {
      std::vector<std::string> m;
      mentionsOf(*ret.kids[0], m);
      markLenders(*ret.kids[0], m);
      if (!m.empty())
        ret.flags = cat("regions:", join(m));
    }
    strip(item, regions);
  }

  template <typename F>
  static void forEachLender(Node &n, F f) {
    if (n.kind == NodeKind::Annot && !n.kids.empty() &&
        n.kids[0]->kind == NodeKind::Modifiers && !n.kids[0]->kids.empty())
      f(*n.kids[0]->kids[0]);
    for (NodePtr &k : n.kids) forEachLender(*k, f);
  }

  // The regions each type argument of a constraint `C a t r` in `n` is
  // in, for a concept `C` with regions.
  void constraintRegions(const Node &n,
                         std::map<std::string, std::vector<std::string>> &out) {
    if (n.kind == NodeKind::Apply && !n.kids.empty() &&
        n.kids[0]->kind == NodeKind::Name)
      if (auto s = concepts_.find(n.kids[0]->text);
          s != concepts_.end() &&
          n.kids.size() - 1 == s->second.region.size()) {
        const Shape &shape = s->second;
        std::vector<std::string> regions;
        for (size_t i = 0; i < shape.region.size(); ++i)
          if (shape.region[i])
            regions.push_back(n.kids[i + 1]->text);
        for (size_t i = 0; i < shape.region.size(); ++i)
          if (!shape.region[i] && shape.holds[i])
            for (const std::string &r : regions)
              addUnique(out[n.kids[i + 1]->text], r);
      }
    for (const NodePtr &k : n.kids)
      constraintRegions(*k, out);
  }

  template <typename F> static void typeNamesIn(const Node &n, F f) {
    if (n.kind == NodeKind::TypeName)
      f(n.text);
    for (const NodePtr &k : n.kids)
      typeNamesIn(*k, f);
  }

  // Which regions the fields of the record type `name`, defined in `n`, are
  // in.
  void noteFields(const std::string &name, const Node &n) {
    if (n.kind != NodeKind::RecordType) {
      for (const NodePtr &k : n.kids)
        noteFields(name, *k);
      return;
    }
    for (const NodePtr &f : n.kids) {
      std::vector<std::string> m;
      mentionsOf(*f, m);
      if (m.empty())
        continue;
      const bool program = m.size() == 1 && m[0] == kProgram;
      (program ? info_.programFields : info_.regionFields)
          .insert(cat(name, ".", f->text));
    }
  }

  // Whether a type or a lender in the function or signature `n` names the
  // region `program`. Its body says nothing of its own.
  bool namesProgram(Node &n) {
    std::vector<std::string> m;
    const size_t kids = n.kind == NodeKind::LetItem ? 2 : n.kids.size();
    for (size_t i = 0; i < kids; ++i) {
      if (lentFromProgram(*n.kids[i]))
        return true;
      mentionsOf(*n.kids[i], m);
    }
    return llvm::is_contained(m, kProgram);
  }

  // `(x : borrowed(r) moved t)` is a `moved` parameter in the region `r`,
  // which its flags say by now.
  static void movedFrom(Node &annot) {
    Node &mods = *annot.kids[0];
    if (mods.kids.empty() || mods.kids[0]->flags != "region" ||
        !llvm::StringRef(mods.text).consume_front("borrowed moved"))
      return;
    mods.text = mods.text.substr(std::string("borrowed ").size());
    mods.kids.clear();
  }

  // The regions that the type applications in `n` pass.
  void mentionsOf(const Node &n, std::vector<std::string> &out) {
    if (n.kind == NodeKind::TypeApp && !n.kids.empty() &&
        n.kids[0]->kind == NodeKind::TypeName)
      if (auto s = shapes_.find(n.kids[0]->text);
          s != shapes_.end() && n.kids.size() - 1 == s->second.region.size())
        for (size_t i = 0; i < s->second.region.size(); ++i)
          if (s->second.region[i] && n.kids[i + 1]->kind == NodeKind::TypeName)
            addUnique(out, n.kids[i + 1]->text);
    for (const NodePtr &k : n.kids) mentionsOf(*k, out);
  }

  // Whether `name` is a region here: a region parameter in `scope`, or
  // `program`, the region of module state, which outlives every other
  // (ADR 0120, section 3).
  static bool inScope(const std::string &name,
                      const std::vector<std::string> &scope) {
    return name == kProgram ||
           std::find(scope.begin(), scope.end(), name) != scope.end();
  }

  // Removes the region arguments of type applications in `n`, and of
  // constraints such as `Allocator a t r`.
  void strip(Node &n, const std::vector<std::string> &scope) {
    if (n.kind == NodeKind::Apply && !n.kids.empty() &&
        n.kids[0]->kind == NodeKind::Name)
      if (auto s = concepts_.find(n.kids[0]->text); s != concepts_.end() &&
          n.kids.size() - 1 == s->second.region.size())
        for (size_t i = s->second.region.size(); i-- > 0;) {
          if (!s->second.region[i]) continue;
          const Node &a = *n.kids[i + 1];
          if ((a.kind != NodeKind::Name && a.kind != NodeKind::TypeName) ||
              !inScope(a.text, scope))
            diags_.error(a.loc, cat("'", n.kids[0]->text,
                                    "' takes a region "
                                    "here, and this is not one: name a region "
                                    "parameter, as in '(r : region)'"));
          n.kids.erase(n.kids.begin() + i + 1);
        }
    // A type application inside a constraint, `Freeing a (string r) r`,
    // is an expression there: its region arguments go as a TypeApp's do,
    // when each names a region in scope (#1499).
    if (n.kind == NodeKind::Apply && !n.kids.empty() &&
        n.kids[0]->kind == NodeKind::Name)
      if (auto s = shapes_.find(n.kids[0]->text);
          s != shapes_.end() && n.kids.size() - 1 == s->second.region.size() &&
          !concepts_.count(n.kids[0]->text)) {
        const Shape &shape = s->second;
        bool regions = true;
        for (size_t i = 0; i < shape.region.size(); ++i)
          if (shape.region[i] && ((n.kids[i + 1]->kind != NodeKind::Name &&
                                   n.kids[i + 1]->kind != NodeKind::TypeName) ||
                                  !inScope(n.kids[i + 1]->text, scope)))
            regions = false;
        if (regions && llvm::is_contained(shape.region, true)) {
          for (size_t i = shape.region.size(); i-- > 0;)
            if (shape.region[i])
              n.kids.erase(n.kids.begin() + i + 1);
          if (n.kids.size() == 1) {
            NodePtr head = std::move(n.kids[0]);
            n = std::move(*head);
            return;
          }
        }
      }
    if (n.kind == NodeKind::TypeApp && !n.kids.empty() &&
        n.kids[0]->kind == NodeKind::TypeName)
      if (auto s = shapes_.find(n.kids[0]->text); s != shapes_.end()) {
        const Shape &shape = s->second;
        size_t given = n.kids.size() - 1;
        if (given == shape.region.size()) {
          for (size_t i = shape.region.size(); i-- > 0;) {
            if (!shape.region[i]) continue;
            const Node &a = *n.kids[i + 1];
            if (a.kind != NodeKind::TypeName || !inScope(a.text, scope))
              diags_.error(
                  a.loc, cat("'", n.kids[0]->text,
                             "' takes a region here, "
                             "and this is not one: name a region parameter, "
                             "as in '(r : region)', or leave the regions out"));
            n.kids.erase(n.kids.begin() + i + 1);
          }
          if (n.kids.size() == 1) {
            NodePtr head = std::move(n.kids[0]);
            n = std::move(*head);
            return;
          }
        }
      }
    for (NodePtr &k : n.kids) strip(*k, scope);
  }

  syntax::Diagnostics &diags_;
  RegionInfo &info_;
  std::map<std::string, Shape> shapes_;
  std::map<std::string, Shape> concepts_;
  // Every concept's shape, with regions or not, for `include`.
  std::map<std::string, Shape> conceptHolds_;
};

bool anyRegion(const Node &n) {
  if (isRegionParam(n)) return true;
  for (const NodePtr &k : n.kids)
    if (anyRegion(*k)) return true;
  return false;
}

}  // namespace

bool hasRegions(const Node &program) {
  return anyRegion(program) || lentFromProgram(program);
}

void eraseRegions(Node &program, syntax::Diagnostics &diags,
                  RegionInfo &info) {
  Eraser(diags, info).run(program);
}

}  // namespace pia::irgen
