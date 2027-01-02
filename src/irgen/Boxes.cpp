#include "irgen/Boxes.h"

#include <algorithm>
#include <cctype>
#include <functional>
#include <map>
#include <set>
#include <tuple>
#include <vector>

#include "sema/State.h"
#include "support/Cat.h"
#include "syntax/Compilation.h"
#include "syntax/Interfaces.h"
#include "syntax/Lexer.h"
#include "syntax/Parser.h"

namespace pia::irgen {

namespace {

using syntax::Node;
using syntax::NodeKind;
using syntax::NodePtr;
using syntax::Token;
using K = syntax::TokenKind;

// By requirement name, for the stubs flagged "box_uncallable"; the
// program is cloned after this pass, so the flag travels and the name
// finds the reason.
std::map<std::string, std::string> &uncallable() {
  struct Notes {
    std::map<std::string, std::string> reasons;
  };
  return syntax::Compilation::current().notes<Notes>().reasons;
}

// By function name, for the functions flagged "box_op", whose bodies are a
// box's own ops; like uncallable(), it outlives the program's clone.
std::map<std::string, BoxOp> &boxOps() {
  struct Notes {
    std::map<std::string, BoxOp> ops;
  };
  return syntax::Compilation::current().notes<Notes>().ops;
}

// The generic type items whose first parameter is `@unsized`.
std::set<std::string> unsizedTypes(const Node &program) {
  std::set<std::string> out;
  for (const NodePtr &item : program.kids)
    if (item->kind == NodeKind::LetItem && item->kids.size() > 3 &&
        item->kids[3]->kind == NodeKind::Lambda &&
        !item->kids[3]->kids.empty() &&
        item->kids[3]->kids[0]->kind == NodeKind::LParam &&
        item->kids[3]->kids[0]->flags == "unsized")
      out.insert(item->text);
  return out;
}

std::map<std::string, const Node *> concepts(const Node &program) {
  std::map<std::string, const Node *> out;
  for (const NodePtr &item : program.kids)
    if (syntax::isConceptItem(*item)) out[item->text] = item.get();
  return out;
}

// A concept's or a type's name as part of an identifier.
std::string mangle(const std::string &c) {
  std::string out;
  for (char ch : c) out += (ch == '.' ? '_' : ch);
  return out;
}

// The name `view e` is spelled by in identifiers: `e` with every
// character that cannot be in one made `_`.
std::string identOf(const std::string &text) {
  std::string out;
  for (char ch : text)
    out += std::isalnum(static_cast<unsigned char>(ch)) ? ch : '_';
  while (!out.empty() && out.back() == '_')
    out.pop_back();
  while (!out.empty() && out.front() == '_')
    out.erase(out.begin());
  return out;
}

// The concept `view e` boxes (ADR 0105, views as boxes).
const char *const kViewConcept = "Pia.Range.View";

// How generated source names the concept `c`, or a type in a `where`'s
// expression. An imported one is `M.C`, which the parser would read as a
// field of `M`, so it is spelled as one identifier and named back by
// renameConcept once parsed.
std::string conceptRef(const std::string &c) {
  return c.find('.') == std::string::npos ? c : cat("pia_concept_", mangle(c));
}

void renameConcept(Node &n, const std::string &c) {
  if ((n.kind == NodeKind::Name || n.kind == NodeKind::TypeName) &&
      n.text == conceptRef(c))
    n.text = c;
  for (NodePtr &k : n.kids)
    renameConcept(*k, c);
}

// The text of a type as written, for the types requirements use.
std::string typeText(const Node &t, std::string *why) {
  switch (t.kind) {
    case NodeKind::TypeName:
      return t.text;
    case NodeKind::UnitType:
      return "unit";
    case NodeKind::SliceType:
      return cat("[", typeText(*t.kids[0], why), "]");
    case NodeKind::ArrayType:
      return cat("[", typeText(*t.kids[0], why), "; ", t.kids[1]->text, "]");
    case NodeKind::TypeApp: {
      // A tuple type is spelled as written, `(u8, u16)` (ADR 0112).
      if (t.flags.empty() && !t.kids.empty() &&
          t.kids[0]->kind == NodeKind::TypeName &&
          t.kids[0]->text.rfind("__pia_tuple", 0) == 0) {
        std::string out = "(";
        for (size_t i = 1; i < t.kids.size(); ++i)
          out += (i > 1 ? ", " : "") + typeText(*t.kids[i], why);
        return cat(out, ")");
      }
      std::string out = "(";
      for (size_t i = 0; i < t.kids.size(); ++i)
        out += (i ? " " : "") + typeText(*t.kids[i], why);
      return cat(out, ")");
    }
    case NodeKind::Annot:
      return typeText(*t.kids[1], why);
    default:
      if (why) *why = "a requirement's type that boxes cannot spell yet";
      return "unit";
  }
}

bool mentionsName(const Node &n, const std::string &name) {
  if ((n.kind == NodeKind::TypeName || n.kind == NodeKind::Name) &&
      n.text == name)
    return true;
  for (const NodePtr &k : n.kids)
    if (mentionsName(*k, name)) return true;
  return false;
}

struct Param {
  std::string name, type, mods;
  bool receiver = false;
};

struct Requirement {
  std::string name;
  std::vector<Param> params;
  std::string result;
  std::vector<const Node *> contracts;
  std::string why;  // not empty: it cannot be called through a box
  // It returns unit or writes an argument, so its call is no function of
  // the box in the theory: a call gives its `ensures`, and no more.
  bool effect = false;
};

// Whether `mods`, a parameter's modifiers as written, has `word`.
bool hasWord(const std::string &mods, const std::string &word) {
  size_t at = 0;
  while ((at = mods.find(word, at)) != std::string::npos) {
    bool start = at == 0 || mods[at - 1] == ' ';
    bool end = at + word.size() == mods.size() || mods[at + word.size()] == ' ';
    if (start && end)
      return true;
    at += word.size();
  }
  return false;
}

// An argument's modifiers as a call through a box repeats them, with a
// space after. A loan's region is the requirement's own, so a parameter
// lent for one is taken plainly.
std::string argMods(const Param &p) {
  if (p.mods.empty() || p.mods.find('(') != std::string::npos)
    return "";
  return cat(p.mods, " ");
}

struct Law {
  std::string name, param;
  std::vector<const Node *> contracts;
};

// Whether `q` is the concept's word on how its types are dropped, `let
// drop : (x : moved t) -> unit`.
bool isDropRequirement(const Requirement &q) {
  return q.name == "drop" && q.params.size() == 1 && q.params[0].receiver &&
         q.params[0].mods == "moved" && q.result == "unit";
}

// Rewrites a contract's tokens: names in `rename` become their
// replacement, so the text can move to another place.
struct Text {
  std::string_view source;
  std::vector<Token> tokens;

  // The contract `c`, up to `end`, with names renamed.
  std::string contract(const Node &c, uint32_t end,
                       const std::map<std::string, std::string> &rename) {
    std::string out;
    for (const Token &t : tokens) {
      if (t.loc.offset < c.loc.offset) continue;
      if (t.loc.offset >= end || t.kind == K::Eof) break;
      if (t.kind == K::Sep) continue;
      std::string word(t.text);
      if (t.kind == K::Ident)
        if (auto it = rename.find(word); it != rename.end()) word = it->second;
      out += (out.empty() ? "" : " ") + word;
    }
    return out;
  }

  // Where the item that holds `n` ends: the next token `end` or `let`.
  uint32_t endAfter(uint32_t start) {
    for (const Token &t : tokens)
      if (t.loc.offset > start && (t.kind == K::End || t.kind == K::Let))
        return t.loc.offset;
    return static_cast<uint32_t>(source.size());
  }
};

// The end of each contract in `cs`: the next one's start, or the item's.
std::vector<uint32_t> contractEnds(const std::vector<const Node *> &cs,
                                   Text &text) {
  std::vector<uint32_t> out;
  for (size_t i = 0; i < cs.size(); ++i)
    out.push_back(i + 1 < cs.size() ? cs[i + 1]->loc.offset
                                    : text.endAfter(cs[i]->loc.offset));
  return out;
}

// Whether the clause `c` goes where a call's clauses of kind `kind` do: what
// it tells is read at entry, as what it requires is.
bool isOf(const Node &c, NodeKind kind) {
  return c.kind == kind ||
         (kind == NodeKind::Requires && c.kind == NodeKind::Tells);
}

// What a requirement's bounds say of a call through a box: those on the
// stack and the event counters. A bound on a function of the concept's
// module counts nothing a box's caller names.
std::string boxCosts(const std::vector<const Node *> &cs, Text &text,
                     const std::map<std::string, std::string> &rename) {
  std::string out;
  std::vector<uint32_t> ends = contractEnds(cs, text);
  for (size_t i = 0; i < cs.size(); ++i)
    if (cs[i]->kind == NodeKind::Costs &&
        (cs[i]->text == "stack" || cs[i]->text == "calls" ||
         cs[i]->text == "iterations"))
      out += cat("\n  ", text.contract(*cs[i], ends[i], rename));
  return out;
}

// The allocator `make` boxes through (ADR 0046, the 2026-11-30
// amendment), as the program names it: `heap` and `oom` defined here, or
// Pia.Mem.Alloc's when the program imports it and calls `make`. Empty when
// it has neither, and then there is no `make`.
struct LeaseNames {
  std::string heap, oom;
};

LeaseNames leaseNames(const Node &program) {
  // An import is resolved by now: its definitions are in the program by
  // their full names (#2521).
  LeaseNames library{"Pia.Mem.Alloc.heap", "Pia.Mem.Alloc.oom"};
  bool heap = false, oom = false, imported = false, makes = false;
  for (const NodePtr &item : program.kids) {
    heap |= item->text == "heap";
    oom |= item->text == "oom";
    imported |= item->text == library.heap;
    makes |= mentionsName(*item, "make");
  }
  if (heap && oom)
    return {"heap", "oom"};
  // A box that `make` may put in a block owns it, so it is not copied. A
  // program that imports the allocators for something else keeps boxes it
  // may copy.
  if (imported && makes)
    return library;
  return {};
}

// How the program names Pia.Mem.Alloc's `oom`, which `widen` of a view
// that spills to the heap returns (ADR 0105, views as boxes): as `lease`
// does, or by its full name once the import's definitions are in the
// program. Empty when it has none.
std::string viewOom(const Node &program, const LeaseNames &lease) {
  if (!lease.oom.empty())
    return lease.oom;
  for (const NodePtr &item : program.kids)
    if (item->text == "Pia.Mem.Alloc.oom")
      return item->text;
  return "";
}

// Whether the program imports Pia.Mem.Shared, Pia.Mem.Pool and
// Pia.Mem.Alloc: a box over a concept is then also made in a shared
// allocator (ADR 0120, step 9), as `box_in C a r`. Their names, by their
// full paths; empty otherwise.
struct SharedNames {
  std::string shared, pool, alloc;
};

SharedNames sharedNames(const Node &program) {
  // An import's definitions are in the program by their full names.
  bool shared = false, pool = false, alloc = false;
  for (const NodePtr &item : program.kids) {
    shared |= item->text == "Pia.Mem.Shared.block_in";
    pool |= item->text == "Pia.Mem.Pool.Lease";
    alloc |= item->text == "Pia.Mem.Alloc.oom";
  }
  if (!shared || !pool || !alloc)
    return {};
  return {"Pia.Mem.Shared", "Pia.Mem.Pool", "Pia.Mem.Alloc"};
}

// Whether boxes over the concept `c` may come from another module or go to
// one: whether this program imports the concept or its interface lists it.
// An interface that shows a box but not its concept is for C alone, since
// no importer can name the box's type.
bool crossesModules(const Node &program, const std::string &c) {
  if (c.find('.') != std::string::npos)
    return true;
  for (const NodePtr &item : program.kids)
    if (item->kind == NodeKind::Interface)
      for (const NodePtr &k : item->kids)
        if (k->text == c)
          return true;
  return false;
}

// The items that make `box_in C a r`, a box over the concept made in a
// shared allocator (Pia.Mem.Shared, ADR 0120 step 9): the box, whose
// object is laid out in a block of the allocator's words, and the
// `box_in` that holds that block and gives it back through the
// allocator's cell. It is borrowed from the cell's region, so it cannot
// outlive the allocator, and `@linear`, so `drop_in` gives every block
// back. `make_in` makes one, each requirement is forwarded to its box,
// and `x.b` lends the box to anything else that takes one.
// Appends each piece to `out` in turn.
template <typename... Pieces>
void append(std::string &out, const Pieces &...pieces) {
  (out.append(pieces), ...);
}

std::string sharedSource(
    const std::string &boxType, const std::string &theory,
    const std::string &cref, const std::vector<std::string> *closed,
    const std::set<std::string> &drops,
    const std::vector<const Requirement *> &callable,
    std::map<std::string, BoxOp> &ops, int words, const SharedNames &sh,
    const std::function<std::string(const Requirement &, const std::string &,
                                    NodeKind)> &clauses) {
  const std::string held = cat("box_in_", boxType.substr(4));
  std::string lease = conceptRef(cat(sh.pool, ".Lease"));
  lease += " a u64 r";
  const std::string freeBlock = conceptRef(cat(sh.shared, ".free_block"));
  const std::string blockIn = conceptRef(cat(sh.shared, ".block_in"));
  std::string src;
  append(src, "let ", held,
         " = let (a : type) (r : region) => type { b : ", boxType,
         "; h : ", sh.shared, ".box_in u64 a r } @linear\n\n");
  std::string makerArgs;
  append(makerArgs, " (c : inout mutable ", sh.shared,
         ".maker a u64 r) (g : ", sh.shared, ".giver a u64 r)");
  // Before the widened types are known, stand-ins: `make_in<t>`'s
  // instances say which types the module boxes in a shared allocator.
  if (!closed) {
    append(src, "let make_in (t : type where ", cref,
           " t) (r : region) (a : type where ", lease, ")", makerArgs,
           " (v : t) : result (", held, " a r) ", sh.alloc,
           ".oom\n= Err OutOfMemory\n\n");
    append(src, "let drop_in (r : region) (a : type where ", lease,
           ") (x : moved ", held, " a r) : unit\n= match x with | { b; h } -> ",
           freeBlock, " h\n\n");
  }
  for (const std::string &t : closed ? *closed : std::vector<std::string>{}) {
    const bool dropped = drops.count(t) != 0;
    const std::string id = mangle(t);
    std::string wordsOf = theory, lay = theory, pack = theory, holdsT = theory;
    append(wordsOf, "_words_", id);
    append(lay, "_lay_", id);
    append(pack, "_pack_", id);
    append(holdsT, ".holds_", id);
    BoxOp g;
    g.kind = BoxOp::Give;
    g.lease = "pia$l$words";
    g.words = words;
    ops[wordsOf] = g;
    BoxOp l = ops.at(pack);
    l.lease = "pia$l$held";
    ops[lay] = l;
    append(src, "let ", wordsOf, " (v : borrowed ", t,
           ") : usize\n  ensures result >= 1\n= abort ()\n\n");
    append(src, "let ", lay,
           " (blk : borrowed [u64]) (v : ", dropped ? "moved " : "", t,
           ") : ", boxType, "\n  requires len blk >= 1\n  ensures ", holdsT,
           " result\n= abort ()\n\n");
    append(src, "let make_in (r : region) (a : type where ", lease, ")",
           makerArgs, " (v : moved ", t, ") : result (", held, " a r) ",
           sh.alloc,
           ".oom\n  requires len c.s = 1 && len g.s = 1 && g.own = c.own"
           "\n  ensures len c.s = 1 && c.own = old c.own"
           "\n  ensures (match result with | Ok x -> ",
           holdsT, " x.b | Err _ -> true)\n= match ", blockIn, " c g (",
           wordsOf, " v) with\n  | Err e -> Err e\n  | Ok h -> Ok { b = ", lay,
           " h.l.slot v; h = h }\n\n");
  }
  if (closed)
    append(src, "let drop_in (r : region) (a : type where ", lease,
           ") (x : moved ", held,
           " a r) : unit\n= match x with | { b; h } -> (drop b; ", freeBlock,
           " h)\n\n");
  // Each requirement, called on the box the `box_in` holds.
  for (const Requirement *q : callable) {
    std::string recv, ps, inner, outer;
    for (const Param &p : q->params) {
      if (p.receiver) {
        recv = p.name;
        append(ps, " (", p.name, " : borrowed ", held, " la_ lr_)");
        append(inner, " ", p.name, ".b");
        append(outer, " (", p.name, ".b)");
      } else {
        append(ps, " (", p.name, " : ", argMods(p), p.type, ")");
        append(inner, " ", p.name);
        append(outer, " ", p.name);
      }
    }
    append(src, "let ", q->name, " (la_ : type) (lr_ : region)", ps, " : ",
           q->result, clauses(*q, recv, NodeKind::Requires), "\n  requires ",
           theory, ".full_box (", recv, ".b)");
    // What the call on the box gives, as its own function says.
    if (q->effect)
      src += clauses(*q, recv, NodeKind::Ensures);
    else
      append(src, "\n  ensures result = ", theory, ".", q->name, "_of", outer);
    append(src, "\n= ", q->name, inner, "\n\n");
  }
  return src;
}

// The source of the items that make `box C` (ADR 0046, steps 2 to 4).
std::string erasedSource(const std::string &cname, const Node &conceptItem,
                         const std::string &box, Text &text,
                         std::map<std::string, std::string> &whyNot,
                         const std::vector<std::string> *closed, int words,
                         const std::set<std::string> &drops,
                         std::map<std::string, BoxOp> &ops,
                         std::set<std::string> &directs,
                         const LeaseNames &lease, const SharedNames &shared,
                         bool crosses, syntax::Diagnostics &diags) {
  const std::string m = mangle(cname);
  const std::string theory = cat("erased_", m);
  const std::string boxType = cat("box_", m);
  // A box owns its object, so a box that may hold one with a drop has a
  // drop of its own, through its descriptor; it is then not copied, and
  // the functions that only read it borrow it.
  // A box `make` may put out of line gives its block back when dropped.
  // So does a box another module may have made, which this one cannot tell
  // from its own (#2526).
  bool owning = crosses || !lease.heap.empty() || !shared.shared.empty();
  if (closed)
    for (const std::string &t : *closed)
      owning |= drops.count(t) != 0;
  std::string lent = owning ? cat("borrowed ", boxType) : boxType;
  std::string tparam;
  for (const NodePtr &p : conceptItem.kids[0]->kids)
    if (p->kind == NodeKind::Param) {
      tparam = p->text;
      break;
    }
  std::vector<Requirement> reqs;
  std::vector<Law> laws;
  for (const NodePtr &r : conceptItem.kids[3]->kids) {
    if (r->kind == NodeKind::SigVal) {
      Requirement q;
      q.name = r->text;
      const Node *cur = r->kids[0]->kids[1].get();
      int receivers = 0;
      for (; cur->kind == NodeKind::ArrowType; cur = cur->kids[1].get()) {
        const Node &d = *cur->kids[0];
        Param p;
        p.name = d.text;
        p.mods = d.kids[0]->text;
        p.receiver = d.kids[1]->kind == NodeKind::TypeName &&
                     d.kids[1]->text == tparam;
        if (p.receiver) {
          ++receivers;
        } else {
          if (mentionsName(*d.kids[1], tparam))
            q.why = cat("its parameter '", p.name,
                        "' holds a value of the "
                        "concept's type inside another type");
          p.type = typeText(*d.kids[1], &q.why);
        }
        q.params.push_back(p);
      }
      if (mentionsName(*cur, tparam))
        q.why = "its result is a value of the concept's type, which has no "
                "size known through a box";
      else
        q.result = typeText(*cur, &q.why);
      if (std::vector<std::string> states = sema::statesTaken(*r);
          q.why.empty() && !states.empty())
        q.why = cat("it may use the state '", states.front(),
                    "', and a call through a box's descriptor passes no state");
      if (q.why.empty() && receivers != 1)
        q.why = receivers == 0
                    ? "it takes no value of the concept's type to call it on"
                    : cat("it takes ", receivers,
                          " values of the concept's type, and two boxes may "
                          "hold values of different types");
      if (q.why.empty())
        for (const Param &p : q.params)
          if (p.receiver && !p.mods.empty())
            q.why = cat("its receiver is '", p.mods,
                        "', and a box forwards "
                        "only a receiver it lends for now");
      q.effect = q.result == "unit";
      for (const Param &p : q.params) {
        const bool writes = !p.receiver && (hasWord(p.mods, "inout") ||
                                            hasWord(p.mods, "out") ||
                                            hasWord(p.mods, "mutable"));
        q.effect |= writes;
        if (writes && q.why.empty() && p.mods.find('(') != std::string::npos)
          q.why = cat("it writes its parameter '", p.name,
                      "', which it borrows for a region of its own");
      }
      for (const NodePtr &c : r->kids[2]->kids) q.contracts.push_back(c.get());
      reqs.push_back(std::move(q));
    } else if (r->kind == NodeKind::SigLemma) {
      const Node &ps = *r->kids[0];
      if (ps.kids.size() != 1 || ps.kids[0]->kids.empty() ||
          !mentionsName(*ps.kids[0]->kids[0], tparam))
        continue;  // a law over two values says nothing of one box
      Law l;
      l.name = r->text;
      l.param = ps.kids[0]->text;
      for (const NodePtr &c : r->kids[1]->kids) l.contracts.push_back(c.get());
      laws.push_back(std::move(l));
    } else if (r->kind == NodeKind::SigInclude) {
      diags.error(r->loc, cat("a box over '", cname,
                              "' cannot forward the "
                              "concepts it includes yet (ADR 0046, step 4)"));
    }
  }
  // The receiver is the box itself, `b`, a value of box_C: in the
  // theory, the uninterpreted functions take it whole, so one box is one
  // object to them.
  const std::string self = "self_";
  // `let drop : (x : moved t) -> unit` in the concept says how each type it
  // boxes is dropped, and what that may cost: the box's own drop, which is
  // no requirement to forward. Its bounds bind the descriptor's drop entry.
  std::string dropCosts;
  for (auto q = reqs.begin(); q != reqs.end();) {
    if (!isDropRequirement(*q)) {
      ++q;
      continue;
    }
    dropCosts = boxCosts(q->contracts, text, {{q->params[0].name, self}});
    owning = true;
    lent = cat("borrowed ", boxType);
    q = reqs.erase(q);
  }
  // The callable requirements, as the theory's functions.
  std::map<std::string, std::string> inTheory;   // req -> req_of
  std::map<std::string, std::string> outside;    // req -> theory.req_of
  for (const Requirement &q : reqs)
    if (q.why.empty() && !q.effect) {
      inTheory[q.name] = cat(q.name, "_of");
      outside[q.name] = cat(theory, ".", q.name, "_of");
    }
  auto args = [](const Requirement &q, const std::string &recv) {
    std::string out;
    for (const Param &p : q.params)
      out += cat(" ", (p.receiver ? recv : p.name));
    return out;
  };
  auto rewritten = [&](const std::vector<const Node *> &cs,
                       std::map<std::string, std::string> rename) {
    std::string out;
    std::vector<uint32_t> ends = contractEnds(cs, text);
    for (size_t i = 0; i < cs.size(); ++i)
      if (cs[i]->kind != NodeKind::Costs &&
          cs[i]->kind != NodeKind::Tells) // code's, not an axiom's
        out += cat("\n  ", text.contract(*cs[i], ends[i], rename));
    return out;
  };
  auto params = [&](const Requirement &q, const std::string &recvType) {
    std::string ps;
    for (const Param &p : q.params)
      ps += cat(" (", (p.receiver ? self : p.name), " : ",
                (p.receiver ? recvType : argMods(p) + p.type), ")");
    return ps;
  };
  // The theory of the box's erased requirements, over `recvType`: the
  // box's own, and a copy over a one-byte shape for the consistency check.
  auto theorySource = [&](const std::string &name,
                          const std::string &recvType) {
    std::string out = cat("let theory ", name, " = sig\n");
    for (const Requirement &q : reqs) {
      if (!q.why.empty() || q.effect)
        continue;
      std::string sig;
      for (const Param &p : q.params)
        sig += cat("(", (p.receiver ? self : p.name), " : ",
                   (p.receiver ? recvType : p.type), ") -> ");
      out += cat("  let spec ", q.name, "_of : ", sig, q.result, "\n");
    }
    // A box's state (the amendment's theory of a box's state): whether it
    // holds an object, and which of this module's widened types that is.
    // Spec only: nothing at run time.
    const std::string arg = cat("(", self, " : ", recvType, ")");
    out += cat("  let spec full_box : ", arg, " -> bool\n");
    if (closed)
      for (const std::string &t : *closed)
        out += cat("  let spec holds_", mangle(t), " : ", arg, " -> bool\n");
    // A box that holds a type is full, and holds at most one type.
    if (closed)
      for (size_t i = 0; i < closed->size(); ++i) {
        const std::string t = mangle((*closed)[i]);
        out += cat("  let axiom holds_", t, "_full ", arg, "\n  ensures holds_",
                   t, " ", self, " ==> full_box ", self, "\n");
        for (size_t j = i + 1; j < closed->size(); ++j) {
          const std::string u = mangle((*closed)[j]);
          out += cat("  let axiom holds_", t, "_", u, " ", arg,
                     "\n  ensures holds_", t, " ", self, " ==> holds_", u, " ",
                     self, " = false\n");
        }
      }
    for (const Requirement &q : reqs) {
      bool ensures = false;
      for (const Node *c : q.contracts)
        ensures |= c->kind == NodeKind::Ensures;
      if (!q.why.empty() || q.effect || !ensures)
        continue;
      std::map<std::string, std::string> rename = inTheory;
      std::string recv;
      for (const Param &p : q.params)
        if (p.receiver)
          recv = p.name;
      rename[recv] = self;
      rename["result"] = cat("(", q.name, "_of", args(q, self), ")");
      out += cat("  let axiom ", q.name, "_contract", params(q, recvType),
                 rewritten(q.contracts, rename), "\n");
    }
    for (const Law &l : laws) {
      std::map<std::string, std::string> rename = inTheory;
      out += cat("  let axiom ", l.name, "_law (", l.param, " : ", recvType,
                 ")", rewritten(l.contracts, rename), "\n");
    }
    return cat(out, "end\n\n");
  };
  std::string src = cat("@trusted\n", theorySource(theory, boxType));
  // Its axioms speak of one box at a time and never of the box's words, so
  // they are consistent over the box exactly when they are over any other
  // inhabited type: the check runs over a one-byte shape, whose cost does
  // not grow with the box (#563).
  if (closed)
    src += cat("let ", boxType, "_shape = type { tag : u8 }\n\n",
               theorySource(cat(theory, "_shape"), cat(boxType, "_shape")));
  // The box: before the module's widened types are known, a stand-in; then
  // one cache line of words (the cache-line amendment): the descriptor's
  // address, then the object.
  if (!closed) {
    src += cat("let ", boxType, " = type { tag : u8 }\n\n");
  } else {
    src += cat("let ", boxType, " = type {");
    for (int w = 0; w < words; ++w)
      src += cat(std::string(w ? ";" : ""), " w", w, " : u64");
    src += " }\n\n";
  }
  // A box's state as contracts name it: `requires full b`, `ensures
  // unknown b` (every contract states it, the amendment's theory).
  src += cat("let spec full (b : ", boxType, ") : bool = ", theory,
             ".full_box b\n");
  // `unknown` is true of every box: it only says a contract states that
  // the caller cannot know the state, so it gives the solver nothing to
  // instantiate, even under a `forall` over a slice.
  src += cat("let spec unknown (b : ", boxType, ") : bool = true\n\n");
  if (!closed)
    src += cat("let is_full (b : ", boxType,
               ") : bool\n  ensures result = ", theory,
               ".full_box b\n= false\n\n");
  // The requirements a box can call, in the concept's order: the
  // descriptor's entries.
  std::vector<const Requirement *> callable;
  for (const Requirement &q : reqs)
    if (q.why.empty())
      callable.push_back(&q);
  for (const Requirement &q : reqs) {
    std::string recv;
    for (const Param &p : q.params)
      if (p.receiver) recv = p.name;
    if (!q.why.empty()) {
      // A stub, so that a call says why it cannot be made. It is never
      // called: IRGen reports the call (boxUncallable).
      whyNot[q.name] = q.why;
      if (!q.result.empty()) {
        std::string ps;
        for (const Param &p : q.params)
          ps += cat(" (", p.name, " : ", (p.receiver ? boxType : p.type), ")");
        src += cat("let ", q.name, ps, " : ", q.result,
                   "\n  requires false\n= abort ()\n\n");
      }
      continue;
    }
    std::vector<uint32_t> ends = contractEnds(q.contracts, text);
    auto clauses = [&](NodeKind kind,
                       const std::map<std::string, std::string> &rename) {
      std::string out;
      for (size_t i = 0; i < q.contracts.size(); ++i)
        if (isOf(*q.contracts[i], kind))
          out += cat("\n  ", text.contract(*q.contracts[i], ends[i], rename));
      return out;
    };
    auto requiresClauses =
        [&](const std::map<std::string, std::string> &rename) {
          return clauses(NodeKind::Requires, rename);
        };
    // What a call through the box gives: its result is the theory's
    // function of the box `b`, whose axiom is the contract; or, for a
    // requirement with an effect, the contract itself.
    auto post = [&](const std::string &b,
                    const std::map<std::string, std::string> &rename) {
      if (q.effect)
        return clauses(NodeKind::Ensures, rename);
      return cat("\n  ensures result = ", theory, ".", q.name, "_of",
                 args(q, b));
    };
    std::map<std::string, std::string> onSelf = outside;
    onSelf[recv] = self;
    // The descriptor's entry takes the box first, wherever the
    // requirement takes it (#2235).
    Requirement entry = q;
    std::stable_partition(entry.params.begin(), entry.params.end(),
                          [](const Param &p) { return p.receiver; });
    // The call through the box: through the descriptor in code; to the
    // verifier, a proxy whose result is the erased requirement's, so a
    // caller is told the contract and no more. The use check at widen
    // justifies it. Before the widened types are known, a stand-in.
    const std::string call = cat(theory, "_call_", q.name);
    src += cat("let ", call, params(entry, lent), " : ", q.result,
               requiresClauses(onSelf), "\n  requires ", theory, ".full_box ",
               self, post(self, onSelf), boxCosts(q.contracts, text, onSelf),
               "\n= abort ()\n\n");
    if (closed) {
      BoxOp op;
      op.kind = BoxOp::Call;
      op.entry = static_cast<int>(
          std::find(callable.begin(), callable.end(), &q) - callable.begin());
      op.words = words;
      op.function = !q.effect;
      ops[call] = op;
      // Each type's thunk: the requirement called on a value of it, which
      // the descriptor's entry calls with the object it loads.
      for (const std::string &t : *closed) {
        std::map<std::string, std::string> onValue;
        onValue[recv] = self;
        std::string ps;
        for (const Param &p : entry.params)
          ps += cat(" (", (p.receiver ? self : p.name), " : ",
                    (p.receiver ? t : argMods(p) + p.type), ")");
        src += cat("let ", theory, "_thunk_", q.name, "_", mangle(t), ps, " : ",
                   q.result, requiresClauses(onValue),
                   boxCosts(q.contracts, text, onValue), "\n= ", q.name,
                   args(q, self), "\n\n");
      }
    }
    std::map<std::string, std::string> onBox = outside;
    std::string ps;
    for (const Param &p : q.params)
      ps += cat(" (", p.name, " : ", (p.receiver ? lent : argMods(p) + p.type),
                ")");
    // Only a full box has an object to call: a goal at each call, proved
    // from the state the caller's contract or its own code gives the box.
    src += cat("let ", q.name, ps, " : ", q.result, requiresClauses(onBox),
               "\n  requires ", theory, ".full_box ", recv, post(recv, onBox),
               boxCosts(q.contracts, text, onBox), "\n= ", theory, "_call_",
               q.name, args(entry, recv), "\n\n");
    // A call whose box is proved to hold a `t` costs nothing (Dean,
    // 2026-11-30): an overload for each type, told apart by its
    // precondition, `holds_t`, calls that type's entry by name. The
    // verifier picks it where it proves the precondition, and the call
    // through the descriptor is left only where it cannot.
    if (closed)
      for (const std::string &t : *closed) {
        const std::string id = mangle(t);
        const std::string direct = cat(theory, "_direct_", q.name, "_", id);
        BoxOp d;
        d.kind = BoxOp::Call;
        d.entry = ops[call].entry;
        d.words = words;
        d.function = !q.effect;
        d.direct = cat("pia$t$", t, "$", m, "$", d.entry);
        ops[direct] = d;
        const std::string holds = cat(theory, ".holds_", id);
        src += cat("let ", direct, params(entry, lent), " : ", q.result,
                   requiresClauses(onSelf), "\n  requires ", holds, " ", self,
                   post(self, onSelf), boxCosts(q.contracts, text, onSelf),
                   "\n= abort ()\n\n");
        src += cat("let ", q.name, ps, " : ", q.result, requiresClauses(onBox),
                   "\n  requires ", theory, ".full_box ", recv, "\n  requires ",
                   holds, " ", recv, post(recv, onBox),
                   boxCosts(q.contracts, text, onBox), "\n= ", direct,
                   args(entry, recv), "\n\n");
        directs.insert(q.name);
      }
  }
  // The use check, the constraint `C t`, at each instance of widen.
  std::string full = "\n  requires len b.slot = 1 && b.state = 1";
  if (!closed) {
    src += cat("let widen (t : type where ", conceptRef(cname),
               " t) (b : ", box, " t) : ", boxType, full, "\n  ensures ",
               theory, ".full_box result\n= { tag = 0 }\n");
    src +=
        cat("let take (t : type where ", conceptRef(cname),
            " t) (b : inout "
            "mutable ",
            boxType, ") (d : inout mutable ", box,
            " t) : "
            "result unit box_mismatch\n  requires len d.slot = 1 && d.state = "
            "0\n= Err Mismatch\n");
    src += cat("let consume (t : type where ", conceptRef(cname),
               " t) (b : "
               "inout mutable ",
               boxType,
               ") : result t box_mismatch\n= Err "
               "Mismatch\n");
    src += cat("let is (t : type where ", conceptRef(cname),
               " t) (b : ", boxType, ") : bool\n= false\n");
    if (!lease.heap.empty())
      src += cat("let make (t : type where ", conceptRef(cname),
                 " t) (h : ", lease.heap, ") (v : t) : result ", boxType, " ",
                 lease.oom, "\n= Err OutOfMemory\n");
  } else {
    src += cat("let ", theory, "_check (t : type where ", conceptRef(cname),
               " t) (b : borrowed ", box, " t) : unit = ()\n\n");
    // Dropping a box drops its object through the descriptor's drop entry,
    // which for a type with no drop, and for the empty box, does nothing.
    if (owning) {
      const std::string dropThrough = cat(theory, "_drop");
      BoxOp d;
      d.kind = BoxOp::Drop;
      ops[dropThrough] = d;
      src += cat("let ", dropThrough, " (", self, " : moved ", boxType,
                 ") : unit", dropCosts, "\n= abort ()\n\n");
      src += cat("let drop (", self, " : moved ", boxType, ") : unit",
                 dropCosts, "\n= ", dropThrough, " ", self, "\n\n");
    }
    // The empty box `take` and `consume` leave: the concept's one static
    // control block.
    const std::string empty = cat(theory, "_empty");
    BoxOp e;
    e.kind = BoxOp::Empty;
    e.descriptor = cat("pia$e$", m);
    e.entry = static_cast<int>(callable.size());
    ops[empty] = e;
    src += cat("let ", empty, " (b : ", lent, ") : ", boxType, "\n  ensures ",
               theory, ".full_box result = false\n= abort ()\n\n");
    // Whether a box is full, read at run time (an indeterminate state's
    // query): its first word is not the empty control block's address.
    const std::string isEmpty = cat(theory, "_is_empty");
    BoxOp ie;
    ie.kind = BoxOp::Holds;
    ie.descriptor = e.descriptor;
    ie.entry = e.entry;
    ie.emptyBlock = true;
    ops[isEmpty] = ie;
    src +=
        cat("let ", isEmpty, " (b : ", lent, ") : bool\n  ensures result = (",
            theory, ".full_box b = false)\n= abort ()\n\n");
    src +=
        cat("let is_full (b : ", lent, ") : bool\n  ensures result = ", theory,
            ".full_box b\n= if ", isEmpty, " b then false else true\n\n");
    for (const std::string &t : *closed) {
      // The object, packed into the box with its descriptor.
      const std::string id = mangle(t);
      const std::string pack = cat(theory, "_pack_", id);
      BoxOp op;
      op.kind = BoxOp::Pack;
      op.descriptor = cat("pia$t$", t, "$", m);
      for (const Requirement *q : callable) {
        op.thunks.push_back(cat(theory, "_thunk_", q->name, "_", id));
        if (!q->effect)
          op.functions.emplace_back(op.thunks.back(), q->name);
      }
      const bool dropped = drops.count(t) != 0;
      if (dropped) {
        // The descriptor's drop entry: it owns the object the box holds,
        // which is dropped as any value is at the end of its scope, by the
        // type's drop or, when it has none, by its fields' (#1801).
        op.drop = cat(theory, "_dropthunk_", id);
        src += cat("let ", op.drop, " (", self, " : moved ", t, ") : unit",
                   dropCosts, "\n= ()\n\n");
      }
      ops[pack] = op;
      const std::string holdsT = cat(theory, ".holds_", id);
      src += cat("let ", pack, " (v : ", (dropped ? "moved " : ""), t,
                 ") : ", boxType, "\n  ensures ", holdsT,
                 " result\n= abort ()\n\n");
      if (!dropped) {
        src += cat("let widen (b : ", box, " ", t, ") : ", boxType, full,
                   "\n  ensures ", holdsT, " result\n= ", theory,
                   "_check b;\n  ", pack, " b.slot.[0]\n\n");
      } else {
        // An object with a drop has one owner: widen moves it out of the
        // `box t` into the new box and leaves the `box t` empty, as `take`
        // does the other way.
        // The slot it moves out of must be full, and is left moved out
        // of (#1227).
        src += "let widen (b : inout mutable ";
        src += box;
        src += " ";
        src += t;
        src += ") : ";
        src += boxType;
        src += full;
        src += "\n  requires len b.slot = 1 && moved b.slot.[0] = false"
               "\n  ensures ";
        src += holdsT;
        src += " result\n  ensures len b.slot = 1 && b.state = 0 && moved "
               "b.slot.[0]\n= ";
        src += theory;
        src += "_check b;\n  let r = ";
        src += pack;
        src += " b.slot.[0] in\n  b.state <- 0;\n  r\n\n";
      }
      // Making one through the lease (the 2026-11-30 amendment): a block
      // from the heap when the object is too large for the line, which
      // codegen knows, or none; and `Err` when the heap has no room, which
      // drops `v`.
      if (!lease.heap.empty()) {
        const std::string give = cat(theory, "_give_", id);
        const std::string place = cat(theory, "_place_", id);
        BoxOp g;
        g.kind = BoxOp::Give;
        g.lease = "pia$l$heap";
        g.words = words;
        ops[give] = g;
        BoxOp pl = op;
        pl.lease = g.lease;
        ops[place] = pl;
        src +=
            cat("let ", give, " (v : borrowed ", t, ") : u64\n= abort ()\n\n");
        src +=
            cat("let ", place, " (blk : u64) (v : ", (dropped ? "moved " : ""),
                t, ") : ", boxType, "\n  requires blk > 0\n  ensures ", holdsT,
                " result\n= abort ()\n\n");
        src += cat("let make (h : ", lease.heap, ") (v : moved ", t,
                   ") : result ", boxType, " ", lease.oom,
                   "\n  ensures (match result with | Ok b -> ", holdsT,
                   " b | Err _ -> true)\n= let blk = ", give,
                   " v in\n  if blk = 0 then Err OutOfMemory else Ok (", place,
                   " blk v)\n\n");
      }
      // Taking it out (Dean, 2026-11-28): when the box's descriptor is
      // `t`'s, `take b d` copies its object into the caller's empty box
      // `d`, and `consume<t> b` returns it, and both leave `b` empty. IRGen
      // treats `b` as moved from then, and only then: a mismatch is an
      // `Err` that leaves it as it was.
      const std::string holds = cat(theory, "_holds_", id);
      const std::string unpack = cat(theory, "_unpack_", id);
      BoxOp h;
      h.kind = BoxOp::Holds;
      h.descriptor = op.descriptor;
      ops[holds] = h;
      BoxOp u;
      u.kind = BoxOp::Unpack;
      ops[unpack] = u;
      src += cat("let ", holds, " (b : ", lent,
                 ") : bool\n  ensures result "
                 "= ",
                 theory, ".holds_", id, " b\n= abort ()\n\n");
      src += cat("let ", unpack, " (b : ", lent, ") : ", t, "\n  requires ",
                 theory, ".holds_", id, " b\n= abort ()\n\n");
      // On `Ok` the box is empty; on `Err`, its state is as it was.
      std::string unchanged =
          cat(theory, ".full_box b = old (", theory, ".full_box b)");
      for (const std::string &u : *closed)
        unchanged += cat(" && ", theory, ".holds_", mangle(u), " b = old (",
                         theory, ".holds_", mangle(u), " b)");
      const std::string emptied = cat(theory, ".full_box b = false");
      // An object with a drop goes into a slot it was moved out of, and
      // fills it (#1227).
      const std::string slotEmpty = dropped ? " && moved d.slot.[0]" : "";
      const std::string slotFull =
          dropped ? " && moved d.slot.[0] = false" : "";
      const std::string slotKept = dropped ? " && moved d.slot.[0]" : "";
      src += "let take (b : inout mutable ";
      src += boxType;
      src += ") (d : inout mutable ";
      src += box;
      src += " ";
      src += t;
      src += ") : result unit box_mismatch"
             "\n  requires len d.slot = 1 && d.state = 0";
      src += slotEmpty;
      src += "\n  ensures len d.slot = 1"
             "\n  ensures (match result with | Ok -> d.state = 1 && ";
      src += emptied;
      src += slotFull;
      src += " | Err _ -> d.state = 0 && ";
      src += unchanged;
      src += slotKept;
      src += ")\n= if ";
      src += holds;
      src += " b then\n    (d.slot.[0] <- ";
      src += unpack;
      src += " b;\n     b <- ";
      src += empty;
      src += " b;\n     d.state <- 1;"
             "\n     Ok ())\n  else Err Mismatch\n\n";
      // The where is written as the operator expands, since this source
      // is parsed after expansion.
      append(src, "let consume (t : type where eq t ", conceptRef(t),
             ") (b : inout mutable ", boxType, ") : result ", t,
             " box_mismatch\n  ensures (match result with | Ok _ -> ", emptied,
             " | Err _ -> ", unchanged, ")\n= if ", holds,
             " b then\n    (let v = ", unpack, " b in\n     b <- ", empty,
             " b;\n     Ok v)\n  else Err Mismatch\n\n");
      // Which type a box holds, read at run time: `is<t> b`.
      append(src, "let is (t : type where eq t ", conceptRef(t),
             ") (b : ", lent, ") : bool\n  ensures result = ", holdsT,
             " b\n= ", holds, " b\n\n");
    }
  }
  if (!shared.shared.empty())
    src += sharedSource(
        boxType, theory, conceptRef(cname), closed, drops, callable, ops, words,
        shared,
        [&](const Requirement &q, const std::string &recv, NodeKind kind) {
          std::map<std::string, std::string> inner = outside;
          inner[recv] = cat("(", recv, ".b)");
          std::string out;
          std::vector<uint32_t> ends = contractEnds(q.contracts, text);
          for (size_t i = 0; i < q.contracts.size(); ++i)
            if (isOf(*q.contracts[i], kind))
              out +=
                  cat("\n  ", text.contract(*q.contracts[i], ends[i], inner));
          return out;
        });
  return src;
}

// Rewrites `box C r` to `box_C`, and reports a concept anywhere else a
// type is expected. `inType` is whether `n` is in a type.
void rewriteTypes(Node &n, bool inType, const std::set<std::string> &unsized,
                  const std::map<std::string, const Node *> &cs,
                  std::map<std::string, syntax::SourceLoc> &used,
                  syntax::Diagnostics &diags,
                  const std::set<std::string> &sharedBox) {
  // `S.box_in C a r`, a box over a concept made in a shared allocator.
  if (n.kind == NodeKind::TypeApp && n.kids.size() > 1 &&
      n.kids[0]->kind == NodeKind::TypeName &&
      sharedBox.count(n.kids[0]->text) &&
      n.kids[1]->kind == NodeKind::TypeName && cs.count(n.kids[1]->text)) {
    std::string c = n.kids[1]->text;
    used.emplace(c, n.loc);
    n.kids[0]->text = cat("box_in_", mangle(c));
    n.kids.erase(n.kids.begin() + 1);
    for (NodePtr &k : n.kids)
      rewriteTypes(*k, true, unsized, cs, used, diags, sharedBox);
    return;
  }
  if (n.kind == NodeKind::TypeApp && !n.kids.empty() &&
      n.kids[0]->kind == NodeKind::TypeName && unsized.count(n.kids[0]->text) &&
      n.kids.size() > 1 && n.kids[1]->kind == NodeKind::TypeName &&
      cs.count(n.kids[1]->text)) {
    std::string c = n.kids[1]->text;
    used.emplace(c, n.loc);
    n.kind = NodeKind::TypeName;
    n.text = cat("box_", mangle(c));
    n.kids.clear();
    return;
  }
  if (inType && ((n.kind == NodeKind::TypeName && cs.count(n.text)) ||
                 (n.kind == NodeKind::TypeApp && !n.kids.empty() &&
                  n.kids[0]->kind == NodeKind::TypeName &&
                  cs.count(n.kids[0]->text)))) {
    std::string c = n.kind == NodeKind::TypeName ? n.text : n.kids[0]->text;
    diags.error(n.loc, cat("the concept '", c,
                           "' is not a type: a value of "
                           "some type that meets it has no size known here, so "
                           "it can only be held in a box, as in 'box ",
                           c, "' (ADR 0046)"));
    return;
  }
  if (n.kind == NodeKind::Annot || n.kind == NodeKind::Domain) {
    // The modifiers, the type, and a `where`, which names concepts.
    for (size_t i = 0; i < n.kids.size(); ++i)
      rewriteTypes(*n.kids[i], i == 1, unsized, cs, used, diags, sharedBox);
    return;
  }
  bool typeContext = inType || n.kind == NodeKind::TypeValue ||
                     n.kind == NodeKind::SliceType ||
                     n.kind == NodeKind::ArrayType ||
                     n.kind == NodeKind::TypeApp;
  for (NodePtr &k : n.kids)
    rewriteTypes(*k, typeContext, unsized, cs, used, diags, sharedBox);
}

// Rewrites `view e`, written as a parameter's, a field's, a slice's
// element's or a local's type, to `box_view_<e>`, the box over
// Pia.Range's View at `e` (ADR 0105, views as boxes), and records `e` in
// `views` by the name it is spelled by. A function's result written
// `borrowed(m) view e` is not rewritten: it is the view its body builds
// (ADR 0105, section 5), erased into its callers.
// Whether `n`, a kid of `parent`, is a function's result type: a `let`'s
// written type, when the `let` takes parameters, or an arrow's result.
bool resultOf(const Node &parent, const Node &n) {
  // An interface's `(b : bag) -> borrowed(b) view e`: a result too, which
  // the interface check refuses to export for now.
  if (parent.kind == NodeKind::ArrowType && parent.kids.size() == 2 &&
      &n == parent.kids[1].get())
    return true;
  if (n.kind != NodeKind::RetAnnot ||
      (parent.kind != NodeKind::LetItem && parent.kind != NodeKind::LetIn))
    return false;
  return !parent.kids.empty() && parent.kids[0]->kind == NodeKind::Params &&
         !parent.kids[0]->kids.empty();
}

void rewriteViews(Node &n, bool inResult, bool haveConcept,
                  std::map<std::string, std::string> &views,
                  std::map<std::string, syntax::SourceLoc> &firstAt,
                  syntax::Diagnostics &diags) {
  if (n.kind == NodeKind::TypeApp && n.kids.size() == 2 &&
      n.kids[0]->kind == NodeKind::TypeName && n.kids[0]->text == "view" &&
      n.kids[0]->kids.empty()) {
    if (inResult)
      return;
    std::string why;
    std::string entry = typeText(*n.kids[1], &why);
    if (!why.empty()) {
      diags.error(n.loc, "'view' takes the type of its entries, as in "
                         "'view u8' or 'view (entry u16 u8)'");
      return;
    }
    if (!haveConcept) {
      diags.error(n.loc, cat("'view ", entry,
                             "' is a box over Pia.Range's "
                             "View concept: import Pia.Range.Laws (ADR 0105, "
                             "views as boxes)"));
      return;
    }
    const std::string id = identOf(entry);
    views[id] = entry;
    firstAt.emplace(id, n.loc);
    n.kind = NodeKind::TypeName;
    n.text = cat("box_view_", id);
    n.kids.clear();
    return;
  }
  for (NodePtr &k : n.kids)
    rewriteViews(*k, inResult || resultOf(n, *k), haveConcept, views, firstAt,
                 diags);
}

// The `view e` a function's written result type spells, as in
// `borrowed(m) view u8`, or null: one naming no entry type is not boxed.
const Node *viewIn(const Node &type) {
  if (type.kind == NodeKind::TypeApp && type.kids.size() == 2 &&
      type.kids[0]->kind == NodeKind::TypeName &&
      type.kids[0]->text == "view" && type.kids[0]->kids.empty())
    return &type;
  for (const NodePtr &k : type.kids)
    if (const Node *v = viewIn(*k))
      return v;
  return nullptr;
}

// The `view e` an interface's `let f : (b : bag) -> borrowed(b) view e`
// returns, or null.
const Node *sigResultView(const Node &sig) {
  // `@inline` exports the definition instead, whose view importers expand.
  if (sig.kind != NodeKind::SigVal || sig.kids.empty() ||
      syntax::sigInline(sig))
    return nullptr;
  // Its Annot: Modifiers, the type, a default.
  const Node &annot = *sig.kids[0];
  const Node *arrow = annot.kids.size() > 1 ? annot.kids[1].get() : nullptr;
  if (arrow && arrow->kind != NodeKind::ArrowType)
    return nullptr;
  // The result of the last arrow: `(b : bag) -> (n : usize) -> ...`.
  while (arrow && arrow->kids.size() >= 2 &&
         arrow->kids[1]->kind == NodeKind::ArrowType)
    arrow = arrow->kids[1].get();
  if (!arrow || arrow->kids.size() < 2)
    return nullptr;
  return viewIn(*arrow->kids[1]);
}

// Whether an interface of `program` exports a function returning
// `view e`.
// An imported function's result, `borrowed(m) view e`, or null.
const Node *importedResultView(const Node &item) {
  if (item.kind != NodeKind::LetItem ||
      item.flags.find("import from:") == std::string::npos ||
      item.kids.size() < 2 || item.kids[1]->kind != NodeKind::RetAnnot ||
      item.kids[1]->kids.empty())
    return nullptr;
  return viewIn(*item.kids[1]->kids[0]);
}

// Whether an interface of `program` exports a function returning
// `view e`, or `program` imports one.
bool exportsView(const Node &program) {
  for (const NodePtr &item : program.kids) {
    if (importedResultView(*item))
      return true;
    if (item->kind == NodeKind::Interface)
      for (const NodePtr &k : item->kids)
        if (sigResultView(*k))
          return true;
  }
  return false;
}

// A function an interface shows returning `borrowed(m) view e` returns a
// real box (ADR 0105, views as boxes): an importer sees no body, so it
// cannot form the type of the view the body builds, but it can form the
// box. The interface's result and the definition's become `box_view_<e>`
// and the definition's body is widened into it; the module's own callers
// get the box too. Records each boxed entry in `views`.
void boxExportedViews(Node &program, bool haveConcept,
                      std::map<std::string, std::string> &views,
                      std::map<std::string, syntax::SourceLoc> &firstAt,
                      syntax::Diagnostics &diags) {
  auto box = [&](Node &v) -> bool {
    std::string why;
    std::string entry = typeText(*v.kids[1], &why);
    if (!why.empty())
      return false;
    if (!haveConcept) {
      diags.error(v.loc, cat("'view ", entry,
                             "' is a box over Pia.Range's View concept: "
                             "import Pia.Range.Laws (ADR 0105, views as "
                             "boxes)"));
      return false;
    }
    const std::string id = identOf(entry);
    views[id] = entry;
    firstAt.emplace(id, v.loc);
    v.kind = NodeKind::TypeName;
    v.text = cat("box_view_", id);
    v.kids.clear();
    return true;
  };
  std::set<std::string> boxed;
  for (NodePtr &item : program.kids) {
    // An imported one returns the box its module made.
    if (const Node *v = importedResultView(*item)) {
      box(const_cast<Node &>(*v));
      continue;
    }
    if (item->kind != NodeKind::Interface)
      continue;
    for (NodePtr &k : item->kids)
      if (const Node *v = sigResultView(*k); v && box(const_cast<Node &>(*v)))
        boxed.insert(k->text);
  }
  if (boxed.empty())
    return;
  for (NodePtr &item : program.kids) {
    if (item->kind != NodeKind::LetItem || !boxed.count(item->text) ||
        item->flags.find("import from:") != std::string::npos ||
        item->kids.size() < 4 || item->kids[1]->kind != NodeKind::RetAnnot ||
        item->kids[1]->kids.empty())
      continue;
    const Node *v = viewIn(*item->kids[1]->kids[0]);
    if (!v || !box(const_cast<Node &>(*v)))
      continue;
    NodePtr &body = item->kids[3];
    if (body->kind == NodeKind::None)
      continue;
    auto call = std::make_unique<Node>();
    call->kind = NodeKind::Apply;
    call->loc = body->loc;
    auto fn = std::make_unique<Node>();
    fn->kind = NodeKind::Name;
    fn->text = "widen";
    fn->loc = body->loc;
    call->kids.push_back(std::move(fn));
    call->kids.push_back(std::move(body));
    body = std::move(call);
  }
}

// Whether `n` writes `view e` anywhere but a function's result.
bool writesView(const Node &n, bool inResult) {
  if (!inResult && n.kind == NodeKind::TypeApp && n.kids.size() == 2 &&
      n.kids[0]->kind == NodeKind::TypeName && n.kids[0]->text == "view" &&
      n.kids[0]->kids.empty())
    return true;
  for (const NodePtr &k : n.kids)
    if (writesView(*k, inResult || resultOf(n, *k)))
      return true;
  return false;
}

// Whether the program defines a type or function of its own named
// `view`, which `view e` then names instead.
bool ownView(const Node &program) {
  for (const NodePtr &item : program.kids)
    if (item->kind == NodeKind::LetItem && item->text == "view" &&
        item->flags.find("import from:") == std::string::npos)
      return true;
  return false;
}

// The source of the items that make `view e`, a box over Pia.Range's
// `View v e` at the entry type `e` (ADR 0105, views as boxes): a concept
// box (ADR 0046) whose second parameter is bound. A view owns nothing,
// so the box has no drop and no allocator, and it is always full: no
// `take` or `consume` empties it. `widen v` fills one from a view value
// of any type that meets `View t e`, its use check. Through the box:
//
// - `more`, `item` and `step` are the descriptor's entries, in that
//   order; `step` takes the box `inout`, and its entry walks the object
//   in place in the box's line;
// - the `let spec` requirements, `left`, `rest_len` and `rest_at`, are
//   the theory's functions of the box, with no entry;
// - `widen` says the box's model is the value's, so a caller that knows
//   `rest_len v` knows the box's, and every law holds of the box.
//
// `closed` is each widened type's source text and the identifier it is
// spelled by, known in the second pass; `spills`, those of them too large
// for a box's line on every target, which live out of line in a block
// from the heap (Dean, 2026-12-12: "spill to the default heap"). A box
// that may hold one owns that block: it has a drop, which gives the
// block back, so it is not copied, its requirements borrow it, and
// `widen` of a type that spills returns a result, `Err OutOfMemory` when
// the heap has no room, of `oom`, the program's name for Pia.Mem.Alloc's.
// `lent` are those that hold a container by loan: their box holds the
// lender's buffers by address, so `widen`'s result is lent from the view,
// as a `: borrowed(m)` result is, and the box cannot outlive the lender
// nor see it written.
std::string
viewSource(const std::string &entry, const Node &conceptItem, Text &text,
           const std::vector<std::pair<std::string, std::string>> *closed,
           const std::set<std::string> &spills,
           const std::set<std::string> &lent, const std::string &oom, int words,
           std::map<std::string, BoxOp> &ops, std::set<std::string> &directs,
           std::set<std::string> &inoutThunks, syntax::Diagnostics &diags,
           syntax::SourceLoc at) {
  const std::string m = cat("view_", identOf(entry));
  const std::string theory = cat("erased_", m);
  const std::string boxType = cat("box_", m);
  const std::string self = "self_";
  const bool owning = closed && !spills.empty();
  if (owning && oom.empty()) {
    diags.error(at, cat("a view of ", *spills.begin(),
                        " is too large for a 'view ", entry,
                        "' box's line, so boxing it takes a block from the "
                        "heap and can fail: import Pia.Mem.Alloc, whose "
                        "'oom' its 'widen' returns (ADR 0105, views as "
                        "boxes)"));
    return "";
  }
  // A requirement that reads the box takes it as written, which lends a
  // box that owns a block, so the box still meets View.
  const std::string reads;
  std::string tparam, eparam;
  for (const NodePtr &p : conceptItem.kids[0]->kids) {
    if (p->kind != NodeKind::Param)
      continue;
    if (tparam.empty())
      tparam = p->text;
    else if (eparam.empty())
      eparam = p->text;
  }
  // The entry type wherever the concept writes its own name for it.
  auto spell = [&](const Node &t, std::string *why) {
    std::string out = typeText(t, why);
    if (!eparam.empty() && out == eparam)
      return entry;
    return out;
  };
  struct ViewReq : Requirement {
    bool spec = false, inout = false;
  };
  std::vector<ViewReq> reqs;
  std::vector<Law> laws;
  for (const NodePtr &r : conceptItem.kids[3]->kids) {
    if (r->kind == NodeKind::SigLemma) {
      const Node &ps = *r->kids[0];
      if (ps.kids.size() != 1 || ps.kids[0]->kids.empty() ||
          !mentionsName(*ps.kids[0]->kids[0], tparam))
        continue;
      Law l;
      l.name = r->text;
      l.param = ps.kids[0]->text;
      for (const NodePtr &c : r->kids[1]->kids)
        l.contracts.push_back(c.get());
      laws.push_back(std::move(l));
      continue;
    }
    if (r->kind != NodeKind::SigVal)
      continue;
    ViewReq q;
    q.name = r->text;
    q.spec = r->flags == "spec";
    const Node *cur = r->kids[0]->kids[1].get();
    for (; cur->kind == NodeKind::ArrowType; cur = cur->kids[1].get()) {
      const Node &d = *cur->kids[0];
      Param p;
      p.name = d.text;
      p.mods = d.kids[0]->text;
      p.receiver =
          d.kids[1]->kind == NodeKind::TypeName && d.kids[1]->text == tparam;
      if (!p.receiver)
        p.type = spell(*d.kids[1], &q.why);
      else if (hasWord(p.mods, "inout") && hasWord(p.mods, "mutable") &&
               !q.spec)
        q.inout = true;
      else if (!p.mods.empty())
        q.why = cat("its receiver is '", p.mods, "'");
      q.params.push_back(p);
    }
    q.result = spell(*cur, &q.why);
    for (const NodePtr &c : r->kids[2]->kids)
      q.contracts.push_back(c.get());
    if (!q.why.empty()) {
      diags.error(at,
                  cat("'view ", entry, "' cannot be a box over '",
                      std::string(kViewConcept), "': its requirement '", q.name,
                      "' cannot be called through one, since ", q.why));
      return "";
    }
    reqs.push_back(std::move(q));
  }
  // A requirement in the theory: every one with a result.
  std::map<std::string, std::string> outside;
  std::map<std::string, std::string> inTheory;
  for (const ViewReq &q : reqs)
    if (!q.inout) {
      inTheory[q.name] = cat(q.name, "_of");
      outside[q.name] = cat(theory, ".", q.name, "_of");
    }
  auto receiver = [](const Requirement &q) {
    for (const Param &p : q.params)
      if (p.receiver)
        return p.name;
    return std::string();
  };
  auto params = [&](const Requirement &q, const std::string &recvName,
                    const std::string &recvType, const std::string &mods) {
    std::string ps;
    for (const Param &p : q.params)
      append(ps, " (", p.receiver ? recvName : p.name, " : ",
             p.receiver ? mods + recvType : p.type, ")");
    return ps;
  };
  auto args = [](const Requirement &q, const std::string &recv) {
    std::string out;
    for (const Param &p : q.params)
      out += cat(" ", (p.receiver ? recv : p.name));
    return out;
  };
  auto contracts = [&](const Requirement &q, NodeKind kind,
                       const std::map<std::string, std::string> &rename) {
    std::string out;
    std::vector<uint32_t> ends = contractEnds(q.contracts, text);
    for (size_t i = 0; i < q.contracts.size(); ++i)
      if (isOf(*q.contracts[i], kind))
        out += cat("\n  ", text.contract(*q.contracts[i], ends[i], rename));
    return out;
  };
  auto theorySource = [&](const std::string &name,
                          const std::string &recvType) {
    std::string out = cat("let theory ", name, " = sig\n");
    const std::string arg = cat("(", self, " : ", recvType, ")");
    for (const ViewReq &q : reqs) {
      if (q.inout)
        continue;
      std::string sig;
      for (const Param &p : q.params)
        append(sig, "(", p.receiver ? self : p.name, " : ",
               p.receiver ? recvType : p.type, ") -> ");
      append(out, "  let spec ", q.name, "_of : ", sig, q.result, "\n");
    }
    append(out, "  let spec full_box : ", arg, " -> bool\n");
    if (closed)
      for (const auto &[t, id] : *closed)
        append(out, "  let spec holds_", id, " : ", arg, " -> bool\n");
    // A view box is always full: nothing empties one.
    append(out, "  let axiom always_full ", arg, "\n  ensures full_box ", self,
           "\n");
    if (closed)
      for (size_t i = 0; i < closed->size(); ++i)
        for (size_t j = i + 1; j < closed->size(); ++j)
          append(out, "  let axiom holds_", (*closed)[i].second, "_",
                 (*closed)[j].second, " ", arg, "\n  ensures holds_",
                 (*closed)[i].second, " ", self, " ==> holds_",
                 (*closed)[j].second, " ", self, " = false\n");
    for (const ViewReq &q : reqs) {
      bool ensures = false;
      for (const Node *c : q.contracts)
        ensures |= c->kind == NodeKind::Ensures;
      if (q.inout || !ensures)
        continue;
      std::map<std::string, std::string> rename = inTheory;
      rename[receiver(q)] = self;
      rename["result"] = cat("(", q.name, "_of", args(q, self), ")");
      std::string cs;
      std::vector<uint32_t> ends = contractEnds(q.contracts, text);
      for (size_t i = 0; i < q.contracts.size(); ++i)
        cs += cat("\n  ", text.contract(*q.contracts[i], ends[i], rename));
      append(out, "  let axiom ", q.name, "_contract",
             params(q, self, recvType, ""), cs, "\n");
    }
    for (const Law &l : laws) {
      std::string cs;
      std::vector<uint32_t> ends = contractEnds(l.contracts, text);
      for (size_t i = 0; i < l.contracts.size(); ++i)
        cs += cat("\n  ", text.contract(*l.contracts[i], ends[i], inTheory));
      append(out, "  let axiom ", l.name, "_law (", l.param, " : ", recvType,
             ")", cs, "\n");
    }
    return cat(out, "end\n\n");
  };
  std::string src = cat("@trusted\n", theorySource(theory, boxType));
  if (closed) {
    append(src, "let ", boxType, "_shape = type { tag : u8 }\n\n");
    src += theorySource(cat(theory, "_shape"), cat(boxType, "_shape"));
    src += cat("let ", boxType, " = type {");
    for (int w = 0; w < words; ++w)
      src += cat(std::string(w ? ";" : ""), " w", w, " : u64");
    src += " }\n\n";
  } else {
    append(src, "let ", boxType, " = type { tag : u8 }\n\n");
  }
  append(src, "let spec full (b : ", boxType, ") : bool = ", theory,
         ".full_box b\n");
  append(src, "let spec unknown (b : ", boxType, ") : bool = true\n\n");
  // Whether two boxes hold the same type: a walk's invariant over its
  // copy of the box, so each call in the loop is to the type's entry by
  // name where the walk sees the `widen`.
  append(src, "let spec ", theory, "_same (a : ", boxType, ") (b : ", boxType,
         ") : bool =");
  if (closed && !closed->empty()) {
    for (size_t i = 0; i < closed->size(); ++i)
      append(src, i ? " &&" : "", " ", theory, ".holds_", (*closed)[i].second,
             " a = ", theory, ".holds_", (*closed)[i].second, " b");
  } else {
    src += " true";
  }
  src += "\n\n";
  // The descriptor's entries: the requirements with code, in order.
  std::vector<const ViewReq *> callable;
  for (const ViewReq &q : reqs)
    if (!q.spec)
      callable.push_back(&q);
  for (const ViewReq &q : reqs) {
    const std::string recv = receiver(q);
    if (q.spec) {
      // A model function: the theory's, read in contracts only.
      append(src, "let spec ", q.name, params(q, recv, boxType, ""), " : ",
             q.result, " = ", theory, ".", q.name, "_of", args(q, recv),
             "\n\n");
      continue;
    }
    const std::string mods = q.inout ? "inout mutable " : "";
    const std::string boxMods = q.inout ? mods : reads;
    std::map<std::string, std::string> onSelf = outside;
    onSelf[recv] = self;
    const std::map<std::string, std::string> &onBox = outside;
    // What a call through the box gives: its result, the theory's
    // function of the box; or for `step`, the requirement's own
    // `ensures`, over the box's model, and the box still holds its type.
    auto post = [&](const std::string &b,
                    const std::map<std::string, std::string> &rename) {
      if (!q.inout) {
        std::string out = cat("\n  ensures result = ", theory, ".", q.name,
                              "_of", args(q, b));
        return out;
      }
      std::string out = contracts(q, NodeKind::Ensures, rename);
      if (closed)
        for (const auto &[t, id] : *closed)
          append(out, "\n  ensures ", theory, ".holds_", id, " ", b, " = old (",
                 theory, ".holds_", id, " ", b, ")");
      return out;
    };
    const std::string call = cat(theory, "_call_", q.name);
    append(src, "let ", call, params(q, self, boxType, boxMods), " : ",
           q.result, contracts(q, NodeKind::Requires, onSelf),
           post(self, onSelf), boxCosts(q.contracts, text, onSelf),
           "\n= abort ()\n\n");
    const int entryNo = static_cast<int>(
        std::find(callable.begin(), callable.end(), &q) - callable.begin());
    if (closed) {
      BoxOp op;
      op.kind = BoxOp::Call;
      op.entry = entryNo;
      op.words = words;
      op.function = !q.inout;
      ops[call] = op;
      for (const auto &[t, id] : *closed) {
        std::map<std::string, std::string> onValue;
        onValue[recv] = self;
        std::string thunk;
        append(thunk, theory, "_thunk_", q.name, "_", id);
        if (q.inout)
          inoutThunks.insert(thunk);
        append(src, "let ", thunk, params(q, self, t, mods), " : ", q.result,
               contracts(q, NodeKind::Requires, onValue),
               boxCosts(q.contracts, text, onValue), "\n= ", q.name,
               args(q, self), "\n\n");
      }
    }
    append(src, "let ", q.name, params(q, recv, boxType, boxMods), " : ",
           q.result, contracts(q, NodeKind::Requires, onBox), post(recv, onBox),
           boxCosts(q.contracts, text, onBox), "\n= ", call, args(q, recv),
           "\n\n");
    // Where the verifier proves which type the box holds, the call is to
    // that type's entry by name: the box is erased to its value there.
    if (closed)
      for (const auto &[t, id] : *closed) {
        std::string direct;
        append(direct, theory, "_direct_", q.name, "_", id);
        BoxOp d;
        d.kind = BoxOp::Call;
        d.entry = entryNo;
        d.words = words;
        d.function = !q.inout;
        append(d.direct, "pia$t$", id, "$", m, "$", std::to_string(entryNo));
        ops[direct] = d;
        std::string holds;
        append(holds, theory, ".holds_", id);
        append(src, "let ", direct, params(q, self, boxType, boxMods), " : ",
               q.result, contracts(q, NodeKind::Requires, onSelf),
               "\n  requires ", holds, " ", self, post(self, onSelf),
               boxCosts(q.contracts, text, onSelf), "\n= abort ()\n\n");
        append(src, "let ", q.name, params(q, recv, boxType, boxMods), " : ",
               q.result, contracts(q, NodeKind::Requires, onBox),
               "\n  requires ", holds, " ", recv, post(recv, onBox),
               boxCosts(q.contracts, text, onBox), "\n= ", direct,
               args(q, recv), "\n\n");
        directs.insert(q.name);
      }
  }
  const std::string cref = conceptRef(kViewConcept);
  if (!closed) {
    append(src, "let widen (t : type where ", cref, " t ", entry,
           ") (v : t) : ", boxType, "\n= { tag = 0 }\n\n");
    return src;
  }
  append(src, "let ", theory, "_check (t : type where ", cref, " t ", entry,
         ") (v : t) : unit = ()\n\n");
  // A box that may own a block gives it back when dropped, through its
  // descriptor's drop entry, which for a view held inline does nothing.
  if (owning) {
    const std::string dropThrough = cat(theory, "_drop");
    BoxOp d;
    d.kind = BoxOp::Drop;
    ops[dropThrough] = d;
    append(src, "let ", dropThrough, " (b : moved ", boxType,
           ") : unit = abort ()\n\n");
    append(src, "let drop (b : moved ", boxType, ") : unit = ", dropThrough,
           " b\n\n");
    // Its consumers: Pia.Range's count_view, every_view and any_view walk
    // a copy of the view they lend, and a box that owns a block is not
    // copied, so these take it moved and walk it, dropping it at the end.
    const std::string bx = cat("(b : moved ", boxType, ")");
    const std::string fq =
        cat("(f : type where Function f ", entry, " bool) (q : f) ");
    append(src, "let ", theory, "_count ", bx,
           " : usize\n  requires ok b\n  ensures result = old (rest_len b)\n"
           "= let y : mutable = b in\n  let n : mutable usize = 0 in\n"
           "  while more y\n    invariant ok y\n"
           "    invariant n + rest_len y = old (rest_len b)\n"
           "    decreases left y\n  do\n    step y;\n    n <- n + 1\n"
           "  done;\n  n\n\n");
    for (const char *what : {"every", "any"}) {
      const bool every = std::string(what) == "every";
      const std::string acc = every ? "all" : "found";
      const std::string all = every ? "forall" : "exists";
      append(src, "let ", theory, "_", what, " ", fq, bx,
             " : bool\n  requires ok b\n  ensures result = (", all,
             " (i in 0 .. old (rest_len b)). q (old (rest_at b i)))\n"
             "= let y : mutable = b in\n  let ",
             acc, " : mutable = ", every ? "true" : "false",
             " in\n  let k : mutable usize = 0 in\n  while ",
             every ? "all" : "found = false",
             " && more y\n"
             "    invariant ok y && k <= old (rest_len b) && rest_len y = old "
             "(rest_len b) - k\n"
             "    invariant forall (i in 0 .. rest_len y). rest_at y i = old "
             "(rest_at b (i + k))\n    invariant ",
             acc, " = (", all,
             " (i in 0 .. k). q (old (rest_at b i)))\n"
             "    decreases left y\n  do\n"
             "    assert (item y = old (rest_at b k));\n    ",
             acc, " <- q (item y);\n    step y;\n    k <- k + 1\n  done;\n  ",
             acc, "\n\n");
    }
  }
  for (const auto &[t, id] : *closed) {
    std::string pack;
    append(pack, theory, "_pack_", id);
    BoxOp op;
    op.kind = BoxOp::Pack;
    append(op.descriptor, "pia$t$", id, "$", m);
    for (const ViewReq *q : callable) {
      op.thunks.emplace_back();
      append(op.thunks.back(), theory, "_thunk_", q->name, "_", id);
      if (!q->inout)
        op.functions.emplace_back(op.thunks.back(), q->name);
    }
    // The box's model is the value's: each model function of the box is
    // the value's, and so is each one with code, in contracts.
    std::vector<std::string> model;
    for (const ViewReq &q : reqs) {
      if (q.inout || !q.spec)
        continue;
      std::string bound, extra;
      for (const Param &p : q.params)
        if (!p.receiver) {
          append(bound, "(", p.name, " : ", p.type, ") ");
          extra += cat(" ", p.name);
        }
      std::string fact;
      if (!bound.empty())
        append(fact, "forall ", bound, ". ");
      append(fact, theory, ".", q.name, "_of result", extra, " = ", q.name,
             " v", extra);
      model.push_back(std::move(fact));
    }
    std::string ensures;
    for (const std::string &c : model)
      append(ensures, "\n  ensures ", c);
    std::string holds;
    append(holds, theory, ".holds_", id);
    const std::string loan = lent.count(t) ? "borrowed(v) " : "";
    if (!spills.count(t)) {
      ops[pack] = op;
      append(src, "let ", pack, " (v : ", t, ") : ", loan, boxType,
             "\n  ensures ", holds, " result", ensures, "\n= abort ()\n\n");
      append(src, "let widen (v : ", t, ") : ", loan, boxType, "\n  ensures ",
             holds, " result", ensures, "\n= ", theory, "_check v;\n  ", pack,
             " v\n\n");
      continue;
    }
    // Too large for the line: the view goes in a block from the heap,
    // which the box's drop gives back, and boxing it fails when the heap
    // has no room. Codegen asks for the block only when the view does not
    // fit the target's line, which is larger on some targets.
    std::string give;
    append(give, theory, "_give_", id);
    BoxOp g;
    g.kind = BoxOp::Give;
    g.lease = "pia$l$heap";
    g.words = words;
    ops[give] = g;
    op.lease = g.lease;
    ops[pack] = op;
    std::string inOk = cat(holds, " b");
    for (const std::string &c : model) {
      std::string onB = c;
      for (size_t at = onB.find("_of result"); at != std::string::npos;
           at = onB.find("_of result", at))
        onB.replace(at, 10, "_of b");
      inOk += cat(" && (", onB, ")");
    }
    append(src, "let ", give, " (v : borrowed ", t, ") : u64\n= abort ()\n\n");
    append(src, "let ", pack, " (blk : u64) (v : ", t, ") : ", loan, boxType,
           "\n  requires blk > 0\n  ensures ", holds, " result", ensures,
           "\n= abort ()\n\n");
    append(src, "let widen (v : ", t, ") : ", loan, "result ", boxType, " ",
           oom, "\n  ensures (match result with | Ok b -> ", inOk,
           " | Err _ -> true)\n= ", theory, "_check v;\n  let blk = ", give,
           " v in\n  if blk = 0 then Err OutOfMemory else Ok (", pack,
           " blk v)\n\n");
  }
  return src;
}

// The types this program gives a drop, `let drop (x : moved t) : unit`,
// the `Drop` concept met by name (ADR 0034): a box over a concept that
// holds one drops it through its descriptor.
std::set<std::string>
droppedTypes(const Node &program,
             std::map<std::string, const Node *> *stateful) {
  std::set<std::string> out;
  for (const NodePtr &item : program.kids) {
    if (item->kind != NodeKind::LetItem || item->text != "drop" ||
        item->kids.empty() || item->kids[0]->kind != NodeKind::Params)
      continue;
    const Node &ps = *item->kids[0];
    if (ps.kids.size() != 1 || ps.kids[0]->kind != NodeKind::Param ||
        ps.kids[0]->kids.empty())
      continue;
    const Node &annot = *ps.kids[0]->kids[0];
    if (annot.kind != NodeKind::Annot || annot.kids.size() < 2 ||
        annot.kids[1]->kind != NodeKind::TypeName)
      continue;
    if (!hasWord(annot.kids[0]->text, "moved"))
      continue;
    out.insert(annot.kids[1]->text);
    if (stateful && !sema::statesTaken(*item).empty())
      (*stateful)[annot.kids[1]->text] = item.get();
  }
  return out;
}

// Whether `n` states the state of the box `name`: applies `full` or
// `unknown` to it (or the theory's facts they stand for).
bool statesState(const Node &n, const std::string &name) {
  // The box itself, or an element of a slice of boxes, `xs.[i]`.
  auto names = [&](const Node &a) {
    const Node *b = &a;
    if (b->kind == NodeKind::Index && !b->kids.empty())
      b = b->kids[0].get();
    return b->kind == NodeKind::Name && b->text == name;
  };
  if (n.kind == NodeKind::Apply && n.kids.size() == 2 && names(*n.kids[1])) {
    const Node &f = *n.kids[0];
    if ((f.kind == NodeKind::Name &&
         (f.text == "full" || f.text == "unknown")) ||
        (f.kind == NodeKind::Field && f.text == "full_box"))
      return true;
  }
  for (const NodePtr &k : n.kids)
    if (statesState(*k, name))
      return true;
  return false;
}

bool statedIn(const std::vector<const Node *> &contracts, NodeKind kind,
              const std::string &name) {
  for (const Node *c : contracts)
    if (c->kind == kind && statesState(*c, name))
      return true;
  return false;
}

using Params = std::vector<std::tuple<std::string, std::string, const Node *>>;

// Every contract states the state of each box over a concept in its
// signature (Dean, 2026-11-28): a box it takes, in a `requires`, and a box
// it hands out, as its result or an `inout` or `out` parameter, in an
// `ensures`. `params` are the parameters' names, modifiers and types, and
// `boxes` the box types.
void checkStated(const std::string &fn, syntax::SourceLoc at,
                 const Params &params, const Node *result,
                 const std::vector<const Node *> &contracts,
                 const std::set<std::string> &boxes,
                 syntax::Diagnostics &diags) {
  auto isBox = [&](const Node *t) {
    return t && t->kind == NodeKind::TypeName && boxes.count(t->text);
  };
  // A slice or array of boxes: each element is a box of its own, so its
  // state is stated element by element, `forall (i in 0 .. len xs). full
  // xs.[i]`.
  auto isBoxes = [&](const Node *t) {
    return t &&
           (t->kind == NodeKind::SliceType || t->kind == NodeKind::ArrayType) &&
           !t->kids.empty() && isBox(t->kids[0].get());
  };
  for (const auto &[name, mods, type] : params) {
    bool many = isBoxes(type);
    if (!isBox(type) && !many)
      continue;
    bool out = hasWord(mods, "out");
    // A caller sees what a function writes into a mutable slice.
    bool inout = hasWord(mods, "inout") || (many && hasWord(mods, "mutable"));
    if (many) {
      std::string each;
      append(each, "forall (i in 0 .. len ", name, "). full ", name, ".[i]");
      if (!out && !statedIn(contracts, NodeKind::Requires, name)) {
        std::string msg;
        append(msg, "'", fn, "' takes the boxes in '", name,
               "' and states no state for them: add 'requires ", each,
               "', or 'unknown' for an element callers may pass in any "
               "state (ADR 0046: each box in a slice is its own, and every "
               "contract states its state)");
        diags.error(at, msg);
      }
      if ((out || inout) && !statedIn(contracts, NodeKind::Ensures, name)) {
        std::string msg;
        append(msg, "'", fn, "' may write the boxes in '", name,
               "' and states no state it leaves them in: add 'ensures ", each,
               "' (ADR 0046: each box in a slice is its own, and every "
               "contract states its state)");
        diags.error(at, msg);
      }
      continue;
    }
    if (!out && !statedIn(contracts, NodeKind::Requires, name)) {
      std::string msg;
      append(msg, "'", fn, "' takes the box '", name,
             "' and states no state for it: add 'requires full ", name,
             "', or 'requires unknown ", name,
             "' when callers may pass any (ADR 0046: every contract states a "
             "box's state)");
      diags.error(at, msg);
    }
    if ((out || inout) && !statedIn(contracts, NodeKind::Ensures, name)) {
      std::string msg;
      append(msg, "'", fn, "' hands back the box '", name,
             "' and states no state it leaves it in: add 'ensures full ", name,
             "', 'ensures full ", name, " = false' or 'ensures unknown ", name,
             "' (ADR 0046: every contract states a box's state)");
      diags.error(at, msg);
    }
  }
  if (isBox(result) && !statedIn(contracts, NodeKind::Ensures, "result"))
    diags.error(at, cat("'", fn,
                        "' returns a box and states no state for it: "
                        "add 'ensures full result' or 'ensures unknown result' "
                        "(ADR 0046: every contract states a box's state)"));
}

// The state check over the program's own functions and the functions its
// interfaces declare. A definition with no contract of its own inherits
// its interface's (ADR 0077), so the interface's is checked instead.
void checkStates(const Node &program, const std::set<std::string> &boxes,
                 syntax::Diagnostics &diags) {
  std::set<std::string> declared;
  for (const NodePtr &item : program.kids) {
    if (item->kind != NodeKind::Interface)
      continue;
    for (const NodePtr &k : item->kids) {
      if (k->kind != NodeKind::SigVal || k->kids.size() < 3 ||
          k->kids[0]->kids.size() < 2)
        continue;
      declared.insert(k->text);
      Params params;
      const Node *cur = k->kids[0]->kids[1].get();
      for (; cur->kind == NodeKind::ArrowType; cur = cur->kids[1].get()) {
        const Node &d = *cur->kids[0];
        if (d.kind != NodeKind::Domain || d.kids.size() < 2)
          continue;
        params.emplace_back(d.text, d.kids[0]->text, d.kids[1].get());
      }
      std::vector<const Node *> contracts;
      for (const NodePtr &c : k->kids[2]->kids)
        contracts.push_back(c.get());
      checkStated(k->text, k->loc, params, cur, contracts, boxes, diags);
    }
  }
  for (const NodePtr &item : program.kids) {
    if (item->kind != NodeKind::LetItem || item->kids.size() < 3 ||
        item->kids[0]->kind != NodeKind::Params)
      continue;
    const Node *ret = nullptr, *cs = nullptr;
    for (const NodePtr &k : item->kids) {
      if (k->kind == NodeKind::RetAnnot && !k->kids.empty() &&
          k->kids[0]->kind == NodeKind::Annot && k->kids[0]->kids.size() > 1)
        ret = k->kids[0]->kids[1].get();
      if (k->kind == NodeKind::Contracts)
        cs = k.get();
    }
    std::vector<const Node *> contracts;
    if (cs)
      for (const NodePtr &c : cs->kids)
        contracts.push_back(c.get());
    if (contracts.empty() && declared.count(item->text))
      continue;
    Params params;
    for (const NodePtr &p : item->kids[0]->kids) {
      if (p->kind != NodeKind::Param || p->kids.empty() ||
          p->kids[0]->kind != NodeKind::Annot || p->kids[0]->kids.size() < 2)
        continue;
      params.emplace_back(p->text, p->kids[0]->kids[0]->text,
                          p->kids[0]->kids[1].get());
    }
    checkStated(item->text, item->loc, params, ret, contracts, boxes, diags);
  }
}

}  // namespace

// The boxes made so far; like boxOps(), it outlives the program's clone.
static std::set<std::string> &conceptBoxes() {
  struct Notes {
    std::set<std::string> names;
  };
  return syntax::Compilation::current().notes<Notes>().names;
}

bool isConceptBox(const std::string &name) {
  return conceptBoxes().count(name) != 0;
}

bool hasErasedBoxes(const Node &program) {
  return !unsizedTypes(program).empty() ||
         (!ownView(program) &&
          (writesView(program, false) || exportsView(program)));
}

std::string boxUncallable(const Node &item) {
  if (item.flags.find("box_uncallable") == std::string::npos) return "";
  auto it = uncallable().find(item.text);
  return it == uncallable().end() ? "" : it->second;
}

BoxOp boxOp(const Node &item) {
  if (item.flags.find("box_op") == std::string::npos)
    return {};
  auto it = boxOps().find(item.text);
  return it == boxOps().end() ? BoxOp{} : it->second;
}

namespace {

// Gives `n` and everything in it the location `at`.
void relocate(Node &n, syntax::SourceLoc at) {
  n.loc = at;
  for (NodePtr &k : n.kids)
    relocate(*k, at);
}

// What shows the type `box` to another module, or null: this program's
// interface, or an item it imports.
const Node *shownElsewhere(const Node &program, const std::string &box) {
  for (const NodePtr &item : program.kids)
    if ((item->kind == NodeKind::Interface ||
         item->text.find('.') != std::string::npos) &&
        mentionsName(*item, box))
      return item.get();
  return nullptr;
}

// Adds the items of `view entry`, spelled `box_view_<id>`, to `program`.
// False after an error.
bool expandView(Node &program, const std::string &id, const std::string &entry,
                syntax::SourceLoc use, const Node *conceptItem, Text &text,
                const std::map<std::string, std::vector<std::string>> *widened,
                const ViewFacts *facts, const std::string &oom, int words,
                syntax::Diagnostics &diags) {
  // The widened types' source texts, from the first pass, each with the
  // identifier it is spelled by; and those too large for the line, with
  // where the first is widened.
  std::set<std::string> spills, lent;
  syntax::SourceLoc at = program.loc;
  if (facts) {
    if (auto sp = facts->spills.find(cat("view_", id));
        sp != facts->spills.end())
      for (const auto &[t, where] : sp->second) {
        if (spills.empty())
          at = where;
        spills.insert(t);
      }
    if (auto l = facts->lent.find(cat("view_", id)); l != facts->lent.end())
      lent = l->second;
  }
  // Such a box owns its block, which only this module knows: another one
  // copies every `view e` freely, and would give the block back twice.
  if (!spills.empty()) {
    if (const Node *shown = shownElsewhere(program, cat("box_view_", id))) {
      std::string message;
      append(message, "a view of ", *spills.begin(),
             " is too large for a 'view ", entry,
             "' box's line, so its box owns a block from the heap, and ",
             shown->kind == NodeKind::Interface
                 ? cat("the interface '", shown->text, "' shows 'view ", entry,
                       "' to")
                 : cat("'", shown->text, "' shares 'view ", entry, "' with"),
             " other modules, which copy it as one that owns nothing: box a "
             "smaller view, or keep this one inside the module (#2529)");
      diags.error(at, message);
      return false;
    }
  }
  std::vector<std::pair<std::string, std::string>> types;
  const std::vector<std::pair<std::string, std::string>> *closed = nullptr;
  if (widened) {
    if (auto w = widened->find(cat("view_", id)); w != widened->end())
      for (const std::string &t : w->second)
        types.emplace_back(t, identOf(t));
    closed = &types;
  }
  Text *from = &text;
  std::string definition = syntax::importedDefinitionText(kViewConcept);
  NodePtr reread;
  Text imported{definition, {}};
  if (!definition.empty()) {
    syntax::Diagnostics quiet;
    reread = syntax::parseProgram(definition, quiet);
    if (!quiet.hasErrors() && reread && !reread->kids.empty() &&
        syntax::isConceptItem(*reread->kids[0])) {
      syntax::LexOptions lexImported;
      imported.tokens = syntax::tokenize(definition, quiet, lexImported);
      conceptItem = reread->kids[0].get();
      from = &imported;
    }
  }
  const std::string m = cat("view_", id);
  const std::string theory = cat("erased_", m);
  conceptBoxes().insert(cat("box_", m));
  std::map<std::string, BoxOp> ops;
  std::set<std::string> directs, inoutThunks;
  std::string src =
      viewSource(entry, *conceptItem, *from, closed, spills, lent, oom, words,
                 ops, directs, inoutThunks, diags, at);
  if (diags.hasErrors())
    return false;
  syntax::Diagnostics local;
  NodePtr extra = syntax::parseProgram(src, local);
  if (local.hasErrors() || !extra) {
    std::string message;
    append(message, "the box 'view ", entry,
           "' could not be made from Pia.Range's View:\n", src);
    diags.error(program.loc, message);
    return false;
  }
  auto flag = [](Node &k, const char *f) {
    k.flags += k.flags.empty() ? f : std::string(" ") + f;
  };
  std::map<std::string, int> seen;
  for (NodePtr &k : extra->kids) {
    if (k->kind == NodeKind::FileAttr)
      continue;
    renameConcept(*k, kViewConcept);
    // A requirement's function on the box only forwards, and a thunk only
    // calls the type's own (IRGen's `wrappers_`).
    if (k->kind == NodeKind::LetItem) {
      if (directs.count(k->text))
        flag(*k, "box_forward");
      else if (k->text.find("_thunk_") != std::string::npos)
        flag(*k, "box_thunk");
    }
    if (k->kind == NodeKind::LetItem && directs.count(k->text) &&
        seen[k->text]++ > 0)
      flag(*k, "box_direct");
    if (k->kind == NodeKind::Theory)
      k->flags = closed && k->text == theory ? "box modelled" : "box";
    if (k->kind == NodeKind::LetItem)
      if (auto o = ops.find(k->text); o != ops.end()) {
        boxOps()[k->text] = o->second;
        flag(*k, "box_op");
      }
    if (k->kind == NodeKind::LetItem &&
        (k->text == "widen" || k->text == theory + "_check"))
      flag(*k, "box_widen");
    if (k->kind == NodeKind::LetItem && inoutThunks.count(k->text))
      flag(*k, "box_inout");
    // Its goals and errors are at the first `view e` the program writes,
    // not at lines of the generated source past the program's end.
    relocate(*k, use);
    program.kids.push_back(std::move(k));
  }
  return true;
}

} // namespace

void expandErasedBoxes(
    Node &program, std::string_view source, syntax::Diagnostics &diags,
    const std::map<std::string, std::vector<std::string>> *widened, int words,
    const ViewFacts *facts) {
  std::set<std::string> unsized = unsizedTypes(program);
  std::map<std::string, const Node *> cs = concepts(program);
  // Each concept boxed, at its first `box C` in the program.
  std::map<std::string, syntax::SourceLoc> used;
  SharedNames shared = sharedNames(program);
  // Shared's `box_in`, by its full name, which an import's alias stands
  // for here.
  std::set<std::string> sharedBox;
  if (!shared.shared.empty())
    sharedBox.insert(cat(shared.shared, ".box_in"));
  // `view e`, a box over Pia.Range's View at e (ADR 0105, views as
  // boxes), by the name e is spelled by.
  std::map<std::string, std::string> views;
  std::map<std::string, syntax::SourceLoc> viewAt;
  if (!ownView(program))
    boxExportedViews(program, cs.count(kViewConcept) != 0, views, viewAt,
                     diags);
  if (!ownView(program))
    for (NodePtr &item : program.kids)
      if (!syntax::isConceptItem(*item))
        rewriteViews(*item, false, cs.count(kViewConcept) != 0, views, viewAt,
                     diags);
  for (NodePtr &item : program.kids) {
    if (syntax::isConceptItem(*item)) continue;
    rewriteTypes(*item, false, unsized, cs, used, diags, sharedBox);
  }
  if (diags.hasErrors() || (used.empty() && views.empty()))
    return;
  // Once, in the first pass: the second sees the same program.
  if (!widened && !used.empty()) {
    std::set<std::string> boxes;
    for (const auto &[c, at] : used)
      boxes.insert(cat("box_", mangle(c)));
    checkStates(program, boxes, diags);
    if (diags.hasErrors())
      return;
  }
  // A box is one cache line whose layout is the target's and whose
  // descriptor's is the concept's (the cache-line amendment), so another
  // module that sees the concept makes the same box: an interface may show
  // one, and a module may box values of a concept it imports. The interface
  // lists the box as a type of its own, as `box C` reads in its artifact;
  // to C (@abi(c)) it is an opaque block of that size.
  for (NodePtr &item : program.kids) {
    if (item->kind != NodeKind::Interface)
      continue;
    std::set<std::string> shown;
    for (const NodePtr &k : item->kids)
      if (k->kind == NodeKind::SigVal || k->kind == NodeKind::SigType)
        for (const auto &[u, at] : used)
          if (mentionsName(*k, cat("box_", mangle(u))))
            shown.insert(cat("box_", mangle(u)));
    for (const NodePtr &k : item->kids)
      if (k->kind == NodeKind::SigVal || k->kind == NodeKind::SigType)
        for (const auto &[id, entry] : views)
          if (mentionsName(*k, cat("box_view_", id)))
            shown.insert(cat("box_view_", id));
    for (const std::string &b : shown) {
      syntax::Diagnostics local;
      NodePtr sig = syntax::parseProgram(
          cat("interface I = sig\n  let ", b, " : type\nend\n"), local);
      if (!sig || sig->kids.empty()) continue;
      for (NodePtr &k : sig->kids[0]->kids)
        if (k->kind == NodeKind::SigVal || k->kind == NodeKind::SigType)
          item->kids.push_back(std::move(k));
    }
  }
  if (diags.hasErrors()) return;
  if (source.empty()) {
    diags.error(program.loc, "a box over a concept needs the program's "
                             "source, which this tool does not give yet");
    return;
  }
  Text text{source, {}};
  syntax::LexOptions lex;
  text.tokens = syntax::tokenize(source, diags, lex);
  std::string box = unsized.empty() ? std::string() : *unsized.begin();
  std::map<std::string, const Node *> statefulDrops;
  std::set<std::string> drops = droppedTypes(program, &statefulDrops);
  if (facts)
    drops.insert(facts->dropped.begin(), facts->dropped.end());
  LeaseNames lease = leaseNames(program);
  // What `take` and `consume` return when the box holds another type:
  // one error for every concept.
  bool defined = used.empty();
  for (const NodePtr &item : program.kids)
    defined |= item->text == "box_mismatch";
  if (!defined) {
    syntax::Diagnostics local;
    NodePtr mismatch =
        syntax::parseProgram("let box_mismatch = type | Mismatch\n", local);
    if (mismatch)
      for (NodePtr &k : mismatch->kids)
        if (k->kind != NodeKind::FileAttr)
          program.kids.push_back(std::move(k));
  }
  for (const auto &[c, at] : used) {
    std::map<std::string, std::string> whyNot;
    std::map<std::string, BoxOp> ops;
    std::set<std::string> directs;
    const std::vector<std::string> *closed = nullptr;
    // The second pass knows what the module widens, which may be nothing:
    // a box it only receives, from a module that boxed values.
    static const std::vector<std::string> none;
    if (widened) {
      auto w = widened->find(c);
      closed = w != widened->end() ? &w->second : &none;
    }
    // A box's drop runs where no state is passed: at the end of a scope,
    // through the descriptor. So the drop of a type it holds cannot use
    // module state yet (#1226), and saying so beats never calling it.
    if (closed)
      for (const std::string &t : *closed) {
        auto d = statefulDrops.find(t);
        if (d == statefulDrops.end())
          continue;
        std::string states;
        for (const std::string &state : sema::statesTaken(*d->second))
          append(states, states.empty() ? "'" : ", '", state, "'");
        std::string message;
        append(message, "a box over '", c, "' holds a '", t,
               "', whose drop uses the module state ", states,
               ", but a box drops what it holds through its descriptor, "
               "where no state is passed (#1226); keep the drop off module "
               "state, or do not box a '",
               t, "'");
        diags.error(d->second->loc, message);
      }
    if (diags.hasErrors())
      return;
    // An imported concept's nodes sit at the import, so its requirements'
    // contracts are read from its interface artifact's text instead.
    const Node *conceptItem = cs.at(c);
    Text *from = &text;
    std::string definition = syntax::importedDefinitionText(c);
    NodePtr reread;
    Text imported{definition, {}};
    if (!definition.empty()) {
      syntax::Diagnostics quiet;
      reread = syntax::parseProgram(definition, quiet);
      if (!quiet.hasErrors() && reread && !reread->kids.empty() &&
          syntax::isConceptItem(*reread->kids[0])) {
        syntax::LexOptions lexImported;
        imported.tokens = syntax::tokenize(definition, quiet, lexImported);
        conceptItem = reread->kids[0].get();
        from = &imported;
      }
    }
    conceptBoxes().insert(cat("box_", mangle(c)));
    std::string src = erasedSource(c, *conceptItem, box, *from, whyNot, closed,
                                   words, drops, ops, directs, lease, shared,
                                   crossesModules(program, c), diags);
    if (diags.hasErrors()) return;
    syntax::Diagnostics local;
    NodePtr extra = syntax::parseProgram(src, local);
    if (local.hasErrors() || !extra) {
      std::string message;
      append(message, "the box over '", c,
             "' could not be made from this concept's requirements:\n", src);
      diags.error(cs.at(c)->loc, message);
      return;
    }
    std::map<std::string, int> seen;
    for (NodePtr &k : extra->kids) {
      if (k->kind == NodeKind::FileAttr) continue;
      renameConcept(*k, c);
      if (closed)
        for (const std::string &t : *closed)
          renameConcept(*k, t);
      if (!shared.shared.empty())
        for (const char *name : {".Lease"})
          renameConcept(*k, shared.pool + name);
      if (!shared.shared.empty())
        for (const char *name : {".block_in", ".free_block"})
          renameConcept(*k, shared.shared + name);
      // A requirement's overloads after the first call a type's entry by
      // name, each for the one type its precondition proves.
      if (k->kind == NodeKind::LetItem && directs.count(k->text)) {
        k->flags += k->flags.empty() ? "box_forward" : " box_forward";
        if (seen[k->text]++ > 0)
          k->flags += " box_direct";
      } else if (k->kind == NodeKind::LetItem && k->text == "drop") {
        k->flags += k->flags.empty() ? "box_forward" : " box_forward";
      } else if (k->kind == NodeKind::LetItem &&
                 (k->text.find("_thunk_") != std::string::npos ||
                  k->text.find("_dropthunk_") != std::string::npos)) {
        k->flags += k->flags.empty() ? "box_thunk" : " box_thunk";
      }
      // Its axioms hold of every type `widen` boxes, by the use check. The
      // box's theory is consistent when its shape's is, which the verifier
      // checks, so only the shape's is checked.
      if (k->kind == NodeKind::Theory)
        k->flags =
            closed && k->text == "erased_" + mangle(c) ? "box modelled" : "box";
      // A function whose body is a box's own op: a proxy to the verifier.
      if (k->kind == NodeKind::LetItem)
        if (auto o = ops.find(k->text); o != ops.end()) {
          boxOps()[k->text] = o->second;
          k->flags += k->flags.empty() ? "box_op" : " box_op";
        }
      if (k->kind == NodeKind::LetItem &&
          (k->text == "widen" || k->text == "make" || k->text == "make_in" ||
           k->text == "erased_" + mangle(c) + "_check"))
        k->flags += k->flags.empty() ? "box_widen" : " box_widen";
      // The stubs for requirements a box cannot forward.
      if (k->kind == NodeKind::LetItem)
        if (auto w = whyNot.find(k->text); w != whyNot.end()) {
          uncallable()[k->text] =
              cat("'", k->text, "' cannot be called through a box over '", c,
                  "': ", w->second, " (ADR 0046, section 4)");
          k->flags += k->flags.empty() ? "box_uncallable" : " box_uncallable";
        }
      // Its goals and errors are at the first `box C` the program writes,
      // not at lines of the generated source past the program's end.
      relocate(*k, at);
      program.kids.push_back(std::move(k));
    }
  }
  for (const auto &[id, entry] : views)
    if (!expandView(program, id, entry, viewAt[id], cs.at(kViewConcept), text,
                    widened, facts, viewOom(program, lease), words, diags))
      return;
}

}  // namespace pia::irgen
