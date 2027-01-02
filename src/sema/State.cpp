#include "sema/State.h"

#include "sema/Sema.h"
#include "syntax/Embeds.h"
#include "syntax/Init.h"
#include "syntax/Interfaces.h"
#include "syntax/NamedStates.h"
#include "syntax/Parser.h"
#include "syntax/Sides.h"

#include "support/Cat.h"
#include <algorithm>
#include <cstdlib>
#include <functional>
#include <optional>

namespace pia::sema {

using syntax::makeNode;
using syntax::Node;
using syntax::NodeKind;
using syntax::NodePtr;

bool isImportedStatic(const Node &item) {
  if (item.kind != NodeKind::LetItem || item.kids.size() < 4 ||
      item.flags.find("from:") == std::string::npos ||
      item.text.find('.') == std::string::npos || item.kids[0]->kids.empty())
    return false;
  if (syntax::cellsItem(item))
    return true;
  const Node &ret = *item.kids[1];
  return ret.kind == NodeKind::RetAnnot && !ret.kids.empty() &&
         ret.kids[0]->kind == NodeKind::Annot &&
         ret.kids[0]->kids[0]->text.find("mutable") != std::string::npos;
}

bool stateMark(const Node &item, std::string_view mark) {
  if (item.kids.size() < 2 || item.kids[1]->kind != NodeKind::RetAnnot ||
      item.kids[1]->kids.size() < 2)
    return false;
  for (const NodePtr &a : item.kids[1]->kids[1]->kids)
    if (a->kind == NodeKind::Attribute && a->text == mark)
      return true;
  return false;
}

bool isStateItem(const Node &item) {
  if (item.kind != NodeKind::LetItem || item.kids.size() < 4)
    return false;
  if (item.flags.find("meta") != std::string::npos)
    return false;
  // A mutable @embed binding is an error Sema reports, not state.
  if (syntax::findEmbedAttr(item))
    return false;
  if (!item.kids[0]->kids.empty())
    return false; // parameters
  const Node &ret = *item.kids[1];
  if (ret.kind != NodeKind::RetAnnot || ret.kids.empty() ||
      ret.kids[0]->kind != NodeKind::Annot)
    return false;
  const Node &mods = *ret.kids[0]->kids[0];
  return mods.text.find("mutable") != std::string::npos;
}

std::vector<std::string> statesTaken(const Node &item) {
  std::vector<std::string> out;
  if ((item.kind != NodeKind::LetItem && item.kind != NodeKind::SigVal) ||
      item.kids.empty())
    return out;
  const std::string &list = item.kids[0]->flags;
  for (size_t at = 0; at < list.size();) {
    size_t end = std::min(list.find(',', at), list.size());
    out.push_back(list.substr(at, end - at));
    at = end + 1;
  }
  return out;
}

const Node *changesMark(const Node &item) {
  if (item.kids.size() < 2)
    return nullptr;
  const Node *attrs = item.kids[1].get();
  if (attrs->kind != NodeKind::Attrs)
    attrs = attrs->kids.size() > 1 ? attrs->kids[1].get() : nullptr;
  if (attrs)
    for (const NodePtr &a : attrs->kids)
      if (a->kind == NodeKind::Attribute && a->text == "changes")
        return a.get();
  return nullptr;
}

bool speaksOfStates(const Node &requirement) {
  return changesMark(requirement) || !statesTaken(requirement).empty();
}

const Node *assignedPlace(const Node &n) {
  if (n.kind != NodeKind::Assign || n.kids.empty())
    return nullptr;
  const Node *target = n.kids[0].get();
  while ((target->kind == NodeKind::Field || target->kind == NodeKind::Index) &&
         !target->kids.empty())
    target = target->kids[0].get();
  return target;
}

std::string_view behindWrapper(std::string_view name) {
  if (name.starts_with(kStatefulPrefix))
    name.remove_prefix(std::string_view(kStatefulPrefix).size());
  if (name.starts_with(kLockedPrefix)) {
    name.remove_prefix(std::string_view(kLockedPrefix).size());
    name.remove_prefix(name.find('_') + 1);
  }
  return name;
}

std::vector<std::string> statesLocked(const Node &item) {
  std::vector<std::string> out;
  size_t at = item.flags.find(kStateLocks);
  if (at == std::string::npos)
    return out;
  at += std::string_view(kStateLocks).size();
  size_t end = std::min(item.flags.find(' ', at), item.flags.size());
  while (at < end) {
    size_t comma = std::min(item.flags.find(',', at), end);
    if (comma > at)
      out.push_back(item.flags.substr(at, comma - at));
    at = comma + 1;
  }
  return out;
}

namespace {

// The module an item was imported from, from its `from:M` flag, or "".
std::string importedFrom(const Node &item) {
  size_t at = item.flags.find("from:");
  if (at == std::string::npos)
    return "";
  std::string m = item.flags.substr(at + 5);
  return m.substr(0, m.find(' '));
}

// Whether `item` is a state of another module, which its interface lists.
bool isForeign(const Node &item) {
  return item.flags.find(syntax::kForeignState) != std::string::npos;
}

using Errors = std::vector<std::pair<syntax::SourceLoc, std::string>>;

// A name as written, or as a quote wrote it: a metaprogram's code reads and
// writes the module's states too.
bool isPlainName(const Node &n) {
  return n.kind == NodeKind::Name && (n.flags.empty() || n.flags == "toplevel");
}

// The parameter through which a state's new initial value reads the value
// it replaces.
constexpr const char *kOldName = "__pia_old";

// The first assignment to the state `s` in `n`, or null. One that only says
// that whoever a handle is given to may change `s` is none (ADR 0144).
const Node *writeTo(const Node &n, const std::string &s) {
  if (n.kind == NodeKind::Quote)
    return nullptr;
  if (const Node *t = assignedPlace(n);
      t && isPlainName(*t) && t->text == s && n.flags != syntax::kGivenFlag)
    return &n;
  for (const NodePtr &k : n.kids)
    if (const Node *w = writeTo(*k, s))
      return w;
  return nullptr;
}

// The state that an argument of `@changes` names: `steps`, or a string with
// its full name.
std::string markedState(const Node &arg) {
  if (arg.kind == NodeKind::StringLit && arg.text.size() > 1)
    return arg.text.substr(1, arg.text.size() - 2);
  return arg.kind == NodeKind::Name ? arg.text : "";
}

struct Rewriter {
  std::map<std::string, const StateDecl *> states;
  std::vector<std::string> order; // state names
  // The states among them that came with an import. An imported item means
  // no other: a name of its own, such as a local, may be spelled as one of
  // this program's states is.
  std::set<std::string> imported;
  // Whether the item being read or rewritten was imported.
  bool abroad = false;
  // Those that a lambda around what `refs` reads has copied.
  std::set<std::string> hidden;

  bool names(const std::string &s) const {
    return states.count(s) && (!abroad || imported.count(s));
  }

  bool plain(const Node &n) const { return isPlainName(n); }

  // `s.[0]`, the state's value.
  NodePtr value(const std::string &s, syntax::SourceLoc loc) const {
    NodePtr i = makeNode(NodeKind::Index, loc);
    i->add(makeNode(NodeKind::Name, loc, s));
    i->add(makeNode(NodeKind::IntLit, loc, "0"));
    return i;
  }

  // Each state becomes its value. A call says nothing of the states its
  // callee takes: IRGen passes them, once it has chosen the overload.
  void refs(NodePtr &n) {
    if (n->kind == NodeKind::Quote)
      return; // metaprogram code
    if (plain(*n) && names(n->text) && !hidden.contains(n->text)) {
      n = value(n->text, n->loc);
      return;
    }
    // `[st]` copies the value when the lambda is made: the capture says what
    // to copy, and `st` is a local of the lambda (#2590).
    if (n->kind == NodeKind::Lambda) {
      std::set<std::string> copied;
      for (NodePtr &k : n->kids)
        if (k->kind == NodeKind::Captures)
          for (NodePtr &c : k->kids)
            if (c->flags.empty() && names(c->text) &&
                hidden.insert(c->text).second) {
              c->add(value(c->text, c->loc));
              copied.insert(c->text);
            }
      for (NodePtr &k : n->kids)
        if (k->kind != NodeKind::Captures)
          refs(k);
      for (const std::string &s : copied)
        hidden.erase(s);
      return;
    }
    for (NodePtr &k : n->kids)
      refs(k);
  }

  // Whether each task has a side of the state `s`, so that several share it
  // (ADR 0144, section 3).
  bool sided(std::string s) const {
    if (s.ends_with(syntax::kUsedSuffix))
      s.resize(s.size() - std::string(syntax::kUsedSuffix).size());
    auto d = states.find(s);
    return d != states.end() && d->second->type &&
           d->second->type->flags == syntax::kSharedFlag;
  }

  // The states that the function `item` of another module may change, as the
  // `@changes` of its interface entry says.
  void saidToChange(const Node &item, std::set<std::string> &out) const {
    if (const Node *mark = changesMark(item))
      for (const NodePtr &arg : mark->kids)
        if (std::string s = markedState(*arg); states.contains(s))
          out.insert(s);
  }

  // The states `n` names, the states it assigns, and the other names.
  void scan(const Node &n, std::set<std::string> &used,
            std::set<std::string> &written,
            std::set<std::string> &others) const {
    if (n.kind == NodeKind::Quote)
      return;
    if (plain(n)) {
      if (names(n.text))
        used.insert(n.text);
      else
        others.insert(n.text);
    }
    // `s <- e`, and a write to part of it, `s.f <- e` or `s.[i] <- e`.
    if (const Node *target = assignedPlace(n);
        target && plain(*target) && names(target->text))
      written.insert(target->text);
    for (const NodePtr &k : n.kids)
      scan(*k, used, written, others);
  }

  // `states` are those `item` takes, and `written` those it may write, itself
  // or through a call. `takes` says whether a call of a name may use a state.
  void rewrite(Node &item, const std::vector<std::string> &states,
               const std::set<std::string> &written,
               const std::function<bool(const std::string &,
                                        const std::string &)> &takes) {
    abroad = !importedFrom(item).empty();
    std::string &taken = item.kids[0]->flags;
    for (const std::string &s : states)
      taken += cat((taken.empty() ? "" : ","), s);

    Node &contracts = *item.kids[2];
    for (NodePtr &k : contracts.kids)
      refs(k);
    // A concept's requirement has no body.
    Node *body = item.kind == NodeKind::LetItem ? item.kids[3].get() : nullptr;
    if (body)
      refs(item.kids[3]);
    std::vector<NodePtr> before, after;
    // What `@changes(line k)` promises of the other names, a loop keeps.
    if (body)
      for (const NodePtr &c : contracts.kids)
        if (c->flags == syntax::kLoopClause)
          for (const std::string &s : states)
            if (std::set<std::string> in, w, o;
                scan(*c, in, w, o), in.contains(s))
              addLoopInvariant(
                  *item.kids[3], *c->kids[0],
                  // A call that takes over a side, or that runs other tasks,
                  // changes a state that it does not name, and leaves the
                  // names that were given given.
                  [&](const std::string &name) {
                    return s.ends_with(syntax::kUsedSuffix) || name == s ||
                           takes(name, s);
                  },
                  sided(s));
    for (const std::string &s : states) {
      const StateDecl &d = *this->states.at(s);
      if (d.invariant) {
        NodePtr inv = syntax::clone(*d.invariant);
        refs(inv);
        // At the invariant, so a failure points at what it breaks.
        NodePtr r = makeNode(NodeKind::Requires, d.invariant->loc);
        r->add(syntax::clone(*inv));
        before.push_back(std::move(r));
        NodePtr e = makeNode(NodeKind::Ensures, d.invariant->loc);
        e->flags = kStateClauseFlag;
        if (std::string_view name = behindWrapper(item.text);
            body && !name.starts_with("__pia_"))
          e->text = cat("'", name, "' keeps the invariant of '", s, "'");
        e->add(std::move(inv));
        after.push_back(std::move(e));
      }
      if (!written.contains(s)) {
        NodePtr same = makeNode(NodeKind::Binary, item.loc, "=");
        // Which a function's callees may take back (Gen::prepareStatics), but
        // not the ones that meet a requirement.
        same->flags = body ? "state_frame" : "same_value"; // Gen::kSameValue
        same->add(value(s, item.loc));
        NodePtr old = makeNode(NodeKind::Apply, item.loc);
        old->add(makeNode(NodeKind::Name, item.loc, "old"));
        old->add(value(s, item.loc));
        same->add(std::move(old));
        NodePtr e = makeNode(NodeKind::Ensures, item.loc);
        e->flags = kStateClauseFlag;
        if (!body)
          e->text = cat("'", s, "' is as it was, as '", item.text,
                        "' does not name it in '@changes'");
        // A call takes the state's buffer to write, so a loop with one forgets
        // what the state was (#2412).
        if (body)
          addLoopInvariant(
              *item.kids[3], *same,
              [&](const std::string &name) { return takes(name, s); },
              sided(s));
        e->add(std::move(same));
        after.push_back(std::move(e));
      }
    }
    for (NodePtr &k : contracts.kids)
      before.push_back(std::move(k));
    for (NodePtr &k : after)
      before.push_back(std::move(k));
    contracts.kids = std::move(before);

    // Between calls the invariants hold, and so at the top of every loop.
    Invariants invs;
    for (const std::string &s : states) {
      const StateDecl &d = *this->states.at(s);
      if (!d.invariant)
        continue;
      NodePtr inv = syntax::clone(*d.invariant);
      refs(inv);
      invs.emplace_back(s, std::move(inv));
    }
    if (body && !invs.empty())
      loops(*item.kids[3], invs);
  }

  // The invariant of each state a function takes, by the state's name.
  using Invariants = std::vector<std::pair<std::string, NodePtr>>;

  void loops(Node &n, const Invariants &invs) const {
    if (n.kind == NodeKind::Quote)
      return;
    // A lambda is a function of its own, which holds only the states it
    // captures.
    if (n.kind == NodeKind::Lambda) {
      Invariants held;
      for (const NodePtr &k : n.kids)
        if (k->kind == NodeKind::Captures)
          for (const auto &inv : invs)
            if (std::any_of(k->kids.begin(), k->kids.end(),
                            // A copy is a value of the lambda's own.
                            [&](const NodePtr &c) {
                              return c->text == inv.first && c->kids.empty();
                            }))
              held.emplace_back(inv.first, syntax::clone(*inv.second));
      for (NodePtr &k : n.kids)
        if (!held.empty())
          loops(*k, held);
      return;
    }
    const bool spread = n.kind == NodeKind::Spread;
    if (spread || n.kind == NodeKind::For || n.kind == NodeKind::While)
      for (NodePtr &k : n.kids)
        if (k->kind == NodeKind::LoopAnnots)
          for (const auto &[state, inv] : invs) {
            if (spread && !sided(state))
              continue;
            NodePtr i = makeNode(NodeKind::Invariant, inv->loc);
            if (spread)
              i->flags = kSpreadKeeps;
            i->add(syntax::clone(*inv));
            k->kids.insert(k->kids.begin(), std::move(i));
          }
    for (NodePtr &k : n.kids)
      loops(*k, invs);
  }
};

// Replaces `old name` by `with`; says whether there was one.
bool replaceOld(NodePtr &n, const std::string &name,
                const std::function<NodePtr()> &with) {
  if (n->kind == NodeKind::Quote)
    return false;
  if (n->kind == NodeKind::Apply && n->kids.size() == 2 &&
      n->kids[0]->kind == NodeKind::Name && n->kids[0]->text == "old" &&
      isPlainName(*n->kids[1]) && n->kids[1]->text == name) {
    n = with();
    return true;
  }
  bool any = false;
  for (NodePtr &k : n->kids)
    any |= replaceOld(k, name, with);
  return any;
}

// Replaces `name` by `result`, for an invariant read as a postcondition.
void toResult(Node &n, const std::string &name) {
  if (isPlainName(n) && n.text == name)
    n.text = "result";
  for (NodePtr &k : n.kids)
    toResult(*k, name);
}

// `__pia_old.[0]`, the value of the state a new definition replaces.
NodePtr oldValue(syntax::SourceLoc at) {
  NodePtr i = makeNode(NodeKind::Index, at);
  i->add(makeNode(NodeKind::Name, at, kOldName));
  i->add(makeNode(NodeKind::IntLit, at, "0"));
  return i;
}

// `(__pia_old : borrowed in [T; 1])`, the old state's buffer.
NodePtr oldParam(const Node &oldType, syntax::SourceLoc at) {
  NodePtr p = makeNode(NodeKind::Param, at, kOldName);
  NodePtr pa = makeNode(NodeKind::Annot, at);
  pa->add(makeNode(NodeKind::Modifiers, at, "borrowed in"));
  NodePtr arr = makeNode(NodeKind::ArrayType, at);
  arr->add(syntax::clone(oldType));
  arr->add(makeNode(NodeKind::IntLit, at, "1"));
  pa->add(std::move(arr));
  pa->add(makeNode(NodeKind::None, at));
  p->add(std::move(pa));
  return p;
}

// Replaces each mention of state `name` by `__pia_old.[0]`, to read the old
// invariant as a precondition on the old value.
void toOld(NodePtr &n, const std::string &name) {
  if (isPlainName(*n) && n->text == name) {
    n = oldValue(n->loc);
    return;
  }
  for (NodePtr &kid : n->kids)
    toOld(kid, name);
}

// A static's name, `node.count`, spelled as one name in text to be parsed,
// where a dot would read a field; `joinDots` puts the dots back.
constexpr const char *kDot = "__pia_dot_";
std::string oneName(std::string name) {
  for (size_t i = 0; (i = name.find('.', i)) != std::string::npos;)
    name.replace(i, 1, kDot);
  return name;
}
void joinDots(Node &n) {
  for (size_t i = 0; (i = n.text.find(kDot, i)) != std::string::npos;)
    n.text.replace(i, std::string(kDot).size(), ".");
  for (NodePtr &k : n.kids)
    if (k)
      joinDots(*k);
}

// The `__pia_init_<name>` function that replaces state item `k`: its body is
// the initial value, and it ensures the invariant, so the value is proved
// to meet it once, before anything uses it. When the value names `old
// <name>`, it also takes the value of the definition it replaces, found in
// `extra`, and requires that one's invariant (d.migrates).
NodePtr initFunction(Node &k, StateDecl &d, const std::vector<Node *> &extra,
                     Errors &errors) {
  NodePtr init = makeNode(NodeKind::LetItem, k.loc, kInitPrefix + d.name);
  init->add(makeNode(NodeKind::Params, k.loc));
  NodePtr ret = makeNode(NodeKind::RetAnnot, k.loc);
  NodePtr annot = makeNode(NodeKind::Annot, k.loc);
  annot->add(makeNode(NodeKind::Modifiers, k.loc));
  annot->add(syntax::clone(*d.type));
  annot->add(makeNode(NodeKind::None, k.loc));
  ret->add(std::move(annot));
  ret->add(makeNode(NodeKind::Attrs, k.loc));
  init->add(std::move(ret));
  NodePtr cs = makeNode(NodeKind::Contracts, k.loc);
  if (d.invariant && d.others.empty()) {
    NodePtr e = makeNode(NodeKind::Ensures, d.invariant->loc);
    e->flags = kStateClauseFlag;
    e->text = cat("the first value of '", d.name, "' meets its invariant");
    NodePtr inv = syntax::clone(*d.invariant);
    toResult(*inv, d.name);
    e->add(std::move(inv));
    cs->add(std::move(e));
  }
  init->add(std::move(cs));

  NodePtr body = std::move(k.kids[3]);
  syntax::SourceLoc at = k.loc;
  d.migrates = replaceOld(body, d.name, [&] { return oldValue(at); });
  const Node *previous = nullptr;
  for (Node *e : extra)
    if (isStateItem(*e) && e->text == d.name)
      previous = e;
  if (d.migrates && !previous)
    errors.emplace_back(k.loc,
                        cat("'old ", d.name, "' is the value of the '", d.name,
                            "' this definition replaces, but there is none; "
                            "use :redef"));
  if (d.migrates && previous) {
    init->kids[0]->add(oldParam(*previous->kids[1]->kids[0]->kids[1], k.loc));
    for (const NodePtr &c : previous->kids[2]->kids) {
      if (c->kind != NodeKind::Invariant)
        continue;
      NodePtr inv = syntax::clone(*c->kids[0]);
      toOld(inv, d.name);
      NodePtr r = makeNode(NodeKind::Requires, c->loc);
      r->add(std::move(inv));
      init->kids[2]->kids.insert(init->kids[2]->kids.begin(), std::move(r));
    }
  }
  init->add(std::move(body));
  return init;
}

} // namespace

namespace {

// Generated code is placed where what it was made for is.
void place(Node &n, syntax::SourceLoc at) {
  n.loc = at;
  for (NodePtr &k : n.kids)
    place(*k, at);
}

// The names in `among` that `n` has.
void namesOf(const Node &n, const std::set<std::string> &among,
             std::set<std::string> &out) {
  if (n.kind == NodeKind::Quote)
    return;
  if (isPlainName(n) && among.contains(n.text))
    out.insert(n.text);
  for (const NodePtr &k : n.kids)
    namesOf(*k, among, out);
}

// Each name in `names` becomes `prefix` and the name.
void prefixNames(Node &n, const std::set<std::string> &names,
                 const std::string &prefix) {
  if (n.kind == NodeKind::Quote)
    return;
  if (isPlainName(n) && names.contains(n.text))
    n.text = prefix + n.text;
  for (NodePtr &k : n.kids)
    prefixNames(*k, names, prefix);
}

// The function that proves that the initial values of `d` and of the states
// its invariant names meet the invariant together (ADR 0144, section 2): each
// value has a name, and the body asserts the invariant of those names.
// Nothing calls it.
NodePtr meetFunction(const StateDecl &d,
                     const std::map<std::string, const StateDecl *> &states,
                     const std::map<std::string, NodePtr> &initial) {
  const std::string prefix = "__pia_first_";
  std::set<std::string> names(d.others.begin(), d.others.end());
  names.insert(d.name);
  std::string text = cat("let ", kMeetPrefix, "it () : unit = ");
  for (size_t i = 0; i < names.size(); ++i)
    text += "let x : unit = () in ";
  text += "assert true";
  syntax::Diagnostics diags;
  NodePtr fn = std::move(syntax::parseProgram(text, diags)->kids[0]);
  place(*fn, d.invariant->loc);
  fn->text = kMeetPrefix + d.name;
  NodePtr *at = &fn->kids[3];
  for (const std::string &s : names) {
    Node &let = **at;
    let.text = prefix + s;
    let.kids[1]->kids[0]->kids[1] = syntax::clone(*states.at(s)->type);
    let.kids[3] = syntax::clone(*initial.at(s));
    at = &let.kids[4];
  }
  NodePtr claim = syntax::clone(*d.invariant);
  prefixNames(*claim, names, prefix);
  (*at)->kids[0] = std::move(claim);
  (*at)->text = cat("the initial values meet the invariant of '", d.name, "'");
  return fn;
}

} // namespace

StateUse rewriteState(Node &program, const std::vector<Node *> &extra,
                      const std::function<bool(const Node &)> &isNew,
                      Errors &errors) {
  StateUse out;
  Rewriter rw;

  std::set<std::string> all;
  for (const NodePtr &k : program.kids)
    if (isStateItem(*k))
      all.insert(k->text);
  std::map<std::string, NodePtr> initial; // of the new states, as written

  // The states, each replaced by its initial value's function, or dropped
  // when it keeps its value.
  for (auto it = program.kids.begin(); it != program.kids.end();) {
    NodePtr &k = *it;
    if (!isStateItem(*k)) {
      ++it;
      continue;
    }
    StateDecl d;
    d.name = k->text;
    d.loc = k->loc;
    d.type = syntax::clone(*k->kids[1]->kids[0]->kids[1]);
    d.perThread = stateMark(*k, "per_thread");
    d.locked = stateMark(*k, "locked");
    d.foreign = isForeign(*k);
    if (!importedFrom(*k).empty())
      rw.imported.insert(d.name);
    for (NodePtr &c : k->kids[2]->kids) {
      if (c->kind == NodeKind::Invariant && !d.invariant)
        d.invariant = syntax::clone(*c->kids[0]);
      else
        errors.emplace_back(
            c->loc, "a state takes one 'invariant', and no other contract");
    }
    if (d.invariant) {
      std::set<std::string> named;
      namesOf(*d.invariant, all, named);
      named.erase(d.name);
      d.others.assign(named.begin(), named.end());
    }
    if (d.foreign || !isNew(*k)) {
      out.states.push_back(std::move(d));
      it = program.kids.erase(it);
      continue;
    }
    initial[d.name] = syntax::clone(*k->kids[3]);
    k = initFunction(*k, d, extra, errors);
    out.states.push_back(std::move(d));
    ++it;
  }
  for (const StateDecl &d : out.states) {
    rw.states[d.name] = &d;
    rw.order.push_back(d.name);
  }
  for (StateDecl &d : out.states) {
    if (d.others.empty() || d.foreign)
      continue;
    // Its module may move the other one while none of this one's code runs.
    if (auto o = llvm::find_if(
            d.others,
            [&](const std::string &s) { return rw.states.at(s)->foreign; });
        o != d.others.end()) {
      errors.emplace_back(
          d.invariant->loc,
          cat("the invariant of '", d.name, "' names '", *o,
              "', which only the module ", o->substr(0, o->rfind('.')),
              " changes, at any call into it, so this module cannot keep it; "
              "say it in the contracts of the functions that need it"));
      continue;
    }
    bool ok = initial.contains(d.name);
    for (const std::string &s : d.others) {
      const StateDecl &o = *rw.states.at(s);
      const char *why = nullptr;
      if (o.locked || d.locked)
        why = "is @locked";
      else if (o.perThread || d.perThread)
        why = "is @per_thread";
      else if (!initial.contains(s) || !ok)
        why = "has a value from before";
      if (!why)
        continue;
      errors.emplace_back(d.invariant->loc,
                          cat("the invariant of '", d.name, "' names '", s,
                              "', and one of them ", why,
                              ", so nothing shows that they meet it together"));
      ok = false;
    }
    if (ok)
      program.kids.push_back(meetFunction(d, rw.states, initial));
  }

  std::set<std::string> unitFns; // functions written with `()`
  std::vector<Node *> items;
  for (NodePtr &k : program.kids)
    if (k->kind == NodeKind::LetItem &&
        k->flags.find("meta") == std::string::npos)
      items.push_back(k.get());
  for (Node *n : items) {
    for (const NodePtr &c : n->kids[2]->kids)
      if (c->kind == NodeKind::Invariant)
        errors.emplace_back(
            c->loc, "'invariant' belongs to a state, such as "
                    "'let count : mutable u32 = 0 invariant count <= 9'");
    const Node &ps = *n->kids[0];
    if (ps.kids.size() == 1 && ps.kids[0]->kind == NodeKind::ParamUnit)
      unitFns.insert(n->text);
  }
  // The requirements that say which states a call may change, or speak of one
  // (ADR 0144, section 2).
  std::vector<std::pair<Node *, bool>> required; // and whether it is imported
  for (NodePtr &k : program.kids) {
    if (k->kind != NodeKind::LetItem || k->kids.size() < 4 ||
        k->kids[3]->kind != NodeKind::Sig)
      continue;
    const bool imported = !importedFrom(*k).empty();
    for (NodePtr &r : k->kids[3]->kids) {
      if (r->kind != NodeKind::SigVal || r->kids.size() < 3)
        continue;
      required.emplace_back(r.get(), imported);
      const Node *mark = changesMark(*r);
      for (size_t i = 0; mark && !imported && i < mark->kids.size(); ++i) {
        const Node &arg = *mark->kids[i];
        const std::string s = markedState(arg);
        if (!rw.states.contains(s))
          errors.emplace_back(
              arg.loc,
              cat("'@changes' names states, and parts of 'inout' "
                  "parameters as 'd.depth', and ",
                  s.empty() ? "this" : cat("'", s, "'"), " is not one"));
      }
    }
  }
  if (rw.order.empty())
    return out;

  // What each definition uses and writes, directly and through calls. The
  // overloads of a name each have their own facts, and since only IRGen
  // tells which one a call means, a call of the name may be of any.
  struct Facts {
    std::set<std::string> used, written, names;
  };
  std::vector<Facts> own;             // of each item in `items`
  std::set<std::string> ghosts;       // spec functions and lemmas
  for (const Node *n : items)
    if (cat(" ", n->flags, " ").find(" spec ") != std::string::npos ||
        cat(" ", n->flags, " ").find(" lemma ") != std::string::npos)
      ghosts.insert(n->text);
  std::map<std::string, Facts> facts; // by name, of all its overloads
  auto factsOf = [&](const Node &n) {
    Facts f;
    rw.abroad = !importedFrom(n).empty();
    rw.scan(*n.kids[2], f.used, f.written, f.names);
    rw.scan(*n.kids[3], f.used, f.written, f.names);
    if (rw.abroad) {
      rw.saidToChange(n, f.written);
      f.used.insert(f.written.begin(), f.written.end());
    }
    return f;
  };
  // Adds what `from` uses and writes to `to`, but for the states it `binds`
  // itself; says whether it grew.
  auto merge = [](Facts &to, const Facts &from,
                  const std::set<std::string> &binds = {}) {
    size_t before = to.used.size() + to.written.size();
    for (const std::string &s : from.used)
      if (!binds.contains(s))
        to.used.insert(s);
    for (const std::string &s : from.written)
      if (!binds.contains(s))
        to.written.insert(s);
    return to.used.size() + to.written.size() != before;
  };
  // The `@locked` states that each item's wrapper binds, so that no caller of
  // it takes them.
  std::vector<std::set<std::string>> bound;
  for (Node *n : items) {
    own.push_back(factsOf(*n));
    if (importedFrom(*n).empty())
      for (const std::string &s : own.back().written)
        if (const Node *w = writeTo(*n->kids[3], s);
            w && rw.states.at(s)->foreign)
          errors.emplace_back(
              w->loc, cat("'", s, "' is state of the module ",
                          s.substr(0, s.rfind('.')),
                          ", whose interface lists it as 'fixed': only its own "
                          "functions change it, so call one of them"));
    std::vector<std::string> states = statesLocked(*n);
    bound.emplace_back(states.begin(), states.end());
    merge(facts[n->text], own.back());
  }
  // A call in generic code of what a concept requires may do what the
  // requirement says, whichever function meets it. The types say which that
  // is, so what it uses is threaded (addThreadedStates).
  std::vector<Facts> asked;
  for (auto &[r, imported] : required) {
    Facts f;
    rw.abroad = imported;
    rw.scan(*r->kids[2], f.used, f.written, f.names);
    f.names.clear();
    rw.saidToChange(*r, f.written);
    f.used.insert(f.written.begin(), f.written.end());
    if (changesMark(*r) || !f.used.empty())
      out.required.insert(r->text);
    if (!f.used.empty())
      merge(facts[r->text], f);
    asked.push_back(std::move(f));
  }
  // An imported generic names its own module's functions in full. A name of
  // this program in it, `give`, is a requirement of a concept, met by
  // whichever function the types choose, so IRGen's calls say what it uses
  // (addThreadedStates).
  std::set<std::string> here;
  for (Node *n : items)
    if (importedFrom(*n).empty())
      here.insert(n->text);
  auto unsure = [&](size_t i, const std::string &m) {
    if (!here.count(m) || importedFrom(*items[i]).empty())
      return false;
    out.required.insert(m);
    return true;
  };
  // An invariant over several states (ADR 0144, section 2) is a promise of
  // each function that writes one of them, and one that takes a state says all
  // of its invariant.
  auto together = [&](Facts &f, const std::set<std::string> &binds) {
    size_t before = f.used.size();
    for (const StateDecl &d : out.states) {
      if (d.others.empty() || binds.contains(d.name))
        continue;
      if (f.used.contains(d.name) ||
          llvm::any_of(d.others, [&](const std::string &o) {
            return f.written.contains(o);
          })) {
        f.used.insert(d.name);
        f.used.insert(d.others.begin(), d.others.end());
      }
    }
    return f.used.size() != before;
  };
  for (Facts &f : asked)
    together(f, {});
  for (bool changed = true; changed;) {
    changed = false;
    for (size_t i = 0; i < asked.size(); ++i)
      if (!asked[i].used.empty())
        changed |= merge(facts[required[i].first->text], asked[i]);
    for (size_t i = 0; i < items.size(); ++i) {
      changed |= together(own[i], bound[i]);
      for (const std::string &m : own[i].names)
        if (auto g = facts.find(m); g != facts.end() && !unsure(i, m))
          changed |= merge(own[i], g->second, bound[i]);
      changed |= merge(facts[items[i]->text], own[i]);
    }
  }
  // A function that takes a step of a state that threads share does nothing
  // else with it, so its steps are one change that others see at once.
  auto shared = [&](const std::string &s) {
    return rw.states.at(s)->type->flags == syntax::kSharedFlag;
  };
  for (Node *n : items) {
    if (!importedFrom(*n).empty() || n->kids[3]->kind == NodeKind::None)
      continue;
    std::string steps;
    syntax::preorder(*n->kids[3], [&](const Node &k) {
      if (k.kind == NodeKind::Assign && k.flags != syntax::kGivenFlag)
        if (const Node *t = assignedPlace(k);
            t && rw.names(t->text) && shared(t->text))
          steps = t->text;
      return steps.empty();
    });
    if (steps.empty())
      continue;
    syntax::preorder(*n->kids[3], [&](const Node &k) {
      if (k.kind != NodeKind::Name)
        return true;
      auto g = facts.find(k.text);
      if (g == facts.end() || !g->second.used.contains(steps) ||
          ghosts.contains(k.text))
        return true;
      errors.emplace_back(
          k.loc,
          cat("'", behindWrapper(n->text), "' takes a step of '", steps,
              "', which threads share, and calls '", behindWrapper(k.text),
              "', which uses it too: others may change it between the "
              "two, so take the step in a function of its own"));
      return true;
    });
  }
  for (const StateDecl &d : out.states) {
    if (!facts.count(kInitPrefix + d.name))
      continue; // kept, checked before
    // Through any chain of calls, since the facts are closed by now.
    const Facts &f = facts[kInitPrefix + d.name];
    if (!f.used.empty())
      errors.emplace_back(d.loc, cat("the initial value of '", d.name,
                                     "' cannot use state; it is computed once, "
                                     "before anything runs"));
  }
  auto inOrder = [&](const std::set<std::string> &used) {
    std::vector<std::string> v;
    for (const std::string &s : rw.order)
      if (used.count(s))
        v.push_back(s);
    return v;
  };
  for (auto &[name, f] : facts)
    if (!f.used.empty())
      out.uses[name] = inOrder(f.used);

  // Rewrite. An old version uses what its own body names, plus what the
  // current definitions it calls use.
  std::vector<std::pair<
      Node *, std::pair<std::vector<std::string>, std::set<std::string>>>>
      todo;
  todo.reserve(items.size());
  for (size_t i = 0; i < items.size(); ++i)
    todo.push_back({items[i], {inOrder(own[i].used), own[i].written}});
  for (size_t i = 0; i < asked.size(); ++i)
    todo.push_back(
        {required[i].first, {inOrder(asked[i].used), asked[i].written}});
  for (Node *n : extra) {
    if (n->kind != NodeKind::LetItem || isStateItem(*n))
      continue;
    Facts f = factsOf(*n);
    for (const std::string &m : f.names) {
      auto g = facts.find(m);
      if (g != facts.end() && m != n->text)
        merge(f, g->second);
    }
    todo.push_back({n, {inOrder(f.used), f.written}});
  }
  for (auto &[n, w] : todo) {
    // A definition that takes no state calls nothing that does, since
    // calling one counts as using its states, so it needs no rewrite.
    if (w.first.empty())
      continue;
    rw.rewrite(*n, w.first, w.second,
               [&](const std::string &name, const std::string &state) {
                 auto g = facts.find(name);
                 return g != facts.end() && g->second.used.contains(state);
               });
  }
  for (const std::string &f : unitFns)
    if (out.uses.count(f))
      out.unitFns.insert(f);
  return out;
}

namespace {

// `name` becomes `name.[0]` wherever it means the state.
void toValue(NodePtr &n, const std::string &name) {
  if (n->kind == NodeKind::Quote)
    return;
  if (isPlainName(*n) && n->text == name) {
    syntax::SourceLoc at = n->loc;
    NodePtr i = makeNode(NodeKind::Index, at);
    i->add(std::move(n));
    i->add(makeNode(NodeKind::IntLit, at, "0"));
    n = std::move(i);
    return;
  }
  for (NodePtr &k : n->kids)
    toValue(k, name);
}

// The value of a literal initial value: an integer, a negated one, or a
// bool.
std::optional<int64_t> literal(const Node &n) {
  if (n.kind == NodeKind::BoolLit)
    return n.text == "true" ? 1 : 0;
  std::string digits;
  for (char c : n.text)
    if (c != '_' && c != '\'')
      digits += c;
  if (n.kind == NodeKind::IntLit && !digits.empty()) {
    char *end = nullptr;
    long long v = std::strtoll(digits.c_str(), &end, 0);
    if (end && *end == '\0')
      return v;
  }
  if (n.kind == NodeKind::Neg && n.kids.size() == 1)
    if (auto v = literal(*n.kids[0]))
      return -*v;
  return std::nullopt;
}

void renameCalls(Node &n, const std::map<std::string, std::string> &to) {
  if (n.kind == NodeKind::Quote || n.kind == NodeKind::Interface)
    return;
  if (isPlainName(n))
    if (auto r = to.find(n.text); r != to.end())
      n.text = r->second;
  for (NodePtr &k : n.kids)
    renameCalls(*k, to);
}

bool namesAny(const Node &n,
              const std::map<std::string, const StateDecl *> &s) {
  if (isPlainName(n) && s.count(n.text))
    return true;
  for (const NodePtr &k : n.kids)
    if (namesAny(*k, s))
      return true;
  return false;
}

} // namespace

namespace {

// Whether `n` is written as a constant a static's instance can start as
// (ADR 0120, section 4): a literal, a record of constants, a name (a
// constructor of a constant or of none, which IRGen checks) or `[]`.
bool constantInit(const Node &n) {
  switch (n.kind) {
  case NodeKind::IntLit:
  case NodeKind::BoolLit:
  case NodeKind::Name:
    return true;
  case NodeKind::Neg:
    return n.kids.size() == 1 && n.kids[0]->kind == NodeKind::IntLit;
  case NodeKind::ListLit:
    return n.kids.empty();
  case NodeKind::RecordLit:
    for (const NodePtr &k : n.kids)
      if (k->kind != NodeKind::FieldInit || k->kids.empty() ||
          !constantInit(*k->kids[0]))
        return false;
    return true;
  case NodeKind::Apply:
    // A constructor of a constant payload, `Unmade { k = 0 }`.
    return n.kids.size() == 2 && n.kids[0]->kind == NodeKind::Name &&
           constantInit(*n.kids[1]);
  default:
    return false;
  }
}

// Whether an item's result is `mutable`: state, or a static.
bool isMutableItem(const Node &item) {
  const Node &ret = *item.kids[1];
  return ret.kind == NodeKind::RetAnnot && !ret.kids.empty() &&
         ret.kids[0]->kind == NodeKind::Annot &&
         ret.kids[0]->kids[0]->text.find("mutable") != std::string::npos;
}

// Whether a function takes a type parameter, `(t : type)`.
bool isGenericItem(const Node &item) {
  for (const NodePtr &p : item.kids[0]->kids)
    if (p->kind == NodeKind::Param && !p->kids.empty() &&
        p->kids[0]->kind == NodeKind::Annot &&
        p->kids[0]->kids[1]->kind == NodeKind::TypeKind)
      return true;
  return false;
}

// `box.cache X` is an Apply of a Field on the Name `box`; where
// `box.cache` is a generic static, it becomes `r.[0]`, with `r` the Name
// `box.cache` flagged `static_ref` over the type arguments.
void nameFamilies(NodePtr &n, const std::map<std::string, StaticFamily> &fams) {
  if (n->kind == NodeKind::Quote)
    return;
  if (n->kind == NodeKind::Apply && n->kids.size() >= 2 &&
      n->kids[0]->kind == NodeKind::Field && n->kids[0]->kids.size() == 1 &&
      isPlainName(*n->kids[0]->kids[0])) {
    std::string name = cat(n->kids[0]->kids[0]->text, ".", n->kids[0]->text);
    auto f = fams.find(name);
    if (f != fams.end() && n->kids.size() - 1 == f->second.params.size()) {
      NodePtr ref = makeNode(NodeKind::Name, n->loc, name);
      ref->flags = kStaticRefFlag;
      for (size_t i = 1; i < n->kids.size(); ++i) {
        nameFamilies(n->kids[i], fams);
        ref->add(std::move(n->kids[i]));
      }
      NodePtr at = makeNode(NodeKind::Index, n->loc);
      at->add(std::move(ref));
      at->add(makeNode(NodeKind::IntLit, n->loc, "0"));
      n = std::move(at);
      return;
    }
  }
  for (NodePtr &k : n->kids)
    nameFamilies(k, fams);
}

// In a family's invariant, its own uses, `box.cache t`, become `result`.
void resultFor(NodePtr &n, const std::string &family) {
  if (n->kind == NodeKind::Index && n->kids[0]->kind == NodeKind::Name &&
      n->kids[0]->flags == kStaticRefFlag && n->kids[0]->text == family) {
    n = makeNode(NodeKind::Name, n->loc, "result");
    return;
  }
  for (NodePtr &k : n->kids)
    resultFor(k, family);
}

// `node.count` in an expression is a Field on the Name `node`; where
// `node.count` is a static, it becomes the one Name the state rewrite
// threads (ADR 0120, section 2).
void nameStatics(Node &n, const std::set<std::string> &statics) {
  for (NodePtr &k : n.kids) {
    if (k->kind == NodeKind::Field && k->kids.size() == 1 &&
        isPlainName(*k->kids[0]) &&
        statics.count(cat(k->kids[0]->text, ".", k->text))) {
      NodePtr name =
          makeNode(NodeKind::Name, k->loc, cat(k->kids[0]->text, ".", k->text));
      k = std::move(name);
      continue;
    }
    nameStatics(*k, statics);
  }
}

// `a.b.c` parsed as fields of a name, written back out; empty for any other
// expression.
std::string dottedPath(const Node &n) {
  if (isPlainName(n))
    return n.text;
  if (n.kind != NodeKind::Field || n.kids.size() != 1)
    return "";
  std::string path = dottedPath(*n.kids[0]);
  return path.empty() ? path : cat(path, ".", n.text);
}

// `a.b` parsed as a field of a name, where `a.b` is one name the passes
// before made (a static, an imported function), becomes that name. The part
// before the last dot may be a module's dotted name.
void fuseDotted(Node &n, const std::set<std::string> &dotted) {
  for (NodePtr &k : n.kids) {
    if (k->kind == NodeKind::Field)
      if (std::string path = dottedPath(*k); dotted.count(path)) {
        k = makeNode(NodeKind::Name, k->loc, path);
        continue;
      }
    fuseDotted(*k, dotted);
  }
}

// The name `from` becomes `to`, once.
bool replaceName(NodePtr &n, const std::string &from, NodePtr &to) {
  if (n->kind == NodeKind::Name && n->text == from) {
    n = std::move(to);
    return true;
  }
  for (NodePtr &k : n->kids)
    if (replaceName(k, from, to))
      return true;
  return false;
}

// Each `name` in `n` becomes a use of the static `name`.
void flagState(Node &n, const std::string &name) {
  if (isPlainName(n) && n.text == name)
    n.flags = kStaticRefFlag;
  for (NodePtr &k : n.kids)
    flagState(*k, name);
}

// The body of the wrapper `w`: a call of `inner`, which takes what it takes.
NodePtr callBehind(const Node &w, const std::string &inner) {
  syntax::SourceLoc at = w.kids[3]->loc;
  NodePtr call = makeNode(NodeKind::Apply, at);
  call->add(makeNode(NodeKind::Name, at, inner));
  const Node &ps = *w.kids[0];
  bool unit = ps.kids.size() == 1 && ps.kids[0]->kind == NodeKind::ParamUnit;
  // Type and region parameters are deduced at the call, not passed (#1200).
  auto deduced = [](const Node &p) {
    if (p.kind != NodeKind::Param || p.kids.empty() ||
        p.kids[0]->kind != NodeKind::Annot || p.kids[0]->kids.size() < 2)
      return false;
    const Node &t = *p.kids[0]->kids[1];
    return t.kind == NodeKind::TypeKind ||
           (t.kind == NodeKind::TypeName && t.text == "region");
  };
  if (!unit)
    for (const NodePtr &p : ps.kids)
      if (!deduced(*p))
        call->add(makeNode(NodeKind::Name, p->loc, p->text));
  // A function that takes nothing is called by its bare name.
  return call->kids.size() == 1 ? std::move(call->kids[0]) : std::move(call);
}

// The plain names in `n` that are in `names`.
void namedIn(const Node &n, const std::set<std::string> &names,
             std::set<std::string> &out) {
  if (n.kind == NodeKind::Quote)
    return;
  if (isPlainName(n) && names.contains(n.text))
    out.insert(n.text);
  for (const NodePtr &k : n.kids)
    namedIn(*k, names, out);
}

// `@locked` states (ADR 0132, section 9). Each function that names one runs
// from its start to its end with the state's lock held: it is renamed, and a
// wrapper under its old name takes the lock, binds the state, calls it and
// gives the lock back. So its callers, unlike those of a function that uses
// any other state, take no state for it and know nothing of what it did, and
// may be on any thread. IRGen checks what runs under the lock
// (Gen::checkLocked).
void lockStates(Node &program, Errors &errors) {
  std::vector<std::string> order;
  std::set<std::string> locked;
  for (const NodePtr &k : program.kids)
    if (isStateItem(*k) && stateMark(*k, "locked")) {
      if (stateMark(*k, "per_thread"))
        errors.emplace_back(k->loc, cat("'", k->text,
                                        "' is @per_thread, so no other thread "
                                        "reaches it, and @locked has nothing "
                                        "to keep out"));
      if (locked.insert(k->text).second)
        order.push_back(k->text);
    }
  if (locked.empty())
    return;
  std::vector<NodePtr> wrappers;
  for (NodePtr &k : program.kids) {
    if (k->kind != NodeKind::LetItem || isStateItem(*k) ||
        k->flags.find("meta") != std::string::npos || !importedFrom(*k).empty())
      continue;
    std::set<std::string> told, used;
    namedIn(*k->kids[2], locked, told);
    if (!told.empty()) {
      errors.emplace_back(
          k->kids[2]->loc,
          cat("the contract of '", k->text, "' names '", *told.begin(),
              "', which is @locked: another thread may change it as soon as '",
              k->text, "' returns, so a caller can know nothing of it"));
      continue;
    }
    namedIn(*k->kids[3], locked, used);
    if (used.empty())
      continue;
    if (k->flags.find("spec") != std::string::npos ||
        k->flags.find("lemma") != std::string::npos) {
      errors.emplace_back(k->loc, cat("'", k->text, "' names '", *used.begin(),
                                      "', which is @locked, and never runs, so "
                                      "it cannot take the lock"));
      continue;
    }
    if (k->text == "main") {
      errors.emplace_back(k->loc, cat("'main' names '", *used.begin(),
                                      "', which is @locked, and would keep the "
                                      "lock until the program ends; name it in "
                                      "a function that 'main' calls"));
      continue;
    }
    NodePtr w = syntax::clone(*k);
    k->text = cat(kLockedPrefix, wrappers.size(), "_", k->text);
    // What `f` promises of itself is of the function its callers call.
    w->kids[3] = callBehind(*w, k->text);
    std::string flag = kStateLocks;
    for (const std::string &s : order)
      if (used.contains(s))
        flag += cat((flag.back() == ':' ? "" : ","), s);
    w->flags += cat((w->flags.empty() ? "" : " "), flag);
    wrappers.push_back(std::move(w));
  }
  for (NodePtr &w : wrappers)
    program.kids.push_back(std::move(w));
}

} // namespace

void indexStates(ModuleState &ms) {
  for (StateDecl &d : ms.use.states) {
    ms.states[d.name] = &d;
    if (d.invariant) {
      d.entryInvariant = syntax::clone(*d.invariant);
      toValue(d.entryInvariant, d.name);
      for (const std::string &s : d.others)
        toValue(d.entryInvariant, s);
    }
  }
}

namespace {

// `box.inbox X` and `hits` where they name states of cells.
void nameCells(NodePtr &n, const std::map<std::string, CellState> &cells) {
  if (n->kind == NodeKind::Quote)
    return;
  bool applied = n->kind == NodeKind::Apply && n->kids.size() >= 2;
  const Node &head = applied ? *n->kids[0] : *n;
  std::string name;
  if (head.kind == NodeKind::Field && head.kids.size() == 1 &&
      isPlainName(*head.kids[0]))
    name = cat(head.kids[0]->text, ".", head.text);
  else if (isPlainName(head))
    name = head.text;
  auto c = name.empty() ? cells.end() : cells.find(name);
  if (c != cells.end() &&
      (applied ? n->kids.size() - 1 : 0) == c->second.params.size()) {
    NodePtr ref = makeNode(NodeKind::Name, n->loc, name);
    ref->flags = kCellsRefFlag;
    for (size_t i = 1; applied && i < n->kids.size(); ++i)
      ref->add(std::move(n->kids[i]));
    n = std::move(ref);
    return;
  }
  for (NodePtr &k : n->kids)
    nameCells(k, cells);
}

} // namespace

std::map<std::string, CellState>
takeCells(Node &program, const std::set<std::string> &declared,
          Errors &errors) {
  std::map<std::string, CellState> cells;
  std::set<std::string> types;
  for (const NodePtr &k : program.kids)
    if (k->kind == NodeKind::LetItem &&
        (isTypeItem(*k) || isGenericTypeItem(*k)))
      types.insert(k->text);
  for (auto it = program.kids.begin(); it != program.kids.end();) {
    Node &k = **it;
    if (!syntax::cellsItem(k)) {
      ++it;
      continue;
    }
    CellState c;
    c.name = k.text;
    c.module = importedFrom(k);
    c.loc = k.loc;
    auto wrong = [&](syntax::SourceLoc at, const std::string &why) {
      errors.emplace_back(at, cat("'", k.text, "' ", why));
    };
    size_t dot = k.text.rfind('.');
    if (dot != std::string::npos && !types.contains(k.text.substr(0, dot)))
      wrong(k.loc, cat("names '", k.text.substr(0, dot),
                       "', which is not a type this module defines; a static "
                       "belongs to a type of its own module (ADR 0120)"));
    for (const NodePtr &p : k.kids[0]->kids)
      c.params.push_back(p->text);
    if (!c.params.empty() && dot == std::string::npos)
      wrong(k.loc, "takes a type, so it is a static: name it after a type of "
                   "this module, as 'let box.inbox (t : type) : ...'");
    const Node &annot = *k.kids[1]->kids[0];
    if (!annot.kids[0]->text.empty())
      wrong(annot.loc, cat("is made of atomic cells, which every thread may "
                           "change: remove '",
                           annot.kids[0]->text, "'"));
    if (!k.kids[2]->kids.empty())
      wrong(k.kids[2]->kids[0]->loc,
            "is made of atomic cells, and another thread may change one at any "
            "time, so it takes no contract; bound each cell by its type, as "
            "in 'atomic int{0..64}'");
    for (const NodePtr &a : k.kids[1]->kids[1]->kids)
      if (a->text == "per_thread" || a->text == "locked")
        wrong(a->loc, cat("is made of atomic cells, which every thread may use "
                          "at once: remove '@",
                          a->text, "'"));
    const Node &type = *annot.kids[1];
    const Node &value = *k.kids[3];
    if (type.kind == NodeKind::ArrayType) {
      c.table = true;
      c.cell = syntax::clone(*type.kids[0]);
      std::optional<int64_t> n =
          type.kids.size() == 2 ? literal(*type.kids[1]) : std::nullopt;
      if (!n || *n < 1)
        wrong(type.loc, "needs the number of its cells, a literal of at least "
                        "1, as in '[atomic u64; 64]'");
      else
        c.count = static_cast<uint64_t>(*n);
      if (value.kind != NodeKind::Name || value.text != "zeros")
        wrong(value.loc, "is a table of atomic cells, which starts as 'zeros'");
    } else {
      c.cell = syntax::clone(type);
      if (value.kind == NodeKind::Apply && value.kids.size() == 2 &&
          value.kids[0]->text == "atomic_new" && literal(*value.kids[1]))
        c.first = syntax::clone(*value.kids[1]);
      else
        wrong(value.loc, "is an atomic cell, which starts as 'atomic_new' of a "
                         "literal, as in 'atomic_new 0'");
    }
    cells[c.name] = std::move(c);
    it = program.kids.erase(it);
  }
  if (cells.empty())
    return cells;
  // The names of dotted ones are fields still, as those of statics are; an
  // imported item means only its own module's.
  std::map<std::string, CellState> theirs;
  for (auto &[name, c] : cells)
    if (!c.module.empty()) {
      CellState shape;
      shape.params = c.params;
      theirs[name] = std::move(shape);
    }
  for (NodePtr &k : program.kids) {
    const bool own = importedFrom(*k).empty();
    nameCells(k, own ? cells : theirs);
    if (own)
      syntax::preorder(*k, [&](const Node &n) {
        if (n.kind == NodeKind::Name && n.flags == kCellsRefFlag &&
            theirs.contains(n.text))
          errors.emplace_back(n.loc, cat("'", n.text, "' is state of the ",
                                         "module ", cells[n.text].module,
                                         ", which only its own functions read "
                                         "or write (ADR 0120)"));
        return true;
      });
  }
  return cells;
}

void addThreadedStates(const Node &program,
                       const std::set<std::string> &reentering,
                       ModuleState &ms) {
  std::map<std::string, int> defined;
  for (const NodePtr &k : program.kids)
    if (k->kind == NodeKind::LetItem)
      ++defined[k->text];
  // What an interface says of a state must hold of every call, so what each
  // function does to it is found as IRGen resolves the calls.
  auto shown = [&](const Node &item) {
    return llvm::any_of(statesTaken(item), [&](const std::string &s) {
      const StateDecl &d = *ms.states.at(s);
      // Or shared: a call that takes over a side may change it (ADR 0144).
      return d.foreign || d.listed || d.type->flags == syntax::kSharedFlag;
    });
  };
  auto thread = [&](const std::string &name) {
    if (ms.families.contains(name))
      return;
    const StateDecl &d = *ms.states.at(name);
    StaticFamily f;
    f.name = name;
    f.isState = true;
    f.perThread = d.perThread;
    f.type = syntax::clone(*d.type);
    if (d.invariant) {
      f.invariant = syntax::clone(*d.entryInvariant);
      flagState(*f.invariant, name);
    }
    f.init = d.init;
    f.loc = d.loc;
    ms.families[name] = std::move(f);
  };
  for (const NodePtr &k : program.kids) {
    // Which function meets a requirement, only the types say.
    if (k->kind == NodeKind::LetItem && k->kids.size() > 3 &&
        k->kids[3]->kind == NodeKind::Sig)
      for (const NodePtr &r : k->kids[3]->kids)
        if (r->kind == NodeKind::SigVal)
          for (const std::string &name : statesTaken(*r))
            thread(name);
    if (k->kind != NodeKind::LetItem ||
        (!shown(*k) && k->text != "drop" && defined[k->text] < 2 &&
         !syntax::isOperatorFunction(*k) && !reentering.count(k->text) &&
         !ms.use.required.count(k->text)))
      continue;
    for (const std::string &name : statesTaken(*k))
      thread(name);
  }
}

std::map<std::string, StaticFamily>
rewriteStatics(Node &program, const std::set<std::string> &declared,
               Errors &errors) {
  std::map<std::string, StaticFamily> families;
  // Statics: `let node.count ...` belongs to the type `node`, which this
  // module must define.
  std::set<std::string> types, statics;
  for (const NodePtr &k : program.kids)
    if (k->kind == NodeKind::LetItem &&
        (isTypeItem(*k) || isGenericTypeItem(*k)))
      types.insert(k->text);
  for (const NodePtr &k : program.kids) {
    if (k->kind != NodeKind::LetItem || !declared.count(k->text))
      continue; // imported items are named `M.f` too
    size_t dot = k->text.find('.');
    std::string owner = k->text.substr(0, dot);
    if (!types.count(owner)) {
      errors.emplace_back(k->loc, cat("'", k->text, "' names '", owner,
                                      "', which is not a type this module "
                                      "defines; a static belongs to a type "
                                      "of its own module (ADR 0120)"));
      continue;
    }
    if (!k->kids[0]->kids.empty())
      continue; // a generic static: below
    if (!isStateItem(*k)) {
      errors.emplace_back(k->loc, cat("a static such as '", k->text,
                                      "' is state: declare it 'mutable' with a "
                                      "value, as 'let ",
                                      k->text, " : mutable t = e'"));
      continue;
    }
    statics.insert(k->text);
  }
  if (!statics.empty())
    nameStatics(program, statics);

  // Statics of generic types, one state per instance: each family's
  // item goes, and its uses become `static_ref` names IRGen threads.
  // An imported one came with the interface of the module that owns it,
  // for the generic functions of that module this one instantiates.
  for (auto it = program.kids.begin(); it != program.kids.end();) {
    Node &k = **it;
    std::string origin = importedFrom(k);
    size_t dot = k.text.rfind('.');
    bool own = declared.count(k.text) > 0;
    if (k.kind != NodeKind::LetItem || (!own && origin.empty()) ||
        k.kids.size() < 4 || k.kids[0]->kids.empty() ||
        dot == std::string::npos || !types.count(k.text.substr(0, dot)) ||
        (!own && !isMutableItem(k))) {
      ++it;
      continue;
    }
    StaticFamily f;
    f.name = k.text;
    f.module = own ? "" : origin;
    f.loc = k.loc;
    bool ok = true;
    for (const NodePtr &p : k.kids[0]->kids) {
      const Node *annot = p->kids.empty() ? nullptr : p->kids[0].get();
      if (p->kind != NodeKind::Param || !annot ||
          annot->kind != NodeKind::Annot ||
          annot->kids[1]->kind != NodeKind::TypeKind) {
        errors.emplace_back(p->loc, "a static of a generic type takes only "
                                    "type parameters, as '(t : type)'");
        ok = false;
        break;
      }
      f.params.push_back(p->text);
    }
    const Node &ret = *k.kids[1];
    if (ok &&
        (ret.kind != NodeKind::RetAnnot || ret.kids.empty() ||
         ret.kids[0]->kind != NodeKind::Annot ||
         ret.kids[0]->kids[0]->text.find("mutable") == std::string::npos)) {
      errors.emplace_back(k.loc, cat("a static such as '", k.text,
                                     "' is state: declare it 'mutable' with "
                                     "a value"));
      ok = false;
    }
    if (ok) {
      f.type = syntax::clone(*ret.kids[0]->kids[1]);
      f.perThread = stateMark(k, "per_thread");
      if (stateMark(k, "locked"))
        errors.emplace_back(
            k.loc, cat("'", k.text,
                       "' is a static of a generic type, which cannot be "
                       "@locked yet: @locked is for a state of the module, or "
                       "a static of a type with no parameters"));
      for (const NodePtr &c : k.kids[2]->kids) {
        if (c->kind == NodeKind::Invariant && !f.invariant)
          f.invariant = syntax::clone(*c->kids[0]);
        else
          errors.emplace_back(
              c->loc, "a state takes one 'invariant', and no other contract");
      }
      // A literal is its own scalar. Any other initial value must be a
      // constant, which IRGen lays out at each instance (#1254): no
      // instance runs code at launch (ADR 0120, section 4).
      if (std::optional<int64_t> v = literal(*k.kids[3]))
        f.init = {*v};
      else if (constantInit(*k.kids[3]))
        f.initExpr = syntax::clone(*k.kids[3]);
      else
        errors.emplace_back(
            k.kids[3]->loc,
            cat("the initial value of the static '", k.text,
                "' is a constant of its type, laid out at each instance: an "
                "integer or bool literal, a record of constants, a "
                "constructor of a constant or of none, or '[]' for a slice; a "
                "value computed at run time goes in the module's @init"));
    }
    if (!ok) {
      it = program.kids.erase(it);
      continue;
    }
    // The initial value meets the invariant at every instance: a generic
    // function over the family's parameters, proved once, whose result is
    // the value and whose postcondition is the invariant.
    NodePtr init = makeNode(NodeKind::LetItem, k.loc, kInitPrefix + f.name);
    // An imported static's value is its module's code, checked as that
    // module's, as its sealed types allow.
    if (!f.module.empty())
      init->flags = k.flags;
    init->add(syntax::clone(*k.kids[0]));
    NodePtr result = makeNode(NodeKind::RetAnnot, k.loc);
    NodePtr annot = makeNode(NodeKind::Annot, k.loc);
    annot->add(makeNode(NodeKind::Modifiers, k.loc));
    annot->add(syntax::clone(*f.type));
    annot->add(makeNode(NodeKind::None, k.loc));
    result->add(std::move(annot));
    result->add(makeNode(NodeKind::Attrs, k.loc));
    init->add(std::move(result));
    init->add(makeNode(NodeKind::Contracts, k.loc));
    init->add(std::move(k.kids[3]));
    std::string name = f.name;
    families[name] = std::move(f);
    *it = std::move(init);
    ++it;
  }
  if (!families.empty()) {
    for (NodePtr &k : program.kids)
      nameFamilies(k, families);
    // Another module's static is that module's state: only its own
    // functions, instantiated here, name it (ADR 0120, section 2).
    for (const NodePtr &k : program.kids) {
      if (k->kind != NodeKind::LetItem || !importedFrom(*k).empty() ||
          k->text.rfind(kInitPrefix, 0) == 0)
        continue;
      syntax::preorder(*k, [&](const Node &n) {
        if (n.kind != NodeKind::Name || n.flags != kStaticRefFlag)
          return true;
        auto f = families.find(n.text);
        if (f != families.end() && !f->second.module.empty())
          errors.emplace_back(n.loc, cat("'", n.text,
                                         "' is state of the "
                                         "module ",
                                         f->second.module,
                                         ", which only its own functions read "
                                         "or write (ADR 0120)"));
        return true;
      });
    }
    for (auto &[name, f] : families) {
      if (!f.invariant)
        continue;
      nameFamilies(f.invariant, families);
      for (NodePtr &k : program.kids)
        if (k->kind == NodeKind::LetItem && k->text == kInitPrefix + name) {
          NodePtr e = makeNode(NodeKind::Ensures, f.invariant->loc);
          e->flags = kStateClauseFlag;
          e->text = cat("the first value of '", name, "' meets its invariant");
          NodePtr inv = syntax::clone(*f.invariant);
          resultFor(inv, name);
          e->add(std::move(inv));
          k->kids[2]->add(std::move(e));
        }
    }
  }
  return families;
}

namespace {

// The states that the program's interfaces list, `let s : fixed t` (ADR 0144,
// section 2), by name. One that publishes an invariant gets a function that
// proves it from what the module's states keep, which nothing calls.
std::map<std::string, const Node *> shownStates(Node &program, Errors &errors) {
  std::map<std::string, const Node *> shown;
  std::vector<const Node *> published;
  for (const NodePtr &k : program.kids)
    if (k->kind == NodeKind::Interface)
      for (const NodePtr &e : k->kids)
        if (syntax::listsState(*e)) {
          shown.emplace(e->text, e.get());
          for (const NodePtr &c : e->kids[2]->kids)
            if (c->kind == NodeKind::Invariant)
              published.push_back(e.get());
            else
              errors.emplace_back(
                  c->loc,
                  "a state takes one 'invariant', and no other contract");
        }
  std::set<std::string> hidden;
  for (const NodePtr &k : program.kids)
    if (isStateItem(*k) && !shown.contains(k->text))
      hidden.insert(k->text);
  size_t made = 0;
  for (const Node *e : published)
    for (const NodePtr &c : e->kids[2]->kids) {
      if (c->kind != NodeKind::Invariant)
        continue;
      std::set<std::string> names;
      namesOf(*c, hidden, names);
      if (!names.empty()) {
        errors.emplace_back(c->loc,
                            cat("the invariant that the interface gives '",
                                e->text, "' names '", *names.begin(),
                                "', a state that no interface lists"));
        continue;
      }
      syntax::Diagnostics diags;
      NodePtr fn =
          std::move(syntax::parseProgram("let f () : unit = assert true", diags)
                        ->kids[0]);
      place(*fn, c->loc);
      fn->text = cat(kShownPrefix, ++made, "_", e->text);
      fn->kids[3]->kids[0] = syntax::clone(*c->kids[0]);
      fn->kids[3]->text =
          cat("the invariant that the interface gives '", e->text, "' holds");
      program.kids.push_back(std::move(fn));
    }
  return shown;
}

// Whether a clause of `contracts` names a state in `states`.
bool saysOf(const Node &contracts, const std::set<std::string> &states) {
  std::set<std::string> names;
  namesOf(contracts, states, names);
  return !names.empty();
}

// Whether `fn` is an overload that no interface lists: each entry of its
// name is another definition's, so code outside the module cannot call it.
bool hiddenOverload(const Node &program, const Node &fn) {
  if (isGenericItem(fn))
    return false;
  bool listed = false;
  for (const NodePtr &k : program.kids) {
    if (k->kind != NodeKind::Interface)
      continue;
    for (const NodePtr &e : k->kids) {
      if (e->kind != NodeKind::SigVal || e->text != fn.text)
        continue;
      listed = true;
      if (std::none_of(
              program.kids.begin(), program.kids.end(), [&](const NodePtr &d) {
                return d->kind == NodeKind::LetItem && d.get() != &fn &&
                       syntax::meetsEntry(*d, *e, true);
              }))
        return false;
    }
  }
  return listed;
}

// The wrapper that code outside the module enters has the contract that code
// sees, its interface entry's, where that or the definition's names a state:
// no lemma could set the one against the other, since only the function's own
// call changes the state between them.
// Says whether it took one.
bool takeShownContract(const Node &program, Node &wrapper, Errors &errors) {
  std::set<std::string> states;
  size_t same = 0;
  for (const NodePtr &k : program.kids) {
    if (isStateItem(*k))
      states.insert(k->text);
    same += k->kind == NodeKind::LetItem && k->text == wrapper.text;
  }
  if (states.empty() || isGenericItem(wrapper) ||
      wrapper.kids[2]->flags == "inherited")
    return false;
  const Node *taken = nullptr;
  for (const NodePtr &k : program.kids)
    if (k->kind == NodeKind::Interface)
      for (const NodePtr &e : k->kids) {
        if (e->kind != NodeKind::SigVal || !e->flags.empty() ||
            !syntax::meetsEntry(wrapper, *e, same > 1) ||
            (!saysOf(*e->kids[2], states) && !saysOf(*wrapper.kids[2], states)))
          continue;
        if (taken)
          errors.emplace_back(
              e->loc, cat("'", e->text,
                          "' is in another interface of this module too, and "
                          "its contract names a state: list it in one"));
        taken = e.get();
      }
  if (taken)
    syntax::takeEntryContract(wrapper, *taken);
  return taken;
}

} // namespace

ModuleState moduleState(Node &program, const std::set<std::string> &declared,
                        const syntax::ModuleInit *init, Errors &errors,
                        const std::vector<std::string> &entries) {
  ModuleState out;
  out.cells = takeCells(program, declared, errors);
  out.families = rewriteStatics(program, declared, errors);
  lockStates(program, errors);
  // The functions entered from outside: `main` and those an interface
  // lists, as written, before their states are added.
  std::set<std::string> listed{"main"};
  listed.insert(entries.begin(), entries.end());
  for (const NodePtr &k : program.kids)
    if (k->kind == NodeKind::Interface)
      for (const NodePtr &sig : k->kids)
        if (sig->kind == NodeKind::SigVal)
          listed.insert(sig->text);
  const std::map<std::string, const Node *> shown =
      shownStates(program, errors);
  const std::set<std::string> always(entries.begin(), entries.end());
  // Each overload that an interface lists is entered on its own.
  std::map<std::string, std::vector<NodePtr>> before;
  std::set<std::string> told; // those with an entry that names a state
  for (const NodePtr &k : program.kids)
    if (k->kind == NodeKind::LetItem && listed.count(k->text) &&
        !isStateItem(*k)) {
      if (k->text != "main" && !always.contains(k->text) &&
          hiddenOverload(program, *k))
        continue;
      NodePtr entry = syntax::clone(*k);
      // The locks are taken by the function behind this one.
      if (size_t at = entry->flags.find(kStateLocks); at != std::string::npos)
        entry->flags.erase(at);
      if (takeShownContract(program, *entry, errors))
        told.insert(k->text);
      before[k->text].push_back(std::move(entry));
    }

  // Read before its states are taken out of the program.
  std::set<std::string> reentering;
  if (std::any_of(program.kids.begin(), program.kids.end(),
                  [](const NodePtr &k) { return isStateItem(*k); }))
    reentering = syntax::mayReenter(program);
  out.use =
      rewriteState(program, {}, [](const Node &) { return true; }, errors);
  for (StateDecl &d : out.use.states)
    d.listed = shown.contains(d.name);
  indexStates(out);
  for (StateDecl &d : out.use.states)
    if (d.foreign)
      d.init = {0};
  for (NodePtr &k : program.kids) {
    if (k->kind != NodeKind::LetItem || k->text.rfind(kInitPrefix, 0) != 0)
      continue;
    auto d = out.states.find(k->text.substr(std::string(kInitPrefix).size()));
    if (d == out.states.end())
      continue;
    StateDecl &decl = *const_cast<StateDecl *>(d->second);
    // The launch drops what `main`'s thread has; nothing would drop the rest.
    if (decl.perThread && init &&
        std::count(init->drops.begin(), init->drops.end(), decl.name))
      errors.emplace_back(
          k->loc, cat("'", decl.name,
                      "' is @per_thread, and its type has a drop, which would "
                      "run for one thread's only: a thread that starts takes "
                      "over what an ended one left"));
    if (decl.locked && init &&
        std::count(init->drops.begin(), init->drops.end(), decl.name))
      errors.emplace_back(
          k->loc, cat("'", decl.name,
                      "' is @locked, and its type has a drop, which would run "
                      "after 'main' while other threads may still use it"));
    std::optional<int64_t> v = literal(*k->kids[3]);
    if (v) {
      decl.init = {*v};
      continue;
    }
    if (syntax::constantState(*k->kids[3])) {
      decl.initExpr = syntax::clone(*k->kids[3]);
      continue;
    }
    // A value computed at run time: the module's init stores it before
    // anything reads the state (ADR 0033).
    if (decl.perThread || decl.locked) {
      if (constantInit(*k->kids[3])) {
        decl.initExpr = syntax::clone(*k->kids[3]);
        continue;
      }
      errors.emplace_back(
          k->loc,
          decl.perThread
              ? cat("'", decl.name,
                    "' is @per_thread, so each thread's own starts as the "
                    "initial value, which must be a constant")
              : cat("'", decl.name,
                    "' is @locked, so it holds its initial value before any "
                    "thread takes the lock, and that must be a constant"));
    }
    decl.dynamic = true;
    decl.init = {0};
  }

  addThreadedStates(program, reentering, out);

  const std::string setup = init ? init->setup : "";
  if (!setup.empty() && listed.count(setup))
    errors.emplace_back(before[setup][0]->loc,
                        cat("'", setup,
                            "' is the module's @init, which the launch runs "
                            "once before 'main'; nothing else calls it, so "
                            "an interface may not list it (ADR 0033)"));
  bool ownInit = init && init->has;
  // The inits the launch runs before `main`, in order: every module below
  // this one with an init, then this one's own.
  std::vector<std::string> order;
  if (init && before.count("main")) {
    std::vector<std::string> cycle;
    if (auto o = syntax::initOrder(init->imported, cycle))
      order = *o;
  }
  bool launch = before.count("main") && (ownInit || !order.empty());
  // A module with an init exports the function that runs it, which the
  // launch of every program that imports the module calls.
  bool exportInit = ownInit && init && !init->module.empty();

  // With statics of generic types, any entered function may reach one
  // through a call, or a drop that no name in it shows (#1792), which only
  // IRGen can tell. So each gets a wrapper, and dropWrappers takes away
  // those that IRGen's first run finds no use for. One that suspends needs
  // none: a caller of its own waits on it, and the step of a task binds what
  // the task's code uses (#78).
  // Overloads of which only some suspend share a name, so all of them move
  // behind it, and one that does gets a wrapper that waits on it (#2197).
  syntax::Suspending suspending;
  for (const NodePtr &k : program.kids)
    if (k->kind == NodeKind::Interface)
      suspending.add(*k);
  std::map<std::string, std::string> renamed;
  // A spec function or lemma is never entered at run time, so it needs none.
  auto entered = [](const Node &item) {
    return item.flags.find("spec") == std::string::npos &&
           item.flags.find("lemma") == std::string::npos;
  };
  for (auto &[name, items] : before)
    if (((out.use.uses.contains(name) || told.contains(name)) &&
         !suspending.all(name)) ||
        (name == "main" && launch)) {
      renamed[name] = kStatefulPrefix + name;
    } else if (!out.families.empty() && !suspending.all(name) &&
               std::any_of(items.begin(), items.end(),
                           [&](const NodePtr &item) {
                             return !isGenericItem(*item) && entered(*item);
                           })) {
      renamed[name] = kStatefulPrefix + name;
      out.maybeWrapped.insert(name);
    }
  if (renamed.empty() && !exportInit)
    return out;
  for (NodePtr &k : program.kids) {
    // Another module's generic body calls its own module's functions,
    // whatever this module names its own.
    if (k->flags.find("from:") != std::string::npos ||
        (k->kind != NodeKind::LetItem &&
         k->text.find('.') != std::string::npos))
      continue;
    if (k->kind == NodeKind::LetItem && renamed.count(k->text))
      k->text = renamed[k->text];
    renameCalls(*k, renamed);
  }

  // Generated code is written as source, parsed, and placed at `at`. Names
  // with a dot (statics, imported functions) are fused back into one name,
  // as the passes before this one left them.
  std::set<std::string> dotted;
  for (const StateDecl &d : out.use.states)
    if (d.name.find('.') != std::string::npos)
      dotted.insert(d.name);
  // The modules below this one with state to drop at exit.
  std::set<std::string> dropping;
  if (init)
    for (const syntax::InitEntry &e : init->imported)
      if (e.drops)
        dropping.insert(e.module);
  for (const std::string &m : order) {
    dotted.insert(cat(m, ".", syntax::kModuleInitName));
    dotted.insert(cat(m, ".", syntax::kModuleDropName));
  }
  if (init)
    for (const auto &[state, fn] : init->dropFns)
      if (fn.find('.') != std::string::npos)
        dotted.insert(fn);
  auto parseItems = [&](const std::string &text, syntax::SourceLoc at) {
    syntax::Diagnostics diags;
    NodePtr p = syntax::parseProgram(text, diags);
    if (diags.hasErrors()) {
      errors.emplace_back(at,
                          cat("piac made init code it cannot parse: ",
                              diags.errors()[0].message, " in '", text, "'"));
      return std::vector<NodePtr>();
    }
    fuseDotted(*p, dotted);
    place(*p, at);
    return std::move(p->kids);
  };
  auto parseExpr = [&](const std::string &text, syntax::SourceLoc at) {
    std::vector<NodePtr> items =
        parseItems(cat("let __pia_expr () : unit = ", text), at);
    if (items.empty())
      return NodePtr();
    joinDots(*items[0]->kids[3]);
    return std::move(items[0]->kids[3]);
  };
  auto statesOf = [&](const std::string &fn) {
    static const std::vector<std::string> none;
    auto u = out.use.uses.find(fn);
    return u == out.use.uses.end() ? none : u->second;
  };
  // `s.[0] <- __pia_init_s` for each state computed at run time, so the
  // invariant a later call requires is proved from the init's ensures,
  // not assumed.
  std::vector<std::string> dynamic;
  for (const StateDecl &d : out.use.states)
    if (d.dynamic)
      dynamic.push_back(d.name);
  // The invariants over several states of which one is stored here hold once
  // all of them are stored: `__pia_meet_s` proves it.
  std::vector<const StateDecl *> joint;
  auto stored = [&](const std::string &s) {
    return std::find(dynamic.begin(), dynamic.end(), s) != dynamic.end();
  };
  for (const StateDecl &d : out.use.states)
    if (!d.others.empty() &&
        (stored(d.name) ||
         std::any_of(d.others.begin(), d.others.end(), stored)))
      joint.push_back(&d);
  auto claims = [&](NodePtr &body) {
    for (const StateDecl *d : joint) {
      NodePtr a = makeNode(NodeKind::Assume, d->invariant->loc);
      a->flags = kDerivedFlag;
      a->add(syntax::clone(*d->entryInvariant));
      replaceName(body, kMeetPrefix + d->name, a);
    }
  };
  auto stores = [&]() {
    std::string s;
    for (const std::string &d : dynamic)
      s += cat(oneName(d), ".[0] <- ", kInitPrefix, oneName(d), "; ");
    for (const StateDecl *d : joint)
      s += cat(kMeetPrefix, d->name, "; ");
    return s;
  };
  // A failed @init says which module and what error, on standard error.
  bool fallible = init && !init->error.empty();
  if (fallible) {
    std::string who = init->module.empty()
                          ? std::string("the program's main file")
                          : cat("module ", init->module);
    std::string message =
        cat("pia: the init of ", who, " failed: ", init->error, "\n");
    std::string bytes;
    for (unsigned char c : message)
      bytes += (bytes.empty() ? "" : "; ") + std::to_string(c);
    for (NodePtr &k : parseItems(cat("let __pia_init_say (fd : i32) (buf : "
                                     "[u8]) (n : usize) : isize\n"
                                     "  requires n <= len buf\n"
                                     "= extern \"write\"\n"
                                     "let __pia_init_message : [u8; ",
                                     message.size(), "] = [", bytes, "]\n"),
                                 init->loc))
      program.kids.push_back(std::move(k));
  }
  auto say = [&]() {
    return cat(
        "__pia_init_say 2 __pia_init_message ",
        (cat("pia: the init of ",
             (init->module.empty() ? std::string("the program's main file")
                                   : cat("module ", init->module)),
             " failed: ", init->error, "\n"))
            .size());
  };
  // What the module's init does after its stores, `ok` once it succeeds.
  auto afterStores = [&](const std::string &ok, const std::string &failed) {
    if (setup.empty())
      return ok;
    if (!fallible)
      return cat(setup, "; ", ok);
    return cat("match ", setup, " with | Ok -> ", ok, " | Err _ -> (", say(),
               "; ", failed, ")");
  };
  auto boundFlag = [&](const std::vector<std::string> &states) {
    std::string flag = "state_entry:";
    for (size_t i = 0; i < states.size(); ++i)
      flag += (i ? "," : "") + states[i];
    if (!dynamic.empty()) {
      flag += " state_fresh:";
      for (size_t i = 0; i < dynamic.size(); ++i)
        flag += (i ? "," : "") + dynamic[i];
    }
    return flag;
  };
  // The states an init binds: those it stores and those its @init uses.
  auto initStates = [&](std::vector<std::string> extra) {
    std::set<std::string> want(extra.begin(), extra.end());
    want.insert(dynamic.begin(), dynamic.end());
    for (const StateDecl *d : joint) {
      want.insert(d->name);
      want.insert(d->others.begin(), d->others.end());
    }
    for (const std::string &st : statesOf(setup))
      want.insert(st);
    std::vector<std::string> v;
    for (const StateDecl &d : out.use.states)
      if (want.count(d.name))
        v.push_back(d.name);
    return v;
  };

  // This module's states with a drop, dropped in reverse order (ADR 0033):
  // `drop s.[0]` moves each out of its global.
  auto ownDrops = [&]() {
    std::string s;
    if (!init)
      return s;
    for (auto d = init->drops.rbegin(); d != init->drops.rend(); ++d)
      s += cat(init->dropFns.at(*d), " ", oneName(*d), ".[0]; ");
    return s;
  };
  if (exportInit && !init->drops.empty()) {
    // `__pia_module_drop () : unit`, which the launch calls after `main`.
    std::vector<NodePtr> items = parseItems(
        cat(std::string("let "), syntax::kModuleDropName, " () : unit = ()"),
        init->loc);
    if (!items.empty()) {
      NodePtr item = std::move(items[0]);
      if (NodePtr body = parseExpr(cat("(", ownDrops(), "())"), init->loc))
        item->kids[3] = std::move(body);
      std::string flag = "module_init state_entry:";
      for (size_t i = 0; i < init->drops.size(); ++i)
        flag += (i ? "," : "") + init->drops[i];
      item->flags = flag;
      program.kids.push_back(std::move(item));
    }
  }
  if (exportInit) {
    // `__pia_module_init () : i32`, 0 once the module is initialised.
    std::vector<NodePtr> items = parseItems(
        cat(std::string("let "), syntax::kModuleInitName, " () : i32 = 0"),
        init->loc);
    if (!items.empty()) {
      NodePtr item = std::move(items[0]);
      if (NodePtr body = parseExpr(
              cat("(", stores(), afterStores("0", "1"), ")"), init->loc)) {
        claims(body);
        item->kids[3] = std::move(body);
      }
      item->flags = cat("module_init ", boundFlag(initStates({})));
      program.kids.push_back(std::move(item));
    }
  }
  // The launch calls each imported module's init, as its interface
  // implies it exports.
  if (launch)
    for (const std::string &m : order) {
      std::vector<NodePtr> items =
          parseItems(std::string("let __pia_import () : i32 = 0"), init->loc);
      if (items.empty())
        continue;
      NodePtr item = std::move(items[0]);
      item->text = cat(m, ".", syntax::kModuleInitName);
      item->flags = cat("import from:", m);
      item->kids[0]->kids.clear(); // called by its bare name, as imports are
      item->kids[3] = makeNode(NodeKind::Unit, item->loc);
      program.kids.push_back(std::move(item));
      if (!dropping.count(m))
        continue;
      items =
          parseItems(std::string("let __pia_import () : unit = ()"), init->loc);
      if (items.empty())
        continue;
      item = std::move(items[0]);
      item->text = cat(m, ".", syntax::kModuleDropName);
      item->flags = cat("import from:", m);
      item->kids[0]->kids.clear();
      item->kids[3] = makeNode(NodeKind::Unit, item->loc);
      program.kids.push_back(std::move(item));
    }

  // One wrapper for each overload, which IRGen's call resolution matches
  // to its own by the parameters they share.
  std::vector<std::pair<std::string, NodePtr>> wrappers;
  for (auto &[name, items] : before)
    if (renamed.count(name))
      for (NodePtr &item : items)
        wrappers.emplace_back(name, std::move(item));
  for (auto &[name, w] : wrappers) {
    const std::string &inner = renamed[name];
    // Its contract is of the states it binds, as they are when it is entered
    // and when it returns.
    std::set<std::string> said;
    for (NodePtr &c : w->kids[2]->kids)
      for (const auto &[s, d] : out.states) {
        if (!namesAny(*c, {{s, d}}))
          continue;
        if (!d->listed && !d->foreign)
          errors.emplace_back(
              c->loc, cat("the contract of '", name,
                          "', which code outside the module calls, names the "
                          "state '",
                          s, "', which no interface lists: add 'let ", s,
                          " : fixed ...' to the interface (ADR 0144)"));
        toValue(c, s);
        said.insert(s);
      }
    syntax::SourceLoc at = w->kids[3]->loc;
    // IRGen passes the states the wrapper binds.
    std::vector<std::string> states;
    for (const StateDecl &d : out.use.states)
      if (said.contains(d.name) || llvm::is_contained(statesOf(name), d.name))
        states.push_back(d.name);
    NodePtr body = callBehind(*w, inner);
    if (suspending.has(*w)) {
      auto wait = makeNode(NodeKind::Apply, at);
      wait->add(makeNode(NodeKind::Name, at, "wait"));
      wait->add(std::move(body));
      body = std::move(wait);
    }
    std::string flag = boundFlag(states);
    flag = flag.substr(0, flag.find(' ')); // only `main` stores
    if (name == "main" && launch) {
      // The launch (ADR 0033): every imported init in order, then this
      // module's, then `main`. A failed init exits with status 70 and
      // `main` never runs.
      const Node *ret =
          w->kids[1]->kids.empty() ? nullptr : w->kids[1]->kids[0].get();
      bool unitMain = ret && ret->kids.size() > 1 &&
                      (ret->kids[1]->kind == NodeKind::UnitType ||
                       (ret->kids[1]->kind == NodeKind::TypeName &&
                        ret->kids[1]->text == "unit"));
      if (unitMain && !program.kids.empty())
        for (NodePtr &k :
             parseItems("let __pia_init_exit (status : i32) : unit "
                        "ensures true = extern \"exit\"\n",
                        at))
          program.kids.push_back(std::move(k));
      std::string failed = unitMain ? "__pia_init_exit 70" : "70";
      // The drops of the first `n` imported inits, in reverse: those that
      // ran, when the next one fails, and all of them after `main`.
      auto dropsBefore = [&](size_t n) {
        std::string s;
        for (size_t i = n; i-- > 0;)
          if (dropping.count(order[i]))
            s += cat(order[i], ".", syntax::kModuleDropName, "; ");
        return s;
      };
      // A `let` binds no unit, so a `main` that returns one is a statement.
      std::string drops = ownDrops() + dropsBefore(order.size());
      std::string text = unitMain
                             ? cat("(__pia_launch_main; ", drops, "())")
                             : cat("(let __pia_status = __pia_launch_main in (",
                                   drops, "__pia_status))");
      if (ownInit) {
        std::string onFail = "(";
        onFail.append(dropsBefore(order.size())).append(failed).append(")");
        std::string wrapped = "(";
        wrapped.append(stores()).append(afterStores(text, onFail)).append(")");
        text = std::move(wrapped);
      }
      for (size_t i = order.size(); i-- > 0;) {
        std::string guard = "if ";
        guard.append(order[i])
            .append(".")
            .append(syntax::kModuleInitName)
            .append(" <> 0 then (")
            .append(dropsBefore(i))
            .append(failed)
            .append(") else ")
            .append(text);
        text = std::move(guard);
      }
      if (NodePtr launched = parseExpr(text, at)) {
        claims(launched);
        replaceName(launched, "__pia_launch_main", body);
        body = std::move(launched);
      }
      if (ownInit) {
        std::vector<std::string> bound = states;
        if (init)
          bound.insert(bound.end(), init->drops.begin(), init->drops.end());
        flag = boundFlag(initStates(bound));
      }
    }
    w->kids[3] = std::move(body);
    w->flags += (w->flags.empty() ? "" : " ") + flag;
    program.kids.push_back(std::move(w));
  }
  return out;
}

void stateToValue(NodePtr &n, const std::string &name) { toValue(n, name); }

void dropWrappers(Node &program, const std::set<std::string> &names) {
  if (names.empty())
    return;
  program.kids.erase(std::remove_if(program.kids.begin(), program.kids.end(),
                                    [&](const NodePtr &k) {
                                      return k->kind == NodeKind::LetItem &&
                                             names.count(k->text) &&
                                             k->flags.find("state_entry:") !=
                                                 std::string::npos;
                                    }),
                     program.kids.end());
  std::map<std::string, std::string> back;
  for (const std::string &name : names)
    back[kStatefulPrefix + name] = name;
  for (NodePtr &k : program.kids) {
    if (k->kind == NodeKind::LetItem)
      if (auto b = back.find(k->text); b != back.end())
        k->text = b->second;
    renameCalls(*k, back);
  }
}

// Whether a name in `n` is one that `calls` picks.
static bool namesOne(const Node &n,
                     const std::function<bool(const std::string &)> &calls) {
  if (n.kind == NodeKind::Quote || n.kind == NodeKind::Lambda)
    return false;
  if (n.kind == NodeKind::Name && calls(n.text))
    return true;
  return llvm::any_of(
      n.kids, [&](const NodePtr &k) { return k && namesOne(*k, calls); });
}

void addLoopInvariant(Node &n, const Node &pred,
                      const std::function<bool(const std::string &)> &calls,
                      bool spreads) {
  // A lambda is a function of its own, with the invariants of what it
  // reaches.
  if (n.kind == NodeKind::Quote || n.kind == NodeKind::Lambda)
    return;
  const bool spread = spreads && n.kind == NodeKind::Spread;
  if ((spread || n.kind == NodeKind::For || n.kind == NodeKind::While) &&
      (!calls || namesOne(n, calls)))
    for (NodePtr &k : n.kids)
      if (k->kind == NodeKind::LoopAnnots) {
        NodePtr i = makeNode(NodeKind::Invariant, pred.loc);
        if (spread)
          i->flags = kSpreadKeeps;
        i->add(syntax::clone(pred));
        k->kids.insert(k->kids.begin(), std::move(i));
      }
  for (NodePtr &k : n.kids)
    addLoopInvariant(*k, pred, calls, spreads);
}

void eraseLoopFrames(Node &n, const std::set<std::string> &states) {
  if (n.kind == NodeKind::LoopAnnots)
    llvm::erase_if(n.kids, [&](const NodePtr &c) {
      return c->kind == NodeKind::Invariant && !c->kids.empty() &&
             c->kids[0]->flags == "state_frame" &&
             states.contains(c->kids[0]->kids[0]->kids[0]->text);
    });
  for (NodePtr &k : n.kids)
    if (k)
      eraseLoopFrames(*k, states);
}

} // namespace pia::sema
