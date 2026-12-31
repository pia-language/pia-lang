#include "syntax/NamedStates.h"

#include <algorithm>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <vector>

#include "support/Cat.h"
#include "syntax/Interfaces.h"
#include "syntax/Parser.h"

namespace pia::syntax {

using N = NodeKind;

NodePtr namesType(NodePtr value) {
  NodePtr t = makeNode(N::TypeName, value->loc, kNamesType);
  t->add(std::move(value));
  return t;
}

namespace {

NodePtr name(SourceLoc at, const std::string &text) {
  return makeNode(N::Name, at, text);
}

NodePtr apply(SourceLoc at, const char *head, std::vector<NodePtr> args) {
  NodePtr n = makeNode(N::Apply, at);
  n->add(name(at, head));
  for (NodePtr &a : args)
    n->add(std::move(a));
  return n;
}

template <class... Args>
NodePtr op(SourceLoc at, const char *head, Args... args) {
  std::vector<NodePtr> v;
  (v.push_back(std::move(args)), ...);
  return apply(at, head, std::move(v));
}

NodePtr boolean(SourceLoc at, bool value) {
  return makeNode(N::BoolLit, at, value ? "true" : "false");
}

// The annotation of a state's type in a `let` or in an interface's entry, or
// null.
Node *stateAnnot(Node &item) {
  if (item.kind == N::SigVal)
    return listsState(item) ? item.kids[0].get() : nullptr;
  if (item.kind != N::LetItem || item.kids.size() < 4 ||
      item.kids[1]->kind != N::RetAnnot || item.kids[1]->kids.empty() ||
      item.kids[1]->kids[0]->kind != N::Annot)
    return nullptr;
  return item.kids[1]->kids[0].get();
}

bool isNamed(Node &item) {
  Node *a = stateAnnot(item);
  return a && a->kids.size() > 1 && a->kids[1]->kind == N::TypeName &&
         a->kids[1]->text == kNamesType;
}

// `a.b.c` as one name, or "".
std::string dotted(const Node &n) {
  if (n.kind == N::Name)
    return n.text;
  if (n.kind != N::Field || n.kids.size() != 1)
    return "";
  std::string of = dotted(*n.kids[0]);
  return of.empty() ? of : cat(of, ".", n.text);
}

// The module whose code `item` is: of an imported one, its `from:M` flag's.
std::string moduleOf(const Node &item) {
  size_t at = item.flags.find("from:");
  if (at == std::string::npos)
    return "";
  std::string m = item.flags.substr(at + 5);
  return m.substr(0, m.find(' '));
}

bool mentions(const Node &n, const std::string &what) {
  return (n.kind == N::Name && n.text == what) ||
         std::any_of(n.kids.begin(), n.kids.end(),
                     [&](const NodePtr &k) { return mentions(*k, what); });
}

// Whether running `n` twice does what running it once does.
bool plain(const Node &n) {
  switch (n.kind) {
  case N::Name:
  case N::IntLit:
    return true;
  case N::Field:
  case N::Binary:
  case N::Neg:
    return std::all_of(n.kids.begin(), n.kids.end(),
                       [](const NodePtr &k) { return plain(*k); });
  case N::Apply:
    // What the prelude makes of `k + 1`.
    return n.kids.size() == 3 && n.kids[0]->kind == N::Name &&
           n.kids[0]->flags.find("prelude") != std::string::npos &&
           (n.kids[0]->text == "add" || n.kids[0]->text == "sub") &&
           plain(*n.kids[1]) && plain(*n.kids[2]);
  default:
    return false;
  }
}

class NamedStates {
public:
  NamedStates(Node &program, Diagnostics &diags)
      : program_(program), diags_(diags) {}

  void run() {
    twins();
    if (states_.empty())
      return;
    std::set<const Node *> takes; // the entry's contract, with its frames
    Diagnostics ignored;
    for (const InheritedContract &h : inheritedContracts(program_, ignored))
      takes.insert(program_.kids[h.item].get());
    for (NodePtr &k : program_.kids) {
      module_ = moduleOf(*k);
      if (k->kind == N::LetItem && k->text == "unused" && module_.empty())
        diags_.error(k->loc, "'unused k' says that a state of the name k was "
                             "not assigned, where a program has states with "
                             "names, so give this one another name");
      // The marks come last: what they say names the states themselves.
      rewrite(k);
      // An interface's entries, and what a concept requires.
      Node *entries = k->kind == N::Interface ? k.get()
                      : k->kind == N::LetItem && k->kids.size() > 3 &&
                              k->kids[3]->kind == N::Sig
                          ? k->kids[3].get()
                          : nullptr;
      if (entries) {
        for (NodePtr &e : entries->kids)
          if (e->kind == N::SigVal && e->kids.size() > 2)
            marks(*e->kids[1], *e->kids[2], /*frames=*/true, unwritten(*e));
      } else if (k->kind == N::LetItem && k->kids.size() > 2 &&
                 k->kids[1]->kids.size() > 1) {
        marks(*k->kids[1]->kids[1], *k->kids[2], !takes.contains(k.get()),
              unwritten(*k));
      }
    }
  }

private:
  // Finds the states with names that are not rewritten yet, and gives each its
  // record of the names used.
  void twins() {
    auto in = [&](Node &of) {
      std::set<std::string> have;
      for (NodePtr &k : of.kids)
        if (stateAnnot(*k))
          have.insert(k->text);
      for (size_t i = 0; i < of.kids.size(); ++i) {
        Node &k = *of.kids[i];
        if (!isNamed(k) || k.text.ends_with(kUsedSuffix) ||
            have.contains(k.text + kUsedSuffix))
          continue;
        states_.insert(k.text);
        std::string from = moduleOf(k);
        std::vector<std::string> &all = byModule_[from];
        if (std::find(all.begin(), all.end(), k.text) == all.end())
          all.push_back(k.text);
        NodePtr used = clone(k);
        used->text += kUsedSuffix;
        Node &type = *stateAnnot(*used)->kids[1];
        type.flags = "used";
        type.kids[0] = makeNode(N::TypeName, k.loc, "bool");
        const size_t contracts = 2;
        used->kids[contracts]->kids.clear();
        if (k.kind == N::LetItem && from.empty())
          used->kids[3] = op(k.loc, kNamesFill, boolean(k.loc, false));
        of.kids.insert(of.kids.begin() + i + 1, std::move(used));
      }
    };
    for (NodePtr &k : program_.kids)
      if (k->kind == N::Interface)
        in(*k);
    in(program_);
  }

  // The state with names that `n` is the name of, or "".
  std::string stateOf(const Node &n) const {
    std::string s = dotted(n);
    return states_.contains(s) ? s : "";
  }

  // `line k`: the state `line`, and `k`.
  std::optional<std::string> use(const Node &n) const {
    if (n.kind != N::Apply || n.kids.size() != 2)
      return std::nullopt;
    std::string s = stateOf(*n.kids[0]);
    return s.empty() ? std::nullopt : std::optional(s);
  }

  // Replaces `line k` in the `@changes` of `attrs` by the state it is of, and,
  // for `frames`, says in `contracts` that every other name's is as it was.
  // `params` are those that the function never writes.
  void marks(Node &attrs, Node &contracts, bool frames,
             const std::set<std::string> &params) {
    std::map<std::string, std::vector<NodePtr>> named;
    std::set<std::string> whole;
    for (NodePtr &a : attrs.kids) {
      if (a->kind != N::Attribute || a->text != "changes")
        continue;
      std::vector<NodePtr> args;
      auto add = [&](const std::string &s, SourceLoc at) {
        for (const std::string &t : {s, s + kUsedSuffix})
          if (std::none_of(args.begin(), args.end(), [&](const NodePtr &k) {
                return k->kind == N::Name && k->text == t;
              }))
            args.push_back(name(at, t));
      };
      for (NodePtr &arg : a->kids) {
        if (std::optional<std::string> s = use(*arg)) {
          add(*s, arg->loc);
          named[*s].push_back(std::move(arg->kids[1]));
        } else if (std::string s = stateOf(*arg); !s.empty()) {
          add(s, arg->loc);
          whole.insert(s);
        } else {
          args.push_back(std::move(arg));
        }
      }
      a->kids.clear();
      for (NodePtr &k : args)
        a->add(std::move(k));
    }
    if (!frames)
      return;
    for (const auto &[s, ids] : named) {
      if (whole.contains(s))
        continue;
      SourceLoc at = ids.front()->loc;
      const bool inLoops =
          std::all_of(ids.begin(), ids.end(),
                      [&](const NodePtr &id) { return stays(*id, params); });
      for (const std::string &t : {s, s + kUsedSuffix}) {
        NodePtr now = held(at, t, /*old=*/true);
        for (const NodePtr &id : ids)
          now = op(at, kNamesPut, std::move(now), clone(*id),
                   op(at, kNamesAt, name(at, t), clone(*id)));
        promise(contracts, at,
                t == s ? cat("'", s, "' of any other name is as it was, as ",
                             "'@changes' does not name it")
                       : cat("no other name of '", s, "' is used, as ",
                             "'@changes' does not name it"),
                binary(at, "=", name(at, t), std::move(now)), inLoops);
      }
      for (const NodePtr &id : ids)
        staysUsed(contracts, s, *id, nullptr, inLoops);
    }
    for (const std::string &s : whole) {
      auto any = makeNode(N::Quantifier, attrs.loc, "forall");
      any->add(makeNode(N::Binder, attrs.loc, "__pia_name"))
          ->add(makeNode(N::TypeName, attrs.loc, "int"));
      staysUsed(contracts, s, *name(attrs.loc, "__pia_name"), std::move(any),
                /*inLoops=*/true);
    }
  }

  static NodePtr binary(SourceLoc at, const char *what, NodePtr l, NodePtr r) {
    NodePtr n = makeNode(N::Binary, at, what);
    n->add(std::move(l));
    n->add(std::move(r));
    return n;
  }

  // Adds the clause `ensures p`, before any `with`.
  // For `inLoops`, it holds at the top of each loop that may change the state,
  // which rewriteState adds.
  static void promise(Node &contracts, SourceLoc at, std::string says,
                      NodePtr p, bool inLoops) {
    NodePtr e = makeNode(N::Ensures, at, std::move(says));
    e->add(std::move(p));
    if (inLoops)
      e->flags = kLoopClause;
    auto end =
        std::find_if(contracts.kids.begin(), contracts.kids.end(),
                     [](const NodePtr &c) { return c->kind == N::Reveal; });
    contracts.kids.insert(end, std::move(e));
  }

  // Nothing makes a name unused again. `any` quantifies over `id`, or is null.
  static void staysUsed(Node &contracts, const std::string &s, const Node &id,
                        NodePtr any, bool inLoops) {
    SourceLoc at = id.loc;
    NodePtr p = binary(
        at, "==>",
        op(at, kNamesAt, held(at, s + kUsedSuffix, /*old=*/true), clone(id)),
        op(at, kNamesAt, name(at, s + kUsedSuffix), clone(id)));
    if (any) {
      any->add(std::move(p));
      p = std::move(any);
    }
    promise(contracts, at,
            cat("a name of '", s, "' that was used is not unused again"),
            std::move(p), inLoops);
  }

  // Whether `id` is the same from the start of a function to its end: a number,
  // or one of `params`, which it does not write, or a part of one.
  static bool stays(const Node &id, const std::set<std::string> &params) {
    if (id.kind == N::Name)
      return params.contains(id.text);
    return plain(id) &&
           std::all_of(id.kids.begin(), id.kids.end(),
                       [&](const NodePtr &k) { return stays(*k, params); });
  }

  // The parameters of `item`, a definition or an entry, that it never writes.
  static std::set<std::string> unwritten(const Node &item) {
    std::set<std::string> out;
    auto add = [&](const std::string &param, const Node &annot) {
      const std::string &words = annot.kids[0]->text;
      if (words.find("out") == std::string::npos &&
          words.find("mutable") == std::string::npos)
        out.insert(param);
    };
    if (item.kind == N::SigVal) {
      for (const Node *d : domainsOf(item))
        if (!d->text.empty() && !d->kids.empty() &&
            d->kids[0]->kind == N::Modifiers)
          add(d->text, *d);
    } else {
      for (const NodePtr &p : item.kids[0]->kids)
        if (p->kind == N::Param && !p->kids.empty() &&
            !p->kids[0]->kids.empty())
          add(p->text, *p->kids[0]);
    }
    return out;
  }

  // The states whose names `unused` asks of: those of the module whose code it
  // is in, or, where that has none, those of the one it imports.
  const std::vector<std::string> *asked(SourceLoc at) {
    if (auto own = byModule_.find(module_); own != byModule_.end())
      return &own->second;
    if (byModule_.size() == 1)
      return &byModule_.begin()->second;
    diags_.error(at, "'unused' may be of the names of more than one module "
                     "here, so ask it in the module that gives them");
    return nullptr;
  }

  // `state`, or `old state`.
  static NodePtr held(SourceLoc at, const std::string &state, bool old) {
    NodePtr s = name(at, state);
    return old ? op(at, "old", std::move(s)) : std::move(s);
  }

  // What `line k` or `unused k` means, of the states as they are or, for
  // `old`, as they were. Null for anything else.
  NodePtr reads(Node &n, bool old) {
    if (std::optional<std::string> s = use(n)) {
      rewrite(n.kids[1]);
      return op(n.loc, kNamesAt, held(n.loc, *s, old), std::move(n.kids[1]));
    }
    if (n.kind != N::Apply || n.kids.size() != 2 || n.kids[0]->kind != N::Name)
      return nullptr;
    if (n.kids[0]->text == "fresh")
      if (std::string s = stateOf(*n.kids[1]); !s.empty())
        return op(n.loc, kNamesFresh, held(n.loc, s + kUsedSuffix, old));
    if (n.kids[0]->text != "unused")
      return nullptr;
    const std::vector<std::string> *all = asked(n.loc);
    if (!all)
      return nullptr;
    rewrite(n.kids[1]);
    NodePtr out;
    for (const std::string &s : *all) {
      NodePtr one = makeNode(N::Binary, n.loc, "=");
      one->add(op(n.loc, kNamesAt, held(n.loc, s + kUsedSuffix, old),
                  clone(*n.kids[1])));
      one->add(boolean(n.loc, false));
      if (out) {
        NodePtr both = makeNode(N::Binary, n.loc, "&&");
        both->add(std::move(out));
        both->add(std::move(one));
        out = std::move(both);
      } else {
        out = std::move(one);
      }
    }
    return out;
  }

  void rewrite(NodePtr &n) {
    if (n->kind == N::Quote || n->kind == N::Attribute)
      return;
    if (n->kind == N::Assign)
      if (std::optional<std::string> s = use(*n->kids[0])) {
        assign(n, *s);
        return;
      }
    // `old (line result.id)`: a result has no value from before, so what is
    // from before is the state.
    if (n->kind == N::Apply && n->kids.size() == 2 &&
        n->kids[0]->kind == N::Name && n->kids[0]->text == "old" &&
        ofResult(*n->kids[1]))
      if (NodePtr was = reads(*n->kids[1], /*old=*/true)) {
        n = std::move(was);
        return;
      }
    if (NodePtr is = reads(*n, /*old=*/false)) {
      n = std::move(is);
      return;
    }
    if (std::string s = stateOf(*n); !s.empty()) {
      diags_.error(n->loc, cat("'", s,
                               "' is one state for each name, so say "
                               "whose, as in '",
                               s, " k'"));
      return;
    }
    // In `match result with | Ok e -> ...`, `e` is a part of the result.
    const std::set<std::string> outer = resultParts_;
    if (n->kind == N::Match && ofResult(*n->kids[0]))
      for (size_t i = 1; i < n->kids.size(); ++i)
        preorder(*n->kids[i]->kids[0], [&](const Node &p) {
          if (p.kind == N::PVar && p.text != "_")
            resultParts_.insert(p.text);
          return true;
        });
    // Of a state's own item, nothing is a use of it but its invariant.
    for (NodePtr &k : n->kids)
      rewrite(k);
    resultParts_ = outer;
  }

  // Whether `n` names the result, or a part of it that a `match` gave a name.
  bool ofResult(const Node &n) const {
    return std::any_of(resultParts_.begin(), resultParts_.end(),
                       [&](const std::string &r) { return mentions(n, r); });
  }

  // `line k <- v` changes the state of `k`, and marks the name as used.
  void assign(NodePtr &n, const std::string &s) {
    SourceLoc at = n->loc;
    NodePtr id = std::move(n->kids[0]->kids[1]);
    if (!plain(*id)) {
      diags_.error(id->loc, "the name whose state is assigned is a variable, "
                            "a field or a sum of them; bind this to one first");
      return;
    }
    rewrite(id);
    rewrite(n->kids[1]);
    auto put = [&](const std::string &state, NodePtr v) {
      NodePtr a = makeNode(N::Assign, at);
      a->add(name(at, state));
      a->add(op(at, kNamesPut, name(at, state), clone(*id), std::move(v)));
      return a;
    };
    NodePtr both = makeNode(N::Sequence, at);
    both->add(put(s, std::move(n->kids[1])));
    both->add(put(s + kUsedSuffix, boolean(at, true)));
    n = std::move(both);
  }

  Node &program_;
  Diagnostics &diags_;
  std::string module_; // whose code is being rewritten
  std::set<std::string> resultParts_{"result"};
  std::set<std::string> states_;
  std::map<std::string, std::vector<std::string>> byModule_;
};

} // namespace

void takeNamedStates(Node &program, Diagnostics &diags) {
  NamedStates(program, diags).run();
}

} // namespace pia::syntax
