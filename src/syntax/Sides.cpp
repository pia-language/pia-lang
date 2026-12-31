#include "syntax/Sides.h"

#include <algorithm>
#include <functional>
#include <utility>

#include "support/Cat.h"
#include "syntax/Interfaces.h"
#include "syntax/NamedStates.h"
#include "syntax/Parser.h"

namespace pia::syntax {

using N = NodeKind;

namespace {

NodePtr name(SourceLoc at, const std::string &text) {
  return makeNode(N::Name, at, text);
}

template <class... Args>
NodePtr node(N kind, SourceLoc at, std::string text, Args... args) {
  NodePtr n = makeNode(kind, at, std::move(text));
  (n->add(std::move(args)), ...);
  return n;
}

template <class... Args>
NodePtr call(SourceLoc at, const std::string &fn, Args... args) {
  return node(N::Apply, at, "", name(at, fn), std::move(args)...);
}

NodePtr binary(const char *op, NodePtr l, NodePtr r) {
  SourceLoc at = l->loc;
  return node(N::Binary, at, op, std::move(l), std::move(r));
}

NodePtr boolean(SourceLoc at, bool v) {
  return makeNode(N::BoolLit, at, v ? "true" : "false");
}

// `a && b`, where either may be null.
NodePtr both(NodePtr a, NodePtr b) {
  if (!a || !b)
    return a ? std::move(a) : std::move(b);
  return binary("&&", std::move(a), std::move(b));
}

NodePtr either(NodePtr a, NodePtr b) {
  if (!a || !b)
    return a ? std::move(a) : std::move(b);
  return binary("||", std::move(a), std::move(b));
}

std::string dotted(const Node &n) {
  if (n.kind == N::Name || n.kind == N::TypeName)
    return n.text;
  if (n.kind != N::Field || n.kids.size() != 1)
    return "";
  std::string of = dotted(*n.kids[0]);
  return of.empty() ? of : cat(of, ".", n.text);
}

std::string moduleOf(const Node &item) {
  size_t at = item.flags.find("from:");
  if (at == std::string::npos)
    return "";
  std::string m = item.flags.substr(at + 5);
  return m.substr(0, m.find(' '));
}

// The module that a type or a state is of: an imported one is `Queue.sender`.
std::string homeOf(const Node &item) {
  size_t dot = item.text.rfind('.');
  std::string from = moduleOf(item);
  return !from.empty() || dot == std::string::npos ? from
                                                   : item.text.substr(0, dot);
}

bool same(const Node &a, const Node &b) {
  return a.kind == b.kind && a.text == b.text &&
         a.kids.size() == b.kids.size() &&
         std::equal(
             a.kids.begin(), a.kids.end(), b.kids.begin(),
             [](const NodePtr &x, const NodePtr &y) { return same(*x, *y); });
}

bool hasMark(const Node &attrs, std::string_view mark) {
  return std::any_of(attrs.kids.begin(), attrs.kids.end(),
                     [&](const NodePtr &a) {
                       return a->kind == N::Attribute && a->text == mark;
                     });
}

bool hasWord(const std::string &words, std::string_view w) {
  size_t at = words.find(w);
  while (at != std::string::npos) {
    bool starts = at == 0 || words[at - 1] == ' ';
    size_t end = at + w.size();
    if (starts && (end == words.size() || words[end] == ' '))
      return true;
    at = words.find(w, end);
  }
  return false;
}

const std::string &modifiers(const Node &annot) { return annot.kids[0]->text; }

// The type of a state in its `let`, or in an interface's entry, or null.
Node *stateType(Node &item) {
  Node *a = nullptr;
  if (item.kind == N::SigVal && listsState(item))
    a = item.kids[0].get();
  else if (item.kind == N::LetItem && item.kids.size() > 3 &&
           item.kids[0]->kids.empty() && item.kids[1]->kind == N::RetAnnot &&
           !item.kids[1]->kids.empty() &&
           item.kids[1]->kids[0]->kind == N::Annot &&
           hasWord(modifiers(*item.kids[1]->kids[0]), "mutable"))
    a = item.kids[1]->kids[0].get();
  return a && a->kids.size() > 1 ? a->kids[1].get() : nullptr;
}

// The theory whose sort `type` names, as in `Chan.chan`, and the sort.
std::pair<std::string, std::string> sortOf(const Node &type) {
  size_t dot =
      type.kind == N::TypeName ? type.text.rfind('.') : std::string::npos;
  if (dot == std::string::npos)
    return {};
  return {type.text.substr(0, dot), type.text.substr(dot + 1)};
}

// The record that a definition of a type gives, generic or not, or null.
Node *typeValue(Node &item) {
  if (item.kind != N::LetItem || item.kids.size() < 4)
    return nullptr;
  Node *v = item.kids[3].get();
  if (v->kind == N::Lambda && !v->kids.empty())
    v = v->kids.back().get();
  return v->kind == N::TypeValue ? v : nullptr;
}

// The record that an interface's entry gives a type as, generic or not, or
// null.
Node *entryType(Node &entry) {
  Node *found = nullptr;
  for (NodePtr &t : entry.kids) {
    if (t->kind == N::TypeValue)
      found = t.get();
    else if (t->kind == N::Lambda && !t->kids.empty() &&
             t->kids.back()->kind == N::TypeValue)
      found = t->kids.back().get();
  }
  return found;
}

// The parameters of a definition, as (name, annotation) nodes, or the domains
// of an interface's entry.
std::vector<const Node *> paramsOf(const Node &item) {
  std::vector<const Node *> out;
  if (item.kind == N::SigVal)
    return domainsOf(item);
  for (const NodePtr &p : item.kids[0]->kids)
    if (p->kind == N::Param && !p->kids.empty())
      out.push_back(p.get());
  return out;
}

// The annotation of one of paramsOf: a domain is its own.
const Node &annotOf(const Node &param) {
  return param.kind == N::Param ? *param.kids[0] : param;
}

const Node *resultOf(const Node &item) {
  if (item.kind == N::SigVal) {
    const Node *t = item.kids[0]->kids[1].get();
    while (t->kind == N::ArrowType)
      t = t->kids[1].get();
    return t->kind == N::Annot ? t->kids[1].get() : t;
  }
  if (item.kids[1]->kind != N::RetAnnot || item.kids[1]->kids.empty() ||
      item.kids[1]->kids[0]->kids.size() < 2)
    return nullptr;
  return item.kids[1]->kids[0]->kids[1].get();
}

Node *attrsOf(Node &item) {
  if (item.kind == N::SigVal)
    return item.kids.size() > 1 ? item.kids[1].get() : nullptr;
  return item.kids.size() > 1 && item.kids[1]->kids.size() > 1
             ? item.kids[1]->kids[1].get()
             : nullptr;
}

bool isFunction(const Node &item) {
  return (item.kind == N::SigVal && item.kids.size() > 2 &&
          item.kids[0]->kids.size() > 1 &&
          item.kids[0]->kids[1]->kind == N::ArrowType) ||
         (item.kind == N::LetItem && item.kids.size() > 3 &&
          !item.kids[0]->kids.empty());
}

// Calls `visit` on each definition and each entry of an interface.
void eachFunction(Node &program, const std::function<void(Node &)> &visit) {
  for (NodePtr &k : program.kids) {
    if (k->kind == N::Interface) {
      for (NodePtr &e : k->kids)
        if (isFunction(*e))
          visit(*e);
    } else if (isFunction(*k)) {
      visit(*k);
    }
  }
}

void addClause(Node &contracts, NodePtr c) {
  auto end =
      std::find_if(contracts.kids.begin(), contracts.kids.end(),
                   [](const NodePtr &k) { return k->kind == N::Reveal; });
  contracts.kids.insert(end, std::move(c));
}

NodePtr isUsed(const std::string &state, NodePtr id) {
  SourceLoc at = id->loc;
  return binary(
      "=", call(at, kNamesAt, name(at, state + kUsedSuffix), std::move(id)),
      boolean(at, true));
}

} // namespace

void Sides::take() {
  theories(program_);
  if (theories_.empty())
    return;
  for (NodePtr &k : program_.kids)
    if (Node *t = typeValue(*k)) {
      types_[k->text] = t->kids[0].get();
      if (const Node &v = *k->kids[3]; v.kind == N::Lambda)
        for (const NodePtr &p : v.kids)
          if (p->kind == N::LParam)
            typeParams_[k->text].push_back(p->kids[0]->text);
      if (t->kids[0]->kind == N::RecordType)
        records_[k->text] = t->kids[0].get();
    }
  states();
  invariants();
  handles();
  concepts();
  kept();
  inferred();
  marks();
  for (NodePtr &k : program_.kids)
    if (isFunction(*k) && k->kids[3]->kind != N::Sig) {
      assigns(*k);
      if (!handles_.empty() && moduleOf(*k).empty()) {
        unsigned count = 0;
        sites(*k->kids[3], k->text, count);
      }
    }
}

// Takes the sides out of each theory.
void Sides::theories(Node &of) {
  for (NodePtr &k : of.kids) {
    if (k->kind == N::Interface)
      theories(*k);
    if (k->kind != N::Theory)
      continue;
    Theory t;
    std::vector<NodePtr> sides;
    for (NodePtr &m : k->kids)
      if (m->kind == N::SideItem)
        sides.push_back(std::move(m));
    std::erase(k->kids, nullptr);
    for (NodePtr &s : sides) {
      if (t.sides.contains(s->text)) {
        diags_.error(s->loc, cat("the theory '", k->text, "' has a side '",
                                 s->text, "' already"));
        continue;
      }
      Side &side = t.sides[s->text];
      side.many = s->flags == "many";
      for (const NodePtr &step : s->kids) {
        const Node *entry = nullptr;
        for (const NodePtr &m : k->kids)
          if (m->kind == N::LetItem && m->text == step->text &&
              hasWord(m->flags, "spec"))
            entry = m.get();
        // A step goes from one state to the next.
        std::string sort;
        if (entry && entry->kids[1]->kind == N::RetAnnot) {
          const Node *a = entry->kids[1]->kids[0]->kids[1].get();
          if (a->kind == N::ArrowType && a->kids[0]->kids.size() > 1 &&
              a->kids[0]->kids[1]->kind == N::TypeName) {
            const Node *end = a;
            while (end->kind == N::ArrowType)
              end = end->kids[1].get();
            if (end->kind == N::TypeName &&
                end->text == a->kids[0]->kids[1]->text)
              for (const NodePtr &m : k->kids)
                if (m->kind == N::SortItem && m->text == end->text)
                  sort = end->text;
          }
        }
        if (sort.empty() || (!t.sort.empty() && t.sort != sort)) {
          diags_.error(step->loc,
                       cat("a side takes steps, and '", step->text,
                           "' is not one: a step is a spec function of the "
                           "theory from its sort to its sort, as in 'let spec ",
                           step->text, " : (c : s) -> s'",
                           t.sort.empty() ? "" : ", and all are of one sort"));
          continue;
        }
        t.sort = sort;
        side.steps.push_back({step->text, entry});
      }
    }
    if (!sides.empty())
      theories_[k->text] = std::move(t);
  }
}

// Finds the states that threads share: those with a name whose sort has sides.
void Sides::states() {
  std::map<std::pair<std::string, std::string>, std::string> first;
  auto look = [&](Node &of) {
    for (NodePtr &k : of.kids) {
      Node *type = stateType(*k);
      if (!type)
        continue;
      const bool named = type->text == kNamesType;
      const Node &value = named ? *type->kids[0] : *type;
      auto [theory, sort] = sortOf(value);
      auto t = theories_.find(theory);
      if (t == theories_.end() || t->second.sort != sort)
        continue;
      if (!named) {
        diags_.error(k->loc,
                     cat("the theory '", theory,
                         "' has sides, so threads "
                         "share its states and a handle says whose each is: "
                         "give '",
                         k->text, "' names, as in 'let ", k->text,
                         " (id : int) : mutable ", value.text, "'"));
        continue;
      }
      auto [f, isNew] = first.try_emplace({homeOf(*k), theory}, k->text);
      if (!isNew && f->second != k->text) {
        diags_.error(k->loc,
                     cat("a module has one state of a theory with sides, and "
                         "'",
                         f->second, "' is of '", theory, "' too"));
        continue;
      }
      type->flags = kSharedFlag;
      shared_[k->text] = {theory, clone(value)};
    }
  };
  look(program_);
  for (NodePtr &k : program_.kids)
    if (k->kind == N::Interface)
      look(*k);
}

// The shared state that `n` names, or "".
std::string Sides::usesShared(const Node &n) const {
  std::string found;
  preorder(n, [&](const Node &k) {
    if (std::string s = dotted(k); found.empty() && shared_.contains(s))
      found = s;
    return found.empty();
  });
  return found;
}

// An invariant of a shared state is one of each name's value alone, as other
// threads change the values of other names, and other states, meanwhile.
void Sides::invariants() {
  auto look = [&](Node &of) {
    for (NodePtr &k : of.kids) {
      if (!stateType(*k))
        continue;
      for (const NodePtr &c : k->kids[2]->kids) {
        if (c->kind != N::Invariant)
          continue;
        const bool own = shared_.contains(k->text);
        const Node *all = c->kids[0].get();
        const std::string id =
            own && all->kind == N::Quantifier ? all->kids[0]->text : "";
        const Node *bad = nullptr;
        std::function<void(const Node &)> walk = [&](const Node &n) {
          if (n.kind == N::Apply && n.kids.size() == 2 &&
              dotted(*n.kids[0]) == k->text && n.kids[1]->kind == N::Name &&
              n.kids[1]->text == id)
            return;
          std::string s = dotted(n);
          bool other = false;
          if (own && !s.empty() && s != k->text)
            for (const NodePtr &o : of.kids)
              other |= o->text == s && stateType(*o);
          if (shared_.contains(s) || other || (own && s == "unused")) {
            bad = bad ? bad : &n;
            return;
          }
          for (const NodePtr &kid : n.kids)
            walk(*kid);
        };
        walk(own ? *all->kids.back() : *all);
        // `unused` of a module's own shared state, in another's invariant.
        if (!own && !bad)
          preorder(*all, [&](const Node &n) {
            if (n.kind == N::Name && n.text == "unused" && !shared_.empty())
              bad = bad ? bad : &n;
            return !bad;
          });
        if (bad)
          diags_.error(
              bad->loc,
              own ? cat("threads share '", k->text,
                        "', so its invariant says something of the value of "
                        "one name, '",
                        k->text, " ", id, "', and of no other")
                  : cat("the invariant of '", k->text,
                        "' cannot speak of a state that threads share, which "
                        "they change while this one stays; a new name is "
                        "'fresh', as in 'let spec i = fresh line'"));
      }
    }
  };
  look(program_);
  for (NodePtr &k : program_.kids)
    if (k->kind == N::Interface)
      look(*k);
}

// Reads `@side(Chan.receiver id)` on each type, and leaves in it the state and
// the field, which is what making such a value is checked by.
void Sides::handles() {
  auto read = [&](Node &type, const std::string &of,
                  const std::string &module) {
    Node &attrs = *type.kids[1];
    for (NodePtr &a : attrs.kids) {
      if (a->kind != N::Attribute || a->text != "side")
        continue;
      const Node *arg = a->kids.size() == 1 ? a->kids[0].get() : nullptr;
      if (!arg || arg->kind != N::Apply || arg->kids.size() != 2 ||
          arg->kids[0]->kind != N::Field || arg->kids[1]->kind != N::Name) {
        diags_.error(a->loc, "'@side' names a side of a theory and the field "
                             "with the name, as in '@side(Chan.receiver id)'");
        continue;
      }
      std::string theory = dotted(*arg->kids[0]->kids[0]);
      auto t = theories_.find(theory);
      const Side *side = nullptr;
      if (t != theories_.end())
        if (auto s = t->second.sides.find(arg->kids[0]->text);
            s != t->second.sides.end())
          side = &s->second;
      if (!side) {
        diags_.error(arg->loc,
                     cat("there is no side '", dotted(*arg->kids[0]), "'"));
        continue;
      }
      std::string state;
      for (const auto &[n, sh] : shared_)
        for (const NodePtr &k : program_.kids)
          if (k->text == n && sh.theory == theory && homeOf(*k) == module)
            state = n;
      if (state.empty())
        for (const NodePtr &i : program_.kids)
          if (i->kind == N::Interface)
            for (const NodePtr &k : i->kids)
              if (auto sh = shared_.find(k->text);
                  sh != shared_.end() && sh->second.theory == theory &&
                  k->kind == N::SigVal)
                state = k->text;
      if (state.empty()) {
        diags_.error(a->loc,
                     cat("this module has no state for '", of,
                         "' to hold a side of, as in 'let line (id : int) : "
                         "mutable ",
                         theory, ".", t->second.sort, "'"));
        continue;
      }
      const std::string field = arg->kids[1]->text;
      const Node *f = nullptr;
      if (type.kids[0]->kind == N::RecordType)
        for (const NodePtr &d : type.kids[0]->kids)
          if (d->kind == N::FieldDecl && d->text == field)
            f = d.get();
      if (!f || !hasWord(f->flags, "spec") ||
          f->kids[0]->kids[1]->text != "int") {
        diags_.error(arg->kids[1]->loc,
                     cat("'@side' needs a field 'spec ", field, " : int' in '",
                         of, "', the name of the state"));
        continue;
      }
      if (!hasMark(attrs, "linear") || !hasMark(attrs, "sealed"))
        diags_.error(a->loc, cat("'", of,
                                 "' holds a side, so it is @linear, "
                                 "which nothing copies, and @sealed, which "
                                 "only its module makes"));
      const std::string sideName = arg->kids[0]->text;
      if (!side->many && hasMark(attrs, "shareable"))
        diags_.error(a->loc,
                     cat("two threads may use a @shareable value at once, and "
                         "'",
                         sideName,
                         "' is a side for one; mark the side "
                         "'@many' or leave '@shareable' out"));
      handles_[of] = {state, sideName, field, side->many};
      SourceLoc at = a->loc;
      a->kids.clear();
      a->add(makeNode(N::StringLit, at, state));
      a->add(makeNode(N::StringLit, at, field));
      a->flags = side->many ? "many" : "one";
    }
  };
  for (NodePtr &k : program_.kids) {
    if (Node *t = typeValue(*k))
      read(*t, k->text, homeOf(*k));
    if (k->kind == N::Interface)
      for (NodePtr &e : k->kids)
        if (Node *t = entryType(*e))
          read(*t, e->text, "");
  }
}

// What a concept asks of a state would be asked of code that nobody checked.
void Sides::concepts() {
  for (const NodePtr &k : program_.kids)
    if (k->kind == N::LetItem && k->kids.size() > 3 &&
        k->kids[3]->kind == N::Sig)
      for (const NodePtr &e : k->kids[3]->kids)
        if (std::string s = usesShared(*e); !s.empty())
          diags_.error(e->loc, cat("a concept cannot ask anything of '", s,
                                   "' for now, as threads share it"));
}

unsigned Sides::holds(const Node &type, std::set<std::string> &of,
                      unsigned depth) const {
  const unsigned deepest = 8;
  if (depth > deepest)
    return 0;
  unsigned n = 0;
  if (type.kind == N::TypeName) {
    if (auto h = handles_.find(type.text); h != handles_.end()) {
      of.insert(h->second.state);
      return 1;
    }
    if (auto t = types_.find(type.text); t != types_.end())
      n += holds(*t->second, of, depth + 1);
  }
  for (const NodePtr &k : type.kids)
    n += holds(*k, of, depth);
  return n;
}

// A side in a state could be taken from it by any function, at any time.
void Sides::kept() {
  for (NodePtr &k : program_.kids)
    if (const Node *t = stateType(*k); t && homeOf(*k).empty()) {
      std::set<std::string> of;
      if (holds(*t, of))
        diags_.error(k->loc,
                     cat("'", k->text, "' would hold a side of '", *of.begin(),
                         "', which no function could "
                         "then say that it has; pass the value from "
                         "function to function"));
    }
}

// Marks the record literals outside loops and lambdas, which are run once.
void Sides::sites(Node &n, const std::string &fn, unsigned &count) const {
  switch (n.kind) {
  case N::Quote:
  case N::Lambda:
  case N::While:
  case N::For:
  case N::Spread:
    return;
  default:
    break;
  }
  if (n.kind == N::RecordLit && n.flags.empty())
    n.flags = cat(kSiteFlag, fn, ":", count++);
  for (NodePtr &k : n.kids)
    sites(*k, fn, count);
}

// Marks each function of this file that no interface lists, and that has no
// `@changes`, with the shared states that it may change: by a step, by a call,
// or by taking over a side. So its callers know as much as of any function
// with that mark, such as that a name that was given stays given.
void Sides::inferred() {
  std::map<std::string, std::set<std::string>> changes; // by function
  std::set<std::string> listed{"main"};
  std::vector<Node *> plain;
  for (const NodePtr &k : program_.kids)
    if (k->kind == N::Interface)
      for (const NodePtr &e : k->kids)
        listed.insert(e->text);
  eachFunction(program_, [&](Node &item) {
    const Node *attrs = attrsOf(item);
    if (attrs && hasMark(*attrs, "changes")) {
      std::set<std::string> &mine = changes[item.text];
      preorder(*attrs, [&](const Node &n) {
        if (std::string s = dotted(n); shared_.contains(s))
          mine.insert(s);
        return true;
      });
    } else if (attrs && item.kind == N::LetItem && moduleOf(item).empty() &&
               !listed.contains(item.text) && item.kids[3]->kind != N::None &&
               !hasWord(item.flags, "spec") && !hasWord(item.flags, "lemma") &&
               !hasWord(item.flags, "axiom")) {
      plain.push_back(&item);
    }
  });
  // What each takes over, and the states and functions that it names.
  std::vector<std::set<std::string>> found(plain.size()), names(plain.size());
  for (size_t i = 0; i < plain.size(); ++i) {
    for (const Node *p : paramsOf(*plain[i])) {
      const Node &a = annotOf(*p);
      if (a.kids.size() > 1 && !hasWord(p->flags, "spec") &&
          modifiers(a).find("borrowed") == std::string::npos &&
          !hasWord(modifiers(a), "inout") && !hasWord(modifiers(a), "out"))
        holds(*a.kids[1], found[i]);
    }
    preorder(*plain[i]->kids[3], [&](const Node &n) {
      if (n.kind == N::Assign && n.kids[0]->kind == N::Apply)
        if (std::string s = dotted(*n.kids[0]->kids[0]); shared_.contains(s))
          found[i].insert(s);
      if (n.kind == N::Name || n.kind == N::Field)
        names[i].insert(dotted(n));
      return true;
    });
  }
  for (bool more = true; more;) {
    more = false;
    for (size_t i = 0; i < plain.size(); ++i) {
      const size_t before = found[i].size();
      for (const std::string &n : names[i])
        if (auto c = changes.find(n); c != changes.end())
          found[i].insert(c->second.begin(), c->second.end());
      changes[plain[i]->text].insert(found[i].begin(), found[i].end());
      more |= found[i].size() != before;
    }
  }
  for (size_t i = 0; i < plain.size(); ++i) {
    if (found[i].empty())
      continue;
    SourceLoc at = plain[i]->loc;
    Node *mark = attrsOf(*plain[i])->add(makeNode(N::Attribute, at, "changes"));
    for (const std::string &s : found[i])
      mark->add(name(at, s));
  }
}

static void renameAll(Node &n, const std::map<std::string, std::string> &to) {
  if (n.kind == N::Name)
    if (auto r = to.find(n.text); r != to.end())
      n.text = r->second;
  for (NodePtr &k : n.kids)
    renameAll(*k, to);
}

// Keeps what each function's `@changes` names of the shared states, and asks a
// function that takes over a side to say that the state may change.
void Sides::marks() {
  eachFunction(program_, [&](Node &item) {
    Mark m;
    if (Node *attrs = attrsOf(item))
      for (const NodePtr &a : attrs->kids) {
        if (a->kind != N::Attribute || a->text != "changes")
          continue;
        m.any = true;
        for (const NodePtr &arg : a->kids) {
          if (arg->kind == N::Apply && arg->kids.size() == 2 &&
              shared_.contains(dotted(*arg->kids[0])))
            m.names[dotted(*arg->kids[0])].push_back(clone(*arg->kids[1]));
          else if (std::string s = dotted(*arg); shared_.contains(s))
            m.whole.insert(s);
        }
      }
    marks_[&item] = std::move(m);
  });
  // A definition that says none has its entry's.
  Diagnostics ignored;
  for (const InheritedContract &h :
       inheritedContracts(program_, ignored, /*listed=*/true)) {
    auto of = marks_.find(h.entry);
    Mark &own = marks_[program_.kids[h.item].get()];
    if (own.any || of == marks_.end())
      continue;
    own = Mark{of->second.any, of->second.whole, {}};
    for (const auto &[state, ids] : of->second.names)
      for (const NodePtr &id : ids) {
        NodePtr mine = clone(*id);
        renameAll(*mine, h.rename);
        own.names[state].push_back(std::move(mine));
      }
  }
  eachFunction(program_, [&](Node &item) {
    Mark &m = marks_[&item];
    if (!hasWord(item.flags, "lemma") && !hasWord(item.flags, "spec"))
      for (const Node *p : paramsOf(item)) {
        const Node &a = annotOf(*p);
        if (hasWord(p->flags, "spec") || a.kids.size() < 2 ||
            modifiers(a).find("borrowed") != std::string::npos ||
            hasWord(modifiers(a), "inout") || hasWord(modifiers(a), "out"))
          continue;
        std::vector<Held> hs;
        held(*a.kids[1], name(p->loc, p->text), hs);
        std::set<std::string> of;
        const bool more = holds(*a.kids[1], of) > hs.size();
        if (item.kind == N::LetItem)
          givers_[&item].insert(of.begin(), of.end());
        // One in a variant or a container has no name to say here.
        if (more)
          for (const std::string &s : of)
            if (!m.whole.contains(s))
              diags_.error(p->loc,
                           cat("'", item.text, "' takes over what '", p->text,
                               "' may hold a side of, after which others may "
                               "change any of '",
                               s, "', so say '@changes(", s, ")'"));
        for (const Held &h : hs) {
          const std::string &s = h.handle->state;
          auto &ids = m.names[s];
          if (!m.whole.contains(s) &&
              std::none_of(ids.begin(), ids.end(), [&](const NodePtr &id) {
                return same(*id, *h.id);
              })) {
            std::string says = cat(s, " ", dotted(*h.id));
            diags_.error(p->loc, cat("'", item.text,
                                     "' takes over the side that '", p->text,
                                     "' holds, after which others may change "
                                     "'",
                                     says, "', so say '@changes(", says, ")'"));
          }
        }
      }
  });
}

// The sides that a value of `type` at `at` holds.
void Sides::held(const Node &type, NodePtr at, std::vector<Held> &out,
                 unsigned depth) const {
  const Node &head = type.kind == N::TypeApp ? *type.kids[0] : type;
  const unsigned deepest = 8;
  if (head.kind != N::TypeName || depth > deepest)
    return;
  if (auto h = handles_.find(head.text); h != handles_.end()) {
    SourceLoc where = at->loc;
    out.push_back(
        {node(N::Field, where, h->second.field, std::move(at)), &h->second});
    return;
  }
  auto r = records_.find(head.text);
  if (r == records_.end())
    return;
  for (const NodePtr &f : r->second->kids)
    if (f->kind == N::FieldDecl && !hasWord(f->flags, "spec") &&
        f->kids[0]->kids.size() > 1)
      held(*f->kids[0]->kids[1], node(N::Field, at->loc, f->text, clone(*at)),
           out, depth + 1);
}

void Sides::assigns(Node &item) {
  std::vector<Held> hs;
  for (const Node *p : paramsOf(item))
    if (!hasWord(p->flags, "spec") && annotOf(*p).kids.size() > 1)
      held(*annotOf(*p).kids[1], name(p->loc, p->text), hs);
  bool shares = false;
  ownSteps(item.kids[3], hs, shares, nullptr);
  // What a function assumes of a shared state is so when it runs, and what it
  // promises from that has to stand after the steps of others too.
  preorder(*item.kids[3], [&](const Node &n) {
    if (n.kind == N::Assume)
      preorder(n, [&](const Node &k) {
        shares |= k.kind == N::Name && shared_.contains(k.text);
        return !shares;
      });
    return !shares;
  });
  if (shares)
    steppers_.push_back(&item);
}

void Sides::oneStep(SourceLoc at) {
  diags_.error(at,
               "a function takes one step of a shared state each time it is "
               "called, and this may be one more: between two steps others "
               "may take theirs, so take each in a function of its own");
}

// Before each assignment to a shared state, asks that it is a step of a side
// that the function holds, or that the name was unused when it was called.
// Returns the most steps of a side that one run of `n` takes: a function takes
// one, since between two others may take theirs, and what the function knows
// after its first need not stand then. `repeats` is the loop, spread or lambda
// around `n`.
unsigned Sides::ownSteps(NodePtr &n, const std::vector<Held> &hs, bool &shares,
                         const Node *repeats) {
  if (n->kind == N::Quote)
    return 0;
  if (n->kind == N::Lambda || n->kind == N::Spread || n->kind == N::For ||
      n->kind == N::While)
    repeats = n.get();
  const bool branches = n->kind == N::If || n->kind == N::Match;
  unsigned taken = 0, most = 0;
  for (size_t i = 0; i < n->kids.size(); ++i) {
    // A local function may be called more than once.
    const unsigned value = 3;
    const bool local =
        n->kind == N::LetIn && i == value && !n->kids[0]->kids.empty();
    SourceLoc at = n->kids[i]->loc;
    unsigned k = ownSteps(n->kids[i], hs, shares, local ? n.get() : repeats);
    if (branches && i > 0) {
      most = std::max(most, k);
      continue;
    }
    taken += k;
    if (taken > 1) {
      oneStep(at);
      taken = 1;
    }
  }
  taken += most;
  if (taken > 1) {
    oneStep(n->loc);
    taken = 1;
  }
  if (n->kind != N::Assign)
    return taken;
  const Node &to = *n->kids[0];
  std::string s =
      to.kind == N::Apply && to.kids.size() == 2 ? dotted(*to.kids[0]) : "";
  auto sh = shared_.find(s);
  if (sh == shared_.end())
    return taken;
  shares = true;
  SourceLoc at = n->loc;
  const Node &id = *to.kids[1];
  const Node &v = *n->kids[1];
  const Theory &t = theories_.at(sh->second.theory);
  // `Chan.recv (line k) ...` of the same `line k`.
  std::string step;
  if (v.kind == N::Apply && v.kids.size() > 1 && same(*v.kids[1], to))
    if (std::string f = dotted(*v.kids[0]);
        f.starts_with(sh->second.theory + "."))
      step = f.substr(sh->second.theory.size() + 1);
  NodePtr may;
  std::string sides;
  for (const auto &[side, d] : t.sides)
    if (std::any_of(d.steps.begin(), d.steps.end(),
                    [&](const Step &x) { return x.name == step; })) {
      sides += cat(sides.empty() ? "'" : " or '", side, "'");
      for (const Held &h : hs)
        if (h.handle->state == s && h.handle->side == side)
          may = either(std::move(may), binary("=", clone(id), clone(*h.id)));
    }
  if (repeats && (!sides.empty() || repeats->kind == N::Lambda ||
                  repeats->kind == N::Spread || repeats->kind == N::LetIn))
    oneStep(at);
  else if (!sides.empty())
    ++taken;
  NodePtr isNew = binary(
      "=",
      call(at, kNamesAt, call(at, "old", name(at, s + kUsedSuffix)), clone(id)),
      boolean(at, false));
  NodePtr ask =
      node(N::Assert, at,
           sides.empty() ? cat("the name was unused, as no side of '",
                               sh->second.theory, "' may make this change")
                         : cat("the function holds the side ", sides,
                               " of this name, which may take the step '", step,
                               "', or the name was unused"),
           either(std::move(may), std::move(isNew)));
  NodePtr seq = makeNode(N::Sequence, at);
  seq->add(std::move(ask));
  seq->add(std::move(n));
  n = std::move(seq);
  return taken;
}

// What a value of `type` at `at` says of the names of the sides it holds, by
// `of`: of each side there, and of each in what a variant carries.
void Sides::sayOfNames(const Node &type, const NodePtr &at,
                       const std::function<NodePtr(Held &)> &of,
                       const std::function<void(NodePtr)> &say,
                       unsigned depth) const {
  std::vector<Held> hs;
  held(type, clone(*at), hs);
  for (Held &h : hs)
    say(of(h));
  const Node &head = type.kind == N::TypeApp ? *type.kids[0] : type;
  const unsigned deepest = 3;
  if (head.kind != N::TypeName || depth > deepest)
    return;
  // What each constructor carries, `result` being the compiler's own.
  std::vector<std::pair<std::string, NodePtr>> carries;
  if (auto t = types_.find(head.text); t != types_.end()) {
    std::map<std::string, const Node *> args;
    if (auto ps = typeParams_.find(head.text); ps != typeParams_.end())
      for (size_t i = 0; i < ps->second.size() && i + 1 < type.kids.size(); ++i)
        args[ps->second[i]] = type.kids[i + 1].get();
    std::function<void(NodePtr &)> put = [&](NodePtr &n) {
      if (auto a = args.find(n->text);
          n->kind == N::TypeName && a != args.end()) {
        n = clone(*a->second);
        return;
      }
      for (NodePtr &k : n->kids)
        put(k);
    };
    if (t->second->kind == N::Variants)
      for (const NodePtr &c : t->second->kids)
        if (c->kind == N::Ctor && !c->kids.empty()) {
          carries.emplace_back(c->text, clone(*c->kids[0]));
          put(carries.back().second);
        }
  } else if (head.text == "result" && type.kids.size() == 3) {
    carries.emplace_back("Ok", clone(*type.kids[1]));
    carries.emplace_back("Err", clone(*type.kids[2]));
  }
  SourceLoc where = at->loc;
  const std::string payload = cat("__pia_payload", depth);
  for (const auto &one : carries) {
    const std::string &ctor = one.first;
    sayOfNames(
        *one.second, name(where, payload), of,
        [&](NodePtr p) {
          say(node(
              N::Match, where, "", clone(*at),
              node(N::Arm, where, "",
                   node(N::PCtor, where, ctor, node(N::PVar, where, payload)),
                   std::move(p)),
              node(N::Arm, where, "", node(N::PVar, where, "_"),
                   boolean(where, true))));
        },
        depth + 1);
  }
}

void Sides::addClauses(Node &contracts, const std::vector<const Node *> &params,
                       const Node *result) const {
  auto say = [&](N kind, const char *says, NodePtr p) {
    SourceLoc at = p->loc;
    addClause(contracts, node(kind, at, says, std::move(p)));
  };
  static const char *used = "the name that a side is of was given";
  auto given = [](Held &h) { return isUsed(h.handle->state, clone(*h.id)); };
  for (const Node *p : params) {
    const Node &a = annotOf(*p);
    if (a.kids.size() < 2)
      continue;
    NodePtr at = name(p->loc, p->text);
    if (hasWord(modifiers(a), "inout")) {
      std::vector<Held> hs;
      held(*a.kids[1], clone(*at), hs);
      for (Held &h : hs)
        say(N::Ensures, "a side stays of the name it was of",
            binary("=", clone(*h.id), call(h.id->loc, "old", clone(*h.id))));
      sayOfNames(*a.kids[1], at, given,
                 [&](NodePtr p) { say(N::Ensures, used, std::move(p)); });
    }
    sayOfNames(*a.kids[1], at, given,
               [&](NodePtr p) { say(N::Requires, used, std::move(p)); });
  }
  if (result)
    sayOfNames(*result, name(result->loc, "result"), given,
               [&](NodePtr p) { say(N::Ensures, used, std::move(p)); });
}

void Sides::clauses() {
  if (handles_.empty())
    return;
  // A definition that takes its entry's contract takes these with it.
  std::set<const Node *> takes;
  Diagnostics ignored;
  for (const InheritedContract &h : inheritedContracts(program_, ignored))
    takes.insert(program_.kids[h.item].get());
  eachFunction(program_, [&](Node &item) {
    if (!takes.contains(&item) && !hasWord(item.flags, "spec") &&
        !hasWord(item.flags, "axiom"))
      addClauses(*item.kids[2], paramsOf(item), resultOf(item));
  });
  for (auto &[item, states] : givers_)
    if (item->kids[3]->kind != N::None)
      for (const std::string &s : states)
        for (const std::string &t : {s, s + kUsedSuffix}) {
          SourceLoc at = item->loc;
          NodePtr keep = node(N::Assign, at, "", name(at, t), name(at, t));
          keep->flags = kGivenFlag;
          item->kids[3] = node(N::Sequence, at, "", std::move(keep),
                               std::move(item->kids[3]));
        }
}

namespace {

// What a clause says where the states it names, as they are and as they were,
// are given as values.
struct Moved {
  const std::set<std::string> &states;
  const std::set<std::string> &inouts;
  // A state's value now, or before.
  std::function<NodePtr(const std::string &, bool)> value;

  static std::string was(const std::string &n) { return n + "__pia_was"; }

  void in(NodePtr &n, bool old) const {
    if (n->kind == N::Name) {
      if (n->text == "result")
        n->text = "__pia_result";
      else if (states.contains(n->text))
        n = value(n->text, old);
      else if (old && inouts.contains(n->text))
        n->text = was(n->text);
      return;
    }
    if (n->kind == N::Apply && n->kids.size() == 2 &&
        n->kids[0]->kind == N::Name && n->kids[0]->text == "old") {
      NodePtr of = std::move(n->kids[1]);
      in(of, true);
      n = std::move(of);
      return;
    }
    for (NodePtr &k : n->kids)
      in(k, old);
  }
};

} // namespace

// For each step of each side, a lemma: where the function's clauses hold, they
// still do once somebody else has taken that step. A name that nobody used may
// also become used, with any value.
void Sides::standsOf(const Node &item, std::vector<NodePtr> &made) {
  const Mark &mark = marks_.at(&item);
  SourceLoc at = item.loc;
  std::set<std::string> states, inouts;
  for (const auto &[s, sh] : shared_) {
    states.insert(s);
    states.insert(s + kUsedSuffix);
  }
  auto speaks = [&](const Node &c) {
    bool found = false;
    preorder(c, [&](const Node &n) {
      found |= n.kind == N::Name && states.contains(n.text);
      return !found;
    });
    return found;
  };
  std::vector<const Node *> given, kept;
  std::set<std::string> about;
  for (const NodePtr &c : item.kids[2]->kids) {
    if ((c->kind != N::Requires && c->kind != N::Ensures) || !speaks(*c))
      continue;
    (c->kind == N::Requires ? given : kept).push_back(c.get());
    preorder(*c, [&](const Node &n) {
      if (n.kind == N::Name && states.contains(n.text))
        about.insert(n.text);
      return true;
    });
  }
  if (kept.empty())
    return;
  std::vector<Held> hs; // that somebody the function answers to still holds
  for (const Node *p : paramsOf(item)) {
    const Node &a = annotOf(*p);
    if (a.kids.size() < 2)
      continue;
    if (hasWord(modifiers(a), "inout"))
      inouts.insert(p->text);
    if (hasWord(modifiers(a), "inout") ||
        modifiers(a).find("borrowed") != std::string::npos)
      held(*a.kids[1], name(p->loc, p->text), hs);
  }
  if (const Node *r = resultOf(item))
    held(*r, name(at, "__pia_result"), hs);

  for (const auto &[s, sh] : shared_) {
    const std::string used = s + kUsedSuffix;
    if (!about.contains(s) && !about.contains(used))
      continue;
    auto lemma = [&](const std::string &by, const Step *step, const Side *side,
                     const std::string &sideName) {
      auto l = makeNode(N::LetItem, at, cat(item.text, "__pia_stands_", by));
      l->flags = cat("lemma ", kStandsFlag);
      auto params = makeNode(N::Params, at);
      auto param = [&](const std::string &n, NodePtr type) {
        auto annot = node(N::Annot, at, "", makeNode(N::Modifiers, at),
                          std::move(type), makeNode(N::None, at));
        auto p = node(N::Param, at, n, std::move(annot));
        p->flags = "spec";
        params->add(std::move(p));
      };
      for (const NodePtr &p : item.kids[0]->kids) {
        if (p->kind != N::Param || p->kids.empty() ||
            p->kids[0]->kids.size() < 2)
          continue;
        const Node &a = *p->kids[0];
        if (a.kids[1]->kind == N::TypeKind || a.kids[1]->text == "region") {
          params->add(clone(*p));
          continue;
        }
        if (inouts.contains(p->text))
          param(Moved::was(p->text), clone(*a.kids[1]));
        param(p->text, clone(*a.kids[1]));
      }
      if (const Node *r = resultOf(item); r && r->text != "unit")
        param("__pia_result", clone(*r));
      for (const std::string &n : about) {
        const bool twin = n.ends_with(kUsedSuffix);
        std::string base =
            twin ? n.substr(0, n.size() - std::string(kUsedSuffix).size()) : n;
        for (const char *when : {"__pia_x", "__pia_y"}) {
          NodePtr t = namesType(twin ? makeNode(N::TypeName, at, "bool")
                                     : clone(*shared_.at(base).type));
          if (twin)
            t->flags = "used";
          param(cat(n, when), std::move(t));
        }
      }
      // The states that the goal needs and no clause names.
      for (const std::string &n : {s, used})
        if (!about.contains(n))
          param(cat(n, "__pia_y"), [&] {
            NodePtr t = namesType(n == s ? clone(*sh.type)
                                         : makeNode(N::TypeName, at, "bool"));
            if (n != s)
              t->flags = "used";
            return t;
          }());
      param("__pia_e", makeNode(N::TypeName, at, "int"));

      auto now = [&](const std::string &n, bool old) {
        return name(at, cat(n, old ? "__pia_x" : "__pia_y"));
      };
      NodePtr line = call(at, kNamesAt, now(s, false), name(at, "__pia_e"));
      NodePtr isIn = call(at, kNamesAt, now(used, false), name(at, "__pia_e"));
      // Who may take it, and what the state is then.
      NodePtr may = binary("=", std::move(isIn), boolean(at, step != nullptr));
      // For a counterexample, which cannot show a value for every name.
      if (step) {
        param("__pia_is", clone(*sh.type));
        may = both(std::move(may),
                   binary("=", name(at, "__pia_is"), clone(*line)));
      }
      NodePtr next;
      if (!step) {
        param("__pia_v", clone(*sh.type));
        next = name(at, "__pia_v");
      } else {
        const Node *arrow = step->entry->kids[1]->kids[0]->kids[1].get();
        std::map<std::string, std::string> as;
        next = node(N::Apply, at, "",
                    node(N::Field, at, step->name, name(at, sh.theory)),
                    clone(*line));
        const std::string first = arrow->kids[0]->text;
        size_t i = 0;
        for (arrow = arrow->kids[1].get(); arrow->kind == N::ArrowType;
             arrow = arrow->kids[1].get()) {
          std::string a = cat("__pia_a", i++);
          as[arrow->kids[0]->text] = a;
          NodePtr t = clone(*arrow->kids[0]->kids[1]);
          if (t->text == theories_.at(sh.theory).sort)
            t->text = cat(sh.theory, ".", t->text);
          param(a, std::move(t));
          next->add(name(at, a));
        }
        for (const NodePtr &g : step->entry->kids[2]->kids) {
          if (g->kind != N::Requires)
            continue;
          // The guard, of this value, in the theory's own names.
          std::function<NodePtr(const Node &)> of =
              [&](const Node &n) -> NodePtr {
            if (n.kind == N::Name) {
              if (n.text == first)
                return clone(*line);
              if (auto a = as.find(n.text); a != as.end())
                return name(at, a->second);
              return clone(n);
            }
            NodePtr c = makeNode(n.kind, n.loc, n.text);
            c->flags = n.flags;
            for (const NodePtr &k : n.kids)
              c->add(of(*k));
            return c;
          };
          NodePtr guard = of(*g->kids[0]);
          // Members of the theory are qualified outside it.
          std::set<std::string> members;
          for (const NodePtr &k : program_.kids)
            if (k->kind == N::Theory && k->text == sh.theory)
              for (const NodePtr &m : k->kids)
                members.insert(m->text);
          std::function<void(NodePtr &)> qualify = [&](NodePtr &n) {
            if (n->kind == N::Name && members.contains(n->text) &&
                !n->text.empty()) {
              std::string m = n->text;
              n = node(N::Field, at, m, name(at, sh.theory));
              return;
            }
            for (NodePtr &k : n->kids)
              qualify(k);
          };
          qualify(guard);
          may = both(std::move(may), std::move(guard));
        }
        if (!side->many)
          for (const Held &h : hs)
            if (h.handle->state == s && h.handle->side == sideName)
              may = both(std::move(may),
                         binary("<>", name(at, "__pia_e"), clone(*h.id)));
      }
      // Whether the function says that it may change this name's state.
      NodePtr moves, others;
      const bool all = !mark.any || mark.whole.contains(s);
      if (auto m = mark.names.find(s); !all && m != mark.names.end())
        for (const NodePtr &id : m->second) {
          NodePtr k = clone(*id);
          Moved{states, inouts, now}.in(k, false);
          others = both(std::move(others),
                        binary("<>", name(at, "__pia_e"), clone(*k)));
          moves = either(std::move(moves),
                         binary("=", name(at, "__pia_e"), std::move(k)));
        }

      auto contracts = makeNode(N::Contracts, at);
      auto suppose = [&](NodePtr p) {
        contracts->add(node(N::Requires, at, "", std::move(p)));
      };
      for (const Node *c : given) {
        NodePtr p = clone(*c->kids[0]);
        // What a function requires is of the states before it.
        Moved{states, inouts, now}.in(p, true);
        suppose(std::move(p));
      }
      for (const Node *c : kept) {
        NodePtr p = clone(*c->kids[0]);
        Moved{states, inouts, now}.in(p, false);
        suppose(std::move(p));
      }
      // The names of the sides it holds were given, and stay so.
      for (const Held &h : hs)
        if (h.handle->state == s)
          suppose(binary("=",
                         call(at, kNamesAt, now(used, false), clone(*h.id)),
                         boolean(at, true)));
      suppose(std::move(may));
      auto after = [&](bool oldToo) {
        return [&, oldToo](const std::string &n, bool old) -> NodePtr {
          if ((old && !oldToo) || (n != s && n != used) || (n == used && step))
            return now(n, old);
          return call(at, kNamesPut, now(n, old), name(at, "__pia_e"),
                      n == s ? clone(*next) : boolean(at, true));
        };
      };
      for (const Node *c : kept) {
        std::string says =
            cat("this still holds after ",
                step ? cat("the step '", step->name,
                           "', which another thread may take")
                     : cat("another thread gives a new name to '", s, "'"));
        // One the function may change moves after its own step; any other also
        // before it, when it is what it was.
        for (bool oldToo : {false, true}) {
          if (oldToo ? all : !all && !moves)
            continue;
          NodePtr p = clone(*c->kids[0]);
          Moved{states, inouts, after(oldToo)}.in(p, false);
          if (moves)
            p = binary("==>", clone(oldToo ? *others : *moves), std::move(p));
          contracts->add(node(N::Ensures, c->loc,
                              oldToo && moves ? cat(says, ", to a name that "
                                                          "this function "
                                                          "leaves as it was")
                                              : says,
                              std::move(p)));
        }
      }
      auto ret =
          node(N::RetAnnot, at, "",
               node(N::Annot, at, "", makeNode(N::Modifiers, at),
                    makeNode(N::TypeName, at, "unit"), makeNode(N::None, at)),
               makeNode(N::Attrs, at));
      l->add(std::move(params));
      l->add(std::move(ret));
      l->add(std::move(contracts));
      l->add(makeNode(N::Unit, at));
      made.push_back(std::move(l));
    };
    for (const auto &[n, side] : theories_.at(sh.theory).sides)
      for (const Step &step : side.steps)
        lemma(cat(n, "_", step.name), &step, &side, n);
    lemma("fresh", nullptr, nullptr, "");
  }
}

void Sides::stands() {
  std::vector<NodePtr> made;
  for (const Node *item : steppers_)
    if (moduleOf(*item).empty())
      standsOf(*item, made);
  for (NodePtr &m : made)
    program_.kids.push_back(std::move(m));
}

} // namespace pia::syntax
