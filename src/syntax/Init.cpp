#include "syntax/Init.h"
#include "support/Cat.h"

#include <algorithm>
#include <functional>

#include "syntax/Parser.h"

namespace pia::syntax {

namespace {

using N = NodeKind;

bool hasWord(const std::string &flags, const std::string &word) {
  size_t at = 0;
  while ((at = flags.find(word, at)) != std::string::npos) {
    bool start = at == 0 || flags[at - 1] == ' ';
    size_t end = at + word.size();
    if (start && (end == flags.size() || flags[end] == ' '))
      return true;
    at = end;
  }
  return false;
}

std::string unquote(const Node &n) {
  if (n.kind != N::StringLit || n.text.size() < 2)
    return "";
  return n.text.substr(1, n.text.size() - 2);
}

std::vector<std::string> words(const std::string &s) {
  std::vector<std::string> out;
  size_t at = 0;
  while (at < s.size()) {
    size_t end = s.find(' ', at);
    if (end == std::string::npos)
      end = s.size();
    if (end > at)
      out.push_back(s.substr(at, end - at));
    at = end + 1;
  }
  return out;
}

const Node *attrsOfItem(const Node &item) {
  if (item.kids.size() < 2 || item.kids[1]->kind != N::RetAnnot ||
      item.kids[1]->kids.size() < 2)
    return nullptr;
  return item.kids[1]->kids[1].get();
}

const Node *findAttr(const Node *attrs, const std::string &name) {
  if (!attrs)
    return nullptr;
  for (const NodePtr &a : attrs->kids)
    if (a->kind == N::Attribute && a->text == name)
      return a.get();
  return nullptr;
}

bool imported(const Node &item) { return hasWord(item.flags, "import"); }

// A state, `let s : mutable t = e`, of this module (sema::isStateItem).
bool stateItem(const Node &item) {
  if (item.kind != N::LetItem || item.kids.size() < 4 || imported(item) ||
      hasWord(item.flags, "meta") || !item.kids[0]->kids.empty())
    return false;
  const Node &ret = *item.kids[1];
  if (ret.kind != N::RetAnnot || ret.kids.empty() ||
      ret.kids[0]->kind != N::Annot)
    return false;
  return ret.kids[0]->kids[0]->text.find("mutable") != std::string::npos;
}

// The names code mentions: plain names, and `x.f` for a field of a plain
// name, which is how a static (`node.count`) or an imported function
// (`M.f`, before resolving) is written.
void namesIn(const Node &n, std::set<std::string> &out) {
  if (n.kind == N::Quote)
    return;
  if (n.kind == N::Name && n.flags.empty())
    out.insert(n.text);
  if (n.kind == N::Field && n.kids.size() == 1 && n.kids[0]->kind == N::Name &&
      n.kids[0]->flags.empty())
    out.insert(cat(n.kids[0]->text, ".", n.text));
  for (const NodePtr &k : n.kids)
    namesIn(*k, out);
}

std::string typeText(const Node &t) {
  if (t.kind == N::TypeName)
    return t.text;
  if (t.kind == N::TypeApp) {
    std::string s;
    for (const NodePtr &k : t.kids)
      s += (s.empty() ? "" : " ") + typeText(*k);
    return s;
  }
  return "";
}

} // namespace

bool cellsItem(const Node &item) {
  if (item.kind != N::LetItem || item.kids.size() < 4 ||
      hasWord(item.flags, "meta") || item.kids[1]->kind != N::RetAnnot ||
      item.kids[1]->kids.empty() || item.kids[1]->kids[0]->kind != N::Annot)
    return false;
  // Its parameters are types; a function that names a cell's type is an error
  // that Sema reports.
  for (const NodePtr &p : item.kids[0]->kids)
    if (p->kind != N::Param || p->kids.empty() || p->kids[0]->kids.size() < 2 ||
        p->kids[0]->kids[1]->kind != N::TypeKind)
      return false;
  const Node *type = item.kids[1]->kids[0]->kids[1].get();
  if (type->kind == N::ArrayType && !type->kids.empty())
    type = type->kids[0].get();
  return type->kind == N::TypeApp && !type->kids.empty() &&
         type->kids[0]->kind == N::TypeName && type->kids[0]->text == "atomic";
}

bool constantState(const Node &n) {
  auto constructor = [](const Node &c) {
    return c.kind == N::Name && c.flags.empty() && !c.text.empty() &&
           c.text[0] >= 'A' && c.text[0] <= 'Z';
  };
  switch (n.kind) {
  case N::BoolLit:
  case N::IntLit:
    return true;
  case N::Neg:
    return n.kids.size() == 1 && n.kids[0]->kind == N::IntLit;
  case N::Name:
    return constructor(n);
  case N::RecordLit:
    for (const NodePtr &k : n.kids)
      if (k->kind != N::FieldInit || k->kids.empty() ||
          !constantState(*k->kids[0]))
        return false;
    return true;
  case N::Apply:
    return n.kids.size() == 2 && constructor(*n.kids[0]) &&
           constantState(*n.kids[1]);
  default:
    return false;
  }
}

std::vector<InitEntry> initEntries(const Node &header) {
  std::vector<InitEntry> out;
  if (header.kids.empty() || header.kids[0]->kind != N::Attrs)
    return out;
  for (const NodePtr &a : header.kids[0]->kids) {
    if (a->kind != N::Attribute || a->text != "init" || a->kids.empty())
      continue;
    InitEntry e;
    e.module = unquote(*a->kids[0]);
    for (size_t i = 1; i < a->kids.size(); ++i) {
      const Node &arg = *a->kids[i];
      if (arg.kind != N::NamedArg || arg.kids.empty())
        continue;
      if (arg.text == "after")
        e.after = words(unquote(*arg.kids[0]));
      else if (arg.text == "error")
        e.error = unquote(*arg.kids[0]);
      else if (arg.text == "drops")
        e.drops = unquote(*arg.kids[0]) == "true";
    }
    std::sort(e.after.begin(), e.after.end());
    if (!e.module.empty())
      out.push_back(std::move(e));
  }
  return out;
}

std::vector<InitEntry> ModuleInit::graph() const {
  // An entry for this module from below was made from an older version
  // of it, one some module it imports imported in turn: this one's own
  // entry stands, so a cycle through it shows.
  std::vector<InitEntry> g;
  for (const InitEntry &e : imported)
    if (e.module != module)
      g.push_back(e);
  if (has && !module.empty())
    g.push_back(own());
  std::sort(g.begin(), g.end(), [](const InitEntry &a, const InitEntry &b) {
    return a.module < b.module;
  });
  return g;
}

std::optional<std::vector<std::string>>
initOrder(const std::vector<InitEntry> &graph,
          std::vector<std::string> &cycle) {
  std::map<std::string, const InitEntry *> byName;
  for (const InitEntry &e : graph)
    byName.emplace(e.module, &e);
  std::vector<std::string> order;
  std::set<std::string> placed;
  // Kahn's algorithm, always taking the least name that is ready, so the
  // order is a function of the graph alone.
  while (placed.size() < byName.size()) {
    const InitEntry *next = nullptr;
    for (const auto &[name, e] : byName) {
      if (placed.count(name))
        continue;
      bool ready = true;
      for (const std::string &d : e->after)
        if (byName.count(d) && !placed.count(d) && d != name)
          ready = false;
      if (ready) {
        next = e;
        break;
      }
    }
    if (next) {
      placed.insert(next->module);
      order.push_back(next->module);
      continue;
    }
    // Every module left waits on another: follow the least name's first
    // unplaced dependency until a module repeats.
    std::string at;
    for (const auto &[name, e] : byName)
      if (!placed.count(name)) {
        at = name;
        break;
      }
    std::vector<std::string> path;
    std::map<std::string, size_t> seen;
    while (!seen.count(at)) {
      seen[at] = path.size();
      path.push_back(at);
      for (const std::string &d : byName.at(at)->after)
        if (byName.count(d) && !placed.count(d)) {
          at = d;
          break;
        }
    }
    cycle.assign(path.begin() + seen[at], path.end());
    cycle.push_back(at);
    return std::nullopt;
  }
  return order;
}

std::string initHeaderText(const std::vector<InitEntry> &graph) {
  std::string s;
  for (const InitEntry &e : graph) {
    s += cat(" @init(\"", e.module, "\"");
    if (!e.after.empty()) {
      std::string list;
      for (const std::string &a : e.after)
        list += (list.empty() ? "" : " ") + a;
      s += cat(", after = \"", list, "\"");
    }
    if (!e.error.empty())
      s += cat(", error = \"", e.error, "\"");
    if (e.drops)
      s += ", drops = \"true\"";
    s += ")";
  }
  return s;
}

std::string initialisedMark(const std::vector<std::string> &modules) {
  std::string s = "@initialised(";
  for (size_t i = 0; i < modules.size(); ++i)
    s += cat((i ? ", \"" : "\""), modules[i], "\"");
  return cat(s, ")");
}

ModuleInit moduleInit(const Node &resolved,
                      const std::vector<InterfaceArtifact> &imports,
                      Diagnostics &diags) {
  ModuleInit out;
  for (const NodePtr &k : resolved.kids)
    if (k->kind == N::ModuleHeader)
      out.module = k->text;

  // What the imports say: the init graph below this module, and the
  // modules each imported function needs.
  std::set<std::string> importedModules;
  std::map<std::string, std::vector<std::string>> marks; // `M.f`
  std::map<std::string, InitEntry> below;
  for (const InterfaceArtifact &a : imports) {
    importedModules.insert(a.module);
    Diagnostics ignored; // resolveImports reported a broken artifact
    NodePtr artifact = parseProgram(a.text, ignored);
    if (ignored.hasErrors() || artifact->kids.size() < 2)
      continue;
    for (InitEntry &e : initEntries(*artifact->kids[0])) {
      auto [at, fresh] = below.emplace(e.module, e);
      // Two artifacts that disagree on one module were made from
      // different versions of it.
      if (!fresh && !(at->second == e))
        diags.error(
            resolved.loc,
            cat("the imported interfaces disagree on the init of module '",
                e.module,
                "': they were made from different "
                "versions of it; make them again"));
    }
    for (const NodePtr &k : artifact->kids[1]->kids) {
      if (k->kind != N::SigVal || k->kids.size() < 2 ||
          k->kids[1]->kind != N::Attrs)
        continue;
      if (const Node *m = findAttr(k->kids[1].get(), "initialised"))
        for (const NodePtr &arg : m->kids)
          marks[cat(a.module, ".", k->text)].push_back(unquote(*arg));
    }
  }
  for (auto &[name, e] : below)
    out.imported.push_back(e);

  // The module's states, which of them are computed at run time, and its
  // `@init`.
  std::set<std::string> states;
  std::map<std::string, const Node *> dynamicValue;
  const Node *setup = nullptr;
  std::vector<const Node *> fns;
  for (const NodePtr &k : resolved.kids) {
    if (k->kind != N::LetItem || imported(*k) || hasWord(k->flags, "meta"))
      continue;
    if (stateItem(*k)) {
      states.insert(k->text);
      // A `@per_thread` or `@locked` state starts as a constant, which sema
      // checks: no init computes it.
      if (!constantState(*k->kids[3]) &&
          !findAttr(attrsOfItem(*k), "per_thread") &&
          !findAttr(attrsOfItem(*k), "locked")) {
        dynamicValue[k->text] = k->kids[3].get();
        out.dynamic.push_back(k->text);
      }
      continue;
    }
    fns.push_back(k.get());
    const Node *mark = findAttr(attrsOfItem(*k), "init");
    if (!mark)
      continue;
    const Node &ps = *k->kids[0];
    bool unit = ps.kids.size() == 1 && ps.kids[0]->kind == N::ParamUnit;
    const Node *ret =
        k->kids[1]->kids.empty() ? nullptr : k->kids[1]->kids[0].get();
    const Node *type = ret && ret->kind == N::Annot && ret->kids.size() > 1
                           ? ret->kids[1].get()
                           : nullptr;
    auto isUnit = [](const Node *t) {
      return t && (t->kind == N::UnitType ||
                   (t->kind == N::TypeName && t->text == "unit"));
    };
    bool unitResult = isUnit(type);
    bool resultUnit =
        type && type->kind == N::TypeApp && type->kids.size() == 3 &&
        type->kids[0]->text == "result" && isUnit(type->kids[1].get());
    if (!unit || !mark->kids.empty() || (!unitResult && !resultUnit))
      diags.error(k->loc,
                  "an @init takes nothing and returns 'unit', or 'result "
                  "unit e' when it can fail, as 'let setup () : result unit "
                  "setup_error @init = ...' (ADR 0033)");
    if (!k->kids[2]->kids.empty())
      diags.error(k->kids[2]->kids[0]->loc,
                  "an @init states no contract: it keeps the invariants of "
                  "the states it writes, as every function of the module "
                  "does");
    if (setup) {
      diags.error(k->loc, cat("a module has one @init, and '", setup->text,
                              "' is already it (ADR 0033)"));
      continue;
    }
    setup = k.get();
    out.setup = k->text;
    if (resultUnit)
      out.error = typeText(*type->kids[2]);
    if (resultUnit && out.error.empty())
      out.error = "error";
  }
  // A state whose type has a drop in scope, `drop (x : moved t)` of the
  // module or `M.drop` of an import, is dropped at exit.
  std::map<std::string, std::string> droppable; // type -> drop
  for (const NodePtr &k : resolved.kids) {
    if (k->kind != N::LetItem || k->kids.empty())
      continue;
    const std::string &name = k->text;
    if (name != "drop" &&
        !(name.size() > 5 && name.compare(name.size() - 5, 5, ".drop") == 0))
      continue;
    const Node &ps = *k->kids[0];
    if (ps.kids.size() != 1 || ps.kids[0]->kind != N::Param ||
        ps.kids[0]->kids.empty())
      continue;
    const Node &annot = *ps.kids[0]->kids[0];
    if (annot.kind != N::Annot || annot.kids.size() < 2 ||
        annot.kids[0]->text.find("moved") == std::string::npos)
      continue;
    if (std::string t = typeText(*annot.kids[1]); !t.empty())
      droppable.emplace(t, name);
  }
  for (const NodePtr &k : resolved.kids) {
    if (!stateItem(*k))
      continue;
    auto d = droppable.find(typeText(*k->kids[1]->kids[0]->kids[1]));
    if (d == droppable.end())
      continue;
    out.drops.push_back(k->text);
    out.dropFns[k->text] = d->second;
  }
  out.has = setup || !dynamicValue.empty() || !out.drops.empty();
  if (setup)
    out.loc = setup->loc;
  else if (!dynamicValue.empty())
    out.loc = dynamicValue.begin()->second->loc;

  // What each local function needs: its own module, when it reads state
  // the init sets (every state, when an @init may write any of them), and
  // what the functions it calls need, to a fixpoint. `via[f][m]` is the
  // callee through which f needs m, for the call chain in an error.
  std::map<std::string, std::set<std::string>> names, needs;
  std::map<std::string, std::map<std::string, std::string>> via;
  std::set<std::string> local;
  for (const Node *f : fns) {
    local.insert(f->text);
    // The body only: contracts are about values, not run.
    if (f->kids.size() > 3)
      namesIn(*f->kids[3], names[f->text]);
  }
  for (const Node *f : fns)
    for (const std::string &n : names[f->text]) {
      if (out.has && states.count(n) && (setup || dynamicValue.count(n)))
        needs[f->text].insert(out.module);
      if (auto m = marks.find(n); m != marks.end())
        for (const std::string &mod : m->second)
          if (needs[f->text].insert(mod).second)
            via[f->text][mod] = n;
    }
  for (bool changed = true; changed;) {
    changed = false;
    for (const Node *f : fns)
      for (const std::string &n : names[f->text]) {
        if (n == f->text || !local.count(n) || !needs.count(n))
          continue;
        for (const std::string &mod : needs[n])
          if (needs[f->text].insert(mod).second) {
            via[f->text][mod] = n;
            changed = true;
          }
      }
  }
  for (const auto &[f, mods] : needs)
    if (!mods.empty())
      out.needs[f] = std::vector<std::string>(mods.begin(), mods.end());

  // A C host does not run the launch, so nothing would initialise what a
  // function it calls needs.
  for (const NodePtr &k : resolved.kids) {
    if (k->kind != N::Interface || k->kids.empty())
      continue;
    bool abiC = false;
    for (const NodePtr &a : k->kids[0]->kids)
      if (a->kind == N::Attribute && a->text == "abi")
        abiC = true;
    if (!abiC)
      continue;
    for (const NodePtr &sig : k->kids)
      if (sig->kind == N::SigVal && out.needs.count(sig->text))
        diags.error(sig->loc,
                    cat("'", sig->text,
                        "' is called from C through @abi(c), "
                        "but needs module '",
                        out.needs[sig->text][0],
                        "' initialised, and a C host does not run the launch "
                        "that runs inits (ADR 0033)"));
  }

  if (!out.has)
    return out;

  // The call chain from `from` to where it needs `mod`.
  auto chain = [&](std::string from, const std::string &mod) {
    std::string s = cat("'", from, "'");
    std::set<std::string> seen{from};
    for (bool first = true;; first = false) {
      auto v = via.find(from);
      if (v == via.end() || !v->second.count(mod))
        break;
      from = v->second.at(mod);
      s += cat((first ? " calls '" : ", which calls '"), from, "'");
      if (!local.count(from) || !seen.insert(from).second)
        break;
    }
    return s;
  };

  // The init's dependency set: what its initial values and its @init
  // need. An initial value may not need its own module, since it runs
  // before the module is initialised, and every other module the init
  // needs must be one it imports.
  std::set<std::string> after;
  auto need = [&](const std::string &mod, const std::string &what,
                  SourceLoc at) {
    if (mod == out.module || importedModules.count(mod)) {
      after.insert(mod);
      return;
    }
    diags.error(
        at, cat(what, ", which needs module '", mod, "' initialised, but '",
                (out.module.empty() ? std::string("this file") : out.module),
                "' does not import it, so nothing orders its init "
                "before this one; import an interface of '",
                mod, "' (ADR 0033)"));
  };
  for (const auto &[state, value] : dynamicValue) {
    std::set<std::string> used;
    namesIn(*value, used);
    for (const std::string &n : used) {
      std::set<std::string> mods;
      std::string what = "the initial value of '";
      what.append(state).append("' calls '").append(n).append("'");
      if (auto m = marks.find(n); m != marks.end())
        mods.insert(m->second.begin(), m->second.end());
      if (needs.count(n)) {
        mods.insert(needs[n].begin(), needs[n].end());
      }
      for (const std::string &mod : mods) {
        if (mod == out.module)
          continue; // rewriteState reports an initial value that uses state
        if (needs.count(n) && local.count(n))
          what =
              cat("the initial value of '", state, "' calls ", chain(n, mod));
        need(mod, what, value->loc);
      }
    }
  }
  if (setup)
    for (const std::string &mod : needs[setup->text])
      need(mod, cat("the @init ", chain(setup->text, mod)), setup->loc);
  after.erase(out.module);
  out.after.assign(after.begin(), after.end());

  std::vector<std::string> cycle;
  if (!out.module.empty() && !initOrder(out.graph(), cycle)) {
    std::string path;
    for (const std::string &m : cycle)
      path += (path.empty() ? "" : " -> ") + m;
    diags.error(out.loc,
                cat("the inits of these modules wait on each other: ", path,
                    ", where each needs the next initialised first; no "
                    "order can run them (ADR 0033)"));
  }
  return out;
}

} // namespace pia::syntax
