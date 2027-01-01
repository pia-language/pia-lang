#include "syntax/Stores.h"

#include <utility>
#include <vector>

namespace pia::syntax {
namespace {

using N = NodeKind;

std::string unquoted(const std::string &s) {
  return s.size() >= 2 ? s.substr(1, s.size() - 2) : s;
}

std::optional<std::string> qualifiedName(const Node &n) {
  if (n.kind == N::Name)
    return n.text;
  if (n.kind != N::Field || n.kids.empty())
    return std::nullopt;
  auto head = qualifiedName(*n.kids[0]);
  if (!head)
    return std::nullopt;
  return *head + "." + n.text;
}

template <typename F> void eachNode(const Node &root, F &&f) {
  std::vector<const Node *> todo{&root};
  while (!todo.empty()) {
    const Node *n = todo.back();
    todo.pop_back();
    f(*n);
    for (const NodePtr &k : n->kids)
      if (k)
        todo.push_back(k.get());
  }
}

// A buffer of plain values, so that reading an element takes no loan with it.
bool plainBuffer(const Node &t) {
  return (t.kind == N::SliceType || t.kind == N::ArrayType) &&
         !t.kids.empty() && plainType(*t.kids[0]);
}

const Node *paramType(const Node &p) {
  return p.kind == N::Param && !p.kids.empty() && p.kids[0]->kids.size() > 1
             ? p.kids[0]->kids[1].get()
             : nullptr;
}

bool writable(const Node &p) {
  const std::string &m = p.kids[0]->kids[0]->text;
  return m.find("mutable") != std::string::npos ||
         m.find("inout") != std::string::npos;
}

class Stored {
public:
  explicit Stored(const Node &program) {
    for (const NodePtr &item : program.kids)
      if (item->kind == N::LetItem)
        items_[item->text].push_back(item.get());
    // The types that hold loans from `program`, by what they stand for.
    for (bool more = true; more;) {
      more = false;
      for (const NodePtr &item : program.kids)
        if (item->kind == N::LetItem && item->kids.size() > 3 &&
            !lasting_.contains(item->text) &&
            (item->kids[3]->kind == N::TypeValue ||
             item->kids[3]->kind == N::Lambda) &&
            fromProgram(*item->kids[3]))
          more = lasting_.insert(item->text).second;
    }
  }

  // Whether a type may hold loans from `program`.
  bool fromProgram(const Node &type) const {
    bool found = false;
    eachNode(type, [&](const Node &n) {
      if (n.kind == N::Name || n.kind == N::TypeName || n.kind == N::Field)
        if (auto name = n.kind == N::TypeName
                            ? std::optional<std::string>(n.text)
                            : qualifiedName(n))
          found |= *name == "program" || lasting_.contains(*name);
    });
    return found;
  }

  bool keeps(const std::string &name, size_t param) {
    using At = std::pair<const Node *, size_t>;
    auto it = items_.find(name);
    if (it == items_.end())
      return true;
    std::set<At> seen;
    std::vector<At> todo;
    auto reach = [&](const std::vector<const Node *> &defs, size_t i) {
      for (const Node *def : defs)
        if (seen.insert({def, i}).second)
          todo.emplace_back(def, i);
    };
    reach(it->second, param);
    while (!todo.empty()) {
      At at = todo.back();
      todo.pop_back();
      auto had = done_.find(at);
      if (had == done_.end())
        had = done_.emplace(at, follow(*at.first, at.second)).first;
      if (had->second.kept)
        return true;
      for (const auto &[callee, i] : had->second.through)
        reach(items_[callee], i);
    }
    return false;
  }

private:
  struct Does {
    bool kept = false;
    std::set<std::pair<std::string, size_t>> through; // its calls
  };
  // Where the value of an expression goes: nowhere, unless it says.
  struct Sink {
    bool kept = false;
    std::string local;                                // into this local
    std::set<std::pair<std::string, size_t>> through; // to these calls
  };

  // What `def` does with its parameter `param`. An expression this does not
  // know keeps what it names.
  Does follow(const Node &def, size_t param) const {
    Does out;
    out.kept = true;
    if (def.kids.size() < 4 || param >= def.kids[0]->kids.size())
      return out;
    const Node &p = *def.kids[0]->kids[param];
    const Node *type = paramType(p);
    if (!type)
      return out;
    const Node &body = *def.kids[3];
    const bool imported = def.flags.find("import") != std::string::npos;
    const bool foreign = body.kind == N::Apply && !body.kids.empty() &&
                         body.kids[0]->kind == N::Name &&
                         body.kids[0]->text == "extern";
    if (imported || foreign) {
      std::optional<StoresMark> says;
      if (def.kids[1]->kids.size() > 1)
        says = storesMark(*def.kids[1]->kids[1]);
      out.kept = says ? says->kept.contains(p.text) : fromProgram(*p.kids[0]);
      return out;
    }
    std::set<std::string> params, locals;
    for (const NodePtr &k : def.kids[0]->kids)
      params.insert(k->text);
    eachNode(body, [&](const Node &n) {
      if (n.kind == N::PVar || n.kind == N::PAs || n.kind == N::Capture)
        params.insert(n.text); // bound to what this does not follow
      if (n.kind == N::LetIn)
        locals.insert(n.text);
    });
    out.kept = false;
    const bool plain = plainBuffer(*type);
    std::set<std::string> held{p.text};
    for (bool more = true; more && !out.kept;) {
      const size_t before = held.size();
      walk(body, plain, params, locals, held, out);
      more = held.size() != before;
    }
    return out;
  }

  void walk(const Node &body, bool plain, const std::set<std::string> &params,
            const std::set<std::string> &locals, std::set<std::string> &held,
            Does &out) const {
    const Sink dropped, kept{true, {}, {}};
    std::vector<std::pair<const Node *, Sink>> todo{{&body, kept}};
    while (!todo.empty() && !out.kept) {
      auto [n, sink] = todo.back();
      todo.pop_back();
      auto visit = [&](const NodePtr &k, const Sink &to) {
        if (k)
          todo.emplace_back(k.get(), to);
      };
      switch (n->kind) {
      case N::Name:
        if (!held.contains(n->text))
          break;
        out.kept |= sink.kept;
        out.through.insert(sink.through.begin(), sink.through.end());
        if (!sink.local.empty())
          held.insert(sink.local);
        break;
      case N::Contracts:
      case N::LoopAnnots:
      case N::Assert:
      case N::Assume:
        break; // runs nothing
      case N::Field:
        visit(n->kids[0], sink);
        break;
      case N::Index:
        if (n->kids.size() != 2) {
          out.kept = true;
          break;
        }
        visit(n->kids[0],
              plain && n->kids[1]->kind != N::Range ? dropped : sink);
        visit(n->kids[1], dropped);
        break;
      case N::Range:
      case N::Neg:
        for (const NodePtr &k : n->kids)
          visit(k, dropped);
        break;
      case N::Binary: {
        static const std::set<std::string> plainOps = {
            "+", "-",  "*", "/",  "%",  "<",  "<=",
            ">", ">=", "=", "<>", "!=", "&&", "||"};
        for (const NodePtr &k : n->kids)
          visit(k, plainOps.contains(n->text) ? dropped : kept);
        break;
      }
      case N::Reading:
      case N::Sequence:
        visit(n->kids[0], dropped);
        visit(n->kids[1], sink);
        break;
      case N::If:
        visit(n->kids[0], dropped);
        for (size_t i = 1; i < n->kids.size(); ++i)
          visit(n->kids[i], sink);
        break;
      case N::While:
        for (const NodePtr &k : n->kids)
          visit(k, dropped);
        break;
      case N::For:
        for (size_t i = 1; i < n->kids.size(); ++i)
          visit(n->kids[i],
                i > 1 || n->kids[1]->kind == N::Range ? dropped : kept);
        break;
      case N::Match:
        visit(n->kids[0], kept); // a pattern may bind a part of it
        for (size_t i = 1; i < n->kids.size(); ++i)
          if (n->kids[i]->kids.size() > 1)
            visit(n->kids[i]->kids[1], sink);
        break;
      case N::RecordLit:
        for (const NodePtr &k : n->kids)
          for (const NodePtr &value : k->kids)
            visit(value, sink);
        break;
      case N::LetIn:
        if (n->kids.size() != 5) {
          out.kept = true;
          break;
        }
        visit(n->kids[3],
              n->kids[0]->kids.empty() ? Sink{false, n->text, {}} : kept);
        visit(n->kids[4], sink);
        break;
      case N::Assign: {
        // A field of a local record holds it; so does what an element of a
        // buffer is in, which may be a state's.
        const Node *root = n->kids[0].get();
        while (root->kind == N::Field)
          root = root->kids[0].get();
        const bool local = root->kind == N::Name &&
                           locals.contains(root->text) &&
                           !params.contains(root->text);
        const bool same =
            n->kids[0]->kind == N::Name && held.contains(n->kids[0]->text);
        visit(n->kids[0], dropped);
        visit(n->kids[1], local  ? Sink{false, root->text, {}}
                          : same ? dropped
                                 : kept);
        break;
      }
      case N::Apply:
        applied(*n, sink, params, locals, visit);
        break;
      default:
        for (const NodePtr &k : n->kids)
          visit(k, kept);
        break;
      }
    }
  }

  template <typename Visit>
  void applied(const Node &n, const Sink &sink,
               const std::set<std::string> &params,
               const std::set<std::string> &locals, Visit &&visit) const {
    const Sink dropped, kept{true, {}, {}};
    auto name = qualifiedName(*n.kids[0]);
    auto defs = name ? items_.find(*name) : items_.end();
    const size_t given = n.kids.size() - 1;
    if (name && defs == items_.end()) {
      if ((*name == "len" || *name == "not") && given == 1)
        return visit(n.kids[1], dropped);
      if (*name == "unsafe" && given == 2 && n.kids[1]->kind == N::Name &&
          n.kids[1]->text == "loan")
        return visit(n.kids[2], sink);
      // A number, as a call that returns one gives.
      if (*name == "unsafe" && given == 2 && n.kids[1]->kind == N::Name &&
          n.kids[1]->text == "pointer")
        return visit(n.kids[2], dropped);
    }
    bool known = defs != items_.end() && !params.contains(*name) &&
                 !locals.contains(*name);
    // The value may come back in what the call returns, unless that is a
    // number.
    bool number = known;
    if (known)
      for (const Node *def : defs->second) {
        known &= def->kids.size() > 3 && def->kids[0]->kids.size() == given;
        const Node *ret = def->kids.size() > 1 && !def->kids[1]->kids.empty()
                              ? def->kids[1]->kids[0].get()
                              : nullptr;
        number &= ret && ret->kind == N::Annot && ret->kids.size() > 1 &&
                  plainType(*ret->kids[1]);
      }
    if (!known) {
      for (const NodePtr &k : n.kids)
        visit(k, kept);
      return;
    }
    for (size_t i = 0; i < given; ++i) {
      // A call may put it in a buffer that another argument lends.
      bool elsewhere = false;
      for (const Node *def : defs->second)
        for (size_t j = 0; j < given; ++j) {
          const Node *t = paramType(*def->kids[0]->kids[j]);
          elsewhere |= j != i && t && writable(*def->kids[0]->kids[j]) &&
                       !plainType(*t) && !plainBuffer(*t);
        }
      Sink to = elsewhere ? kept : number ? dropped : sink;
      to.through.insert({*name, i});
      visit(n.kids[i + 1], to);
    }
  }

  std::map<std::string, std::vector<const Node *>> items_;
  std::set<std::string> lasting_;
  std::map<std::pair<const Node *, size_t>, Does> done_;
};

} // namespace

bool plainType(const Node &t) {
  static const std::set<std::string> names = {
      "u8",  "u16",  "u32",   "u64",   "u128", "i8",  "i16", "i32",
      "i64", "i128", "usize", "isize", "bool", "f32", "f64", "unit"};
  return t.kind == N::UnitType ||
         (t.kind == N::TypeName && t.kids.empty() && names.contains(t.text));
}

std::optional<StoresMark> storesMark(const Node &attrs) {
  std::optional<StoresMark> out;
  auto names = [&](const Node &from) {
    eachNode(from, [&](const Node &n) {
      if (n.kind == N::StringLit)
        out->kept.insert(unquoted(n.text));
    });
  };
  for (const NodePtr &a : attrs.kids) {
    if (a->kind != N::Attribute)
      continue;
    if (a->text == "stores") {
      out.emplace();
      names(*a);
      return out;
    }
    if (a->text == "derived")
      for (const NodePtr &k : a->kids)
        if (k->kind == N::Apply && k->kids[0]->text == "stores") {
          out.emplace();
          out->derived = true;
          names(*k);
        }
  }
  return out;
}

std::map<std::string, std::map<size_t, bool>>
storedArguments(const Node &resolved) {
  std::map<std::string, std::map<size_t, bool>> out;
  std::optional<Stored> stored;
  for (const NodePtr &item : resolved.kids) {
    if (item->kind != N::Interface)
      continue;
    for (const NodePtr &k : item->kids) {
      if (k->kind != N::SigVal || !k->flags.empty() || k->kids.size() < 2 ||
          storesMark(*k->kids[1]))
        continue;
      if (!stored)
        stored.emplace(resolved);
      size_t i = 0;
      for (const Node *t = k->kids[0]->kids[1].get(); t->kind == N::ArrowType;
           t = t->kids[1].get(), ++i) {
        const Node &dom = *t->kids[0];
        // What is moved in is the call's own.
        if (stored->fromProgram(dom) &&
            dom.kids[0]->text.find("moved") == std::string::npos)
          out[k->text][i] = stored->keeps(k->text, i);
      }
    }
  }
  return out;
}

} // namespace pia::syntax
