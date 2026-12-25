#include "syntax/Syntax.h"
#include "support/Cat.h"

#include <deque>
#include <map>
#include <mutex>
#include <set>
#include <tuple>

namespace pia::syntax {

namespace {
// Origins, never freed: a deque keeps references stable as it grows, and
// the REPL resolves imports on one thread while proofs read on others.
struct Origins {
  std::mutex mutex;
  std::deque<SourceOrigin> all;
  std::map<std::tuple<std::string, uint32_t, uint32_t>, uint32_t> index;
};
Origins &origins() {
  static Origins *o = new Origins;
  return *o;
}
} // namespace

uint32_t addSourceOrigin(SourceOrigin o) {
  Origins &all = origins();
  std::lock_guard<std::mutex> lock(all.mutex);
  auto key = std::make_tuple(o.file, o.line, o.column);
  if (auto it = all.index.find(key); it != all.index.end())
    return it->second;
  all.all.push_back(std::move(o));
  auto n = static_cast<uint32_t>(all.all.size());
  all.index.emplace(std::move(key), n);
  return n;
}

const SourceOrigin *sourceOrigin(uint32_t index) {
  if (index == 0)
    return nullptr;
  Origins &all = origins();
  std::lock_guard<std::mutex> lock(all.mutex);
  return index <= all.all.size() ? &all.all[index - 1] : nullptr;
}

const char *nodeKindName(NodeKind kind) {
  switch (kind) {
#define PIA_NODE_NAME(name) \
  case NodeKind::name:      \
    return #name;
    PIA_NODE_KINDS(PIA_NODE_NAME)
#undef PIA_NODE_NAME
  }
  return "?";
}

bool isBuiltinTypeName(std::string_view name) {
  static const char *names[] = {"u8",  "u16",  "u32",   "u64",   "i8",   "i16",
                                "i32", "i64",  "usize", "isize", "bool", "unit",
                                "int", "real", "f32",   "f64"};
  for (const char *n : names)
    if (name == n)
      return true;
  return false;
}

bool isCoreBuiltin(std::string_view name) {
  // A table laid out by hand, in groups.
  // clang-format off
  static const std::set<std::string, std::less<>> names = {
      "add", "sub", "add_sat", "sub_sat", "mul", "div", "rem",
      "eq",  "ne",  "lt",      "gt",      "le",  "ge",
      "and", "or",  "implies", "iff",     "len", "old",
      "band", "bor", "bxor", "bnot", "shl", "shr", "abort",
      "clz", "ctz", "popcount", "bswap", "rotl", "rotr",
      // Atomics (ADR 0052). Their orders are not reserved: an order is
      // read from the order position of these builtins alone, so a
      // function may still be called `release`.
      "atomic_new", "atomic_load", "atomic_store", "atomic_swap",
      "atomic_cas", "atomic_add", "atomic_sub", "atomic_and", "atomic_or",
      "atomic_xor", "atomic_min", "atomic_max", "fence",
  };
  // clang-format on
  return names.count(name);
}

NodePtr makeNode(NodeKind kind, SourceLoc loc, std::string text) {
  auto n = std::make_unique<Node>();
  n->kind = kind;
  n->loc = loc;
  n->text = std::move(text);
  return n;
}

Node::~Node() {
  std::vector<NodePtr> doomed = std::move(kids);
  for (NodePtr &c : comments)
    doomed.push_back(std::move(c));
  while (!doomed.empty()) {
    NodePtr n = std::move(doomed.back());
    doomed.pop_back();
    if (!n)
      continue;
    for (NodePtr &k : n->kids)
      doomed.push_back(std::move(k));
    for (NodePtr &c : n->comments)
      doomed.push_back(std::move(c));
    // `n` goes now, with nothing left under it.
  }
}

NodePtr clone(const Node &node) {
  // Its own stack, like ~Node: each entry is a node to copy and the slot
  // its copy goes in.
  NodePtr root;
  std::vector<std::pair<const Node *, NodePtr *>> todo{{&node, &root}};
  while (!todo.empty()) {
    auto [from, to] = todo.back();
    todo.pop_back();
    auto n = std::make_unique<Node>();
    n->kind = from->kind;
    n->text = from->text;
    n->flags = from->flags;
    n->loc = from->loc;
    n->kids.resize(from->kids.size());
    n->comments.resize(from->comments.size());
    for (size_t i = 0; i < from->kids.size(); ++i)
      todo.push_back({from->kids[i].get(), &n->kids[i]});
    for (size_t i = 0; i < from->comments.size(); ++i)
      todo.push_back({from->comments[i].get(), &n->comments[i]});
    *to = std::move(n);
  }
  return root;
}

void renameBindersApart(Node &root, const std::string &tag) {
  // Pia has no shadowing, so a name the expression binds means that binder
  // wherever the expression names it, and renaming every use of the name
  // in it is enough.
  std::map<std::string, std::string> to;
  preorder(root, [&](const Node &n) {
    bool binds = n.kind == NodeKind::PVar || n.kind == NodeKind::PAs ||
                 n.kind == NodeKind::Binder ||
                 n.kind == NodeKind::RangeBinder || n.kind == NodeKind::LetIn ||
                 n.kind == NodeKind::Param;
    if (binds && !n.text.empty() && n.text.find('#') == std::string::npos)
      to.emplace(n.text, cat(n.text, "#", tag));
    return n.kind != NodeKind::Quote;
  });
  if (to.empty())
    return;
  preorder(root, [&](Node &n) {
    if (n.kind == NodeKind::Quote)
      return false;
    // A flagged name was resolved elsewhere: to the prelude, a top-level
    // item or a static, never to a binder.
    bool renames = (n.kind == NodeKind::Name && n.flags.empty()) ||
                   n.kind == NodeKind::Capture || n.kind == NodeKind::PVar ||
                   n.kind == NodeKind::PAs || n.kind == NodeKind::Binder ||
                   n.kind == NodeKind::RangeBinder ||
                   n.kind == NodeKind::LetIn || n.kind == NodeKind::Param;
    if (renames)
      if (auto it = to.find(n.text); it != to.end())
        n.text = it->second;
    return true;
  });
}

std::optional<MachineBounds> machineBounds(const std::string &name) {
  static const std::map<std::string, MachineBounds> table = {
      {"u8", {"0", "255"}},
      {"u16", {"0", "65535"}},
      {"u32", {"0", "4294967295"}},
      {"u64", {"0", "18446744073709551615"}},
      {"usize", {"0", "18446744073709551615"}},
      {"i8", {"-128", "127"}},
      {"i16", {"-32768", "32767"}},
      {"i32", {"-2147483648", "2147483647"}},
      {"i64", {"-9223372036854775808", "9223372036854775807"}},
      {"isize", {"-9223372036854775808", "9223372036854775807"}},
  };
  auto it = table.find(name);
  return it == table.end() ? std::nullopt : std::make_optional(it->second);
}

bool sigInline(const Node &sig) {
  if (sig.kind != NodeKind::SigVal || sig.kids.size() < 2 ||
      sig.kids[1]->kind != NodeKind::Attrs)
    return false;
  for (const NodePtr &a : sig.kids[1]->kids)
    if (a->kind == NodeKind::Attribute && a->text == "inline")
      return true;
  return false;
}

bool isConceptItem(const Node &item) {
  if (item.kind != NodeKind::LetItem || item.kids.size() < 4 ||
      item.flags.find("meta") == std::string::npos)
    return false;
  const Node &ret = *item.kids[1];
  return ret.kind == NodeKind::RetAnnot && !ret.kids.empty() &&
         ret.kids[0]->kind == NodeKind::Annot &&
         ret.kids[0]->kids[1]->kind == NodeKind::TypeName &&
         ret.kids[0]->kids[1]->text == "concept";
}

bool isTypeLevelMetaItem(const Node &item) {
  if (item.kind != NodeKind::LetItem || item.kids.size() < 4 ||
      item.flags.find("meta") == std::string::npos || isConceptItem(item))
    return false;
  const Node &params = *item.kids[0];
  if (params.kids.empty()) return false;
  // A type, or a `usize`: a type's value argument, `k` in `simd t k`
  // (ADR 0087).
  bool types = false;
  for (const NodePtr &p : params.kids) {
    if (p->kind != NodeKind::Param || p->kids.empty() ||
        p->kids[0]->kind != NodeKind::Annot)
      return false;
    const Node &pt = *p->kids[0]->kids[1];
    if (pt.kind == NodeKind::TypeKind)
      types = true;
    else if (!(pt.kind == NodeKind::TypeName && pt.text == "usize"))
      return false;
  }
  if (!types)
    return false;
  const Node &ret = *item.kids[1];
  if (ret.kind != NodeKind::RetAnnot || ret.kids.empty() ||
      ret.kids[0]->kind != NodeKind::Annot)
    return false;
  const Node &t = *ret.kids[0]->kids[1];
  // It makes a type, decides a constraint, or gives a type's value
  // argument, as `natural t` gives `simd t (natural t)` its lanes.
  return t.kind == NodeKind::TypeKind ||
         (t.kind == NodeKind::TypeName &&
          (t.text == "bool" || t.text == "usize"));
}

namespace {

void writeQuoted(std::ostream &os, const std::string &s) {
  os << '"';
  for (char c : s) {
    if (c == '"' || c == '\\') os << '\\';
    if (c == '\n') {
      os << "\\n";
      continue;
    }
    os << c;
  }
  os << '"';
}

void dumpAt(std::ostream &os, const Node &n, int indent, bool comments) {
  for (int i = 0; i < indent; ++i) os << "  ";
  os << '(' << nodeKindName(n.kind);
  if (!n.text.empty()) {
    os << ' ';
    writeQuoted(os, n.text);
  }
  if (!n.flags.empty()) os << " [" << n.flags << ']';
  if (n.kids.empty() && (!comments || n.comments.empty())) {
    os << ")\n";
    return;
  }
  os << '\n';
  if (comments)
    for (const NodePtr &c : n.comments) dumpAt(os, *c, indent + 1, comments);
  for (const NodePtr &k : n.kids) dumpAt(os, *k, indent + 1, comments);
  for (int i = 0; i < indent; ++i) os << "  ";
  os << ")\n";
}

}  // namespace

void dump(std::ostream &os, const Node &node, bool comments) {
  dumpAt(os, node, 0, comments);
}

}  // namespace pia::syntax
