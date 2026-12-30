#include "syntax/Syntax.h"
#include "support/Cat.h"

#include <deque>
#include <map>
#include <mutex>
#include <optional>
#include <set>
#include <string_view>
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

namespace {

int hexDigit(char c) {
  if (c >= '0' && c <= '9')
    return c - '0';
  if (c >= 'a' && c <= 'f')
    return c - 'a' + 10;
  if (c >= 'A' && c <= 'F')
    return c - 'A' + 10;
  return -1;
}

// Decodes the escape whose backslash is at `i`, and moves `i` to its last
// character. False if Pia has no such escape; `byte` is then the character
// after the backslash.
bool decodeEscape(std::string_view s, size_t &i, char &byte) {
  char e = s[++i];
  byte = e;
  switch (e) {
  case 'n':
    byte = '\n';
    return true;
  case 't':
    byte = '\t';
    return true;
  case 'r':
    byte = '\r';
    return true;
  case '0':
    byte = '\0';
    return true;
  case '"':
  case '\\':
    return true;
  case 'x': {
    // The closing quote is not a digit, so this stays inside the literal.
    if (i + 2 >= s.size() || hexDigit(s[i + 1]) < 0 || hexDigit(s[i + 2]) < 0)
      return false;
    byte = static_cast<char>(hexDigit(s[i + 1]) * 16 + hexDigit(s[i + 2]));
    i += 2;
    return true;
  }
  default:
    return false;
  }
}

} // namespace

std::string stringValue(std::string_view spelling) {
  std::string out;
  for (size_t i = 1; i + 1 < spelling.size(); ++i) {
    char byte = spelling[i];
    if (byte == '\\' && i + 2 < spelling.size())
      decodeEscape(spelling, i, byte);
    out += byte;
  }
  return out;
}

std::string stringSpelling(std::string_view bytes) {
  std::string out = "\"";
  for (char c : bytes) {
    if (c == '\n')
      out += "\\n";
    else if (c == '\t')
      out += "\\t";
    else if (c == '\r')
      out += "\\r";
    else if (c == '\0')
      out += "\\0";
    else {
      if (c == '"' || c == '\\')
        out += '\\';
      out += c;
    }
  }
  return out += '"';
}

std::string escapedSpelling(std::string_view token) {
  if (token.empty() || token[0] != 'R')
    return std::string(token);
  // R " delimiter ( text ) delimiter "
  size_t open = token.find('(');
  std::string_view text = token.substr(open + 1, token.size() - 2 * open - 1);
  std::string bytes;
  for (size_t i = 0; i < text.size(); ++i)
    if (text[i] != '\r' || i + 1 == text.size() || text[i + 1] != '\n')
      bytes += text[i];
  return stringSpelling(bytes);
}

size_t badEscape(std::string_view spelling) {
  for (size_t i = 1; i + 2 < spelling.size(); ++i) {
    size_t at = i;
    char byte;
    if (spelling[i] == '\\' && !decodeEscape(spelling, i, byte))
      return at;
  }
  return std::string_view::npos;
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
      "join_literals",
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

void numberNodes(const Node &root) {
  unsigned next = 0;
  preorder(root, [&](const Node &n) {
    n.id = ++next;
    return true;
  });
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
    n->id = from->id;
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

namespace {

// An infix operator's spelling and how tightly it binds, or null. The parser
// makes a `Binary`, and expansion a call of the operator's function.
struct Infix {
  const char *spelling;
  int binds;
  const Node *lhs, *rhs;
};
std::optional<Infix> infixOf(const Node &e) {
  static const std::map<std::string, std::pair<const char *, int>> calls = {
      {"implies", {"==>", 1}},
      {"or", {"||", 2}},
      {"and", {"&&", 3}},
      {"eq", {"=", 4}},
      {"ne", {"<>", 4}},
      {"lt", {"<", 4}},
      {"le", {"<=", 4}},
      {"gt", {">", 4}},
      {"ge", {">=", 4}},
      {"add", {"+", 5}},
      {"sub", {"-", 5}},
      {"mul", {"*", 6}},
      {"div", {"/", 6}},
      {"rem", {"%", 6}},
      // Bracketed beside any other, so that nobody has to know which binds
      // tighter.
      {"band", {"&", 0}},
      {"bor", {"|", 0}},
      {"bxor", {"^", 0}},
      {"shl", {"<<", 0}},
      {"shr", {">>", 0}}};
  if (e.kind == NodeKind::Binary && e.kids.size() == 2) {
    for (const auto &[name, op] : calls)
      if (e.text == op.first)
        return Infix{op.first, op.second, e.kids[0].get(), e.kids[1].get()};
    return Infix{e.text.c_str(), 0, e.kids[0].get(), e.kids[1].get()};
  }
  if (e.kind != NodeKind::Apply || e.kids.size() != 3 ||
      e.kids[0]->kind != NodeKind::Name)
    return std::nullopt;
  auto it = calls.find(e.kids[0]->text);
  if (it == calls.end())
    return std::nullopt;
  return Infix{it->second.first, it->second.second, e.kids[1].get(),
               e.kids[2].get()};
}

} // namespace

std::string show(const Node &e) {
  if (std::optional<Infix> op = infixOf(e)) {
    std::string_view spelling = op->spelling;
    // `conj` starts from `true`, which says nothing.
    if ((spelling == "&&" || spelling == "==>") &&
        op->lhs->kind == NodeKind::BoolLit && op->lhs->text == "true")
      return show(*op->rhs);
    // Parentheses where the operand would bind the other way: `a - (b - c)`
    // and `(a ==> b) ==> c`.
    auto side = [&](const Node &k, bool right) {
      std::optional<Infix> in = infixOf(k);
      bool other =
          right ? spelling == "-" || spelling == "/" : spelling == "==>";
      bool loose = in && (in->binds < op->binds ||
                          (in->binds == op->binds && (other || !op->binds)));
      return loose ? cat("(", show(k), ")") : show(k);
    };
    return cat(side(*op->lhs, false), " ", op->spelling, " ",
               side(*op->rhs, true));
  }
  switch (e.kind) {
  case NodeKind::Name:
  case NodeKind::IntLit:
  case NodeKind::FloatLit:
  case NodeKind::BoolLit:
    return e.text;
  case NodeKind::Neg:
    return e.kids.empty() ? "-?" : cat("-", show(*e.kids[0]));
  case NodeKind::Field:
    return e.kids.empty() ? e.text : cat(show(*e.kids[0]), ".", e.text);
  case NodeKind::Index:
    if (e.kids.size() != 2)
      return "...";
    return cat(show(*e.kids[0]), ".[", show(*e.kids[1]), "]");
  case NodeKind::Apply: {
    std::string out;
    for (size_t i = 0; i < e.kids.size(); ++i) {
      const Node &k = *e.kids[i];
      std::string a = show(k);
      if (i > 0 && (k.kind == NodeKind::Apply || k.kind == NodeKind::Neg ||
                    k.kind == NodeKind::Binary))
        a = cat("(", a, ")");
      out += (i ? " " : "") + a;
    }
    return out;
  }
  case NodeKind::If:
    if (e.kids.size() != 3)
      return "...";
    return cat("if ", show(*e.kids[0]), " then ", show(*e.kids[1]), " else ",
               show(*e.kids[2]));
  case NodeKind::ArrayFor:
    return cat("[", show(*e.kids[0]), " for ", e.text, " < ", show(*e.kids[1]),
               "]");
  case NodeKind::Quantifier: {
    std::string out = cat(e.text, " ");
    for (size_t i = 0; i + 1 < e.kids.size(); ++i) {
      const Node &b = *e.kids[i];
      if (b.kids.empty())
        return "...";
      const Node &over = *b.kids[0];
      if (b.kind == NodeKind::RangeBinder && over.kids.size() == 2)
        out += cat("(", b.text, " in ", show(*over.kids[0]), " .. ",
                   show(*over.kids[1]), ")");
      else if (b.kind == NodeKind::Binder && over.kind == NodeKind::TypeName)
        out += cat("(", b.text, " : ", over.text, ")");
      else
        return "...";
      out += i + 2 < e.kids.size() ? " " : ". ";
    }
    return out + show(*e.kids.back());
  }
  default:
    return "...";
  }
}

}  // namespace pia::syntax
