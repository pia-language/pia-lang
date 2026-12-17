#include "Refine.h"

#include <algorithm>
#include <cctype>
#include <map>
#include <optional>

#include "support/Cat.h"
#include "syntax/Diagnostics.h"
#include "syntax/Lexer.h"
#include "llvm/ADT/StringRef.h"

namespace pia::piac {
namespace {

using syntax::Node;
using syntax::NodeKind;
using syntax::Token;
using syntax::TokenKind;

// The smallest offset in `n`'s subtree that a token gave, or `limit`.
uint32_t firstOffset(const Node &n, uint32_t limit) {
  uint32_t best = limit;
  if (n.loc.line != 0)
    best = std::min(best, n.loc.offset);
  for (const syntax::NodePtr &k : n.kids)
    best = std::min(best, firstOffset(*k, limit));
  return best;
}

// One parameter as written: its name, its modifiers and its type.
struct Param {
  std::string name;
  std::string type;     // the type as written, after the modifiers
  bool generic = false; // a `type`, `region` or `shape` parameter
};

std::string replaceAll(std::string s, const std::string &from,
                       const std::string &to) {
  for (size_t at = s.find(from); at != std::string::npos;
       at = s.find(from, at + to.size()))
    s.replace(at, from.size(), to);
  return s;
}

struct Restated {
  std::string name; // the function's Pia name
  // Where an attribute may go: the first contract or `=` after the
  // parameters. Unset when the function is already `@opaque`.
  std::optional<uint32_t> attrAt;
  std::string header; // everything between the name and `=`, less @lower
  std::vector<Param> params;
  std::string why; // when it cannot be restated
};

Restated restate(const Node &item, const std::vector<Token> &tokens,
                 const std::string &source) {
  Restated r;
  r.name = item.text;
  size_t i = 0;
  while (i < tokens.size() && tokens[i].loc.offset < item.loc.offset)
    ++i;
  // The item starts at `let` or at its name.
  while (i < tokens.size() && (tokens[i].kind == TokenKind::Sep ||
                               tokens[i].kind == TokenKind::Let ||
                               tokens[i].kind == TokenKind::Spec ||
                               tokens[i].kind == TokenKind::Rec ||
                               tokens[i].kind == TokenKind::Lemma))
    ++i;
  if (i >= tokens.size() || tokens[i].text != item.text) {
    r.why = "piac cannot find its definition in the source";
    return r;
  }
  size_t name = i;
  const Node *body = item.kids.empty() ? nullptr : item.kids.back().get();
  uint32_t bodyAt = body ? firstOffset(*body, ~0u) : ~0u;
  size_t eq = 0;
  for (size_t k = name + 1; k < tokens.size() && tokens[k].loc.offset < bodyAt;
       ++k)
    if (tokens[k].kind == TokenKind::Eq)
      eq = k;
  if (!eq) {
    r.why = "piac cannot find its body in the source";
    return r;
  }
  // The header, less the `@lower(...)` attribute.
  uint32_t from = tokens[name].loc.offset + tokens[name].text.size();
  std::string header;
  for (size_t k = name + 1; k < eq; ++k) {
    const Token &t = tokens[k];
    if (t.kind == TokenKind::AttrOpen &&
        llvm::StringRef(t.text.data(), t.text.size()).starts_with("@lower")) {
      header += source.substr(from, t.loc.offset - from);
      int depth = 1;
      size_t j = k + 1;
      for (; j < eq && depth > 0; ++j) {
        TokenKind kind = tokens[j].kind;
        if (kind == TokenKind::LParen || kind == TokenKind::AttrOpen)
          ++depth;
        else if (kind == TokenKind::RParen)
          --depth;
      }
      k = j - 1;
      from = tokens[k].loc.offset + tokens[k].text.size();
    }
  }
  header += source.substr(from, tokens[eq].loc.offset - from);
  r.header = header;
  bool opaque = false;
  int parens = 0;
  for (size_t k = name + 1; k <= eq; ++k) {
    const Token &t = tokens[k];
    if (t.kind == TokenKind::AttrOpen &&
        llvm::StringRef(t.text.data(), t.text.size()).starts_with("@opaque"))
      opaque = true;
    if (t.kind == TokenKind::LParen)
      ++parens;
    else if (t.kind == TokenKind::RParen)
      --parens;
    if (parens == 0 && !r.attrAt &&
        (t.kind == TokenKind::AttrOpen || t.kind == TokenKind::Requires ||
         t.kind == TokenKind::Ensures || t.kind == TokenKind::Decreases ||
         t.kind == TokenKind::With || t.kind == TokenKind::Eq))
      r.attrAt = t.loc.offset;
  }
  if (opaque)
    r.attrAt.reset();
  // Each parameter, from its parentheses.
  for (size_t k = name + 1; k < eq; ++k) {
    if (tokens[k].kind != TokenKind::LParen || k + 2 >= eq ||
        tokens[k + 1].kind != TokenKind::Ident ||
        tokens[k + 2].kind != TokenKind::Colon)
      continue;
    Param p;
    p.name = std::string(tokens[k + 1].text);
    size_t j = k + 3;
    // The modifiers, with a lender's name.
    for (;;) {
      TokenKind kind = tokens[j].kind;
      if (kind == TokenKind::Borrowed &&
          tokens[j + 1].kind == TokenKind::LParen) {
        j += 3;
        if (tokens[j].kind == TokenKind::RParen)
          ++j;
        continue;
      }
      if (kind == TokenKind::Borrowed || kind == TokenKind::Moved ||
          kind == TokenKind::Out || kind == TokenKind::Inout ||
          kind == TokenKind::Fixed || kind == TokenKind::Mutable ||
          kind == TokenKind::In) {
        ++j;
        continue;
      }
      break;
    }
    int depth = 1;
    size_t end = j;
    for (; end < eq; ++end) {
      TokenKind kind = tokens[end].kind;
      if (kind == TokenKind::LParen || kind == TokenKind::AttrOpen)
        ++depth;
      else if (kind == TokenKind::RParen && --depth == 0)
        break;
    }
    if (end >= eq)
      break;
    p.type = source.substr(tokens[j].loc.offset,
                           tokens[end].loc.offset - tokens[j].loc.offset);
    while (!p.type.empty() &&
           std::isspace(static_cast<unsigned char>(p.type.back())))
      p.type.pop_back();
    p.generic = p.type == "type" || p.type == "region" || p.type == "shape";
    r.params.push_back(p);
    k = end;
  }
  return r;
}

// `matmul` for the symbol `matmul`, and `sqrt` for the overload
// `sqrt(f32)`.
std::string piaName(const std::string &symbol) {
  return symbol.substr(0, symbol.find('('));
}

} // namespace

RefinementSource
refinementSource(const std::vector<codegen::Lowering> &lowerings,
                 const syntax::Node &tree, const std::string &source) {
  RefinementSource out;
  out.firstLine = 2 + std::count(source.begin(), source.end(), '\n');
  syntax::Diagnostics diags;
  std::vector<Token> tokens = syntax::tokenize(source, diags);
  std::map<std::string, const Node *> items;
  for (const syntax::NodePtr &k : tree.kids)
    if (k->kind == NodeKind::LetItem)
      items.emplace(k->text, k.get());
  std::map<std::string, unsigned> overloads;
  for (const codegen::Lowering &l : lowerings) {
    std::string name = piaName(l.function);
    ++overloads[name];
  }
  for (const codegen::Lowering &l : lowerings) {
    const codegen::Meaning &m = l.meaning;
    if (!m.unknown.empty()) {
      out.trusted.emplace_back(l.function, m.unknown);
      continue;
    }
    std::string name = piaName(l.function);
    auto item = items.find(name);
    if (item == items.end() || overloads[name] > 1 || diags.hasErrors()) {
      out.trusted.emplace_back(
          l.function, "piac cannot restate a function of a nested module, an "
                      "overload or a literate file yet");
      continue;
    }
    Restated r = restate(*item->second, tokens, source);
    if (!r.why.empty()) {
      out.trusted.emplace_back(l.function, r.why);
      continue;
    }
    std::map<std::string, const Param *> byName;
    std::string generics;
    for (const Param &p : r.params) {
      byName[p.name] = &p;
      if (p.generic)
        generics += cat(" (", p.name, " : ", p.type, ")");
    }
    std::string text;
    auto substitute = [&](std::string s) {
      s = replaceAll(s, "${f}", name);
      s = replaceAll(s, "${generics}", generics);
      for (const Param &p : r.params)
        s = replaceAll(s, cat("${", p.name, "}"),
                       cat("(", p.name, " : ", p.type, ")"));
      return s;
    };
    for (const std::string &s : m.specs)
      text += cat(substitute(s), "\n");
    std::string calls;
    bool ok = true;
    std::vector<std::string> lemmas;
    std::vector<std::string> hidden; // folds to mark @opaque
    auto normal = [](std::string t) {
      t.erase(std::remove_if(t.begin(), t.end(),
                             [](unsigned char c) { return std::isspace(c); }),
              t.end());
      return t;
    };
    for (size_t k = 0; k < m.ops.size(); ++k) {
      const codegen::OpMeaning &op = m.ops[k];
      std::string fn = cat(name, "'op", k);
      std::string ensures = op.ensures;
      // A reduction's fold is the user's own spec when they have one of
      // the same parameters that the contract calls: a lemma, proved by
      // induction over the fold's measure, says the two are equal, so the
      // op's postcondition may name it.
      if (!op.fold.empty()) {
        std::vector<std::string> want;
        for (const auto &[pn, pt] : op.foldParams) {
          std::string t = pt;
          if (t.size() > 3 && t.compare(0, 2, "${") == 0) {
            auto q = byName.find(t.substr(2, t.size() - 3));
            if (q == byName.end()) {
              ok = false;
              break;
            }
            t = q->second->type;
          }
          want.push_back(normal(t));
        }
        std::string spec;
        std::optional<uint32_t> specAttrAt;
        for (const auto &[cand, node] : items) {
          if (cand == name || !ok)
            continue;
          // A word of the contract.
          bool named = false;
          for (size_t at = r.header.find(cand); at != std::string::npos;
               at = r.header.find(cand, at + 1)) {
            auto word = [&](size_t i) {
              return i < r.header.size() &&
                     (std::isalnum(static_cast<unsigned char>(r.header[i])) ||
                      r.header[i] == '_' || r.header[i] == '\'');
            };
            if ((at == 0 || !word(at - 1)) && !word(at + cand.size())) {
              named = true;
              break;
            }
          }
          if (!named)
            continue;
          Restated c = restate(*node, tokens, source);
          std::vector<std::string> have;
          for (const Param &p : c.params)
            if (!p.generic)
              have.push_back(normal(p.type));
          if (c.why.empty() && have == want) {
            spec = cand;
            specAttrAt = c.attrAt;
            break;
          }
        }
        if (!spec.empty()) {
          std::string lemma = cat(name, "'same", k);
          std::string decls = generics, args, step;
          for (const auto &[pn, pt] : op.foldParams) {
            std::string t = pt;
            if (t.compare(0, 2, "${") == 0)
              t = byName[t.substr(2, t.size() - 3)]->type;
            decls += cat(" (", pn, " : ", t, ")");
            args += cat(" ", pn);
            step +=
                cat(" ", (pn == op.foldMeasure ? cat("(", pn, " - 1)") : pn));
          }
          text += substitute(
              cat("(* The fold of '", op.op, "' is '", spec,
                  "'. *)\nlet lemma ", lemma, decls, " : unit\n  requires ",
                  op.foldRequires, "\n  ensures ", op.fold, args, " = ", spec,
                  args, "\n  decreases ", op.foldMeasure, "\n  with ", op.fold,
                  ", ", spec, "\n= if ", op.foldMeasure, " > 0 then ", lemma,
                  step, "\n"));
          lemmas.push_back(lemma);
          // Both sides opaque, revealed only in the lemma: the goal then
          // composes the ops' meanings as atoms, where unfolding the
          // recursion under the ops' quantifiers would time out.
          hidden.push_back(op.fold);
          if (specAttrAt)
            out.inserts.emplace_back(*specAttrAt, "@opaque ");
          ensures = replaceAll(ensures, cat(op.fold, " "), cat(spec, " "));
        }
      }
      std::string decls = generics, args;
      for (const std::string &p : op.reads) {
        if (!byName.count(p)) {
          ok = false;
          break;
        }
        decls += cat(" (", p, " : ", byName[p]->type, ")");
        args += cat(" ", p);
      }
      if (!ok || !byName.count(op.writes)) {
        ok = false;
        break;
      }
      decls += cat(" (", op.writes, " : inout mutable ",
                   byName[op.writes]->type, ")");
      args += cat(" ", op.writes);
      text += cat("(* What '", op.op, "' in the lowering of '", name,
                  "' does. *)\nlet ", fn, decls, " : unit\n  ensures ",
                  substitute(ensures), "\n= ()\n");
      calls += (calls.empty() ? "" : ";\n  ") + fn + args;
    }
    if (!ok) {
      out.trusted.emplace_back(l.function,
                               "piac cannot name a parameter of its meaning");
      continue;
    }
    for (const std::string &fold : hidden) {
      std::string head = cat("let spec ", substitute(fold), " ");
      size_t at = text.find(head);
      size_t fuel = at == std::string::npos ? at : text.find("@fuel(1)", at);
      if (fuel != std::string::npos)
        text.insert(fuel + 8, " @opaque");
    }
    std::string goal = cat(name, "'lowered");
    text += cat("(* The refinement goal of the lowering of '", name,
                "' (ADR 0065). *)\nlet ", goal, r.header, "= ",
                (calls.empty() ? "()" : calls), "\n");
    out.text += text;
    out.refinements.push_back({l.function, goal, l.where});
    for (const std::string &lemma : lemmas)
      out.refinements.push_back({l.function, lemma, l.where});
  }
  if (!out.text.empty())
    out.text = cat("\n", out.text);
  return out;
}

} // namespace pia::piac
