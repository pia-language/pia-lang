#include "syntax/Parser.h"
#include "support/Cat.h"

#include <algorithm>
#include <cctype>
#include <functional>
#include <map>
#include <set>
#include <string>
#include <utility>
#include <vector>

#include "syntax/Comments.h"
#include "syntax/Embeds.h"
#include "syntax/Lexer.h"
#include "syntax/NamedStates.h"
#include "syntax/Tolerance.h"

namespace pia::syntax {
namespace {

using K = TokenKind;
using N = NodeKind;

struct ParseError {
  SourceLoc loc;
  std::string message;
};

using Assoc = Fixity::Assoc;
using OpInfo = Fixity;  // level 0 means "not a binary operator"

// An operator with no declaration gets a level from its first character,
// as in OCaml (docs/grammar.md, "Operators").
// Levels are held in tenths (Fixity).
OpInfo defaultFixity(std::string_view op) {
  if (op.substr(0, 2) == "||") return {20, Assoc::Right};
  if (op.substr(0, 2) == "&&") return {30, Assoc::Right};
  switch (op[0]) {
    case '=': case '<': case '>': case '|': case '&': case '$': case '!':
      return {40, Assoc::None};
    case '+': case '-':
      return {60, Assoc::Left};
    default:
      return {70, Assoc::Left};
  }
}

// "6" is 60 and "6.5" is 65; anything else is 0.
int parseLevel(std::string_view text) {
  int whole = 0, tenth = 0;
  size_t i = 0;
  if (text.empty() || !std::isdigit(static_cast<unsigned char>(text[0])))
    return 0;
  for (; i < text.size() && std::isdigit(static_cast<unsigned char>(text[i]));
       ++i) {
    whole = whole * 10 + (text[i] - '0');
    if (whole > 99) return 0;
  }
  if (i < text.size()) {
    if (text[i] != '.' || i + 2 != text.size() ||
        !std::isdigit(static_cast<unsigned char>(text[i + 1])))
      return 0;
    tenth = text[i + 1] - '0';
  }
  return whole * 10 + tenth;
}

class Parser {
 public:
  Parser(std::vector<Token> toks, Diagnostics &diags,
         const OperatorTable &operators)
      : toks_(std::move(toks)), diags_(diags), operators_(operators) {}

  NodePtr program() {
    auto prog = makeNode(N::Program, loc());
    skipSeps();
    while (!at(K::Eof)) {
      try {
        // `@trusted` may come before a module header, which is still the
        // first item.
        firstItem_ = std::all_of(
            prog->kids.begin(), prog->kids.end(),
            [](const NodePtr &k) { return k->kind == N::FileAttr; });
        prog->add(item());
        if (!at(K::Eof) && !at(K::Sep))
          fail("expected the end of the item; a new top-level item starts in "
               "column 1");
      } catch (const ParseError &e) {
        diags_.error(e.loc, e.message);
        while (!at(K::Eof) && !at(K::Sep)) ++pos_;
      }
      skipSeps();
    }
    return prog;
  }

  // REPL cells: a top-level expression may be any expression.
  void allowExpressionItems() { expressionItems_ = true; }

  NodePtr contractFragment() {
    auto out = makeNode(N::Contracts, loc());
    try {
      while (atContract()) out->add(contract());
      if (!at(K::Eof)) fail("expected 'requires', 'ensures' or 'decreases'");
    } catch (const ParseError &e) {
      diags_.error(e.loc, e.message);
    }
    return out;
  }

 private:
  // ------------------------------------------------------------ tokens

  const Token &tok(size_t k = 0) const {
    size_t i = pos_ + k;
    return i < toks_.size() ? toks_[i] : toks_.back();
  }
  K kind(size_t k = 0) const { return tok(k).kind; }
  bool at(K k) const { return kind() == k; }
  bool atOp(std::string_view op) const { return at(K::Op) && tok().text == op; }
  SourceLoc loc() const { return tok().loc; }
  std::string text() const { return std::string(tok().text); }

  // A tuple is the anonymous record `__pia_tupleN` whose fields are `_0`,
  // `_1`, ... (ADR 0112): IRGen defines the generic record, and every later
  // stage sees a record.
  static std::string tupleField(size_t i) { return cat("_", i); }
  static std::string tupleType(size_t n) { return cat("__pia_tuple", n); }

  [[noreturn]] void fail(std::string message) const {
    throw ParseError{loc(), std::move(message)};
  }

  Token take() {
    Token t = tok();
    if (pos_ < toks_.size() - 1) ++pos_;
    return t;
  }

  bool accept(K k) {
    if (!at(k)) return false;
    take();
    return true;
  }

  Token expect(K k, const char *what) {
    if (!at(k)) fail(std::string("expected ") + what);
    return take();
  }

  void skipSeps() {
    while (at(K::Sep)) take();
  }

  // Speculative parsing: run `f`; on a syntax error, rewind and return null.
  template <typename F>
  NodePtr attempt(F f) {
    size_t saved = pos_;
    bool savedContract = contractMode_, savedEnded = clauseEnded_;
    try {
      return f();
    } catch (const ParseError &) {
      pos_ = saved;
      contractMode_ = savedContract;
      clauseEnded_ = savedEnded;
      return nullptr;
    }
  }

  // Brackets reset the contract-clause rules: `(a = b = c)` is still an error.
  struct Bracket {
    Parser &p;
    bool contract, ended, bitOr, reads;
    explicit Bracket(Parser &p)
        : p(p), contract(p.contractMode_), ended(p.clauseEnded_),
          bitOr(p.bitOr_), reads(p.reads_) {
      p.contractMode_ = false;
      p.clauseEnded_ = false;
      p.bitOr_ = true;
      p.reads_ = true;
    }
    ~Bracket() {
      p.contractMode_ = contract;
      p.clauseEnded_ = ended;
      p.bitOr_ = bitOr;
      p.reads_ = reads;
    }
  };

  static bool canStartAtom(K k) {
    switch (k) {
      case K::Ident: case K::Int: case K::Float: case K::String: case K::True:
      case K::False: case K::QIdent: case K::Hole: case K::LParen:
      case K::LBracket: case K::LBrace: case K::LBraceAdj: case K::QuoteOpen:
      case K::SpliceIdent: case K::SpliceOpen:
        return true;
      default:
        return false;
    }
  }

  bool canStartStmt() const {
    if (canStartAtom(kind()) || atOp("-")) return true;
    switch (kind()) {
      case K::Let: case K::Match: case K::If: case K::For: case K::Spread:
      case K::While: case K::Forall: case K::Exists: case K::Assert:
      case K::Assume:
      case K::Type:
      case K::Sig:
      case K::Defer:
      case K::With:
        return true;
      default:
        return false;
    }
  }

  // ------------------------------------------------------------ items

  NodePtr item() {
    switch (kind()) {
      case K::Let:
        if (kind(1) == K::Meta && kind(2) == K::Operator) return metaOperator();
        if (kind(1) == K::LParen) break;  // a function literal: an expression
        // `let adapter name : C t = struct ... end` (ADR 0034); `adapter`
        // is not a keyword.
        if (kind(1) == K::Ident && tok(1).text == "adapter" &&
            kind(2) == K::Ident && kind(3) == K::Colon)
          return adapterItem();
        // `let theory T = sig ... end` (ADR 0036); `theory`, `sort` and
        // `axiom` are keywords only between `let` and a name.
        if (kind(1) == K::Ident && tok(1).text == "theory" &&
            kind(2) == K::Ident)
          return theoryItem();
        // `let model m : T = struct ... end` (ADR 0036).
        if (kind(1) == K::Ident && tok(1).text == "model" &&
            kind(2) == K::Ident && kind(3) == K::Colon)
          return modelItem();
        if (kind(1) == K::Ident &&
            (tok(1).text == "sort" || tok(1).text == "axiom") &&
            kind(2) == K::Ident)
          fail(cat("'", std::string(tok(1).text),
                   "' declares part of a theory, "
                   "so it belongs inside 'let theory T = sig ... end'"));
        return let(/*allowItem=*/true, /*allowIn=*/false);
      case K::Interface:
        return interfaceItem();
      case K::Module:
        return moduleItem();
      // `@trusted` on a line of its own marks the whole file (ADR 0036).
      case K::Attr: {
        if (tok().text == "@refutable")
          return refutable();
        auto n = makeNode(N::FileAttr, loc(),
                          std::string(tok().text.substr(1)));
        take();
        // `@test item` holds the item, which only test mode keeps (ADR
        // 0093); piac's applyTestItems removes the marker before anything
        // else sees it.
        // `@comptime item`, only in an interface artifact, holds a
        // definition that importers compile for compile-time calls (ADR
        // 0097).
        if ((n->text == "test" || n->text == "comptime") && !at(K::Eof))
          n->add(item());
        // `@source "file" "positions"`, only in an interface artifact, says
        // where the definition after it was written (#928).
        // `@imports "M.I" ...` lists the interfaces its module imports
        // (#1383).
        if (n->text == "source" || n->text == "imports")
          while (at(K::String)) {
            n->add(makeNode(N::StringLit, loc(), std::string(tok().text)));
            take();
          }
        return n;
      }
      case K::Import: {
        auto n = makeNode(N::Import, loc());
        take();
        n->text = path();
        // `import M.I as X` names the module X here, and `{ a, b }` also
        // brings a and b in unqualified (ADR 0039).
        if (at(K::As)) {
          SourceLoc l = loc();
          take();
          n->add(makeNode(N::Name, l,
                          std::string(expect(K::Ident, "a local module name")
                                          .text)))
              ->flags = "as";
        }
        if (at(K::LBrace) || at(K::LBraceAdj)) {
          take();
          while (!at(K::RBrace)) {
            SourceLoc l = loc();
            n->add(makeNode(N::Name, l,
                            std::string(expect(K::Ident, "a name to import")
                                            .text)));
            if (!accept(K::Comma)) break;
          }
          expect(K::RBrace, "'}'");
        }
        // `import M trusting` accepts every trusted axiom of the theories M
        // exports (ADR 0036); `trusting` is a keyword only here.
        if (at(K::Ident) && text() == "trusting") {
          take();
          n->flags = "trusting";
        }
        return n;
      }
      default:
        break;
    }
    auto n = makeNode(N::ExprItem, loc());
    // In a file, a top-level expression can only be a metaprogram's
    // invocation. A REPL cell can be any expression, such as `1 + 2`.
    n->add(expressionItems_ ? seq() : application());
    return n;
  }

  // `@refutable let lemma f params : unit requires ... ensures p = ()`: what
  // the axioms must not imply (ADR 0102, section 3).
  NodePtr refutable() {
    take(); // @refutable
    skipSeps();
    if (!at(K::Let) || kind(1) != K::Lemma)
      fail("'@refutable' marks a lemma, '@refutable let lemma name ...'");
    NodePtr n = let(/*allowItem=*/true, /*allowIn=*/false);
    size_t claims = 0;
    for (const NodePtr &c : n->kids[2]->kids)
      claims += c->kind == N::Ensures;
    if (claims != 1)
      diags_.error(n->loc, "a '@refutable' lemma has one 'ensures', the claim "
                           "that must not follow from the axioms");
    if (n->kids[3]->kind != N::Unit)
      diags_.error(n->loc, "a '@refutable' lemma has no proof, since what "
                           "shows it is a model where its claim is false: "
                           "end it with '= ()'");
    n->flags += " refutable";
    return n;
  }

  std::string path() {
    std::string p(expect(K::Ident, "a module path").text);
    while (at(K::Dot) && kind(1) == K::Ident) {
      take();
      p += ".";
      p += take().text;
    }
    return p;
  }

  // `let theory T = sig item* end`. An item is `let sort s [= t]`, an
  // abstract `let spec f : (a : t) -> r` with no body, a spec function, a
  // `let axiom name params requires ... ensures ...` (no body) or a lemma.
  NodePtr theoryItem() {
    auto n = makeNode(N::Theory, loc());
    take();  // let
    take();  // theory
    if (!at(K::Ident) && !at(K::SpliceIdent)) fail("expected a theory name");
    n->text = std::string(take().text);
    // `let theory T @solver(nlsat) = ...`: how Z3 solves its goals.
    NodePtr theoryAttrs;
    if (at(K::Attr) || at(K::AttrOpen)) {
      theoryAttrs = attrs();
      for (const NodePtr &a : theoryAttrs->kids)
        if (a->text != "solver" && !allowsTrivialModel(*a))
          diags_.error(a->loc, cat("a theory takes only @solver and "
                                   "@allow(trivial_model), not @",
                                   a->text));
    }
    expect(K::Eq, "'='");
    // `let theory Assoc = let (k : type where Eq k) (v : type) => sig ...
    // end`: a theory over types (#1404). Its parameters lead the theory's
    // kids, and the theory pass makes every member generic in them.
    NodePtr typeParams;
    if (at(K::Let) && kind(1) == K::LParen) {
      take();
      typeParams = params();
      for (const NodePtr &p : typeParams->kids)
        if (p->kind != N::Param || p->kids.empty() ||
            p->kids[0]->kids.size() < 2 ||
            p->kids[0]->kids[1]->kind != N::TypeKind)
          diags_.error(p->loc, "a theory's parameters are types, as in "
                               "'(k : type)'");
      expect(K::FatArrow, "'=>' after the theory's parameters");
      if (!at(K::Sig))
        fail("expected 'sig' after the theory's parameters");
    }
    // `let theory Conn = machine ...`: a metaprogram builds it (step 5).
    // Its attributes stay beside the call, for the theory it builds.
    if (!at(K::Sig)) {
      n->flags = "call";
      n->add(application());
      if (theoryAttrs) n->add(std::move(theoryAttrs));
      return n;
    }
    expect(K::Sig, "'sig'");
    if (typeParams) {
      n->flags = "generic";
      n->add(std::move(typeParams));
    }
    skipSeps();
    while (!at(K::End)) {
      if (NodePtr sp = memberSplice()) {
        n->add(std::move(sp));
        skipSeps();
        continue;
      }
      if (at(K::Attr) && tok().text == "@refutable") {
        n->add(refutable());
        skipSeps();
        continue;
      }
      if (!at(K::Let)) fail("expected 'let' or 'end' in a theory");
      if (atSide()) {
        n->add(side());
      } else if (kind(1) == K::Ident && tok(1).text == "sort" &&
                 (kind(2) == K::Ident || kind(2) == K::SpliceIdent)) {
        auto sort = makeNode(N::SortItem, loc());
        take();
        take();
        sort->text = std::string(take().text);
        if (accept(K::Eq)) sort->add(type());
        n->add(std::move(sort));
      } else if (kind(1) == K::Ident && tok(1).text == "axiom" &&
                 (kind(2) == K::Ident || kind(2) == K::SpliceIdent)) {
        n->add(let(true, false, Bodyless::Axiom));
      } else if (kind(1) == K::Spec) {
        n->add(let(true, false, Bodyless::Abstract));
      } else {
        n->add(let(true, false));
      }
      skipSeps();
    }
    take();
    if (theoryAttrs) applyTheoryAttrs(*n, *theoryAttrs);
    return n;
  }

  // What `let model m : T @reference` or `@allow(unpinned_model)` marks
  // (ADR 0102, section 4).
  void modelMarks(Node &model, const Node *marks) {
    if (!marks)
      return;
    bool lean = model.flags == "lean";
    for (const NodePtr &a : marks->kids) {
      bool allow = a->text == "allow" && a->kids.size() == 1 &&
                   a->kids[0]->text == "unpinned_model";
      if (allow && lean)
        model.flags += " allow_unpinned_model";
      else if (a->text == "reference" && !lean && a->kids.empty())
        model.flags += model.flags.empty() ? "reference" : " reference";
      else
        diags_.error(a->loc,
                     lean ? "a model in Lean takes only "
                            "@allow(unpinned_model): its pinned terms say "
                            "what the theory means"
                          : "a model takes only @reference");
    }
  }

  // `let model m : T = struct item* end`: a sort for each of T's sorts,
  // `let sort s = t`, and a spec function with a body for each of its
  // abstract functions.
  NodePtr modelItem() {
    auto n = makeNode(N::Model, loc());
    take();  // let
    take();  // model
    n->text = std::string(take().text);
    expect(K::Colon, "':'");
    SourceLoc theoryAt = loc();
    n->add(makeNode(N::TypeName, theoryAt,
                    std::string(expect(K::Ident, "a theory").text)));
    NodePtr marks;
    if (at(K::Attr) || at(K::AttrOpen))
      marks = attrs();
    expect(K::Eq, "'='");
    // `= by lean Name`: a model given in Lean (ADR 0061, section 2), whose
    // sorts and functions are Lean's, so the theory means what Lean's do.
    if (at(K::Ident) && text() == "by" && kind(1) == K::Ident &&
        tok(1).text == "lean") {
      SourceLoc at = loc();
      take(); // by
      take(); // lean
      n->flags = "lean";
      n->add(makeNode(N::ByLean, at, path()));
      // `with rsin = "Real.sin", rcos = "Real.cos"`: the Lean terms that
      // the theory's sorts and functions are (ADR 0102, section 4).
      if (tok().kind == K::With) {
        do {
          take(); // with, or a comma
          auto pin = makeNode(N::NamedArg, loc(),
                              std::string(expect(K::Ident, "the sort or "
                                                           "function a Lean "
                                                           "term gives")
                                              .text));
          expect(K::Eq, "'=' and a Lean term, as in 'rsin = \"Real.sin\"'");
          pin->add(makeNode(N::StringLit, loc(),
                            escapedSpelling(expect(K::String, "a Lean term in "
                                                              "quotes")
                                                .text)));
          n->kids[1]->add(std::move(pin));
        } while (tok().kind == K::Comma);
      }
      modelMarks(*n, marks.get());
      return n;
    }
    modelMarks(*n, marks.get());
    expect(K::Struct, "'struct'");
    skipSeps();
    while (!at(K::End)) {
      if (NodePtr sp = memberSplice()) {
        n->add(std::move(sp));
        skipSeps();
        continue;
      }
      if (!at(K::Let)) fail("expected 'let' or 'end' in a model");
      if (kind(1) == K::Ident && tok(1).text == "sort" &&
                 (kind(2) == K::Ident || kind(2) == K::SpliceIdent)) {
        auto sort = makeNode(N::SortItem, loc());
        take();
        take();
        sort->text = std::string(take().text);
        expect(K::Eq, "'=' and the type the sort is, as in 'let sort s = u8'");
        sort->add(type());
        // `let sort s = t @witness(e)`: a value of t that shows the sort
        // is inhabited (ADR 0102, section 1).
        if (at(K::Attr) || at(K::AttrOpen))
          sort->add(attrs());
        n->add(std::move(sort));
      } else {
        n->add(let(true, false));
      }
      skipSeps();
    }
    take();
    return n;
  }

  // In a quote, `$xs` or `$(e)` in a theory's or model's body splices a
  // list of members.
  NodePtr memberSplice() {
    SourceLoc start = loc();
    if (at(K::SpliceIdent)) {
      auto n = makeNode(N::Splice, start, text());
      take();
      return n;
    }
    if (at(K::SpliceOpen)) {
      take();
      Bracket b(*this);
      auto n = makeNode(N::Splice, start);
      n->add(seq());
      expect(K::RParen, "')'");
      return n;
    }
    return nullptr;
  }

  // An item in a quote: a theory, a model, or a definition.
  NodePtr quotedItem(bool allowIn) {
    if (kind(1) == K::Ident && tok(1).text == "theory" &&
        (kind(2) == K::Ident || kind(2) == K::SpliceIdent))
      return theoryItem();
    if (kind(1) == K::Ident && tok(1).text == "model" &&
        (kind(2) == K::Ident || kind(2) == K::SpliceIdent) && kind(3) == K::Colon)
      return modelItem();
    if (kind(1) == K::Ident && (tok(1).text == "sort" || tok(1).text == "axiom") &&
        (kind(2) == K::Ident || kind(2) == K::SpliceIdent))
      return theoryMember();
    if (kind(1) == K::Spec && (kind(2) == K::Ident || kind(2) == K::SpliceIdent) &&
        kind(3) == K::Colon)
      return theoryMember();
    return let(/*allowItem=*/true, allowIn);
  }

  // `let side sender @many = send, close`: who may take which steps of the
  // state that a theory describes (ADR 0144, section 4).
  bool atSide() const {
    return kind(1) == K::Ident && tok(1).text == "side" && kind(2) == K::Ident;
  }

  NodePtr side() {
    auto n = makeNode(N::SideItem, loc());
    take();
    take();
    n->text = std::string(take().text);
    if (at(K::Attr)) {
      if (tok().text != "@many")
        fail("a side takes no mark but '@many', for one that any number may "
             "hold");
      take();
      n->flags = "many";
    }
    expect(K::Eq, "'=' and the steps of the side, as in 'let side sender = "
                  "send'");
    do {
      if (!at(K::Ident))
        fail("expected the name of a step of the theory");
      n->add(makeNode(N::Name, loc(), std::string(take().text)));
    } while (accept(K::Comma));
    return n;
  }

  // One member of a theory, as in theoryItem.
  NodePtr theoryMember() {
    if (atSide())
      return side();
    if (kind(1) == K::Ident && tok(1).text == "sort") {
      auto sort = makeNode(N::SortItem, loc());
      take();
      take();
      sort->text = std::string(take().text);
      if (accept(K::Eq)) sort->add(type());
      return sort;
    }
    if (kind(1) == K::Ident && tok(1).text == "axiom")
      return let(true, false, Bodyless::Axiom);
    return let(true, false, Bodyless::Abstract);
  }

  // A definition with no body: an abstract spec function, `let spec f :
  // (a : t) -> r`, or an axiom, whose contracts are all it says.
  enum class Bodyless { No, Abstract, Axiom };

  // `let [rec] [spec|lemma] [meta] name params [: annot attrs] contracts = body [in body]`
  NodePtr let(bool allowItem, bool allowIn, Bodyless bodyless = Bodyless::No) {
    SourceLoc start = loc();
    expect(K::Let, "'let'");
    std::string flags;
    if (bodyless == Bodyless::Axiom) {
      take();  // axiom
      flags = "axiom";
    }
    if (accept(K::Rec)) flags = "rec";
    if (accept(K::Spec)) flags += flags.empty() ? "spec" : " spec";
    else if (accept(K::Lemma)) flags += flags.empty() ? "lemma" : " lemma";
    if (accept(K::Meta)) flags += flags.empty() ? "meta" : " meta";
    if (!at(K::Ident) && !at(K::SpliceIdent)) fail("expected a name after 'let'");
    auto n = makeNode(N::LetItem, start, text());
    n->flags = flags;
    take();
    // `let node.count : mutable u32 = 0`: a static, state that belongs to
    // the type `node` (ADR 0120, section 2). Only an item can be one.
    if (allowItem && !allowIn && flags.empty() && at(K::Dot) &&
        kind(1) == K::Ident) {
      take(); // .
      n->text += cat(".", text());
      take();
    }
    n->add(params());
    std::vector<std::pair<std::string, NodePtr>> patterns;
    patterns.swap(paramPatterns_);
    n->add(retAnnot());
    Node *contracts = n->add(makeNode(N::Contracts, loc()));
    while (atContract()) contracts->add(contract());
    const bool named = allowItem && !allowIn && flags.empty() && nameState(*n);
    bindResultNames(*n->kids[1], *contracts);
    bindParamPieces(patterns, *contracts);
    // `with f, g`: reveal opaque spec functions in the body (ADR 0063).
    if (at(K::With))
      contracts->add(reveal(/*clause=*/true));

    // `yield e` suspends the body of a function that returns `gen t`, and is
    // a name everywhere else, a function local to that body included (#77).
    bool outer = generator_;
    generator_ = returnsGen(*n->kids[1]);
    struct Leave {
      bool &now, was;
      ~Leave() { now = was; }
    } leave{generator_, outer};

    NodePtr body;
    if (hasEmbedAttr(*n->kids[1])) {
      if (bodyless != Bodyless::No)
        fail("@embed is not allowed inside a theory or model");
      if (!allowItem || at(K::In))
        fail("@embed is only allowed on top-level 'let' bindings");
      if (at(K::Eq))
        fail("an @embed binding cannot have a '= ...' body");
      n->add(makeNode(N::None, loc()));
      return n;
    }
    if (bodyless == Bodyless::Axiom) {
      // An axiom has no body, so its last clause is never split at `=`.
      n->add(makeNode(N::None, loc()));
      return n;
    }
    if (bodyless == Bodyless::Abstract && !at(K::Eq)) {
      n->flags += " abstract";
      n->add(makeNode(N::None, loc()));
      return n;
    }
    if (accept(K::Eq)) {
      // `= by lean Name`: a lemma proved in Lean (ADR 0061). `by` and `lean`
      // are names elsewhere, so they are a body form only here.
      if (flags.find("lemma") != std::string::npos && at(K::Ident) &&
          text() == "by" && kind(1) == K::Ident && tok(1).text == "lean") {
        SourceLoc at = loc();
        take(); // by
        take(); // lean
        n->add(makeNode(N::ByLean, at, path()));
        return n;
      }
      body = seq();
    } else {
      body = splitBodyFromContract(*contracts);
      if (!body) fail("expected '=' and a definition");
    }
    body = withHandle(std::move(body));
    for (auto it = patterns.rbegin(); it != patterns.rend(); ++it)
      body = takeApart(it->first, std::move(it->second), std::move(body));
    // Every name's state starts as the one value.
    if (named) {
      auto fill = makeNode(N::Apply, body->loc);
      fill->add(makeNode(N::Name, body->loc, kNamesFill));
      fill->add(std::move(body));
      body = std::move(fill);
    }
    n->add(std::move(body));

    if (allowIn && accept(K::In)) {
      generator_ = outer; // what follows `in` is the outer body's
      n->kind = N::LetIn;
      arrowLetContracts(*n);
      n->add(seq());
    } else if (!allowItem) {
      fail("expected 'in'");
    }
    return n;
  }

  // The name of a parameter taken apart by `pat`, at `position`: `x0_y0`
  // for `(x0, y0)`; a pattern of fewer than two names is named by its
  // position, `p1`, so the name is not one it binds.
  static std::string patternParamName(const Node &pat, size_t position) {
    std::vector<std::string> names;
    binders(pat, names);
    if (names.size() < 2)
      return cat("p", position);
    std::string name;
    for (const std::string &b : names)
      name += (name.empty() ? "" : "_") + b;
    return name;
  }

  // The names a pattern binds, in order.
  static void binders(const Node &p, std::vector<std::string> &out) {
    if (p.kind == N::PVar) {
      if (p.text != "_")
        out.push_back(p.text);
      return;
    }
    if (p.kind == N::PField && (p.kids.empty() || p.kids[0]->kind == N::None)) {
      out.push_back(p.text);
      return;
    }
    for (const NodePtr &k : p.kids)
      binders(*k, out);
  }

  // Each name a pattern binds, with the field path it reads.
  static void paths(const Node &p, std::vector<std::string> path,
                    std::map<std::string, std::vector<std::string>> &out) {
    if (p.kind == N::PVar) {
      if (p.text != "_")
        out[p.text] = path;
      return;
    }
    if (p.kind == N::PTyped) {
      paths(*p.kids[0], path, out);
      return;
    }
    if (p.kind != N::PRecord)
      return;
    for (const NodePtr &f : p.kids) {
      std::vector<std::string> sub = path;
      sub.push_back(f->text);
      if (f->kids.empty() || f->kids[0]->kind == N::None)
        out[f->text] = sub;
      else
        paths(*f->kids[0], sub, out);
    }
  }

  // A function's contracts may name the pieces of a parameter taken apart
  // by a pattern: `x0` there is `x0_y0._0`.
  static void
  bindParamPieces(const std::vector<std::pair<std::string, NodePtr>> &patterns,
                  Node &contracts) {
    for (const auto &[param, pat] : patterns) {
      std::map<std::string, std::vector<std::string>> pieces;
      paths(*pat, {}, pieces);
      for (NodePtr &c : contracts.kids)
        for (NodePtr &k : c->kids)
          renamePieces(k, param, pieces);
    }
  }

  static void
  renamePieces(NodePtr &n, const std::string &param,
               const std::map<std::string, std::vector<std::string>> &pieces) {
    if (n->kind == N::Name && n->flags.empty()) {
      auto it = pieces.find(n->text);
      if (it != pieces.end()) {
        NodePtr e = makeNode(N::Name, n->loc, param);
        for (const std::string &f : it->second) {
          auto fld = makeNode(N::Field, n->loc, f);
          fld->add(std::move(e));
          e = std::move(fld);
        }
        n = std::move(e);
        return;
      }
    }
    for (NodePtr &k : n->kids)
      renamePieces(k, param, pieces);
  }

  // `let p = name in body`, as `match name with | p -> body`.
  static NodePtr takeApart(const std::string &name, NodePtr pat, NodePtr body) {
    auto m = makeNode(N::Match, pat->loc);
    m->flags = "let";
    m->add(makeNode(N::Name, pat->loc, name));
    auto arm = makeNode(N::Arm, pat->loc);
    arm->add(std::move(pat));
    arm->add(std::move(body));
    m->add(std::move(arm));
    return m;
  }

  // `: (q : u32, r : u32)` names a tuple result's elements for the
  // function's own contracts (ADR 0112, section 3): `r` there is
  // `result._1`. The names are not part of the type.
  static void bindResultNames(const Node &ret, Node &contracts) {
    if (ret.kind != N::RetAnnot || ret.kids.empty() ||
        ret.kids[0]->kind != N::Annot || ret.kids[0]->kids.size() < 2)
      return;
    const Node &t = *ret.kids[0]->kids[1];
    if (t.kind != N::TypeApp || t.flags.rfind("names:", 0) != 0)
      return;
    std::map<std::string, std::string> fields;
    std::string list = t.flags.substr(6);
    size_t i = 0, from = 0;
    for (;;) {
      size_t comma = list.find(',', from);
      std::string name = list.substr(
          from, comma == std::string::npos ? std::string::npos : comma - from);
      if (!name.empty())
        fields[name] = tupleField(i);
      ++i;
      if (comma == std::string::npos)
        break;
      from = comma + 1;
    }
    for (NodePtr &c : contracts.kids)
      if (c->kind == N::Ensures || c->kind == N::Costs)
        for (NodePtr &k : c->kids)
          renameResults(k, fields);
  }

  static void renameResults(NodePtr &n,
                            const std::map<std::string, std::string> &fields) {
    if (n->kind == N::Name && n->flags.empty()) {
      auto it = fields.find(n->text);
      if (it != fields.end()) {
        auto f = makeNode(N::Field, n->loc, it->second);
        f->add(makeNode(N::Name, n->loc, "result"));
        n = std::move(f);
        return;
      }
    }
    for (NodePtr &k : n->kids)
      renameResults(k, fields);
  }

  // The longest-predicate rule (ADR 0019): `requires sorted xs = g xs` with no
  // later `=` reads as the predicate `sorted xs` and the body `g xs`. Split at
  // the last `=` on the right spine of the final clause. A `decreases`
  // measure is an integer, so `decreases n = f (n - 1)` splits the same way.
  // A quantifier and an `if` run as far right as they can, so the spine goes
  // through a quantifier's body and an `else` (#2222). It ends at
  // parentheses: the `=` in `ensures (a = b)` is the predicate's.
  NodePtr splitBodyFromContract(Node &contracts) {
    if (contracts.kids.empty()) return nullptr;
    Node &clause = *contracts.kids.back();
    NodePtr *slot = &clause.kids[0];
    auto inParens = [&](const Node &n) {
      return parenEnd_ == pos_ && parenExpr_ == &n;
    };
    while (!inParens(**slot) &&
           ((*slot)->kind == N::Quantifier || (*slot)->kind == N::If ||
            ((*slot)->kind == N::Binary && (*slot)->text != "=" &&
             operatorInfo((*slot)->text).level < 40)))
      slot = &(*slot)->kids.back();
    if (inParens(**slot))
      return nullptr;
    if ((*slot)->kind != N::Binary || (*slot)->text != "=") return nullptr;
    NodePtr eq = std::move(*slot);
    *slot = std::move(eq->kids[0]);
    NodePtr body = std::move(eq->kids[1]);
    if (accept(K::Semi) && canStartStmt()) {
      auto s = makeNode(N::Sequence, body->loc);
      s->add(std::move(body));
      s->add(seq());
      return s;
    }
    return body;
  }

  NodePtr params() {
    auto ps = makeNode(N::Params, loc());
    for (;;) {
      if (at(K::Ident) || at(K::SpliceIdent)) {
        ps->add(makeNode(N::Param, loc(), text()));
        take();
      } else if (at(K::LParen) && kind(1) == K::RParen) {
        ps->add(makeNode(N::ParamUnit, loc()));
        take();
        take();
      } else if (at(K::LParen) && kind(1) == K::Hole && kind(2) == K::RParen) {
        ps->add(makeNode(N::ParamHole, loc()));
        take();
        take();
        take();
      } else if (at(K::LParen) &&
                 (kind(1) == K::Ident || kind(1) == K::SpliceIdent) &&
                 kind(2) == K::Colon) {
        take();
        auto p = makeNode(N::Param, loc(), text());
        take();
        take();
        p->add(annot());
        paramContracts(*p);
        expect(K::RParen, "')' after the parameter's type");
        ps->add(std::move(p));
      } else if (at(K::LParen) &&
                 (kind(1) == K::LParen || kind(1) == K::LBrace ||
                  kind(1) == K::LBraceAdj)) {
        // `((x, y) : (f32, f32))`: a parameter taken apart by a pattern
        // (ADR 0112, section 2). The parameter is named after its
        // pieces, and `let` takes it apart at the top of the body.
        take();
        SourceLoc at = loc();
        NodePtr pat = patternAtom();
        checkIrrefutable(*pat);
        expect(K::Colon, "':' and the parameter's type after its pattern");
        std::string name = patternParamName(*pat, ps->kids.size());
        auto p = makeNode(N::Param, at, name);
        p->add(annot());
        expect(K::RParen, "')' after the parameter's type");
        ps->add(std::move(p));
        paramPatterns_.emplace_back(name, std::move(pat));
      } else if (atKeepsParam()) {
        // `(@keeps m : inout mutable t)`: the callee proves that every loan
        // taken from the argument survives the call (ADR 0103).
        take();
        take(); // @keeps
        auto p = makeNode(N::Param, loc(), text());
        p->flags = "keeps";
        take();
        take();
        p->add(annot());
        expect(K::RParen, "')' after the parameter's type");
        ps->add(std::move(p));
      } else if (atSpecParam()) {
        // `(spec ref : inout [u8; 4096])`: a spec parameter (ADR 0058),
        // which callers and the callee share as spec state.
        take();
        take(); // spec
        auto p = makeNode(N::Param, loc(), text());
        p->flags = "spec";
        take();
        take();
        p->add(annot());
        expect(K::RParen, "')' after the parameter's type");
        ps->add(std::move(p));
      } else {
        return ps;
      }
    }
  }

  // `(f : (x : u8) -> u8 requires x < 255 ensures result > x)`: a
  // function type's contracts (ADR 0044), on its innermost arrow. A record
  // field's annotation is its first child too.
  void paramContracts(Node &p) {
    if (p.kids[0]->kids[1]->kind != N::ArrowType || !atContract())
      return;
    Node *arrow = p.kids[0]->kids[1].get();
    while (arrow->kids[1]->kind == N::ArrowType)
      arrow = arrow->kids[1].get();
    Node *cs = arrow->add(makeNode(N::Contracts, loc()));
    while (atContract())
      cs->add(contract());
  }

  // `let h : (x : u8) -> u8 requires x < 100 = succ in ...`: a local of a
  // function type holds a function reference (ADR 0071), and a value has no
  // contracts of its own, so the clauses after the arrow are the arrow's.
  void arrowLetContracts(Node &let) {
    Node &params = *let.kids[0];
    Node &ret = *let.kids[1];
    Node &contracts = *let.kids[2];
    if (!params.kids.empty() || contracts.kids.empty() ||
        ret.kind != N::RetAnnot || ret.kids[0]->kind != N::Annot ||
        ret.kids[0]->kids[1]->kind != N::ArrowType)
      return;
    Node *arrow = ret.kids[0]->kids[1].get();
    while (arrow->kids[1]->kind == N::ArrowType)
      arrow = arrow->kids[1].get();
    if (arrow->kids.size() > 2)
      return;
    Node *cs = arrow->add(makeNode(N::Contracts, contracts.loc));
    for (NodePtr &c : contracts.kids)
      if (c->kind != N::Reveal)
        cs->add(std::move(c));
    contracts.kids.erase(std::remove_if(contracts.kids.begin(),
                                        contracts.kids.end(),
                                        [](const NodePtr &c) { return !c; }),
                         contracts.kids.end());
  }

  // `(spec name :`, which opens a spec parameter (ADR 0058). `spec` is not
  // a keyword here, so a parameter may still be named `spec`.
  // `(@keeps name :`, a parameter whose loans survive the call (ADR 0103).
  bool atKeepsParam() const {
    return at(K::LParen) && kind(1) == K::Attr && tok(1).text == "@keeps" &&
           (kind(2) == K::Ident || kind(2) == K::SpliceIdent) &&
           kind(3) == K::Colon;
  }

  // `(id : int) : fixed`, after the name of an interface's entry.
  bool atNamedState() const {
    return at(K::LParen) && kind(1) == K::Ident && kind(2) == K::Colon &&
           kind(3) == K::Ident && kind(4) == K::RParen && kind(5) == K::Colon;
  }

  bool atSpecParam() const {
    return at(K::LParen) && kind(1) == K::Ident && tok(1).text == "spec" &&
           (kind(2) == K::Ident || kind(2) == K::SpliceIdent) &&
           kind(3) == K::Colon;
  }

  NodePtr retAnnot() {
    if (!at(K::Colon) && !at(K::Attr) && !at(K::AttrOpen))
      return makeNode(N::None, loc());
    auto r = makeNode(N::RetAnnot, loc());
    if (accept(K::Colon))
      r->add(annot());
    else
      r->add(makeNode(N::None, loc()));
    r->add(attrs());
    return r;
  }

  // `invariant` is a contract of a state (ADR 0031); loops read their own.
  bool atContract() const {
    return at(K::Requires) || at(K::Ensures) || at(K::Decreases) ||
           at(K::Invariant) || at(K::Reads) || atCosts() || atTells();
  }

  // `costs c <= e` (ADR 0062). `costs` is a keyword only here, before a
  // name and `<=`, so it takes no name away from code.
  bool atCosts() const {
    return at(K::Ident) && tok().text == "costs" && kind(1) == K::Ident &&
           kind(2) == K::Op && tok(2).text == "<=";
  }

  // `tells e` (ADR 0104). `tells` is a keyword only here, after a complete
  // type or clause and before an expression, so it takes no name away from
  // code either.
  bool atTells() const {
    return at(K::Ident) && tok().text == "tells" &&
           (canStartAtom(kind(1)) || kind(1) == K::Forall ||
            kind(1) == K::Exists || kind(1) == K::If);
  }

  NodePtr contract() {
    if (atCosts()) {
      auto c = makeNode(N::Costs, loc());
      take(); // costs
      c->text = std::string(take().text);
      take(); // <=
      bool savedContract = contractMode_, savedEnded = clauseEnded_;
      contractMode_ = true;
      clauseEnded_ = false;
      c->add(stmt());
      contractMode_ = savedContract;
      clauseEnded_ = savedEnded;
      return c;
    }
    N k = at(K::Requires)    ? N::Requires
          : at(K::Ensures)   ? N::Ensures
          : at(K::Invariant) ? N::Invariant
          : at(K::Reads)     ? N::Reads
          : atTells()        ? N::Tells
                             : N::Decreases;
    auto c = makeNode(k, loc());
    take();
    bool savedContract = contractMode_, savedEnded = clauseEnded_;
    contractMode_ = true;
    clauseEnded_ = false;
    c->add(stmt());
    // `reads xs.[c] where owner.[c] = v` (ADR 0060, section 3).
    if (k == N::Reads && accept(K::Where)) {
      clauseEnded_ = false;
      c->add(stmt());
    }
    contractMode_ = savedContract;
    clauseEnded_ = savedEnded;
    return c;
  }

  NodePtr metaOperator() {
    auto n = makeNode(N::MetaOperator, loc());
    take();  // let
    take();  // meta
    take();  // operator
    expect(K::LParen, "'(' before the operator");
    if (!at(K::Op) && !at(K::Eq) && !at(K::Bar)) fail("expected an operator");
    n->text = text();
    take();
    expect(K::RParen, "')' after the operator");
    if (accept(K::Colon)) {
      auto f = makeNode(N::Fixity, loc());
      std::string prec(expect(K::Ident, "'prec'").text);
      if (prec != "prec") fail("expected 'prec'");
      if (!at(K::Int) && !at(K::Float)) fail("expected a precedence level");
      std::string level(take().text);
      int tenths = parseLevel(level);
      if (tenths < 10)
        fail("a precedence level is a number from 1 to 99 with at most one "
             "decimal place, such as 6 or 6.5");
      std::string assoc(expect(K::Ident, "'left', 'right' or 'none'").text);
      if (assoc != "left" && assoc != "right" && assoc != "none")
        fail("expected 'left', 'right' or 'none'");
      f->text = cat("prec ", level, " ", assoc);
      n->add(std::move(f));
    } else {
      n->add(makeNode(N::None, loc()));
    }
    if (accept(K::For))
      n->add(type());
    else
      n->add(makeNode(N::None, loc()));
    expect(K::Eq, "'='");
    n->add(seq());
    return n;
  }

  NodePtr interfaceItem() {
    auto n = makeNode(N::Interface, loc());
    take();
    n->text = std::string(expect(K::Ident, "an interface name").text);
    n->add(attrs());  // `interface I @abi(c) = sig` (ADR 0039)
    expect(K::Eq, "'='");
    expect(K::Sig, "'sig'");
    sigItems(*n, /*isConcept=*/false);
    return n;
  }

  // `sig ... end` as a value: the body of a concept (ADR 0034).
  NodePtr sigValue() {
    auto n = makeNode(N::Sig, loc());
    expect(K::Sig, "'sig'");
    sigItems(*n, /*isConcept=*/true);
    return n;
  }

  // The items of a signature up to and including its `end`. A concept's
  // signature may also `include` another concept and state laws as
  // `let lemma name params ensures ...`.
  void sigItems(Node &n, bool isConcept) {
    while (!at(K::End)) {
      if (at(K::Hole)) {
        n.add(makeNode(N::Hole, loc()));
        take();
        continue;
      }
      SourceLoc start = loc();
      if (isConcept && at(K::Ident) && text() == "include") {
        take();
        // `include (C a b)`: parentheses end the arguments, so another
        // `include` can follow it; without them they run to the next `let`.
        bool paren = accept(K::LParen);
        NodePtr t = type();
        if (paren)
          expect(K::RParen, "')' after the included concept");
        auto inc = makeNode(N::SigInclude, start);
        if (t->kind == N::TypeApp) {
          inc->text = t->kids[0]->text;
          for (size_t i = 1; i < t->kids.size(); ++i)
            inc->add(std::move(t->kids[i]));
        } else if (t->kind == N::TypeName) {
          inc->text = t->text;
        } else {
          fail("expected a concept after 'include'");
        }
        n.add(std::move(inc));
        continue;
      }
      expect(K::Let, isConcept ? "'let', 'include' or 'end' in a concept"
                             : "'let' or 'end' in a signature");
      if (isConcept && accept(K::Lemma)) {
        auto law = makeNode(N::SigLemma, start,
                            std::string(expect(K::Ident, "a law's name").text));
        law->add(params());
        if (!paramPatterns_.empty())
          fail("a law's parameters are names; take them apart in its body");
        Node *cs = law->add(makeNode(N::Contracts, loc()));
        while (atContract()) cs->add(contract());
        n.add(std::move(law));
        continue;
      }
      // `let theory T` lists a theory, which an interface exports with its
      // declaration but not its model (ADR 0088). In an artifact it carries
      // its status, `@modelled` or `@trusted`.
      if (!isConcept && at(K::Ident) && text() == "theory" &&
          kind(1) == K::Ident) {
        take();
        auto th = makeNode(N::SigTheory, start, std::string(take().text));
        th->add(attrs());
        n.add(std::move(th));
        continue;
      }
      // `let meta C : concept` lists a concept, which an interface exports
      // with its definition (ADR 0039).
      bool meta = !isConcept && accept(K::Meta);
      // `let spec f : ...` lists a spec function, which is exported with
      // its definition, since importers reason with its body (ADR 0039).
      // In a concept it is a requirement only contracts call, a model
      // function such as a view's `rest_len`: a box over the concept knows
      // it as its theory's and gives it no entry (ADR 0105, section 5).
      bool spec = !meta && accept(K::Spec);
      // `let lemma f : ...` lists a lemma, which is proved once in its
      // module, and which importers call as a fact: its precondition a
      // goal, its postcondition assumed (#305).
      bool lemma = !isConcept && !meta && !spec && accept(K::Lemma);
      // `let rec t = type ...` shows a recursive type (ADR 0047).
      bool rec = !isConcept && !meta && !spec && !lemma && accept(K::Rec);
      if (!at(K::Ident) && !at(K::SpliceIdent)) fail("expected a name");
      std::string name = text();
      take();
      if (meta && !at(K::Colon)) fail("expected ':' after a concept's name");
      if (spec && !at(K::Colon))
        fail("expected ':' after a spec function's name");
      if (lemma && !at(K::Colon))
        fail("expected ':' after a lemma's name");
      if (rec && !at(K::Eq))
        fail("expected '=' after a recursive type's name: an interface "
             "shows a recursive type with its definition");
      if (accept(K::Colon)) {
        auto v = makeNode(N::SigVal, start, name);
        if (meta) v->flags = "meta";
        if (spec) v->flags = "spec";
        if (lemma)
          v->flags = "lemma";
        v->add(annot());
        v->add(attrs());
        Node *cs = v->add(makeNode(N::Contracts, loc()));
        while (atContract()) cs->add(contract());
        // `let n : u32 = 4096` shows a value, which importers' proofs may
        // use (ADR 0039).
        if (!isConcept && !meta && !spec && !lemma && accept(K::Eq))
          v->add(seq());
        n.add(std::move(v));
      } else if (accept(K::Eq)) {
        auto t = makeNode(N::SigType, start, name);
        if (rec) t->flags = "rec";
        // A generic type is shown as it is defined, `let (t : type) =>
        // type ...` (ADR 0039).
        if (at(K::Let) && kind(1) == K::LParen)
          t->add(lambda(/*elemBody=*/false));
        else if (at(K::Type))
          t->add(typeValue());
        else
          // `let byte = u8`: another name for a type (ADR 0064).
          t->add(aliasValue(type()));
        n.add(std::move(t));
      } else if (!isConcept && !meta && !spec && !lemma && !rec &&
                 atNamedState()) {
        // `let line (id : int) : fixed t`.
        NodePtr ps = params();
        take(); // :
        auto v = makeNode(N::SigVal, start, name);
        v->add(annot());
        v->add(attrs());
        Node *cs = v->add(makeNode(N::Contracts, loc()));
        while (atContract())
          cs->add(contract());
        if (!namesStates(*ps, *v->kids[0], "fixed"))
          diags_.error(ps->loc, cat("'", name,
                                    "' is listed as a state with a name, "
                                    "'let ",
                                    name, " (id : int) : fixed t'"));
        else
          holdNames(*ps, *v->kids[0], *cs);
        n.add(std::move(v));
      } else if (!meta && !spec && !lemma && at(K::LParen)) {
        // `let log_map (r : region) = btree u16 u8 r`: a type alias or
        // generic type written as a function is (#1265), shown as the
        // lambda it stands for, `let log_map = let (r : region) => ...`.
        auto t = makeNode(N::SigType, start, name);
        if (rec)
          t->flags = "rec";
        auto fn = makeNode(N::Lambda, start);
        while (at(K::LParen)) {
          auto p = makeNode(N::LParam, loc());
          take();
          Bracket b(*this);
          if (!at(K::Ident))
            fail("expected a parameter's name");
          p->add(makeNode(N::PVar, loc(), std::string(take().text)));
          expect(K::Colon,
                 "':' and the parameter's kind, as in '(r : region)'");
          p->add(annot());
          expect(K::RParen, "')' after the parameter");
          fn->add(std::move(p));
        }
        expect(K::Eq, "'=' and the type it names");
        fn->add(at(K::Type) ? typeValue() : seq());
        t->add(std::move(fn));
        n.add(std::move(t));
      } else {
        fail("expected ':' or '=' after the name");
      }
    }
    take();
  }

  // `let line (id : int) : mutable t`, or `: fixed t` in an interface: a state
  // for each name (ADR 0144, section 3). It becomes one state that holds what
  // each name's does, whose invariant is of every name.
  static bool namesStates(const Node &params, const Node &annot,
                          std::string_view word) {
    if (params.kids.size() != 1 || params.kids[0]->kind != N::Param ||
        params.kids[0]->kids.empty() || annot.kind != N::Annot ||
        annot.kids[0]->text != word || !annot.kids[0]->kids.empty())
      return false;
    const Node &p = *params.kids[0]->kids[0];
    return p.kids[0]->text.empty() && p.kids[1]->kind == N::TypeName &&
           p.kids[1]->text == "int" && p.kids[1]->kids.empty();
  }

  static void holdNames(Node &params, Node &annot, Node &contracts) {
    for (NodePtr &c : contracts.kids)
      if (c->kind == N::Invariant) {
        auto all = makeNode(N::Quantifier, c->loc, "forall");
        auto b = all->add(
            makeNode(N::Binder, params.kids[0]->loc, params.kids[0]->text));
        b->add(std::move(params.kids[0]->kids[0]->kids[1]));
        all->add(std::move(c->kids[0]));
        c->kids[0] = std::move(all);
        break;
      }
    params.kids.clear();
    annot.kids[1] = namesType(std::move(annot.kids[1]));
  }

  // As holdNames, for a definition, if it is a state with a name.
  bool nameState(Node &n) {
    if (n.kids[1]->kind != N::RetAnnot ||
        n.kids[1]->kids[0]->kind != N::Annot ||
        n.kids[1]->kids[0]->kids[0]->text != "mutable")
      return false;
    // `let node.count (t : type) : mutable u32` is a static of a type.
    if (n.text.find('.') != std::string::npos)
      return false;
    if (!namesStates(*n.kids[0], *n.kids[1]->kids[0], "mutable")) {
      // One of a number that ends, or of more than one.
      static const std::set<std::string, std::less<>> numbers{
          "int", "u8", "u16", "u32", "u64", "usize", "i8", "i16", "i32", "i64"};
      for (const NodePtr &p : n.kids[0]->kids)
        if (p->kind == N::Param && !p->kids.empty() &&
            p->kids[0]->kids.size() > 1 &&
            p->kids[0]->kids[1]->kind == N::TypeName &&
            numbers.contains(p->kids[0]->kids[1]->text)) {
          diags_.error(p->loc, "the name of a state is one 'int', as in "
                               "'let line (id : int) : mutable t', which "
                               "never runs out of names");
          break;
        }
      return false;
    }
    holdNames(*n.kids[0], *n.kids[1]->kids[0], *n.kids[2]);
    return true;
  }

  NodePtr adapterItem() {
    auto n = makeNode(N::Adapter, loc());
    take();
    take();
    n->text = std::string(expect(K::Ident, "an adapter's name").text);
    expect(K::Colon, "':'");
    n->add(type());
    expect(K::Eq, "'='");
    expect(K::Struct, "'struct'");
    skipSeps();
    while (!at(K::End)) {
      n->add(item());
      skipSeps();
    }
    take();
    return n;
  }

  // `module Pixels.Core @attrs : I, J` as the first item of a file is its
  // header (ADR 0039): the rest of the file is the module's body.
  // `module M : I = struct ... end` is a module nested in the file.
  NodePtr moduleItem() {
    SourceLoc start = loc();
    bool first = firstItem_;
    firstItem_ = false;
    take();
    std::string name = path();
    NodePtr as = attrs();
    auto paths = makeNode(N::Paths, loc());
    if (accept(K::Colon)) {
      do {
        paths->add(makeNode(N::Path, loc(), path()));
      } while (accept(K::Comma));
    }
    if (!at(K::Eq)) {
      if (!first)
        diags_.error(start, "a module header must be the first item of its "
                            "file; a nested module is 'module M : I = struct "
                            "... end' (ADR 0039)");
      auto h = makeNode(N::ModuleHeader, start, name);
      h->add(std::move(as));
      h->add(std::move(paths));
      return h;
    }
    if (name.find('.') != std::string::npos)
      fail("a nested module's name is one identifier, not a path");
    if (!as->kids.empty())
      fail("attributes go on a module header, not on a nested module");
    auto n = makeNode(N::Module, start, name);
    n->add(std::move(paths));
    expect(K::Eq, "'='");
    expect(K::Struct, "'struct'");
    skipSeps();
    while (!at(K::End)) {
      n->add(item());
      skipSeps();
    }
    take();
    return n;
  }

  // ------------------------------------------------------------ types

  NodePtr modifiers() {
    auto m = makeNode(N::Modifiers, loc());
    auto addWord = [&](const char *w) {
      if (!m->text.empty()) m->text += " ";
      m->text += w;
      take();
    };
    if (at(K::Borrowed)) {
      // `borrowed(m)`, written with no space before the parenthesis: a
      // result borrowed from the parameter `m` (#70). `borrowed (t)` is
      // `borrowed` before a parenthesised type.
      bool lender = kind(1) == K::LParen &&
                    tok(1).loc.offset == tok().loc.offset + tok().text.size() &&
                    kind(2) == K::Ident && kind(3) == K::RParen;
      addWord("borrowed");
      if (lender) {
        take();
        m->add(makeNode(N::Name, loc(), text()));
        take();
        take();
        // `(x : borrowed(r) moved t)`: a parameter that is moved in, and
        // whose loans are from the region `r` (#1941).
        if (at(K::Moved))
          addWord("moved");
      }
    } else if (at(K::Moved)) {
      addWord("moved");
    }
    if (at(K::In)) addWord("in");
    else if (at(K::Out)) addWord("out");
    else if (at(K::Inout)) addWord("inout");
    if (at(K::Fixed)) addWord("fixed");
    else if (at(K::Mutable)) addWord("mutable");
    if (at(K::Borrowed) || at(K::Moved) || at(K::In) || at(K::Out) ||
        at(K::Inout) || at(K::Fixed) || at(K::Mutable))
      fail("modifiers go in the order ownership, access, mutability, at most "
           "one of each");
    return m;
  }

  // annot = modifiers type [where stmt]. Modifiers before a function type
  // belong to its first parameter.
  NodePtr annot() {
    auto a = makeNode(N::Annot, loc());
    NodePtr mods = modifiers();
    // `let x : mutable = e`: a local whose type is deduced from `e` (#453).
    if (mods->text == "mutable" && at(K::Eq)) {
      a->add(std::move(mods));
      a->add(makeNode(N::None, loc()));
      a->add(makeNode(N::None, loc()));
      return a;
    }
    parenArrow_ = nullptr;
    NodePtr t = type();
    // `mutable (u8 -> u8)` is a mutable place holding a function reference
    // (ADR 0071); without the parentheses the modifier is the parameter's.
    if (t->kind == N::ArrowType && !mods->text.empty() &&
        t.get() != parenArrow_) {
      Node &dom = *t->kids[0];
      if (!dom.kids[0]->text.empty())
        fail("a function type's first parameter has modifiers twice");
      dom.kids[0] = std::move(mods);
      mods = makeNode(N::Modifiers, a->loc);
    }
    a->add(std::move(mods));
    a->add(std::move(t));
    if (accept(K::Where))
      a->add(stmt());
    else
      a->add(makeNode(N::None, loc()));
    return a;
  }

  // `u32{1..}`, after its brace: a machine type with one side left open
  // (#153), which is that side's end of the type. It is kept as the range
  // it means, int{1..4294967295}, whose filled-in bound is marked "open".
  // It is stored as the machine type is, since it keeps an end of it.
  NodePtr openRange(SourceLoc start, const std::string &name,
                    const MachineBounds &bounds) {
    auto n = makeNode(N::RangeType, start, "int");
    bool lowOpen = at(K::DotDot);
    if (!lowOpen)
      n->add(binary(60));
    SourceLoc dots = loc();
    expect(K::DotDot, "'..' in a range type");
    bool highOpen = at(K::RBrace);
    if (lowOpen && highOpen)
      fail(cat("'", name, "{..}' bounds nothing; write ", name));
    if (!lowOpen && !highOpen)
      // Sema says that a range closed on both sides is an int's.
      n->text = name;
    if (lowOpen && bounds.lo == "0")
      fail(cat("'", name,
               "' starts at 0, so its low side is not open; "
               "write int{0..n}"));
    auto end = [&](const std::string &digits) {
      bool negative = digits[0] == '-';
      auto lit = makeNode(N::IntLit, dots, digits.substr(negative));
      lit->flags = "open";
      if (!negative)
        return lit;
      auto neg = makeNode(N::Neg, dots);
      neg->flags = "open";
      neg->add(std::move(lit));
      return neg;
    };
    if (lowOpen)
      n->add(end(bounds.lo));
    n->add(highOpen ? end(bounds.hi) : binary(60));
    n->flags = name; // which sema checks the written bound against
    expect(K::RBrace, "'}'");
    return n;
  }

  NodePtr type() {
    SourceLoc start = loc();
    auto dom = makeNode(N::Domain, start);
    bool specDom = atSpecParam();
    bool keepsDom = atKeepsParam();
    if (specDom || keepsDom ||
        (at(K::LParen) && kind(1) == K::Ident && kind(2) == K::Colon &&
         !parenHasComma(0))) {
      take();
      if (specDom) {
        // `(spec ref : inout [u8; 4096]) -> r` in a signature (ADR 0058).
        take();
        dom->flags = "spec";
      }
      if (keepsDom) {
        // `(@keeps m : inout mutable t) -> r` (ADR 0103).
        take();
        dom->flags = "keeps";
      }
      dom->text = text();
      take();
      take();
      NodePtr inner = annot();
      expect(K::RParen, "')' after the parameter's type");
      for (NodePtr &k : inner->kids) dom->add(std::move(k));
      expect(K::Arrow, "'->' after a named parameter");
      auto arrow = makeNode(N::ArrowType, start);
      arrow->add(std::move(dom));
      arrow->add(type());
      return arrow;
    }
    NodePtr mods = modifiers();
    NodePtr t = unionType(/*allowUnion=*/true);
    if (accept(K::Arrow)) {
      dom->add(std::move(mods));
      dom->add(std::move(t));
      dom->add(makeNode(N::None, start));
      auto arrow = makeNode(N::ArrowType, start);
      arrow->add(std::move(dom));
      arrow->add(type());
      return arrow;
    }
    if (!mods->kids.empty()) {
      // `result (borrowed(m) [u8]) e`: a lender inside a result type.
      auto a = makeNode(N::Annot, start);
      a->add(std::move(mods));
      a->add(std::move(t));
      a->add(makeNode(N::None, start));
      return a;
    }
    if (!mods->text.empty()) fail("expected '->': modifiers only apply to a parameter");
    if (t->kind == N::ArrowType)
      parenArrow_ = t.get();
    return t;
  }

  NodePtr unionType(bool allowUnion) {
    NodePtr first = appType();
    if (!allowUnion || !at(K::Bar) || !canStartTypeAtom(kind(1))) return first;
    auto u = makeNode(N::UnionType, first->loc);
    u->add(std::move(first));
    while (at(K::Bar) && canStartTypeAtom(kind(1))) {
      take();
      u->add(appType());
    }
    return u;
  }

  static bool canStartTypeAtom(K k) {
    switch (k) {
      case K::Ident: case K::Type: case K::LBracket: case K::LBrace:
      case K::LParen: case K::SpliceIdent: case K::SpliceOpen:
        return true;
      default:
        return false;
    }
  }

  // `@level(2)` where a type goes: the level of a lock, as the last argument
  // of its type (docs/concurrency.md, "Locks").
  bool atLevel() { return at(K::AttrOpen) && tok().text == "@level("; }

  NodePtr appType() {
    NodePtr head = typeAtom();
    if (head->kind == N::TypeKind) return head;
    std::vector<NodePtr> args;
    for (;;) {
      if (at(K::Int)) {
        args.push_back(makeNode(N::IntLit, loc(), text()));
        take();
      } else if (at(K::LParen) && kind(1) != K::RParen) {
        NodePtr t = attempt([&] { return typeAtom(); });
        if (!t) {
          take();
          Bracket b(*this);
          t = seq();
          expect(K::RParen, "')'");
        }
        args.push_back(std::move(t));
      } else if (at(K::LBracket)) {
        // A type, `[u8; 4]`, or else a shape, `[4; 4]` (ADR 0074): a list of
        // extents for a value parameter.
        NodePtr t = attempt([&] { return typeAtom(); });
        if (!t)
          t = atom();
        args.push_back(std::move(t));
      } else if ((canStartTypeAtom(kind()) && !at(K::Type) && !atCosts() &&
                  !atTells()) ||
                 atLevel()) {
        args.push_back(typeAtom());
      } else {
        break;
      }
    }
    if (args.empty()) return head;
    auto app = makeNode(N::TypeApp, head->loc);
    app->add(std::move(head));
    for (NodePtr &a : args) app->add(std::move(a));
    return app;
  }

  NodePtr typeAtom() {
    SourceLoc start = loc();
    // It names a type without values, one for each level.
    if (atLevel()) {
      take();
      std::string n = at(K::Int) ? text() : "";
      expect(K::Int, "a lock's level, as in '@level(2)'");
      expect(K::RParen, "')' after a lock's level");
      return makeNode(N::TypeName, start, cat("@level(", n, ")"));
    }
    switch (kind()) {
      case K::Ident: {
        std::string name = text();
        take();
        // A qualified name, such as a theory's sort `Lip.layer` (ADR 0036).
        while (at(K::Dot) && kind(1) == K::Ident) {
          take();
          name += cat(".", std::string(take().text));
        }
        if (at(K::TargsOpen)) {
          auto n = makeNode(N::TypeInst, start, name);
          targs(*n);
          // A sort of a generated theory instance: `lanes_theory<f32, 4>.vec`
          // (ADR 0088, section 3).
          if (at(K::Dot) && kind(1) == K::Ident) {
            take();
            auto f = makeNode(N::Field, start, text());
            take();
            f->add(std::move(n));
            return f;
          }
          return n;
        }
        if (accept(K::LBraceAdj)) {
          Bracket b(*this);
          if (auto bounds = machineBounds(name))
            return openRange(start, name, *bounds);
          auto n = makeNode(N::RangeType, start, name);
          n->add(binary(60));
          expect(K::DotDot, "'..' in a range type");
          if (name == "int" && at(K::RBrace))
            fail("an open side needs a machine type to end at, as in "
                 "u32{1..}; 'int' has no largest value");
          n->add(binary(60));
          expect(K::RBrace, "'}'");
          return n;
        }
        return makeNode(N::TypeName, start, name);
      }
      case K::Type:
        take();
        return makeNode(N::TypeKind, start);
      case K::LBracket: {
        take();
        Bracket b(*this);
        NodePtr elem = type();
        if (accept(K::Semi)) {
          auto n = makeNode(N::ArrayType, start);
          n->add(std::move(elem));
          n->add(seq());
          expect(K::RBracket, "']'");
          return n;
        }
        expect(K::RBracket, "']' or ';' and a length");
        auto n = makeNode(N::SliceType, start);
        n->add(std::move(elem));
        return n;
      }
      case K::LBrace:
        return braceType();
      case K::LParen: {
        take();
        if (accept(K::RParen)) return makeNode(N::UnitType, start);
        Bracket b(*this);
        // `(u32, bool)` is a tuple type, and `(q : u32, r : u32)` names its
        // elements for a function's contracts (ADR 0112, section 3).
        std::vector<std::string> names;
        std::vector<NodePtr> elems;
        do {
          std::string name;
          if (at(K::Ident) && kind(1) == K::Colon) {
            name = text();
            take();
            take();
          }
          names.push_back(std::move(name));
          elems.push_back(type());
        } while (accept(K::Comma));
        expect(K::RParen, "')' or ',' in a tuple type");
        if (elems.size() == 1) {
          if (!names[0].empty())
            fail("a type in parentheses has no name; name the elements of "
                 "a tuple, as in '(q : u32, r : u32)'");
          return std::move(elems[0]);
        }
        auto app = makeNode(N::TypeApp, start);
        app->add(makeNode(N::TypeName, start, tupleType(elems.size())));
        for (NodePtr &e : elems)
          app->add(std::move(e));
        bool named = false;
        for (const std::string &n : names)
          named |= !n.empty();
        if (named) {
          app->flags = "names:";
          for (size_t i = 0; i < names.size(); ++i)
            app->flags += (i ? "," : "") + names[i];
        }
        return app;
      }
      case K::SpliceIdent: {
        auto n = makeNode(N::Splice, start, text());
        take();
        return n;
      }
      case K::SpliceOpen: {
        take();
        Bracket b(*this);
        auto n = makeNode(N::Splice, start);
        n->add(seq());
        expect(K::RParen, "')'");
        return n;
      }
      default:
        fail("expected a type");
    }
  }

  // `{ f : t; ... }` is a record type; `{ x : t | p }` is a refinement.
  NodePtr braceType() {
    SourceLoc start = loc();
    take();
    Bracket b(*this);
    if (at(K::Ident) && kind(1) == K::Colon) {
      NodePtr refinement = attempt([&] {
        auto r = makeNode(N::RefinementType, loc(), text());
        take();
        take();
        r->add(unionType(/*allowUnion=*/false));
        expect(K::Bar, "'|'");
        r->add(stmt());
        expect(K::RBrace, "'}'");
        return r;
      });
      if (refinement) return refinement;
    }
    auto rec = makeNode(N::RecordType, start);
    // `type { $fs }` in a quote: fields a metaprogram computed, as
    // [name; type] pairs (docs/meta.md).
    if (at(K::SpliceIdent) && kind(1) == K::RBrace) {
      rec->add(makeNode(N::Splice, loc(), text()));
      take();
      expect(K::RBrace, "'}' after the spliced fields");
      return rec;
    }
    while (!at(K::RBrace)) {
      // `spec hist : [u8; 64]`: a spec field (ADR 0058). `spec` is a
      // keyword only before a name and a colon.
      bool spec = at(K::Ident) && tok().text == "spec" && kind(1) == K::Ident &&
                  kind(2) == K::Colon;
      if (spec)
        take();
      auto f = makeNode(N::FieldDecl, loc(), std::string(expect(K::Ident, "a field name").text));
      if (spec)
        f->flags = "spec";
      expect(K::Colon, "':' after the field name");
      f->add(annot());
      // `op : (x : u8) -> u8 requires x < 50; ...`: a function reference
      // field's contracts are its arrow's (ADR 0071).
      paramContracts(*f);
      // `x : i32 @json(name = "x")`: attributes a derive reads (ADR 0045).
      if (at(K::Attr) || at(K::AttrOpen)) f->add(attrs());
      rec->add(std::move(f));
      if (!accept(K::Semi)) break;
    }
    expect(K::RBrace, "'}'");
    return rec;
  }

  void targs(Node &into) {
    expect(K::TargsOpen, "'<'");
    Bracket b(*this);
    do {
      if (at(K::Ident) && kind(1) == K::Eq) {
        auto named = makeNode(N::NamedArg, loc(), text());
        take();
        take();
        named->add(elem());
        into.add(std::move(named));
        continue;
      }
      NodePtr t = attempt([&] {
        NodePtr r = type();
        if (!at(K::Comma) && !at(K::TargsClose)) fail("not a type argument");
        return r;
      });
      into.add(t ? std::move(t) : elem());
    } while (accept(K::Comma));
    expect(K::TargsClose, "'>' to close the type arguments");
  }

  // The type `t` as a value that names it, `let byte = u8` (ADR 0064,
  // section 1): the type item `type t`, marked as another name for `t`
  // rather than a new type.
  NodePtr aliasValue(NodePtr t) {
    auto n = makeNode(N::TypeValue, t->loc);
    n->flags = "alias";
    n->add(std::move(t));
    n->add(makeNode(N::Attrs, loc()));
    n->add(makeNode(N::None, loc()));
    return n;
  }

  NodePtr typeValue() {
    auto n = makeNode(N::TypeValue, loc());
    expect(K::Type, "'type'");
    NodePtr trailing;
    if (at(K::Bar)) {
      auto vs = makeNode(N::Variants, loc());
      // Attributes after the last constructor's name, with no payload
      // after them, are the type's, as they always were.
      while (accept(K::Bar)) {
        // `| $c of t` in a quote: a constructor a metaprogram names.
        std::string cname = at(K::SpliceIdent)
                                ? std::string(take().text)
                                : std::string(expect(K::Ident, "a constructor name").text);
        auto c = makeNode(N::Ctor, loc(), cname);
        // `| Circle @json(name = "c") of ...` and `| Empty @json(...) |`:
        // attributes a derive reads, between the name and `of` or `|`
        // (ADR 0045).
        NodePtr cas;
        if (at(K::Attr) || at(K::AttrOpen)) cas = attrs();
        if (accept(K::Of))
          c->add(appType());
        else
          c->add(makeNode(N::None, loc()));
        if (cas && !at(K::Bar) && c->kids[0]->kind == N::None)
          trailing = std::move(cas);
        else if (cas)
          c->add(std::move(cas));
        vs->add(std::move(c));
      }
      n->add(std::move(vs));
    } else {
      n->add(type());
      // `type (x : u8) -> u8 requires x < 100`: a distinct arrow type
      // (ADR 0071, amendment of 2026-11-28), whose contracts are its
      // arrow's and so part of the new type.
      if (n->kids[0]->kind == N::ArrowType && atContract()) {
        Node *arrow = n->kids[0].get();
        while (arrow->kids[1]->kind == N::ArrowType)
          arrow = arrow->kids[1].get();
        Node *cs = arrow->add(makeNode(N::Contracts, loc()));
        while (atContract())
          cs->add(contract());
      }
    }
    NodePtr as = trailing ? std::move(trailing) : makeNode(N::Attrs, loc());
    NodePtr where = makeNode(N::None, loc());
    NodePtr withClause;
    for (;;) {
      if (at(K::Attr) || at(K::AttrOpen)) {
        addAttrs(*as);
      } else if (where->kind == N::None && accept(K::Where)) {
        where = stmt();
      } else if (!withClause && accept(K::With)) {
        // `type { ... } with lanes_theory t k`: a theory-building metaprogram
        // run for each instance of this generic type (ADR 0088, section 3).
        withClause = application();
      } else {
        break;
      }
    }
    n->add(std::move(as));
    n->add(std::move(where));
    if (withClause)
      n->add(std::move(withClause));
    return n;
  }

  // Moves the attributes that follow into `as`. They are parsed into a
  // named list first: a range-for over `attrs()->kids` would iterate a
  // list whose owner is already destroyed.
  void addAttrs(Node &as) {
    NodePtr more = attrs();
    for (NodePtr &a : more->kids)
      as.add(std::move(a));
  }

  NodePtr attrs() {
    auto as = makeNode(N::Attrs, loc());
    while (at(K::Attr) || at(K::AttrOpen)) {
      bool hasArgs = at(K::AttrOpen);
      auto a = makeNode(N::Attribute, loc(), std::string(tok().text.substr(1, tok().text.size() - (hasArgs ? 2 : 1))));
      take();
      if (hasArgs) {
        Bracket b(*this);
        if (!at(K::RParen)) {
          do {
            if (at(K::Ident) && kind(1) == K::Eq) {
              auto named = makeNode(N::NamedArg, loc(), text());
              take();
              take();
              named->add(stmt());
              a->add(std::move(named));
            } else {
              a->add(stmt());
            }
          } while (accept(K::Comma));
        }
        expect(K::RParen, "')' to close the attribute");
      }
      as->add(std::move(a));
    }
    return as;
  }

  // ------------------------------------------------------------ expressions

  NodePtr seq() {
    if (at(K::Let)) {
      if (atLetPattern())
        return letPattern();
      if (kind(1) == K::LParen || kind(1) == K::LBracket)
        return lambda(/*elemBody=*/false);
      return let(/*allowItem=*/false, /*allowIn=*/true);
    }
    if (at(K::Match)) return match();
    if (at(K::With))
      return reveal(/*clause=*/false);
    NodePtr s = stmt();
    if (at(K::Semi)) {
      take();
      if (!canStartStmt()) return s;
      auto sq = makeNode(N::Sequence, s->loc);
      sq->add(std::move(s));
      sq->add(seq());
      return sq;
    }
    return s;
  }

  // `let` before a pattern rather than a name or a function literal's
  // parameters (ADR 0112, section 2): `let a, b`, `let { f; g }`, or
  // parentheses that hold a comma or are followed by one. `let (x) => e`
  // and `let (x : u8) : u8 => e` stay function literals.
  bool atLetPattern() const {
    if (kind(1) == K::Moved || kind(1) == K::Borrowed || kind(1) == K::Inout)
      return true;
    if (kind(1) == K::Ident)
      return kind(2) == K::Comma;
    if (kind(1) == K::LBrace || kind(1) == K::LBraceAdj)
      return true;
    if (kind(1) != K::LParen)
      return false;
    return parenHasComma(1) || kind(closingParen(1) + 1) == K::Comma;
  }

  // The offset of the bracket that closes the one at `open`.
  size_t closingParen(size_t open) const {
    int depth = 0;
    for (size_t i = open;; ++i) {
      K k = kind(i);
      if (k == K::Eof)
        return i;
      if (k == K::LParen || k == K::LBracket || k == K::LBrace ||
          k == K::LBraceAdj || k == K::SpliceOpen || k == K::DotLBracket ||
          k == K::TargsOpen || k == K::QuoteOpen || k == K::AttrOpen)
        ++depth;
      else if (k == K::RParen || k == K::RBracket || k == K::RBrace ||
               k == K::TargsClose) {
        if (--depth == 0)
          return i;
      }
    }
  }

  // Whether the parentheses at `open` hold a comma of their own, as a
  // tuple's do.
  bool parenHasComma(size_t open) const {
    int depth = 0;
    for (size_t i = open;; ++i) {
      K k = kind(i);
      if (k == K::Eof)
        return false;
      if (k == K::LParen || k == K::LBracket || k == K::LBrace ||
          k == K::LBraceAdj || k == K::SpliceOpen || k == K::DotLBracket ||
          k == K::TargsOpen || k == K::QuoteOpen || k == K::AttrOpen)
        ++depth;
      else if (k == K::RParen || k == K::RBracket || k == K::RBrace ||
               k == K::TargsClose) {
        if (--depth == 0)
          return false;
      } else if (k == K::Comma && depth == 1) {
        return true;
      }
    }
  }

  // `let p = e in body` takes `e` apart: the one-arm match
  // `match e with | p -> body`, whose pattern must not fail.
  NodePtr letPattern() {
    SourceLoc start = loc();
    expect(K::Let, "'let'");
    NodePtr p = topPattern();
    checkIrrefutable(*p);
    expect(K::Eq, "'=' after the pattern");
    auto m = makeNode(N::Match, start);
    m->flags = "let";
    m->add(withHandle(seq()));
    expect(K::In, "'in' after a 'let' that takes a value apart");
    auto arm = makeNode(N::Arm, p->loc);
    arm->add(std::move(p));
    arm->add(seq());
    m->add(std::move(arm));
    return m;
  }

  void checkIrrefutable(const Node &p) const {
    switch (p.kind) {
    case N::PLit:
      throw ParseError{p.loc, "a pattern in a 'let', a parameter or a "
                              "'for' cannot hold a literal, "
                              "since it must match every value; use "
                              "'match' to test a value"};
    case N::PCtor:
      throw ParseError{p.loc, "a pattern in a 'let', a parameter or a "
                              "'for' cannot name a constructor, "
                              "since it must match every value; use "
                              "'match' to test a value"};
    default:
      for (const NodePtr &k : p.kids)
        checkIrrefutable(*k);
    }
  }

  NodePtr elem() {
    if (at(K::Let) && (kind(1) == K::LParen || kind(1) == K::LBracket))
      return lambda(/*elemBody=*/true);
    return stmt();
  }

  // Whether a result is written `gen t`.
  static bool returnsGen(const Node &ret) {
    return ret.kind == N::RetAnnot && !ret.kids.empty() &&
           ret.kids[0]->kind == N::Annot && ret.kids[0]->kids.size() > 1 &&
           ret.kids[0]->kids[1]->kind == N::TypeApp &&
           ret.kids[0]->kids[1]->kids[0]->kind == N::TypeName &&
           ret.kids[0]->kids[1]->kids[0]->text == "gen";
  }

  NodePtr lambda(bool elemBody) {
    bool outer = generator_;
    generator_ = false; // a lambda is a function of its own
    NodePtr n = lambdaOf(elemBody);
    generator_ = outer;
    return n;
  }

  NodePtr lambdaOf(bool elemBody) {
    auto n = makeNode(N::Lambda, loc());
    std::vector<std::pair<std::string, NodePtr>> lambdaPatterns;
    take();  // let
    // `let [lo, borrowed keys, inout count] (x : u8) => ...` (ADR 0044,
    // section 6): what the lambda captures, and how. A bare name is
    // copied.
    if (at(K::LBracket)) {
      auto cs = makeNode(N::Captures, loc());
      take();
      Bracket b(*this);
      do {
        auto c = makeNode(N::Capture, loc());
        if (accept(K::Borrowed)) c->flags = "borrowed";
        else if (accept(K::Inout)) c->flags = "inout";
        else if (accept(K::Moved)) c->flags = "moved";
        if (!at(K::Ident))
          fail("expected a captured name, as in '[lim]', '[borrowed keys]' "
               "or '[inout count]'");
        c->text = text();
        take();
        cs->add(std::move(c));
      } while (accept(K::Comma));
      expect(K::RBracket, "']' after the captures");
      n->add(std::move(cs));
    }
    while (at(K::LParen)) {
      auto p = makeNode(N::LParam, loc());
      take();
      if (accept(K::RParen)) {
        p->add(makeNode(N::Unit, p->loc));
        p->add(makeNode(N::None, p->loc));
      } else {
        Bracket b(*this);
        // `(@unsized t : type)`, a type parameter that takes an unsized
        // type, such as a concept (ADR 0046, section 2).
        if (at(K::Attr) && text() == "@unsized") {
          take();
          p->flags = "unsized";
        }
        NodePtr pat = pattern();
        // `let ((k, v) : (u8, u8)) => k`: a parameter taken apart by a
        // pattern (ADR 0112, section 2), named after its pieces as a
        // function's is.
        if (pat->kind == N::PRecord) {
          checkIrrefutable(*pat);
          std::string name =
              patternParamName(*pat, lambdaPatterns.size() + n->kids.size());
          auto v = makeNode(N::PVar, pat->loc, name);
          lambdaPatterns.emplace_back(name, std::move(pat));
          pat = std::move(v);
        }
        p->add(std::move(pat));
        if (accept(K::Colon))
          p->add(annot());
        else
          p->add(makeNode(N::None, loc()));
        expect(K::RParen, "')' after the parameter");
      }
      n->add(std::move(p));
    }
    if (n->kids.empty()) fail("expected '(' and a parameter");
    // `let (x : u8) : u8 requires x < 255 => x + 1` (ADR 0044): a result
    // type and contracts, each present only when written.
    if (at(K::Colon)) {
      auto r = makeNode(N::RetAnnot, loc());
      take();
      r->add(annot());
      r->add(makeNode(N::Attrs, loc()));
      n->add(std::move(r));
    }
    if (atContract()) {
      auto cs = makeNode(N::Contracts, loc());
      while (atContract()) cs->add(contract());
      n->add(std::move(cs));
    }
    expect(K::FatArrow, "'=>' after the parameters");
    NodePtr body = elemBody ? elem() : seq();
    if (!lambdaPatterns.empty()) {
      for (NodePtr &k : n->kids)
        if (k->kind == N::Contracts)
          bindParamPieces(lambdaPatterns, *k);
      for (auto it = lambdaPatterns.rbegin(); it != lambdaPatterns.rend(); ++it)
        body = takeApart(it->first, std::move(it->second), std::move(body));
    }
    n->add(std::move(body));
    return n;
  }

  NodePtr match() {
    auto n = makeNode(N::Match, loc());
    take();
    n->add(seq());
    expect(K::With, "'with'");
    arms(*n);
    return n;
  }

  // `| p -> e ...`, the arms of a `match` or a `handle`.
  void arms(Node &n) {
    accept(K::Bar);
    // An arm's body ends at the next `|`, even inside brackets.
    struct Restore {
      bool &flag;
      bool old;
      ~Restore() { flag = old; }
    } restore{bitOr_, bitOr_};
    bitOr_ = false;
    do {
      auto arm = makeNode(N::Arm, loc());
      arm->add(topPattern());
      // `| p requires c ensures d -> e` (ADR 0035): the arm's contracts.
      NodePtr cs;
      if (at(K::Requires) || at(K::Ensures)) {
        cs = makeNode(N::Contracts, loc());
        while (at(K::Requires) || at(K::Ensures)) cs->add(contract());
      }
      expect(K::Arrow, "'->' after the pattern");
      arm->add(seq());
      if (cs) arm->add(std::move(cs));
      n.add(std::move(arm));
    } while (accept(K::Bar));
  }

  // `body handle | p -> e ...` (ADR 0028): the handler of the errors the
  // `?`s in `body` raise. It ends a function body, a `let` value, a
  // parenthesised expression or a loop body.
  NodePtr withHandle(NodePtr body) {
    if (!at(K::Handle)) return body;
    auto h = makeNode(N::Handle, loc());
    take();
    h->add(std::move(body));
    arms(*h);
    return h;
  }

  // `with f, g in e` (ADR 0063): the opaque spec functions f and g are
  // revealed in e. As a clause after a function's contracts, `with f, g`
  // reveals them in its whole body, and has no `in`.
  NodePtr reveal(bool clause) {
    auto n = makeNode(N::Reveal, loc());
    expect(K::With, "'with'");
    do {
      // In a quote, `with $f` reveals the function a metaprogram names,
      // as a derive's own spec functions are (ADR 0063).
      if (at(K::SpliceIdent)) {
        n->add(makeNode(N::Splice, loc(), text()));
        take();
        continue;
      }
      if (!at(K::Ident))
        fail("expected the name of a spec function after 'with'");
      NodePtr f = makeNode(N::Name, loc(), text());
      take();
      // `M.f`, an imported function, as an expression writes it.
      while (at(K::Dot) && kind(1) == K::Ident) {
        take();
        auto field = makeNode(N::Field, f->loc, text());
        take();
        field->add(std::move(f));
        f = std::move(field);
      }
      n->add(std::move(f));
    } while (accept(K::Comma));
    if (clause) {
      n->flags = "clause";
      return n;
    }
    expect(K::In, "'in' after the functions 'with' reveals");
    n->add(seq());
    return n;
  }

  // Whether a `do` follows the name, or the field of one, after `read`.
  bool readsBlock() {
    unsigned at = 2;
    while (kind(at) == K::Dot && kind(at + 1) == K::Ident)
      at += 2;
    return kind(at) == K::Do;
  }

  // `x`, or `x.f.g`.
  NodePtr place() {
    NodePtr p = makeNode(N::Name, loc(), text());
    take();
    while (accept(K::Dot)) {
      auto field = makeNode(N::Field, p->loc, text());
      take();
      field->add(std::move(p));
      p = std::move(field);
    }
    return p;
  }

  NodePtr stmt() {
    SourceLoc start = loc();
    if (at(K::With))
      return reveal(/*clause=*/false);
    if (generator_ && at(K::Ident) && text() == "yield") {
      auto n = makeNode(N::Yield, start);
      take();
      n->add(binary(0));
      return n;
    }
    // `read x do e done` (ADR 0141): `read` is a name everywhere else, also
    // in `while read x do`, where no statement starts.
    if (reads_ && at(K::Ident) && text() == "read" && kind(1) == K::Ident &&
        readsBlock()) {
      auto n = makeNode(N::Reading, start);
      take();
      n->add(place());
      expect(K::Do, "'do'");
      n->add(withHandle(seq()));
      expect(K::Done, "'done'");
      return n;
    }
    switch (kind()) {
      case K::If: {
        take();
        auto n = makeNode(N::If, start);
        n->add(seq());
        expect(K::Then, "'then'");
        n->add(stmt());
        if (accept(K::Else))
          n->add(stmt());
        else
          n->add(makeNode(N::None, loc()));
        return n;
      }
      case K::For:
      case K::Spread: {
        bool spread = at(K::Spread);
        take();
        auto n = makeNode(spread ? N::Spread : N::For, start);
        // `for k, v in pairs`: each element taken apart by a pattern
        // (ADR 0112, section 2), bound whole to a hidden name first.
        NodePtr forPat = topPattern();
        if (forPat->kind == N::PRecord || forPat->kind == N::PTyped) {
          checkIrrefutable(*forPat);
          n->add(
              makeNode(N::PVar, forPat->loc, cat("#each", forPat->loc.offset)));
        } else {
          n->add(std::move(forPat));
          forPat = nullptr;
        }
        expect(K::In, "'in'");
        {
          // Nothing in a loop's header is a match arm, so `|` is the
          // operator there, as in `for x in a | b` (ADR 0105, section 4),
          // and a pipeline `v |> filter p` (level 17) is walked whole.
          bool bitOr = bitOr_;
          bitOr_ = true;
          n->add(binary(17));
          bitOr_ = bitOr;
        }
        // A `for` takes its attributes after its step, such as the
        // `@place(gpu)` of a placed sequence (ADR 0068, section 9), and
        // keeps them last, only when there are some, so its other children
        // stay where they were.
        NodePtr forAttrs;
        if (spread) {
          n->add(attrs());
        } else if (accept(K::Step)) {
          n->add(binary(60));
        } else {
          n->add(makeNode(N::None, loc()));
        }
        if (!spread)
          forAttrs = attrs();
        n->add(loopAnnots(spread));
        expect(K::Do, "'do'");
        NodePtr loopBody = withHandle(seq());
        if (forPat) {
          std::string each = n->kids[0]->text;
          std::map<std::string, std::vector<std::string>> pieces;
          paths(*forPat, {}, pieces);
          for (NodePtr &k : n->kids)
            if (k->kind == N::LoopAnnots)
              for (NodePtr &a : k->kids)
                renamePieces(a, each, pieces);
          loopBody = takeApart(each, std::move(forPat), std::move(loopBody));
        }
        n->add(std::move(loopBody));
        expect(K::Done, "'done'");
        if (forAttrs && !forAttrs->kids.empty())
          n->add(std::move(forAttrs));
        return n;
      }
      case K::While: {
        take();
        auto n = makeNode(N::While, start);
        bool reads = std::exchange(reads_, false);
        n->add(seq());
        reads_ = reads;
        n->add(loopAnnots());
        expect(K::Do, "'do'");
        n->add(withHandle(seq()));
        expect(K::Done, "'done'");
        return n;
      }
      case K::Forall:
      case K::Exists:
        return quantifier();
      case K::Defer: {
        auto n = makeNode(N::Defer, start);
        take();
        // `defer? e`: a cleanup that can fail (ADR 0028).
        if (atOp("?")) {
          take();
          n->flags = "?";
        }
        n->add(binary(0));
        return n;
      }
      case K::Assert:
      case K::Assume: {
        auto n = makeNode(at(K::Assert) ? N::Assert : N::Assume, start);
        take();
        n->add(binary(0));
        return n;
      }
      case K::Type:
        return typeValue();
      case K::Sig:
        return sigValue();
      default:
        break;
    }
    NodePtr e = binary(0);
    if (at(K::LArrow)) {
      switch (e->kind) {
        case N::Name: case N::Field: case N::Index: case N::Splice:
          break;
        // `box.cache t <- v`: a static of a generic type (ADR 0120).
        // `line k <- v`: a state with a name (ADR 0144).
        case N::Apply:
          if ((e->kids[0]->kind == N::Field &&
               e->kids[0]->kids[0]->kind == N::Name) ||
              (e->kids[0]->kind == N::Name && e->kids.size() == 2))
            break;
          [[fallthrough]];
        default:
          fail("the left of '<-' must be a name, a field or an index");
      }
      take();
      auto a = makeNode(N::Assign, e->loc);
      a->add(std::move(e));
      a->add(stmt());
      return a;
    }
    return e;
  }

  NodePtr loopAnnots(bool spread = false) {
    auto as = makeNode(N::LoopAnnots, loc());
    while (at(K::Invariant) || at(K::Decreases) || (spread && at(K::Ensures))) {
      // A spread's `ensures` holds for each iteration (ADR 0060).
      auto a = makeNode(at(K::Invariant)   ? N::Invariant
                        : at(K::Decreases) ? N::Decreases
                                           : N::Ensures,
                        loc());
      take();
      a->add(stmt());
      as->add(std::move(a));
    }
    return as;
  }

  NodePtr quantifier() {
    auto n = makeNode(N::Quantifier, loc(), text());
    take();
    while (!at(K::QDot)) {
      bool paren = accept(K::LParen);
      // In a quote, `$x` binds the name a metaprogram computed, as a
      // `let` does (docs/meta.md).
      std::string name;
      if (at(K::SpliceIdent)) {
        name = text();
        take();
      } else {
        name = std::string(expect(K::Ident, "a bound variable").text);
      }
      if (accept(K::In)) {
        auto b = makeNode(N::RangeBinder, loc(), name);
        b->add(binary(50));
        n->add(std::move(b));
      } else {
        auto b = makeNode(N::Binder, loc(), name);
        if (accept(K::Colon))
          b->add(type());
        else if (paren)
          fail("expected ':' or 'in' after the bound variable");
        else
          b->add(makeNode(N::None, loc()));
        n->add(std::move(b));
      }
      if (paren) expect(K::RParen, "')'");
      if (!at(K::QDot) && !at(K::Ident) && !at(K::SpliceIdent) &&
          !at(K::LParen))
        fail("expected '.' and a space after the bound variables");
    }
    if (n->kids.empty()) fail("expected a bound variable");
    take();
    n->add(stmt());
    return n;
  }

  // Precedence climbing over the operator table.
  OpInfo binaryInfo() const {
    if (at(K::Eq)) return operatorInfo("=");
    if (at(K::DotDot)) return {50, Assoc::None};
    // `|` is bitwise or only inside brackets, away from match arms: at the
    // top level it separates variants and arms (docs/grammar.md).
    if (at(K::Bar) && bitOr_) return operatorInfo("|");
    // `a ~= e within b` is a comparison (ADR 0038, section 1).
    if (atOp("~=") || atOp("\xE2\x89\x88"))
      return {40, Assoc::None};
    if (at(K::Op)) return operatorInfo(tok().text);
    return {};
  }

  static bool isApprox(const Token &t) {
    return t.kind == K::Op && (t.text == "~=" || t.text == "\xE2\x89\x88");
  }

  // `a ~= e within b`, a float `a` within `b` of the real `e` (ADR 0038,
  // section 1), as `finite a && to_real a - e <= b && e - to_real a <= b`.
  // `within` is a word only here, so it stays free as a name elsewhere.
  NodePtr tolerance(const Token &op, NodePtr a, NodePtr e) {
    // Without `within`, the bound is derived from the function's body once
    // the item is whole (Tolerance.cpp); until then the clause is `a ~= e`.
    if (!(at(K::Ident) && tok().text == "within")) {
      auto n = makeNode(N::Binary, op.loc, std::string(op.text));
      n->add(std::move(a));
      n->add(std::move(e));
      return n;
    }
    take();
    NodePtr b = binary(41);
    return toleranceNode(op.loc, *a, *e, std::move(b));
  }

  NodePtr binary(int minLevel) {
    NodePtr lhs = unary();
    int usedNone = 0;  // level of a non-associative operator already used here
    // The operands still waiting for their right-associative operator's
    // right side, innermost last. `a && b && c` would otherwise recurse once
    // per `&&`, and a chain of thousands overflowed the stack (#642).
    struct Pending {
      NodePtr lhs;
      Token op;
      int level;
    };
    std::vector<Pending> pending;
    // Joins the waiting operands of operators that bind tighter than
    // `level` to `lhs`, from the inside out.
    auto reduce = [&](int level) {
      while (!pending.empty() && pending.back().level > level) {
        Pending p = std::move(pending.back());
        pending.pop_back();
        auto n = makeNode(N::Binary, p.op.loc, std::string(p.op.text));
        n->add(std::move(p.lhs));
        n->add(std::move(lhs));
        lhs = std::move(n);
      }
    };
    while (!clauseEnded_) {
      OpInfo info = binaryInfo();
      if (info.level == 0 || info.level < minLevel) break;
      reduce(info.level);
      if (info.assoc == Assoc::None && usedNone == info.level) {
        // Inside a contract clause, a second `=` ends the predicate: it is
        // the body's `=` (ADR 0019, rule 1).
        if (contractMode_ && at(K::Eq)) {
          clauseEnded_ = true;
          break;
        }
        fail("comparisons do not associate; add parentheses");
      }
      // An `=` that starts a line ends the predicate: it is the body's
      // (#259). The predicate's own `=` never starts a line in this
      // library, and a definition the interface prints keeps the break.
      if (contractMode_ && at(K::Eq) && pos_ > 0 &&
          tok().loc.line != toks_[pos_ - 1].loc.line) {
        clauseEnded_ = true;
        break;
      }
      if (contractMode_ && at(K::Eq) && !canStartAtom(kind(1)) &&
          !(kind(1) == K::Op && tok(1).text == "-") && kind(1) != K::Forall &&
          kind(1) != K::Exists) {
        clauseEnded_ = true;
        break;
      }
      Token op = take();
      if (info.assoc == Assoc::None) usedNone = info.level;
      NodePtr rhs;
      bool quantified = false;
      if (info.level <= 40 && (at(K::Forall) || at(K::Exists))) {
        rhs = quantifier();
        quantified = true;
      } else if (op.kind == K::DotDot && at(K::RBracket)) {
        // `xs.[lo ..]`: the upper end is the container's own (ADR 0105,
        // section 1), written as a missing bound.
        rhs = makeNode(N::None, op.loc);
      } else if (isApprox(op)) {
        // The real `e` ends at `within`, which is not an argument.
        bool saved = tolerance_;
        tolerance_ = true;
        rhs = binary(info.level + 1);
        tolerance_ = saved;
      } else if (info.assoc == Assoc::Right && op.kind != K::DotDot) {
        pending.push_back({std::move(lhs), op, info.level});
        lhs = binary(info.level + 1);
        continue;
      } else {
        rhs = binary(info.level + 1);
      }
      if (isApprox(op)) {
        lhs = tolerance(op, std::move(lhs), std::move(rhs));
        if (quantified)
          break;
        continue;
      }
      auto n = makeNode(op.kind == K::DotDot ? N::Range : N::Binary, op.loc,
                        op.kind == K::DotDot ? "" : std::string(op.text));
      n->add(std::move(lhs));
      n->add(std::move(rhs));
      lhs = std::move(n);
      if (quantified) break;
    }
    reduce(-1);
    return lhs;
  }

  NodePtr unary() {
    if (atOp("-")) {
      auto n = makeNode(N::Neg, loc());
      take();
      n->add(unary());
      return n;
    }
    // `~x` is the core builtin `bnot x` (docs/stdlib.md, group 2).
    if (atOp("~")) {
      auto n = makeNode(N::Apply, loc());
      auto fn = makeNode(N::Name, loc(), "bnot");
      fn->flags = "prelude";  // the builtin, whatever is in scope
      n->add(std::move(fn));
      take();
      n->add(unary());
      return n;
    }
    // `@wrap e`, `@trap e`, `@saturate e` and `@proof e` set the overflow
    // mode of one expression (docs/design.md). It is the prelude builtin
    // `#overflow mode e`, as `~x` is `bnot x`.
    if (at(K::Attr) && isOverflowMode(tok().text.substr(1))) {
      auto n = makeNode(N::Apply, loc());
      auto fn = makeNode(N::Name, loc(), "#overflow");
      fn->flags = "prelude";
      n->add(std::move(fn));
      n->add(makeNode(N::Name, loc(), std::string(tok().text.substr(1))));
      take();
      n->add(unary());
      return n;
    }
    // `moved s.[i]` in a contract: whether a linear element was moved out
    // of its slot (#1227). It is the builtin `#moved e`, which IRGen takes
    // only in contracts and spec code; nothing else starts an expression
    // with `moved`.
    if (at(K::Moved)) {
      auto n = makeNode(N::Apply, loc());
      auto fn = makeNode(N::Name, loc(), "#moved");
      fn->flags = "prelude";
      n->add(std::move(fn));
      take();
      n->add(unary());
      return n;
    }
    // `@ordered e`: a relaxed load the program asks to be ordered before
    // the rest of its thread (ADR 0052). It is the builtin `#ordered e`.
    if (at(K::Attr) && tok().text == "@ordered") {
      auto n = makeNode(N::Apply, loc());
      auto fn = makeNode(N::Name, loc(), "#ordered");
      fn->flags = "prelude";
      n->add(std::move(fn));
      take();
      n->add(unary());
      return n;
    }
    // `@allow(unsafe_hazard) unsafe view a n`: the author accepts that
    // nothing says what is at `a` (ADR 0148). The mark is the view's own.
    if (at(K::AttrOpen) && tok().text == "@allow(") {
      take();
      if (!at(K::Ident) || tok().text != "unsafe_hazard" ||
          kind(1) != K::RParen)
        fail("before an expression, '@allow' takes 'unsafe_hazard' alone; the "
             "other lints are allowed for a whole function, after its return "
             "type");
      take();
      take();
      if (tok().text != "unsafe" || tok(1).text != "view")
        fail("'@allow(unsafe_hazard)' marks one 'unsafe view', as in "
             "'@allow(unsafe_hazard) unsafe view a n'");
      NodePtr n = application();
      n->flags = "unsafe_hazard";
      return n;
    }
    return application();
  }

  static bool isOverflowMode(std::string_view m) {
    return m == "wrap" || m == "trap" || m == "saturate" || m == "proof";
  }

  NodePtr application() {
    // `cost of g x`: g's bound on the cost clause's counter at x (ADR 0128,
    // rung A). `cost` is a word only before `of`.
    if (at(K::Ident) && tok().text == "cost" && kind(1) == K::Of) {
      auto c = makeNode(N::Apply, loc());
      c->add(makeNode(N::Name, loc(), "cost of"));
      take();
      take();
      c->add(application());
      return c;
    }
    NodePtr f = postfix();
    // A cost clause after a predicate ends it: `ensures result <= len xs`
    // then `costs iterations <= len xs`.
    auto argument = [&] {
      return canStartAtom(kind()) &&
             !(contractMode_ && (atCosts() || atTells())) &&
             !(tolerance_ && at(K::Ident) && tok().text == "within");
    };
    if (argument()) {
      auto app = makeNode(N::Apply, f->loc);
      app->add(std::move(f));
      while (argument())
        app->add(postfix());
      f = std::move(app);
    }
    // `e?` passes an error on (ADR 0028). It applies to the whole
    // application, so `read_all m f?` is `(read_all m f)?`.
    while (atOp("?")) {
      auto t = makeNode(N::Try, loc());
      take();
      t->add(std::move(f));
      f = std::move(t);
    }
    return f;
  }

  NodePtr postfix() {
    NodePtr e = atom();
    for (;;) {
      if (at(K::Dot) && (kind(1) == K::Ident || kind(1) == K::SpliceIdent)) {
        take();
        auto f = makeNode(N::Field, e->loc, text());
        take();
        f->add(std::move(e));
        e = std::move(f);
      } else if (at(K::Dot) && (kind(1) == K::Int || kind(1) == K::Float)) {
        // `t.0`, a tuple's element (ADR 0112). `t.0.1` lexes as `t` and
        // the float `0.1`, so a float is two elements.
        take();
        std::string digits = text();
        take();
        size_t from = 0;
        for (;;) {
          size_t dot = digits.find('.', from);
          std::string part = digits.substr(
              from, dot == std::string::npos ? std::string::npos : dot - from);
          if (part.empty() ||
              part.find_first_not_of("0123456789") != std::string::npos)
            fail("expected a tuple element's position after '.', as in "
                 "'t.0'");
          auto f = makeNode(N::Field, e->loc, cat("_", part));
          f->add(std::move(e));
          e = std::move(f);
          if (dot == std::string::npos)
            break;
          from = dot + 1;
        }
      } else if (at(K::DotLBracket)) {
        take();
        Bracket b(*this);
        auto ix = makeNode(N::Index, e->loc);
        ix->add(std::move(e));
        if (at(K::DotDot)) {
          // `xs.[.. hi]` and `xs.[..]`: the lower end, or both, are the
          // container's own (ADR 0105, section 1).
          auto r = makeNode(N::Range, loc());
          r->add(makeNode(N::None, loc()));
          take();
          r->add(at(K::RBracket) ? makeNode(N::None, loc()) : seq());
          ix->add(std::move(r));
        } else {
          ix->add(seq());
        }
        expect(K::RBracket, "']'");
        e = std::move(ix);
      } else if (at(K::TargsOpen)) {
        auto inst = makeNode(N::Instantiate, e->loc);
        inst->add(std::move(e));
        targs(*inst);
        e = std::move(inst);
      } else {
        return e;
      }
    }
  }

  NodePtr atom() {
    SourceLoc start = loc();
    switch (kind()) {
    case K::Ident: {
      // `int{0..100}`: a range type as a value, as in `let percent =
      // int{0..100}` (ADR 0064). Anything else after `name{` is a
      // record literal applied to the name.
      if (kind(1) == K::LBraceAdj)
        if (NodePtr r = attempt([&] {
              NodePtr t = type();
              if (t->kind != N::RangeType)
                fail("not a range type");
              return t;
            }))
          return aliasValue(std::move(r));
      if (text() == "_")
        fail("'_' names nothing, so it cannot be read");
      auto n = makeNode(N::Name, start, text());
      take();
      return n;
    }
      case K::Int: { auto n = makeNode(N::IntLit, start, text()); take(); return n; }
      case K::Float: { auto n = makeNode(N::FloatLit, start, text()); take(); return n; }
      case K::String: {
        auto n = makeNode(N::StringLit, start, escapedSpelling(tok().text));
        take();
        return n;
      }
      case K::True:
      case K::False: { auto n = makeNode(N::BoolLit, start, text()); take(); return n; }
      case K::QIdent: {
        auto n = makeNode(N::QuotedIdent, start, std::string(tok().text.substr(1)));
        take();
        return n;
      }
      case K::Hole: take(); return makeNode(N::Hole, start);
      case K::LParen: {
        take();
        if (accept(K::RParen)) return makeNode(N::Unit, start);
        if ((at(K::Op) || at(K::Eq)) && kind(1) == K::RParen) {
          auto n = makeNode(N::OperatorValue, start, text());
          take();
          take();
          return n;
        }
        Bracket b(*this);
        NodePtr e = withHandle(seq());
        if (at(K::Comma)) {
          // `(a, b)`: a tuple value (ADR 0112), the record literal
          // `{ _0 = a; _1 = b }` of the tuple type its elements make.
          auto t = makeNode(N::RecordLit, start);
          t->flags = "tuple";
          size_t i = 0;
          auto first = makeNode(N::FieldInit, e->loc, tupleField(i++));
          first->add(std::move(e));
          t->add(std::move(first));
          while (accept(K::Comma)) {
            auto f = makeNode(N::FieldInit, loc(), tupleField(i++));
            f->add(withHandle(seq()));
            t->add(std::move(f));
          }
          expect(K::RParen, "')' or ',' in a tuple");
          return t;
        }
        expect(K::RParen, "')'");
        parenExpr_ = e.get();
        parenEnd_ = pos_;
        return e;
      }
      case K::LBracket: {
        take();
        Bracket b(*this);
        auto n = makeNode(N::ListLit, start);
        while (!at(K::RBracket)) {
          n->add(elem());
          // `[e for i < n]`: the array whose element i is e, for each i
          // below n, in specifications (ADR 0088, section 5).
          if (n->kids.size() == 1 && at(K::For)) {
            auto c = makeNode(N::ArrayFor, start);
            take();
            if (!at(K::Ident))
              fail("expected the index's name after 'for', as in "
                   "'[a.[i] + 1 for i < n]'");
            c->text = text();
            take();
            if (!(at(K::Op) && text() == "<"))
              fail("expected '<' and the array's length after the index, "
                   "as in '[a.[i] + 1 for i < n]'");
            take();
            c->add(std::move(n->kids[0]));
            c->add(elem());
            expect(K::RBracket, "']' after the length");
            return c;
          }
          if (!accept(K::Semi)) break;
        }
        expect(K::RBracket, "']' or ';'");
        return n;
      }
      case K::LBrace:
      case K::LBraceAdj: {
        take();
        Bracket b(*this);
        NodePtr n;
        // `{ $fs }` in a quote: the fields a metaprogram computed, as a
        // list of [name; value] pairs (docs/meta.md).
        if (at(K::SpliceIdent) && kind(1) == K::RBrace) {
          n = makeNode(N::RecordLit, start);
          n->add(makeNode(N::Splice, loc(), text()));
          take();
          expect(K::RBrace, "'}' after the spliced fields");
          return n;
        }
        if (at(K::Ident) && kind(1) == K::Eq) {
          n = makeNode(N::RecordLit, start);
        } else {
          n = makeNode(N::RecordUpdate, start);
          n->add(postfix());
          expect(K::With, "'with' or a field initialiser");
        }
        while (!at(K::RBrace)) {
          auto f = makeNode(N::FieldInit, loc(), std::string(expect(K::Ident, "a field name").text));
          expect(K::Eq, "'=' after the field name");
          f->add(elem());
          n->add(std::move(f));
          if (!accept(K::Semi)) break;
        }
        expect(K::RBrace, "'}' or ';'");
        return n;
      }
      case K::QuoteOpen:
        return quote();
      case K::SpliceIdent: { auto n = makeNode(N::Splice, start, text()); take(); return n; }
      case K::SpliceOpen: {
        take();
        Bracket b(*this);
        auto n = makeNode(N::Splice, start);
        n->add(seq());
        expect(K::RParen, "')'");
        return n;
      }
      default:
        fail("expected an expression");
    }
  }

  // `( items )`, `( name : type )` or `( expression )`.
  NodePtr quote() {
    auto q = makeNode(N::Quote, loc());
    take();
    Bracket b(*this);
    if (at(K::Ident) && kind(1) == K::Colon) {
      auto d = makeNode(N::QuotedDecl, loc(), text());
      take();
      take();
      d->add(type());
      q->add(std::move(d));
    } else if (at(K::Let) && kind(1) == K::Meta && kind(2) == K::Operator) {
      while (at(K::Let)) {
        q->add(metaOperator());
        skipSeps();
      }
    } else if (at(K::Let) && kind(1) != K::LParen) {
      NodePtr first = quotedItem(/*allowIn=*/true);
      bool isItem = first->kind != N::LetIn;
      q->add(std::move(first));
      if (isItem) {
        skipSeps();
        while (at(K::Let)) {
          q->add(kind(1) == K::Meta && kind(2) == K::Operator
                     ? metaOperator()
                     : quotedItem(/*allowIn=*/false));
          skipSeps();
        }
      }
    } else {
      q->add(seq());
    }
    expect(K::RParen, "')' to close the quote");
    return q;
  }

  // ------------------------------------------------------------ patterns

  static bool canStartPatternAtom(K k) {
    switch (k) {
      case K::Ident: case K::Int: case K::String: case K::True: case K::False:
      case K::SpliceIdent: case K::LParen: case K::LBrace: case K::LBracket:
      case K::Moved:
      case K::Borrowed:
      case K::Inout:
        return true;
      default:
        return false;
    }
  }

  // A binder's mode (ADR 0112, section 2): `moved`, `borrowed`, or
  // `inout`, which `borrowed inout` also spells. Empty for none.
  std::string binderMode() {
    if (accept(K::Moved))
      return "moved";
    if (accept(K::Inout))
      return "inout";
    if (!accept(K::Borrowed))
      return "";
    return accept(K::Inout) ? "inout" : "borrowed";
  }

  // `moved x`, `borrowed x`, `inout x`: a name bound with a mode.
  NodePtr modeBinder() {
    SourceLoc start = loc();
    std::string mode = binderMode();
    if (!at(K::Ident) || text() == "_")
      fail(cat("expected a name after '",
               (mode == "inout" ? std::string("inout") : mode),
               "', as in 'borrowed x'"));
    auto n = makeNode(N::PVar, start, text());
    n->flags = mode;
    take();
    return n;
  }

  // `p as x` matches `p` and binds `x` to the whole value. The node sits
  // at `x`, the name it binds.
  NodePtr pattern() {
    NodePtr p;
    // `$c x` in a quote: a constructor a metaprogram names, applied.
    bool spliced = at(K::SpliceIdent) && text().rfind("$!", 0) != 0;
    if ((at(K::Ident) || spliced) && canStartPatternAtom(kind(1))) {
      auto c = makeNode(N::PCtor, loc(), text());
      take();
      while (canStartPatternAtom(kind())) c->add(patternAtom());
      p = std::move(c);
    } else {
      p = patternAtom();
    }
    if (!accept(K::As)) return p;
    SourceLoc at = loc();
    auto a = makeNode(N::PAs, at,
                      std::string(expect(K::Ident, "a name after 'as'").text));
    a->add(std::move(p));
    return a;
  }

  // `p` or `p : t`, as inside parentheses.
  NodePtr typedPattern(SourceLoc start) {
    NodePtr p = pattern();
    if (!accept(K::Colon))
      return p;
    auto t = makeNode(N::PTyped, start);
    t->add(std::move(p));
    t->add(type());
    return t;
  }

  // `p, q, ...` after its first element: the record pattern
  // `{ _0 = p; _1 = q }` of a tuple (ADR 0112, section 2).
  template <typename Elem>
  NodePtr tuplePattern(SourceLoc start, NodePtr first, Elem elem) {
    auto r = makeNode(N::PRecord, start);
    r->flags = "tuple";
    size_t i = 0;
    auto f0 = makeNode(N::PField, first->loc, tupleField(i++));
    f0->add(std::move(first));
    r->add(std::move(f0));
    while (accept(K::Comma)) {
      auto f = makeNode(N::PField, loc(), tupleField(i++));
      f->add(elem());
      r->add(std::move(f));
    }
    return r;
  }

  // An arm's or a `let`'s pattern, where a tuple needs no parentheses:
  // `| a, b -> ...`, `let e, inserted = ...`.
  NodePtr topPattern() {
    SourceLoc start = loc();
    NodePtr p = pattern();
    if (!at(K::Comma))
      return p;
    return tuplePattern(start, std::move(p), [&] { return pattern(); });
  }

  NodePtr patternAtom() {
    SourceLoc start = loc();
    switch (kind()) {
      case K::Ident: { auto n = makeNode(N::PVar, start, text()); take(); return n; }
      case K::Moved:
      case K::Borrowed:
      case K::Inout:
        return modeBinder();
      case K::Int: case K::String: case K::True: case K::False: {
        auto n = makeNode(N::PLit, start,
                          at(K::String) ? escapedSpelling(tok().text)
                                        : std::string(text()));
        take();
        return n;
      }
      case K::SpliceIdent: { auto n = makeNode(N::PSplice, start, text()); take(); return n; }
      // Code of a shape, in a metaprogram's `match`.
      case K::QuoteOpen:
        return quote();
      case K::LParen: {
        if (kind(1) == K::RParen) {  // `()`, as in `Ok ()`
          take();
          take();
          return makeNode(N::PLit, start, "()");
        }
        take();
        Bracket b(*this);
        NodePtr p = typedPattern(start);
        if (at(K::Comma)) {
          p = tuplePattern(start, std::move(p),
                           [&] { return typedPattern(loc()); });
          expect(K::RParen, "')' or ',' in a tuple pattern");
          return p;
        }
        expect(K::RParen, "')'");
        return p;
      }
      case K::LBracket: {  // `[e]` and `[e; n]`, on types (ADR 0035)
        take();
        Bracket b(*this);
        NodePtr elem = pattern();
        NodePtr p;
        if (accept(K::Semi)) {
          p = makeNode(N::PArray, start);
          p->add(std::move(elem));
          p->add(pattern());
        } else {
          p = makeNode(N::PSlice, start);
          p->add(std::move(elem));
        }
        expect(K::RBracket, "']'");
        return p;
      }
      case K::LBrace: {
        take();
        Bracket b(*this);
        auto r = makeNode(N::PRecord, start);
        while (!at(K::RBrace)) {
          // `; _` ends a pattern that leaves the other fields unnamed.
          if (at(K::Ident) && text() == "_" && kind(1) != K::Eq) {
            take();
            r->flags = "rest";
            break;
          }
          // `{ borrowed at }`: the field bound to its own name, with a mode.
          if (at(K::Moved) || at(K::Borrowed) || at(K::Inout)) {
            NodePtr v = modeBinder();
            auto f = makeNode(N::PField, v->loc, v->text);
            f->add(std::move(v));
            r->add(std::move(f));
            if (!accept(K::Semi))
              break;
            continue;
          }
          auto f = makeNode(N::PField, loc(), std::string(expect(K::Ident, "a field name").text));
          if (accept(K::Eq))
            f->add(pattern());
          else // `{ at }` is `{ at = at }`, so that whoever looks for the
               // names a pattern binds finds this one too (#2578)
            f->add(makeNode(N::PVar, f->loc, f->text));
          r->add(std::move(f));
          if (!accept(K::Semi)) break;
        }
        expect(K::RBrace, "'}'");
        return r;
      }
      default:
        fail("expected a pattern");
    }
  }

  OpInfo operatorInfo(std::string_view op) const {
    auto it = operators_.find(op);
    return it != operators_.end() ? it->second : defaultFixity(op);
  }

  std::vector<Token> toks_;
  Diagnostics &diags_;
  const OperatorTable &operators_;
  size_t pos_ = 0;
  // Whether the item being parsed is the file's first, where a module
  // header may stand.
  bool firstItem_ = false;
  bool expressionItems_ = false; // a top-level expression may be any (REPL)
  // The last function type that type() read in parentheses, as in
  // `mutable (u8 -> u8)`, so annot() keeps its modifiers off the parameter.
  const Node *parenArrow_ = nullptr;
  // The last expression read in parentheses, and the position after its `)`,
  // so splitBodyFromContract() does not look inside them.
  const Node *parenExpr_ = nullptr;
  size_t parenEnd_ = 0;
  bool contractMode_ = false;  // parsing a requires/ensures predicate
  bool clauseEnded_ = false;   // the predicate has ended at a body `=`
  bool generator_ = false;     // in the body of a function returning `gen t`
  bool reads_ = true;          // `read x do` is a block (stmt)
  bool bitOr_ = false;         // `|` is bitwise or here (binaryInfo)
  bool tolerance_ = false;     // `within` ends the real of a `~=`
  // The patterns of the parameters `params()` just read, by the names it
  // gave them, which `let` takes apart at the top of the body.
  std::vector<std::pair<std::string, NodePtr>> paramPatterns_;
};

}  // namespace

namespace {

// `unsafe lent x n` calls the file's own foreign function `lent` where it
// declares one, as it did before the words were a contract (ADR 0148). The
// name says so with a flag.
void callOwnLent(Node &program) {
  auto declares = [](const NodePtr &item) {
    if (!item || item->kind != NodeKind::LetItem || item->text != "lent" ||
        item->kids.size() < 4 || !item->kids[3])
      return false;
    const Node &body = *item->kids[3];
    return body.kind == NodeKind::Apply && !body.kids.empty() &&
           body.kids[0]->kind == NodeKind::Name &&
           body.kids[0]->text == "extern";
  };
  if (std::none_of(program.kids.begin(), program.kids.end(), declares))
    return;
  std::vector<Node *> work{&program};
  while (!work.empty()) {
    Node &n = *work.back();
    work.pop_back();
    if (n.kind == NodeKind::Apply && n.kids.size() > 1 &&
        n.kids[0]->kind == NodeKind::Name && n.kids[0]->text == "unsafe" &&
        n.kids[1]->kind == NodeKind::Name && n.kids[1]->text == "lent")
      n.kids[1]->flags = "own";
    for (const NodePtr &k : n.kids)
      if (k)
        work.push_back(k.get());
  }
}

NodePtr parseWith(std::string_view source, Diagnostics &diags,
                  const OperatorTable &operators, bool literate,
                  bool expressionItems) {
  std::vector<RawComment> comments;
  LexOptions options;
  options.literate = literate;
  options.cells = expressionItems;
  options.comments = &comments;
  std::vector<Token> toks = tokenize(source, diags, options);
  if (diags.hasErrors()) return makeNode(NodeKind::Program, SourceLoc{});
  Parser parser(toks, diags, operators);
  if (expressionItems)
    parser.allowExpressionItems();
  NodePtr tree = parser.program();
  attachComments(*tree, toks, comments, source);
  deriveTolerances(*tree, diags);
  callOwnLent(*tree);
  return tree;
}

// A program's own `let meta operator` declarations change how it parses,
// so parse again with them until the table stops changing. Only the last
// parse reports its errors.
NodePtr parseToFixedPoint(std::string_view source, Diagnostics &diags,
                          bool literate, bool expressionItems) {
  OperatorTable table = preludeOperators();
  for (int round = 0;; ++round) {
    Diagnostics local;
    NodePtr tree = parseWith(source, local, table, literate, expressionItems);
    OperatorTable next = preludeOperators();
    collectOperators(*tree, next);
    if (next == table || round == 3 || local.hasErrors()) {
      for (const Diagnostic &d : local.errors()) diags.error(d.loc, d.message);
      return tree;
    }
    table = std::move(next);
  }
}

} // namespace

NodePtr parseProgram(std::string_view source, Diagnostics &diags,
                     const OperatorTable &operators, bool literate) {
  return parseWith(source, diags, operators, literate,
                   /*expressionItems=*/false);
}

NodePtr parseProgram(std::string_view source, Diagnostics &diags,
                     bool literate) {
  return parseToFixedPoint(source, diags, literate,
                           /*expressionItems=*/false);
}

NodePtr parseCells(std::string_view source, Diagnostics &diags) {
  return parseToFixedPoint(source, diags, /*literate=*/false,
                           /*expressionItems=*/true);
}

NodePtr parseContractFragment(std::string_view source, Diagnostics &diags) {
  std::vector<RawComment> comments;
  LexOptions options;
  options.comments = &comments;
  std::vector<Token> toks = tokenize(source, diags, options);
  if (diags.hasErrors()) return makeNode(NodeKind::Contracts, SourceLoc{});
  NodePtr tree = Parser(toks, diags, preludeOperators()).contractFragment();
  attachComments(*tree, toks, comments, source);
  return tree;
}

void collectOperators(const Node &program, OperatorTable &table) {
  for (const NodePtr &item : program.kids) {
    if (item->kind != NodeKind::MetaOperator) continue;
    const Node &fixity = *item->kids[0];
    if (fixity.kind != NodeKind::Fixity) continue;
    // "prec <level> <assoc>"
    size_t a = fixity.text.find(' '), b = fixity.text.rfind(' ');
    Fixity f;
    f.level = parseLevel(fixity.text.substr(a + 1, b - a - 1));
    std::string assoc = fixity.text.substr(b + 1);
    f.assoc = assoc == "left"    ? Assoc::Left
              : assoc == "right" ? Assoc::Right
                                 : Assoc::None;
    table[item->text] = f;
  }
}

const OperatorTable &preludeOperators() {
  // The prelude's own operators appear only inside quotes, so it parses
  // with no table at all.
  static const OperatorTable table = [] {
    OperatorTable empty, out;
    Diagnostics diags;
    NodePtr prelude = parseProgram(preludeSource(), diags, empty);
    collectOperators(*prelude, out);
    return out;
  }();
  return table;
}

bool allowsTrivialModel(const Node &attr) {
  return attr.text == "allow" && attr.kids.size() == 1 &&
         attr.kids[0]->text == "trivial_model";
}

void applyTheoryAttrs(Node &theory, const Node &attrs) {
  // `@allow(trivial_model)` is about the theory, not its members.
  for (const NodePtr &a : attrs.kids)
    if (allowsTrivialModel(*a))
      theory.flags +=
          theory.flags.empty() ? "allow_trivial_model" : " allow_trivial_model";
  for (NodePtr &m : theory.kids) {
    if (m->kind != NodeKind::LetItem || m->kids.size() < 2) continue;
    NodePtr &ret = m->kids[1];
    if (ret->kind != NodeKind::RetAnnot) {
      auto r = makeNode(NodeKind::RetAnnot, ret->loc);
      r->add(makeNode(NodeKind::None, ret->loc));
      r->add(makeNode(NodeKind::Attrs, ret->loc));
      ret = std::move(r);
    }
    Node &own = *ret->kids[1];
    for (const NodePtr &a : attrs.kids) {
      if (allowsTrivialModel(*a))
        continue;
      bool has = false;
      for (const NodePtr &b : own.kids) has |= b->text == a->text;
      if (!has) own.add(clone(*a));
    }
  }
}

}  // namespace pia::syntax
