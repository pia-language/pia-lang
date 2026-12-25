#include "verify/Repeats.h"

#include <algorithm>
#include <charconv>
#include <cstdint>
#include <cstring>
#include <optional>
#include <unordered_map>

#include "mlir/IR/Builders.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/Hashing.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/Config/llvm-config.h"

namespace smt = mlir::smt;
using mlir::Operation;
using mlir::Value;

namespace pia::verify {
namespace {

// What the export names a term it binds with `let`: `tmp`, `tmp_0`, ...
constexpr llvm::StringLiteral kLet = "tmp";

// A declared symbol or a constant: the export writes its name or value
// wherever it is used, and the encoder makes one op for each.
bool isLeaf(Operation *op) {
  return mlir::isa<smt::DeclareFunOp, smt::BVConstantOp, smt::BoolConstantOp,
                   smt::IntConstantOp>(op);
}

// Whether a symbol the block declares or binds by name could be read as a
// `let` name, or take one's number.
bool namesLet(mlir::Block &block) {
  bool found = false;
  auto note = [&](std::optional<mlir::ArrayAttr> names) {
    // Unnamed variables take the next `let` numbers, and a copy's shift
    // counts them.
    if (!names)
      return;
    for (auto n : names->getAsRange<mlir::StringAttr>())
      found |= n.getValue().starts_with(kLet);
  };
  block.walk([&](Operation *op) {
    if (auto d = mlir::dyn_cast<smt::DeclareFunOp>(op))
      found |= !d.getNamePrefix() || d.getNamePrefix()->starts_with(kLet);
    else if (auto q = mlir::dyn_cast<smt::ForallOp>(op))
      note(q.getBoundVarNames());
    else if (auto q = mlir::dyn_cast<smt::ExistsOp>(op))
      note(q.getBoundVarNames());
  });
  return found;
}

bool endsSymbol(char c) {
  return c == ' ' || c == '(' || c == ')' || c == '\n';
}

// The width of the number-`n` `let` name: `tmp`, `tmp_0`, ...
size_t letWidth(size_t n) {
  size_t w = kLet.size();
  if (n > 0)
    for (++w, --n;; n /= 10) {
      ++w;
      if (n < 10)
        break;
    }
  return w;
}

// Calls `use` with the place, length and number of each `let` name in `text`.
template <typename Use> void eachLet(llvm::StringRef text, Use use) {
  for (size_t at = text.find(kLet); at != llvm::StringRef::npos;
       at = text.find(kLet, at)) {
    size_t start = at;
    at += kLet.size();
    if (start != 0 && !endsSymbol(text[start - 1]))
      continue;
    // `tmp` is number 0 and `tmp_<n>` is number n + 1.
    size_t number = 0;
    if (at < text.size() && text[at] == '_') {
      size_t digits = at + 1;
      while (digits < text.size() && llvm::isDigit(text[digits]))
        number = number * 10 + (text[digits++] - '0');
      if (digits == at + 1)
        continue;
      ++number;
      at = digits;
    }
    if (at < text.size() && !endsSymbol(text[at]))
      continue;
    use(start, at - start, number);
  }
}

// A `let` name in a statement: where it lies, and its number.
struct LetName {
  size_t at, size, number;
};

// Appends `text`, whose `let` names are `names`, to `out` with every name's
// number raised by `by`.
void appendRaised(llvm::StringRef text, llvm::ArrayRef<LetName> names,
                  size_t by, std::string &out) {
  // No number has more digits than this, and a name keeps its `tmp`.
  constexpr size_t kDigits = 20;
  size_t start = out.size();
  out.resize(start + text.size() + names.size() * (kDigits + 1));
  char *to = out.data() + start;
  size_t from = 0;
  auto copy = [&](size_t end) {
    std::memcpy(to, text.data() + from, end - from);
    to += end - from;
  };
  for (const LetName &n : names) {
    copy(n.at + kLet.size());
    from = n.at + n.size;
    if (n.number + by > 0) {
      *to++ = '_';
      to = std::to_chars(to, to + kDigits, n.number + by - 1).ptr;
    }
  }
  copy(text.size());
  out.resize(to - out.data());
}

// The same for a text whose names are not known, which gives the number
// after the highest that it holds, or 0.
size_t appendRaised(llvm::StringRef text, size_t by, std::string &out) {
  size_t next = 0;
  llvm::SmallVector<LetName> names;
  eachLet(text, [&](size_t at, size_t size, size_t number) {
    next = std::max(next, number + 1);
    names.push_back({at, size, number});
  });
  if (by == 0)
    out.append(text.data(), text.size());
  else
    appendRaised(text, names, by, out);
  return next;
}

// As appendRaised, for a statement with a quantifier. The export prints the
// lines of a quantifier's body in from the `let` that names it by the
// width of that name, which grows with its number.
size_t appendRaisedLines(llvm::StringRef text, size_t by, std::string &out) {
  // The quantifiers a line is inside: how far in its lines are, and how
  // much wider the names around it have become.
  struct Inside {
    size_t indent, wider;
  };
  llvm::SmallVector<Inside> inside;
  size_t next = 0, widened = 0;
  bool first = true;
  while (!text.empty()) {
    size_t end = text.find('\n');
    llvm::StringRef line =
        text.take_front(end == llvm::StringRef::npos ? end : end + 1);
    text = text.drop_front(line.size());
    size_t indent = line.find_first_not_of(' ');
    // A line at the margin after the first holds a quantifier's triggers.
    if (indent != 0 || first) {
      while (!inside.empty() && indent < inside.back().indent)
        inside.pop_back();
      if (widened != 0) // the line before opened a quantifier
        inside.push_back(
            {indent, widened + (inside.empty() ? 0 : inside.back().wider)});
      if (!inside.empty())
        out.append(inside.back().wider, ' ');
      widened = 0;
    }
    first = false;
    if (line.contains("(forall (") || line.contains("(exists (")) {
      size_t number = 0;
      bool named = false;
      eachLet(line, [&](size_t, size_t, size_t n) {
        if (!named)
          number = n;
        named = true;
      });
      widened = letWidth(number + by) - letWidth(number);
    }
    next = std::max(next, appendRaised(line, by, out));
  }
  return next;
}

} // namespace

void TermKey::clear() {
  words_.clear();
  place_.clear();
}

void TermKey::addOperand(Value v) {
  // An operation's address is even, so an odd number is a place.
  Operation *def = v.getDefiningOp();
  if (isLeaf(def))
    add(def);
  else
    add(place_.lookup(def) * 2 + 1);
}

bool TermKey::add(Value term) {
  work_.assign(1, term);
  while (!work_.empty()) {
    Operation *op = work_.back().getDefiningOp();
    if (!op || op->getNumRegions() != 0 || op->getNumResults() != 1)
      return false;
    if (isLeaf(op) || place_.contains(op)) {
      work_.pop_back();
      continue;
    }
    size_t before = work_.size();
    for (Value o : op->getOperands()) {
      Operation *def = o.getDefiningOp();
      if (!def || (!isLeaf(def) && !place_.contains(def)))
        work_.push_back(o);
    }
    if (work_.size() != before)
      continue;
    work_.pop_back();
    add(op->getName().getAsOpaquePointer());
    add(op->getResult(0).getType().getAsOpaquePointer());
    // The attributes that say what the operation is. Another, such as a
    // call's source text, is not exported.
    if (op->getPropertiesStorageSize() != 0)
      add(op->getPropertiesAsAttribute().getAsOpaquePointer());
    add(uintptr_t(op->getNumOperands()));
    for (Value o : op->getOperands())
      addOperand(o);
    place_.try_emplace(op, place_.size());
  }
  addOperand(term);
  return true;
}

Repeats foldRepeats(mlir::Block &block, smt::AssertOp goal) {
  Repeats repeats;
  // With such a name an assertion's numbers are not its own.
  if (namesLet(block))
    return repeats;
  constexpr unsigned kNever = ~0u;
  std::unordered_map<TermKey::Words, unsigned, TermKey::Hash> first;
  // A term asserted again as it is, which the encoder does for the facts of
  // a call it has met before, needs no key. One with a quantifier is always
  // exported.
  llvm::DenseMap<Value, unsigned> asserted;
  TermKey key;
  llvm::SmallVector<smt::AssertOp> again;
  // Counted in the order the export prints them, which takes one inside a
  // quantifier too. That one stays: the linear search reads the query's own
  // assertions alone, so none of those may be left to it.
  block.walk([&](smt::AssertOp a) {
    unsigned k = repeats.size();
    repeats.push_back(k);
    if (a == goal || a->getBlock() != &block || a->hasAttr("pia.axiom") ||
        a->hasAttr("pia.premise"))
      return;
    auto [same, unseen] = asserted.try_emplace(a.getInput(), k);
    if (unseen) {
      key.clear();
      if (!key.add(a.getInput())) {
        same->second = kNever;
        return;
      }
      auto [it, fresh] = first.try_emplace(key.words(), k);
      if (fresh)
        return;
      same->second = it->second;
    }
    if (same->second == kNever)
      return;
    repeats[k] = same->second;
    again.push_back(a);
  });
  if (again.empty())
    return {};
  mlir::OpBuilder b(&block, block.begin());
#if LLVM_VERSION_MAJOR >= 21
  Value t = smt::BoolConstantOp::create(b, b.getUnknownLoc(), true);
#else
  Value t = b.create<smt::BoolConstantOp>(b.getUnknownLoc(), true);
#endif
  for (smt::AssertOp a : again)
    a.getInputMutable().assign(t);
  return repeats;
}

std::string expandRepeats(std::string text, const Repeats &repeats) {
  if (repeats.empty() || text.empty())
    return text;
  std::vector<char> repeated(repeats.size());
  for (unsigned k = 0; k < repeats.size(); ++k)
    if (repeats[k] != k)
      repeated[repeats[k]] = 1;
  // An assertion that others repeat: its text, the `let` names in it, and
  // the numbers they take there.
  struct Repeated {
    llvm::StringRef text;
    llvm::SmallVector<LetName, 0> names;
    size_t from = 0, count = 0;
  };
  std::vector<Repeated> sources(repeats.size());
  std::string out;
  out.reserve(text.size() * 8);
  // The numbers used in `text` so far, and those the repeats have added.
  size_t used = 0, added = 0;
  llvm::StringRef rest(text);
  unsigned k = 0;
  while (!rest.empty()) {
    // A statement's lines after its first start with a space or a `:`.
    size_t end = rest.find('\n');
    while (end != llvm::StringRef::npos && end + 1 < rest.size() &&
           rest[end + 1] != '(' && rest[end + 1] != ';')
      end = rest.find('\n', end + 1);
    llvm::StringRef stmt =
        rest.take_front(end == llvm::StringRef::npos ? end : end + 1);
    rest = rest.drop_front(stmt.size());
    if (!stmt.starts_with("(assert ") || k >= repeats.size()) {
      out.append(stmt.data(), stmt.size());
      continue;
    }
    if (repeats[k] != k) {
      const Repeated &s = sources[repeats[k]];
      appendRaised(s.text, s.names, used + added - s.from, out);
      added += s.count;
    } else if (repeated[k]) {
      Repeated &s = sources[k];
      s.text = stmt;
      s.from = used;
      eachLet(stmt, [&](size_t at, size_t size, size_t number) {
        s.names.push_back({at, size, number});
        used = std::max(used, number + 1);
      });
      s.count = used - s.from;
      appendRaised(stmt, s.names, added, out);
    } else {
      bool lines = added != 0 &&
                   (stmt.contains("(forall (") || stmt.contains("(exists ("));
      used = std::max(used, lines ? appendRaisedLines(stmt, added, out)
                                  : appendRaised(stmt, added, out));
    }
    ++k;
  }
  return out;
}

} // namespace pia::verify
