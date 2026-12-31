#include "sema/Sema.h"

#include <algorithm>
#include <cctype>
#include <functional>
#include <map>
#include <set>

#include "dialect/PiaDialect.h"
#include "mlir/IR/BuiltinTypes.h"
#include "support/Cat.h"
#include "syntax/Embeds.h"
#include "syntax/NamedStates.h"
#include "syntax/RecTypes.h"
#include "llvm/ADT/SmallString.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/Support/Error.h"
#include "llvm/Support/raw_ostream.h"

namespace pia::sema {

using syntax::Node;
using syntax::NodeKind;

// Why a `let rec` type cannot be used yet.
static std::string recursiveNotYet(const std::string &name) {
  return cat("'", name,
             "' is a recursive record, which is not supported "
             "yet: only a recursive variant is (ADR 0047, step 2); make it one "
             "with a single constructor");
}

namespace {

constexpr unsigned kWidth = 128;

llvm::APInt signedMin(unsigned bits) {
  return llvm::APInt::getSignedMinValue(bits).sext(kWidth);
}
llvm::APInt signedMax(unsigned bits) {
  return llvm::APInt::getSignedMaxValue(bits).sext(kWidth);
}
llvm::APInt unsignedMax(unsigned bits) {
  return llvm::APInt::getMaxValue(bits).zext(kWidth);
}

const char *const kSuffixes[] = {"usize", "isize", "u8",  "u16", "u32",
                                 "u64",   "i8",    "i16", "i32", "i64"};

}  // namespace

std::optional<IntLiteral> parseIntLiteral(std::string_view s) {
  IntLiteral lit;
  for (const char *suffix : kSuffixes) {
    std::string_view sv(suffix);
    if (s.size() > sv.size() && s.substr(s.size() - sv.size()) == sv) {
      // `0x1u8` has no hex digit 'u', so the suffix check is safe for hex
      // except for spellings like 0xe8 (which has no 'u' or 'i' either).
      lit.suffix = suffix;
      s.remove_suffix(sv.size());
      break;
    }
  }
  unsigned radix = 10;
  if (s.size() > 2 && s[0] == '0' &&
      (s[1] == 'x' || s[1] == 'o' || s[1] == 'b')) {
    radix = s[1] == 'x' ? 16 : s[1] == 'o' ? 8 : 2;
    s.remove_prefix(2);
  }
  std::string digits;
  for (char c : s)
    if (!syntax::isDigitSeparator(c))
      digits.push_back(c);
  if (digits.empty()) return std::nullopt;
  llvm::APInt v(kWidth, 0);
  llvm::APInt base(kWidth, radix);
  for (char c : digits) {
    unsigned d;
    if (std::isdigit(static_cast<unsigned char>(c)))
      d = c - '0';
    else if (std::isxdigit(static_cast<unsigned char>(c)))
      d = std::tolower(static_cast<unsigned char>(c)) - 'a' + 10;
    else
      return std::nullopt;
    if (d >= radix) return std::nullopt;
    v = v * base + llvm::APInt(kWidth, d);
    if (v.ugt(unsignedMax(64))) return std::nullopt;  // larger than any type
  }
  lit.value = v;
  return lit;
}

std::string floatText(const llvm::APFloat &value) {
  if (value.isNaN())
    return "nan";
  if (value.isInfinity())
    return value.isNegative() ? "-inf" : "inf";
  // APFloat prints enough digits for any value of the format; the fewest
  // significant digits that read back exactly give the shortest spelling.
  // Zeros stand in for an exponent up to 10^15, as most languages print.
  llvm::SmallString<32> text;
  for (unsigned digits = 1; digits <= 17; ++digits) {
    text.clear();
    value.toString(text, digits, /*FormatMaxPadding=*/15);
    llvm::APFloat back(value.getSemantics());
    auto status =
        back.convertFromString(text, llvm::APFloat::rmNearestTiesToEven);
    if (!status) {
      llvm::consumeError(status.takeError());
      continue;
    }
    if (back.bitwiseIsEqual(value)) {
      // APFloat pads zeros only up to the precision it is given: 100 at
      // one digit is 1E+2, so widen the precision to the integer digits.
      size_t at = text.find_first_of("eE");
      int exp10 = 0;
      if (at != llvm::StringRef::npos &&
          !llvm::StringRef(text).substr(at + 1).ltrim('+').getAsInteger(
              10, exp10) &&
          exp10 >= 0 && exp10 < 16 && unsigned(exp10) + 1 > digits) {
        text.clear();
        value.toString(text, exp10 + 1, /*FormatMaxPadding=*/15);
      }
      break;
    }
  }
  // As a Pia literal: a decimal point before any exponent, and `e`.
  std::string out(text.str());
  size_t e = out.find_first_of("eE");
  std::string mantissa = out.substr(0, e);
  std::string exponent = e == std::string::npos ? "" : out.substr(e + 1);
  if (mantissa.find('.') == std::string::npos)
    mantissa += ".0";
  return exponent.empty() ? mantissa : cat(mantissa, "e", exponent);
}

bool isBuiltinTypeName(std::string_view name) {
  return syntax::isBuiltinTypeName(name);
}

mlir::Type specOnlyPart(mlir::Type t) {
  if (!t) return {};
  if (mlir::isa<UnboundedIntType, RealType, SortType, NamesType>(t))
    return t;
  if (auto a = mlir::dyn_cast<ArrayType>(t))
    return specOnlyPart(a.getElementType());
  if (auto s = mlir::dyn_cast<SliceType>(t))
    return specOnlyPart(s.getElementType());
  if (auto r = mlir::dyn_cast<RecordType>(t))
    for (mlir::Type f : r.getFieldTypes())
      if (mlir::Type x = specOnlyPart(f)) return x;
  return {};
}

// `__pia_tuple2<u32, bool>`, the record a tuple is (ADR 0112), spelled as
// it is written: `(u32, bool)`.
static std::string spellTuples(llvm::StringRef name) {
  static constexpr llvm::StringLiteral prefix = "__pia_tuple";
  std::string out;
  std::vector<bool> tuple; // per open '<': whether it opened a tuple
  for (size_t i = 0; i < name.size();) {
    if (name.substr(i).starts_with(prefix)) {
      size_t j = i + prefix.size();
      while (j < name.size() && llvm::isDigit(name[j]))
        ++j;
      if (j < name.size() && name[j] == '<') {
        out += '(';
        tuple.push_back(true);
        i = j + 1;
        continue;
      }
    }
    char c = name[i++];
    if (c == '<') {
      tuple.push_back(false);
    } else if (c == '>' && !tuple.empty()) {
      bool closesTuple = tuple.back();
      tuple.pop_back();
      if (closesTuple) {
        out += ')';
        continue;
      }
    }
    out += c;
  }
  return out;
}

std::string asWritten(llvm::StringRef text,
                      const std::map<std::string, std::string> &standIns) {
  auto inName = [](char c) {
    return llvm::isAlnum(c) || c == '_' || c == '\'';
  };
  std::string out;
  bool quoted = false; // inside a name the message quotes, 'max<t'>'
  int depth = 0;       // inside the brackets of a type in it
  while (!text.empty()) {
    llvm::StringRef word = text.take_while(inName);
    text = text.drop_front(word.size());
    llvm::StringRef name = word.ltrim('\'');
    bool opens = name.size() != word.size();
    out += word.drop_back(name.size()).str();
    quoted ^= opens;
    if (opens)
      depth = 0;
    // Outside quotes, and in a type's brackets, a last quote is part of the
    // stand-in's name. Otherwise it closes what the message quotes.
    auto param = standIns.end();
    llvm::StringRef close;
    if (name.ends_with("'")) {
      if (!quoted || depth > 0) {
        param = standIns.find(name.str());
      } else {
        param = standIns.find(name.drop_back().str());
        close = "'";
        quoted = false;
      }
    }
    out += param == standIns.end() ? name.str() : cat(param->second, close);
    if (!text.empty()) {
      char c = text.front();
      depth += c == '<' || c == '[' ? 1 : c == '>' || c == ']' ? -1 : 0;
      out += c;
      text = text.drop_front();
    }
  }
  return out;
}

std::string typeName(mlir::Type t) {
  if (!t) return "?";
  if (mlir::isa<mlir::NoneType>(t)) return "unit";
  if (t.isInteger(1)) return "bool";
  if (mlir::isa<mlir::IndexType>(t)) return "index";
  if (t.isF32())
    return "f32";
  if (t.isF64())
    return "f64";
  if (auto it = mlir::dyn_cast<IntType>(t)) {
    llvm::APInt lo = it.getLo().sextOrTrunc(kWidth);
    llvm::APInt hi = it.getHi().sextOrTrunc(kWidth);
    for (unsigned bits : {8u, 16u, 32u, 64u}) {
      if (lo.isZero() && hi == unsignedMax(bits))
        return bits == 64 ? "usize" : cat("u", bits);
      if (lo == signedMin(bits) && hi == signedMax(bits))
        return cat("i", bits);
    }
    return cat("int{", llvm::toString(lo, 10, true), "..",
               llvm::toString(hi, 10, true), "}");
  }
  if (auto a = mlir::dyn_cast<ArrayType>(t))
    return cat("[", typeName(a.getElementType()), "; ", a.getLength(), "]");
  if (auto s = mlir::dyn_cast<SliceType>(t))
    return cat("[", typeName(s.getElementType()), "]");
  if (auto r = mlir::dyn_cast<RecordType>(t)) {
    if (r.getName().contains("__pia_tuple"))
      return spellTuples(r.getName());
    return r.getName().str();
  }
  if (auto a = mlir::dyn_cast<AtomicType>(t))
    return cat("atomic ", typeName(a.getElementType()));
  if (mlir::isa<UnboundedIntType>(t)) return "int";
  if (mlir::isa<RealType>(t)) return "real";
  if (auto so = mlir::dyn_cast<SortType>(t)) return so.getName().str();
  if (auto n = mlir::dyn_cast<NamesType>(t))
    return cat("one ", typeName(n.getValueType()), " for each name");
  if (auto r = mlir::dyn_cast<RecType>(t)) return r.getName().str();
  if (auto s = spellShape(t))
    return *s;
  std::string out;
  llvm::raw_string_ostream os(out);
  t.print(os);
  return out;
}

std::optional<unsigned> lockLevel(std::string_view name) {
  llvm::StringRef n(name);
  if (!n.consume_front("@level(") || !n.consume_back(")"))
    return std::nullopt;
  std::optional<IntLiteral> lit = parseIntLiteral(n);
  if (!lit || !lit->suffix.empty() || lit->value.getActiveBits() > 16)
    return std::nullopt;
  return lit->value.getZExtValue();
}

bool hasModifier(std::string_view modifiers, std::string_view word) {
  size_t pos = 0;
  while (pos < modifiers.size()) {
    size_t end = modifiers.find(' ', pos);
    if (end == std::string_view::npos) end = modifiers.size();
    if (modifiers.substr(pos, end - pos) == word) return true;
    pos = end + 1;
  }
  return false;
}

const syntax::Node *findLentAnnot(const syntax::Node &annot) {
  if (annot.kind == NodeKind::Annot && !annot.kids.empty() &&
      annot.kids[0]->kind == NodeKind::Modifiers && !annot.kids[0]->kids.empty())
    return &annot;
  for (const syntax::NodePtr &k : annot.kids)
    if (const syntax::Node *a = findLentAnnot(*k)) return a;
  return nullptr;
}

const syntax::Node *findLender(const syntax::Node &annot) {
  const syntax::Node *a = findLentAnnot(annot);
  return a ? a->kids[0]->kids[0].get() : nullptr;
}

mlir::Type TypeResolver::builtin(std::string_view name) {
  auto make = [&](llvm::APInt lo, llvm::APInt hi) -> mlir::Type {
    return IntType::get(&ctx_, lo, hi);
  };
  if (name == "usize") return make(llvm::APInt(kWidth, 0), unsignedMax(64));
  if (name == "isize") return make(signedMin(64), signedMax(64));
  // `u8` to `i64` read in place: building each candidate name to compare
  // made eight strings for every type name resolved.
  if (name.size() >= 2 && (name[0] == 'u' || name[0] == 'i')) {
    std::string_view digits = name.substr(1);
    for (unsigned bits : {8u, 16u, 32u, 64u}) {
      if (digits != (bits == 8    ? "8"
                     : bits == 16 ? "16"
                     : bits == 32 ? "32"
                                  : "64"))
        continue;
      if (name[0] == 'u')
        return make(llvm::APInt(kWidth, 0), unsignedMax(bits));
      return make(signedMin(bits), signedMax(bits));
    }
  }
  if (name == "bool") return boolType();
  if (name == "unit") return unitType();
  // IEEE 754 binary32 and binary64, strict by default (ADR 0004, 0012).
  if (name == "f32")
    return mlir::Float32Type::get(&ctx_);
  if (name == "f64")
    return mlir::Float64Type::get(&ctx_);
  // The spec-only types of ADR 0036: `int` without a range is unbounded.
  if (name == "int") return UnboundedIntType::get(&ctx_);
  if (name == "real") return RealType::get(&ctx_);
  return {};
}

mlir::Type TypeResolver::boolType() { return mlir::IntegerType::get(&ctx_, 1); }

mlir::Type TypeResolver::typeParam(const std::string &name) const {
  for (auto it = typeScopes_.rbegin(); it != typeScopes_.rend(); ++it)
    if (auto p = it->find(name); p != it->end())
      return p->second;
  return {};
}
mlir::Type TypeResolver::unitType() { return mlir::NoneType::get(&ctx_); }
bool TypeResolver::isUnit(mlir::Type t) const {
  return t && mlir::isa<mlir::NoneType>(t);
}

std::optional<llvm::APInt> TypeResolver::constantBound(const Node &n) {
  if (n.kind == NodeKind::IntLit) {
    auto lit = parseIntLiteral(n.text);
    if (lit && lit->suffix.empty()) return lit->value;
  } else if (n.kind == NodeKind::Neg && n.kids.size() == 1 &&
             n.kids[0]->kind == NodeKind::IntLit) {
    auto lit = parseIntLiteral(n.kids[0]->text);
    if (lit && lit->suffix.empty()) return -lit->value;
  }
  diags_.error(n.loc, "a range bound must be an integer literal for now");
  return std::nullopt;
}

std::optional<llvm::APInt> TypeResolver::valueArg(const Node &n,
                                                  mlir::Type want) {
  std::optional<llvm::APInt> v;
  if (n.kind == NodeKind::Name || n.kind == NodeKind::TypeName) {
    // Inside a generic's body, its own value parameter: `vec t n`.
    if (auto it = values_.find(n.text); it != values_.end())
      v = it->second.value;
    // A generic function's value parameter, bound to int{v..v}.
    for (auto it = typeScopes_.rbegin(); !v && it != typeScopes_.rend(); ++it)
      if (auto p = it->find(n.text); p != it->end()) {
        auto single = mlir::dyn_cast<IntType>(p->second);
        if (single && single.getLo() == single.getHi())
          v = single.getLo();
        break;
      }
  } else if (n.kind == NodeKind::TypeApp && !n.kids.empty() &&
             n.kids[0]->kind == NodeKind::TypeName &&
             isTypeFunction(n.kids[0]->text)) {
    // A type-level metaprogram's value, `simd f32 (natural f32)`
    // (ADR 0087).
    mlir::Type t = resolve(n);
    if (!t)
      return std::nullopt;
    auto single = mlir::dyn_cast<IntType>(t);
    if (single && single.getLo() == single.getHi())
      v = single.getLo();
  } else if (n.kind == NodeKind::IntLit) {
    auto lit = parseIntLiteral(n.text);
    if (lit && lit->suffix.empty())
      v = lit->value;
  } else if (n.kind == NodeKind::Neg && n.kids.size() == 1 &&
             n.kids[0]->kind == NodeKind::IntLit) {
    auto lit = parseIntLiteral(n.kids[0]->text);
    if (lit && lit->suffix.empty())
      v = -lit->value;
  }
  if (!v) {
    diags_.error(n.loc, "a value argument must be an integer literal, or a "
                        "value parameter of the type being defined, for now");
    return std::nullopt;
  }
  auto range = mlir::dyn_cast<IntType>(want);
  if (!range) {
    diags_.error(n.loc, "a value parameter must have an integer type for now");
    return std::nullopt;
  }
  if (!range.contains(*v)) {
    diags_.error(n.loc, cat(llvm::toString(*v, 10, true), " does not fit in ",
                            typeName(want)));
    return std::nullopt;
  }
  return v->sextOrTrunc(kWidth);
}

std::optional<std::vector<const Node *>> shapeElements(const Node &n) {
  std::vector<const Node *> out;
  switch (n.kind) {
  case NodeKind::ListLit: // `[4; 4]`
    for (const syntax::NodePtr &k : n.kids)
      out.push_back(k.get());
    return out;
  case NodeKind::ArrayType: // `[m; k]`, which parses as a type
    out.push_back(n.kids[0].get());
    out.push_back(n.kids[1].get());
    return out;
  case NodeKind::SliceType: // `[m]`
    out.push_back(n.kids[0].get());
    return out;
  default:
    return std::nullopt;
  }
}

std::optional<std::string> spellShape(mlir::Type t) {
  auto tuple = mlir::dyn_cast_or_null<mlir::TupleType>(t);
  if (!tuple)
    return std::nullopt;
  std::string out = "[";
  for (size_t i = 0; i < tuple.size(); ++i) {
    auto single = mlir::dyn_cast<IntType>(tuple.getType(i));
    if (!single || single.getLo() != single.getHi())
      return std::nullopt;
    out += (i ? "; " : "") +
           llvm::toString(single.getLo().sextOrTrunc(kWidth), 10, true);
  }
  return cat(out, "]");
}

mlir::Type TypeResolver::shapeArg(const Node &n) {
  // `s`, a shape the body or the function was given whole.
  if (n.kind == NodeKind::Name || n.kind == NodeKind::TypeName) {
    if (auto it = values_.find(n.text);
        it != values_.end() && it->second.isShape) {
      llvm::SmallVector<mlir::Type> extents;
      for (const llvm::APInt &e : it->second.shape)
        extents.push_back(IntType::get(&ctx_, e, e));
      return mlir::TupleType::get(&ctx_, extents);
    }
    for (auto it = typeScopes_.rbegin(); it != typeScopes_.rend(); ++it)
      if (auto p = it->find(n.text); p != it->end()) {
        if (spellShape(p->second))
          return p->second;
        break;
      }
  }
  auto elements = shapeElements(n);
  if (!elements) {
    diags_.error(n.loc, "a shape is a list of extents, as in '[4; 4]'");
    return {};
  }
  llvm::SmallVector<mlir::Type> extents;
  for (const Node *e : *elements) {
    auto v = valueArg(*e, usize());
    if (!v)
      return {};
    extents.push_back(IntType::get(&ctx_, *v, *v));
  }
  return mlir::TupleType::get(&ctx_, extents);
}

bool TypeResolver::plainElement(mlir::Type elem, syntax::SourceLoc at) {
  // An array is a value, which a copy reads whole, and a cell is a place.
  if (mlir::isa<AtomicType>(elem)) {
    diags_.error(at, "an array cannot hold atomic cells, since copying it "
                     "would read them; take a slice of them, such as "
                     "'[atomic u64]', which views cells in memory (ADR 0052)");
    return false;
  }
  return true;
}

namespace {
mlir::Type functionReferenceType(const Node &arrow, TypeResolver &types,
                                 syntax::Diagnostics &diags);
} // namespace

mlir::Type TypeResolver::resolve(const Node &type) {
  switch (type.kind) {
    case NodeKind::Annot:  // `(borrowed(m) [u8])` in a result type (#70)
      return resolveAnnot(type);
    case NodeKind::TypeName: {
      if (values_.count(type.text)) {
        diags_.error(type.loc, cat("'", type.text,
                                   "' is a value parameter, "
                                   "not a type"));
        return {};
      }
      for (auto it = typeScopes_.rbegin(); it != typeScopes_.rend(); ++it)
        if (auto p = it->find(type.text); p != it->end()) return p->second;
      // `let line (id : int) : mutable Chan.chan` (ADR 0144, section 3).
      if (type.text == syntax::kNamesType && type.kids.size() == 1) {
        mlir::Type v = resolve(*type.kids[0]);
        if (v && type.flags != "used" &&
            !mlir::isa<UnboundedIntType, RealType, SortType>(v)) {
          diags_.error(type.kids[0]->loc,
                       cat("a state with a name holds what no code reads, such "
                           "as a value of a theory's sort, and '",
                           typeName(v),
                           "' has bytes: a table of those is a container"));
          return {};
        }
        return v ? NamesType::get(&ctx_, v) : mlir::Type();
      }
      if (mlir::Type t = builtin(type.text)) return t;
      if (mlir::Type t = named(type.text)) return t;
      // `@level(2)`: a type that only tells the levels of locks apart.
      if (type.text.starts_with("@level(")) {
        std::optional<unsigned> level = lockLevel(type.text);
        if (level)
          return SortType::get(context(), cat("@level(", *level, ")"));
        diags_.error(type.loc, "a lock's level is a number from 0 to 65535, "
                               "as in '@level(2)'");
        return {};
      }
      if (type.text == "range")
        return rangeType();
      if (isTypeFunction(type.text)) {
        diags_.error(type.loc, cat("'", type.text,
                                   "' is a type-level "
                                   "metaprogram: apply it to types, as in '",
                                   type.text, " u8'"));
        return {};
      }
      if (const Generic *g = generic(type.text)) {
        diags_.error(type.loc, cat("'", type.text, "' is generic: it takes ",
                                   g->params.size(), " type argument",
                                   (g->params.size() == 1 ? "" : "s"),
                                   ", as in '", type.text, " u8'"));
        return {};
      }
      if (isRecursive(type.text)) {
        diags_.error(type.loc, recursiveNotYet(type.text));
        return {};
      }
      if (type.text == "literal") {
        diags_.error(type.loc,
                     "'literal' is the type of a function's parameter or "
                     "result, or of a 'let', where the compiler can follow "
                     "its text; hold a '[u8]' here");
        return {};
      }
      diags_.error(type.loc, cat("unknown type '", type.text, "'"));
      return {};
    }
    case NodeKind::TypeApp: {
      const Node &head = *type.kids[0];
      if (head.kind == NodeKind::TypeName && head.text == "atomic" &&
          !generic(head.text))
        return resolveAtomic(type);
      if (head.kind == NodeKind::TypeName && isTypeFunction(head.text)) {
        llvm::SmallVector<mlir::Type> args;
        for (size_t i = 1; i < type.kids.size(); ++i) {
          const Node &arg = *type.kids[i];
          // A value, `8` or the type's own `k`, for a `usize` parameter
          // (ADR 0087), as int{v..v}.
          bool value =
              arg.kind == NodeKind::IntLit ||
              ((arg.kind == NodeKind::Name || arg.kind == NodeKind::TypeName) &&
               values_.count(arg.text));
          mlir::Type a;
          if (value) {
            std::optional<llvm::APInt> v = valueArg(arg, usize());
            if (!v)
              return {};
            a = IntType::get(&ctx_, *v, *v);
          } else {
            a = resolve(arg);
          }
          if (!a) return {};
          args.push_back(a);
        }
        return callTypeFunction_(head.text, args, type.loc);
      }
      if (head.kind == NodeKind::TypeName && isRecursive(head.text)) {
        diags_.error(head.loc, recursiveNotYet(head.text));
        return {};
      }
      if (head.kind != NodeKind::TypeName || !generic(head.text)) {
        diags_.error(head.loc, "only a generic type can take type arguments");
        return {};
      }
      // A value argument, `4` in `vec u8 4`, is carried as the type that
      // holds only it, int{4..4}, so instances and deduction compare
      // value arguments the way they compare types (ADR 0074).
      const Generic *g = generic(head.text);
      llvm::SmallVector<mlir::Type> args;
      for (size_t i = 1; i < type.kids.size(); ++i) {
        const Node *valueType =
            i - 1 < g->valueTypes.size() ? g->valueTypes[i - 1] : nullptr;
        if (valueType && valueType->text == "shape") {
          mlir::Type s = shapeArg(*type.kids[i]);
          if (!s)
            return {};
          args.push_back(s);
          continue;
        }
        if (valueType) {
          mlir::Type want = resolve(*valueType);
          if (!want)
            return {};
          auto v = valueArg(*type.kids[i], want);
          if (!v)
            return {};
          args.push_back(IntType::get(&ctx_, *v, *v));
          continue;
        }
        mlir::Type a = resolve(*type.kids[i]);
        if (!a) return {};
        args.push_back(a);
      }
      return instantiate(head.text, args, type.loc);
    }
    case NodeKind::UnionType: {
      llvm::SmallVector<mlir::Type> members;
      for (const syntax::NodePtr &k : type.kids) {
        mlir::Type m = resolve(*k);
        if (!m) return {};
        members.push_back(m);
      }
      return unionOf(members, type.loc);
    }
    case NodeKind::UnitType:
      return unitType();
    case NodeKind::RangeType: {
      if (type.text != "int") {
        diags_.error(type.loc,
                     cat("only 'int' takes a range closed on both sides, as "
                         "in int{0..255}; a machine type leaves one side "
                         "open, as in u32{1..}"));
        return {};
      }
      auto lo = constantBound(*type.kids[0]);
      auto hi = constantBound(*type.kids[1]);
      if (!lo || !hi) return {};
      // `u8{300..}`: the written bound must be one of the type's values.
      if (!type.flags.empty())
        if (auto base = mlir::dyn_cast_or_null<IntType>(builtin(type.flags)))
          for (const llvm::APInt &v : {*lo, *hi})
            if (!base.contains(v)) {
              diags_.error(type.loc, cat(llvm::toString(v, 10, true),
                                         " is not a value of ", type.flags));
              return {};
            }
      if (lo->sgt(*hi)) {
        diags_.error(type.loc, "the range's lower bound exceeds its upper bound");
        return {};
      }
      if (lo->slt(signedMin(64)) || hi->sgt(unsignedMax(64))) {
        diags_.error(type.loc, "a range must lie within [-2^63, 2^64 - 1]");
        return {};
      }
      return IntType::get(&ctx_, *lo, *hi);
    }
    case NodeKind::ArrayType: {
      mlir::Type elem = resolve(*type.kids[0]);
      if (!elem) return {};
      if (!plainElement(elem, type.kids[0]->loc)) return {};
      const Node &len = *type.kids[1];
      // `[t; r]` over a range parameter: its length is the range's.
      if ((len.kind == NodeKind::Name || len.kind == NodeKind::TypeName) &&
          rangeParams_.count(len.text))
        return SliceType::get(&ctx_, elem);
      if (len.kind == NodeKind::Name || len.kind == NodeKind::TypeName)
        if (auto v = values_.find(len.text);
            v != values_.end() && !v->second.isShape) {
          if (v->second.value.isNegative() ||
              v->second.value.ugt(unsignedMax(64))) {
            diags_.error(len.loc,
                         cat("an array's length cannot be ",
                             llvm::toString(v->second.value, 10, true)));
            return {};
          }
          return ArrayType::get(&ctx_, v->second.value.getZExtValue(), elem);
        }
      // In an instance of a function generic over `(k : usize)`, `k` is
      // bound to its argument, `int{4..4}`, so `[f32; k]` is `[f32; 4]`
      // there, as it is in the signature (ADR 0074).
      if (len.kind == NodeKind::Name || len.kind == NodeKind::TypeName)
        if (auto single = mlir::dyn_cast_or_null<IntType>(typeParam(len.text));
            single && single.getLo() == single.getHi() &&
            !single.getLo().isNegative())
          return ArrayType::get(&ctx_, single.getLo().getZExtValue(), elem);
      auto lit = len.kind == NodeKind::IntLit ? parseIntLiteral(len.text)
                                              : std::nullopt;
      if (!lit || !lit->suffix.empty()) {
        diags_.error(len.loc,
                     "an array length must be an integer literal for now");
        return {};
      }
      return ArrayType::get(&ctx_, lit->value.getZExtValue(), elem);
    }
    case NodeKind::SliceType: {
      mlir::Type elem = resolve(*type.kids[0]);
      if (!elem)
        return {};
      return SliceType::get(&ctx_, elem);
    }
    case NodeKind::ArrowType: {
      // `option (u8 -> u8)`: a bare arrow as a type is a function reference
      // with no contract (ADR 0071). A contract would be lost here, since
      // arrows with different contracts share one type, so it goes on a
      // distinct arrow type instead (the amendment of 2026-11-28).
      for (const Node *a = &type; a->kind == NodeKind::ArrowType;
           a = a->kids[1].get())
        if (a->kids.size() > 2) {
          diags_.error(a->kids[2]->loc,
                       "an arrow in a type takes no contract; name it with "
                       "'let op = type (x : u8) -> u8 requires ...' and use "
                       "'op' (ADR 0071)");
          return {};
        }
      mlir::Type t = functionReferenceType(type, *this, diags_);
      if (t && !bareArrows_.count(t.getAsOpaquePointer()))
        bareArrows_[t.getAsOpaquePointer()] = &type;
      return t;
    }
    case NodeKind::Field: {
      // A sort of a generated theory instance: `lanes_theory<f32, 4>.vec`
      // or `M.lanes_theory<t, k>.vec` (ADR 0088, section 3).
      if (type.kids.size() == 1 && type.kids[0]->kind == NodeKind::TypeInst) {
        const Node &inst = *type.kids[0];
        std::string args;
        for (size_t i = 0; i < inst.kids.size(); ++i) {
          const Node &a = *inst.kids[i];
          std::string piece;
          if (a.kind == NodeKind::IntLit) {
            piece = a.text;
          } else if (a.kind == NodeKind::StringLit ||
                     a.kind == NodeKind::BoolLit ||
                     a.kind == NodeKind::FloatLit) {
            piece = a.text;
          } else if (a.kind == NodeKind::TypeName && valueParam(a.text)) {
            piece = llvm::toString(valueParam(a.text)->value, 10, true);
          } else if (a.kind == NodeKind::Name && valueParam(a.text)) {
            piece = llvm::toString(valueParam(a.text)->value, 10, true);
          } else {
            mlir::Type rt = resolve(a);
            if (!rt)
              return {};
            if (onStandIn_ && onStandIn_(rt))
              return {};
            auto single = mlir::dyn_cast<IntType>(rt);
            if (single && single.getLo() == single.getHi())
              piece = llvm::toString(single.getLo(), 10, true);
            else
              piece = typeName(rt);
          }
          args += (i ? ", " : "") + piece;
        }
        std::string suffix = cat("<", args, ">.", type.text);
        if (mlir::Type found = named(inst.text + suffix))
          return found;
        if (inst.text.find('.') == std::string::npos && !moduleName_.empty())
          if (mlir::Type found =
                  named(cat(moduleName_, ".", inst.text, suffix)))
            return found;
        diags_.error(type.loc, cat("unknown type '", inst.text, suffix, "'"));
        return {};
      }
      diags_.error(type.loc, cat(std::string("the type form '"),
                                 syntax::nodeKindName(type.kind),
                                 "' is not supported yet"));
      return {};
    }
    default:
      diags_.error(type.loc, cat(std::string("the type form '"),
                                 syntax::nodeKindName(type.kind),
                                 "' is not supported yet"));
      return {};
  }
}

mlir::Type TypeResolver::unionOf(llvm::ArrayRef<mlir::Type> in,
                                 syntax::SourceLoc at) {
  // Members are variants; a member that is a union adds its own members.
  std::vector<mlir::Type> members;
  for (mlir::Type m : in) {
    if (const std::vector<mlir::Type> *inner = unionMembers(m)) {
      members.insert(members.end(), inner->begin(), inner->end());
      continue;
    }
    if (!isVariant(m)) {
      diags_.error(at, cat("an error set is a union of variants, but ",
                           typeName(m), " is not one"));
      return {};
    }
    if (mlir::isa<RecType>(m) && in.size() > 1) {
      diags_.error(at, cat("'", typeName(m),
                           "' is a recursive variant, which "
                           "cannot be in an error set yet (ADR 0047)"));
      return {};
    }
    members.push_back(m);
  }
  std::sort(members.begin(), members.end(), [](mlir::Type a, mlir::Type b) {
    return typeName(a) < typeName(b);
  });
  members.erase(std::unique(members.begin(), members.end()), members.end());
  if (members.size() == 1) return members[0];
  std::string name;
  std::vector<std::pair<std::string, mlir::Type>> ctors;
  std::map<std::string, mlir::Type> owner;
  for (mlir::Type m : members) {
    name += (name.empty() ? "" : " | ") + typeName(m);
    for (const Ctor *c : ctorsOf(m)) {
      if (auto o = owner.find(c->name); o != owner.end()) {
        diags_.error(at, cat("'", c->name, "' is a constructor of both ",
                             typeName(o->second), " and ", typeName(m),
                             ", so their union cannot tell them apart"));
        return {};
      }
      owner[c->name] = m;
      ctors.emplace_back(c->name, c->payload);
    }
  }
  mlir::MLIRContext *ctx = &ctx_;
  llvm::SmallVector<mlir::StringAttr> names{mlir::StringAttr::get(ctx, "tag")};
  llvm::SmallVector<mlir::Type> fieldTypes{IntType::get(
      ctx, llvm::APInt(kWidth, 0), llvm::APInt(kWidth, ctors.size() - 1))};
  for (auto &[n, t] : ctors)
    if (t) {
      names.push_back(mlir::StringAttr::get(ctx, n));
      fieldTypes.push_back(t);
    }
  mlir::Type u = RecordType::get(ctx, name, names, fieldTypes);
  if (isVariant(u)) return u;
  for (unsigned i = 0; i < ctors.size(); ++i)
    defineCtor(Ctor{ctors[i].first, u, i, ctors[i].second}, false);
  unions_[u] = members;
  return u;
}

// `atomic t` (ADR 0052, section 1): one integer or bool, which every target
// reads and writes in one instruction, so no cell needs a lock. A range type
// such as `int{0..64}` is a refined cell, and its storage is the range's.
mlir::Type TypeResolver::resolveAtomic(const Node &type) {
  if (type.kids.size() != 2) {
    diags_.error(type.loc, "'atomic' takes one type, as in 'atomic u32'");
    return {};
  }
  mlir::Type elem = resolve(*type.kids[1]);
  if (!elem)
    return {};
  if (!mlir::isa<IntType>(elem) && !elem.isInteger(1)) {
    diags_.error(
        type.kids[1]->loc,
        cat("an atomic cell holds an integer or bool, not ", typeName(elem)));
    return {};
  }
  return AtomicType::get(&ctx_, elem);
}

mlir::Type TypeResolver::resolveAnnot(const Node &annot) {
  if (annot.kids.size() > 1 && annot.kids[1]->kind == NodeKind::None) {
    diags_.error(annot.loc, "only a local 'let' deduces its type after its "
                            "modifiers, as in 'let x : mutable = e'; "
                            "write the type here");
    return {};
  }
  if (annot.kids.size() > 2 && annot.kids[2]->kind != NodeKind::None) {
    diags_.error(annot.kids[2]->loc, "refinements ('where') are not supported yet");
    return {};
  }
  return resolve(*annot.kids[1]);
}

bool isTypeItem(const Node &item) {
  return item.kind == NodeKind::LetItem && item.kids.size() > 3 &&
         item.kids[0]->kids.empty() && item.kids[3]->kind == NodeKind::TypeValue;
}

bool isGenericTypeItem(const Node &item) {
  if (item.kind != NodeKind::LetItem || item.kids.size() < 4 ||
      !item.kids[0]->kids.empty())
    return false;
  const Node &value = *item.kids[3];
  if (value.kind != NodeKind::Lambda || value.kids.empty() ||
      value.kids.back()->kind != NodeKind::TypeValue)
    return false;
  for (size_t i = 0; i + 1 < value.kids.size(); ++i) {
    const Node &p = *value.kids[i];
    // `(t : type)`, or a value parameter `(n : usize)` (ADR 0074).
    if (p.kind != NodeKind::LParam || p.kids.size() < 2 ||
        p.kids[0]->kind != NodeKind::PVar ||
        p.kids[1]->kind != NodeKind::Annot ||
        (p.kids[1]->kids[1]->kind != NodeKind::TypeKind &&
         p.kids[1]->kids[1]->kind != NodeKind::TypeName))
      return false;
  }
  return true;
}

// The parameter names of a generic type item.
static std::vector<std::string> genericParams(const Node &item) {
  std::vector<std::string> out;
  const Node &value = *item.kids[3];
  for (size_t i = 0; i + 1 < value.kids.size(); ++i)
    out.push_back(value.kids[i]->kids[0]->text);
  return out;
}

// The body of the type family `g`, which names a type (#1265), with each
// parameter replaced by its argument in `app`, `log_map r`.
static syntax::NodePtr unfoldFamily(const Generic &g, const Node &app) {
  std::function<syntax::NodePtr(const Node &)> put =
      [&](const Node &n) -> syntax::NodePtr {
    if (n.kind == NodeKind::TypeName || n.kind == NodeKind::Name) {
      auto at = std::find(g.params.begin(), g.params.end(), n.text);
      if (at != g.params.end())
        return syntax::clone(*app.kids[1 + (at - g.params.begin())]);
    }
    syntax::NodePtr copy = syntax::clone(n);
    copy->kids.clear();
    for (const syntax::NodePtr &k : n.kids)
      copy->add(put(*k));
    return copy;
  };
  return put(*g.value->kids[0]);
}

bool TypeResolver::unify(const Node &written, mlir::Type actual,
                         const std::vector<std::string> &params,
                         std::map<std::string, mlir::Type> &bound) const {
  if (!actual) return true;
  // `[m; k]` against a shape argument, tuple<int{2..2}, int{3..3}>: each
  // name binds to its extent (ADR 0074).
  if (auto tuple = mlir::dyn_cast<mlir::TupleType>(actual))
    if (auto elements = shapeElements(written)) {
      if (elements->size() != tuple.size())
        return false;
      for (size_t i = 0; i < elements->size(); ++i) {
        const Node &e = *(*elements)[i];
        if ((e.kind != NodeKind::TypeName && e.kind != NodeKind::Name) ||
            std::find(params.begin(), params.end(), e.text) == params.end())
          continue;
        auto [it, fresh] = bound.emplace(e.text, tuple.getType(i));
        if (!fresh && it->second != tuple.getType(i))
          return false;
      }
      return true;
    }
  switch (written.kind) {
    case NodeKind::TypeName: {
      if (std::find(params.begin(), params.end(), written.text) == params.end())
        return true;  // a concrete type: coercion checks it later
      auto [it, fresh] = bound.emplace(written.text, actual);
      return fresh || it->second == actual;
    }
    case NodeKind::TypeApp: {
      // `log_map r` names its body with `r` put in, so deduce through that.
      if (const Generic *g = generic(written.kids[0]->text);
          g && g->value->flags == "alias" &&
          g->params.size() + 1 == written.kids.size())
        return unify(*unfoldFamily(*g, written), actual, params, bound);
      const Instance *inst = instanceOf(actual);
      if (!inst || written.kids[0]->text != inst->generic ||
          inst->args.size() + 1 != written.kids.size())
        return true;
      for (size_t i = 0; i < inst->args.size(); ++i)
        if (!unify(*written.kids[i + 1], inst->args[i], params, bound))
          return false;
      return true;
    }
    case NodeKind::ArrayType:
    case NodeKind::SliceType: {
      mlir::Type elem;
      if (auto a = mlir::dyn_cast<ArrayType>(actual)) elem = a.getElementType();
      if (auto sl = mlir::dyn_cast<SliceType>(actual)) elem = sl.getElementType();
      return !elem || unify(*written.kids[0], elem, params, bound);
    }
    case NodeKind::Annot:
      return unify(*written.kids[1], actual, params, bound);
    default:
      return true;
  }
}

bool isCoreBuiltin(std::string_view name) {
  return syntax::isCoreBuiltin(name);
}

namespace {

// `let shape = type | Circle of u32 | Empty`: a record with a `tag` and one
// field per payload (struct Ctor in Sema.h).
mlir::Type buildVariant(const std::string &name, const Node &body,
                        TypeResolver &types, syntax::Diagnostics &diags,
                        bool instance, mlir::Type rec) {
  mlir::MLIRContext *ctx = types.boolType().getContext();
  std::vector<std::pair<std::string, mlir::Type>> ctors;
  for (const syntax::NodePtr &c : body.kids) {
    if (!instance && types.isCtorName(c->text)) {
      diags.error(c->loc, cat("the constructor '", c->text,
                              "' is already defined by another type"));
      return {};
    }
    for (auto &[name, t] : ctors)
      if (name == c->text) {
        diags.error(c->loc,
                    cat("the constructor '", c->text, "' is already declared"));
        return {};
      }
    mlir::Type payload;
    if (!c->kids.empty() && c->kids[0]->kind != NodeKind::None) {
      payload = types.resolve(*c->kids[0]);
      if (!payload) return {};
      // `Ok of unit`, as in `result unit e`, carries nothing.
      if (types.isUnit(payload)) payload = {};
      if (payload && mlir::isa<ArrayType>(payload)) {
        // In an instance, at the use that forms it: `result [pt; 1] u8`.
        syntax::SourceLoc at = c->kids[0]->loc;
        if (instance && types.formedAt().line)
          at = types.formedAt();
        diags.error(at, cat("a constructor's payload of type ",
                            typeName(payload), " is not supported yet"));
        return {};
      }
    }
    ctors.push_back({c->text, payload});
  }
  if (ctors.empty()) {
    diags.error(body.loc, "a variant needs at least one constructor");
    return {};
  }
  llvm::SmallVector<mlir::StringAttr> names{mlir::StringAttr::get(ctx, "tag")};
  llvm::SmallVector<mlir::Type> fieldTypes{IntType::get(
      ctx, llvm::APInt(kWidth, 0), llvm::APInt(kWidth, ctors.size() - 1))};
  for (auto &[name, t] : ctors)
    if (t) {
      names.push_back(mlir::StringAttr::get(ctx, name));
      fieldTypes.push_back(t);
    }
  // A recursive variant (ADR 0047) is its leaf type, whose constructors
  // the module's pia.datatype lists.
  mlir::Type variant =
      rec ? rec : mlir::Type(RecordType::get(ctx, name, names, fieldTypes));
  if (types.isVariant(variant)) return variant;  // made before
  if (rec) types.addDatatype(rec);
  for (unsigned i = 0; i < ctors.size(); ++i)
    types.defineCtor(Ctor{ctors[i].first, variant, i, ctors[i].second},
                     !instance);
  return variant;
}

// `@lower(mlir_type, field)` on the record `name` (ADR 0074, section 3):
// checks it and records the view. `$n` splices a value parameter, `$s` a
// shape as `4x4`, and `$t` the buffer's element type parameter. False
// after an error.
bool lowerRecord(const std::string &name, const Node &attr,
                 llvm::ArrayRef<mlir::StringAttr> names,
                 llvm::ArrayRef<mlir::Type> fieldTypes, TypeResolver &types,
                 syntax::Diagnostics &diags) {
  auto usage = [&] {
    diags.error(attr.loc,
                "@lower on a type takes its MLIR type and the field that "
                "holds its elements, as in '@lower(\"memref<4x4xi8>\", "
                "data)'");
    return false;
  };
  if (attr.kids.size() < 2 || attr.kids[0]->kind != NodeKind::StringLit ||
      attr.kids[1]->kind != NodeKind::Name)
    return usage();
  if (attr.kids.size() > 2) {
    diags.error(attr.kids[2]->loc,
                "@lower on a type takes no extent fields yet: every extent "
                "is a literal or a value parameter, which the type gives");
    return false;
  }
  const std::string &field = attr.kids[1]->text;
  auto at = llvm::find_if(
      names, [&](mlir::StringAttr n) { return n.getValue() == field; });
  if (at == names.end()) {
    diags.error(attr.kids[1]->loc,
                cat("'", name, "' has no field '", field, "' to lower"));
    return false;
  }
  unsigned index = at - names.begin();
  mlir::Type buffer = fieldTypes[index], element;
  if (auto a = mlir::dyn_cast<ArrayType>(buffer))
    element = a.getElementType();
  else if (auto sl = mlir::dyn_cast<SliceType>(buffer))
    element = sl.getElementType();
  if (!element ||
      !(mlir::isa<IntType>(element) || element == types.boolType() ||
        mlir::isa<mlir::FloatType>(element))) {
    diags.error(attr.kids[1]->loc,
                cat("the field '", field, "' of '", name, "' is ",
                    typeName(buffer),
                    "; a lowered type's elements are an array or a slice "
                    "of integers, bools or floats"));
    return false;
  }

  // Splices first, then the type: `memref<` extents `x` element `>`.
  const std::string &spelling = attr.kids[0]->text;
  std::string text = spelling.substr(1, spelling.size() - 2);
  // `shown` is the text for messages, with `$t` where the element is.
  std::string spliced, shown;
  constexpr llvm::StringLiteral kElement = "$";
  for (size_t i = 0; i < text.size(); ++i) {
    if (text[i] != '$') {
      if (!std::isspace(static_cast<unsigned char>(text[i]))) {
        spliced += text[i];
        shown += text[i];
      }
      continue;
    }
    size_t end = i + 1;
    while (end < text.size() &&
           (std::isalnum(static_cast<unsigned char>(text[end])) ||
            text[end] == '_' || text[end] == '\''))
      ++end;
    std::string splice = text.substr(i + 1, end - i - 1);
    i = end - 1;
    if (const TypeResolver::ValueArg *v = types.valueParam(splice)) {
      std::string value;
      if (!v->isShape)
        value = llvm::toString(v->value, 10, /*Signed=*/true);
      for (size_t k = 0; v->isShape && k < v->shape.size(); ++k)
        value += (k ? "x" : "") + llvm::toString(v->shape[k], 10, true);
      spliced += value;
      shown += value;
      continue;
    }
    if (mlir::Type t = types.typeParam(splice)) {
      if (t != element) {
        diags.error(attr.loc, cat("@lower on '", name, "' splices '$", splice,
                                  "', which is ", typeName(t),
                                  ", not the element type of '", field,
                                  "'; a type's lowering splices only its "
                                  "elements' type, for now"));
        return false;
      }
      spliced += kElement;
      shown += cat("$", splice);
      continue;
    }
    diags.error(attr.loc, cat("@lower on '", name, "' splices '$", splice,
                              "', which is not a value or type parameter "
                              "of '",
                              name, "'"));
    return false;
  }

  llvm::StringRef rest(spliced);
  // A `vector` is a value (ADR 0087): its lanes are part of it, so they
  // are an array, never a loan.
  bool vector = rest.consume_front("vector<");
  if (vector && !mlir::isa<ArrayType>(buffer)) {
    diags.error(attr.kids[1]->loc,
                cat("'", name, "' lowers to '", shown,
                    "', a value, so its "
                    "lanes '",
                    field, "' are an array, not ", typeName(buffer)));
    return false;
  }
  // A tensor is a value, which a lowering reads as a tensor of its
  // buffer's view, and writes only as a destination (ADR 0074, step 3b).
  bool tensor = !vector && rest.consume_front("tensor<");
  if ((!vector && !tensor && !rest.consume_front("memref<")) ||
      !rest.consume_back(">")) {
    diags.error(attr.loc, cat("@lower on '", name, "' names '", shown,
                              "'; a type lowers to a ranked memref or "
                              "tensor, as in 'memref<4x4xi8>', or to a "
                              "vector, as in 'vector<4xf32>'"));
    return false;
  }
  TypeResolver::TypeLowering l;
  l.vector = vector;
  l.tensor = tensor;
  l.field = field;
  l.fieldIndex = index;
  l.text = shown;
  l.at = attr.loc;
  uint64_t count = 1;
  for (;;) {
    size_t digits = 0;
    while (digits < rest.size() &&
           std::isdigit(static_cast<unsigned char>(rest[digits])))
      ++digits;
    if (digits == 0 || digits >= rest.size() || rest[digits] != 'x')
      break;
    uint64_t extent = 0;
    if (rest.substr(0, digits).getAsInteger(10, extent) || extent == 0 ||
        count > (uint64_t(1) << 48) / extent) {
      diags.error(attr.loc, cat("@lower on '", name, "' names '", shown,
                                "', whose extents are not each between 1 "
                                "and 2^48 in all"));
      return false;
    }
    count *= extent;
    l.extents.push_back(static_cast<int64_t>(extent));
    rest = rest.drop_front(digits + 1);
  }
  if (rest.starts_with("?")) {
    diags.error(attr.loc, cat("@lower on '", name, "' names '", shown,
                              "'; a '?' extent, fixed at run time, is not "
                              "built yet"));
    return false;
  }
  if (l.extents.empty() || rest.empty() || rest.contains(',')) {
    diags.error(attr.loc,
                cat("@lower on '", name, "' names '", shown,
                    "'; a type lowers to a ranked memref or tensor of static "
                    "extents with the identity layout, as in "
                    "'memref<4x4xi8>'"));
    return false;
  }
  if (vector && l.extents.size() != 1) {
    diags.error(attr.loc, cat("@lower on '", name, "' names '", shown,
                              "'; a type lowers to a vector of one "
                              "dimension, as in 'vector<4xf32>'"));
    return false;
  }
  if (rest != kElement)
    l.element = rest.str();
  if (auto a = mlir::dyn_cast<ArrayType>(buffer); a && a.getLength() != count) {
    diags.error(attr.loc,
                cat("@lower on '", name, "' names '", shown, "', of ", count,
                    " elements, but '", field, "' holds ", a.getLength()));
    return false;
  }
  types.lowerType(name, std::move(l));
  return true;
}

// `@fp(reassoc)`, `@fp(contract)` or both on a type (ADR 0012): a type of
// one float field, which a distinct type over f32 or f64 is, whose `+ - *
// /` carry the licence. In a generic type's definition the field is a
// type parameter, a record of no fields, and each instance is checked.
static bool licenseRecord(const std::string &name, const Node &attr,
                          llvm::ArrayRef<mlir::StringAttr> names,
                          llvm::ArrayRef<mlir::Type> fieldTypes,
                          TypeResolver &types, syntax::Diagnostics &diags) {
  unsigned flags = 0;
  bool ok = !attr.kids.empty();
  for (const syntax::NodePtr &k : attr.kids) {
    if (k->kind == NodeKind::Name && k->text == "reassoc")
      flags |= TypeResolver::kReassoc;
    else if (k->kind == NodeKind::Name && k->text == "contract")
      flags |= TypeResolver::kContract;
    else
      ok = false;
  }
  if (!ok) {
    diags.error(attr.loc, "@fp takes reassoc, contract or both, as in "
                          "@fp(reassoc, contract)");
    return false;
  }
  if (names.size() == 1) {
    if (auto stand = mlir::dyn_cast<RecordType>(fieldTypes[0]);
        stand && stand.getFieldNames().empty())
      return true;
    if (mlir::isa<mlir::FloatType>(fieldTypes[0])) {
      types.licenseFloats(name, flags);
      return true;
    }
  }
  diags.error(attr.loc,
              cat("@fp on a type licenses the arithmetic of one float, "
                  "as in 'let fast = let (t : type) => type t "
                  "@fp(reassoc, contract)'; '",
                  name, "' is not a type of one f32 or f64"));
  return false;
}

// The function type a function reference field holds at run time
// (ADR 0071): integers, bools, floats and fixed arrays of them in, a
// scalar or unit out, as a mutable local reference takes.
mlir::Type functionReferenceType(const Node &arrow, TypeResolver &types,
                                 syntax::Diagnostics &diags) {
  auto scalar = [](mlir::Type t) {
    return t && (mlir::isa<IntType>(t) || t.isInteger(1) ||
                 mlir::isa<mlir::FloatType>(t));
  };
  // A fixed array travels as the address of its first element, which is
  // what C passes for `const T *`, so qsort can call a comparator; a
  // slice as that address and its length.
  auto scalarArray = [&](mlir::Type t) {
    if (auto s = mlir::dyn_cast_or_null<SliceType>(t))
      return scalar(s.getElementType());
    auto a = mlir::dyn_cast_or_null<ArrayType>(t);
    return a && scalar(a.getElementType());
  };
  llvm::SmallVector<mlir::Type> inputs, results;
  const Node *cur = &arrow;
  for (; cur->kind == NodeKind::ArrowType; cur = cur->kids[1].get()) {
    const Node &d = *cur->kids[0];
    if (!d.kids[0]->text.empty()) {
      diags.error(d.loc, "a parameter of a stored function reference takes "
                         "no modifiers yet (ADR 0071)");
      return {};
    }
    // `() -> t` takes nothing, as `let f () : t` does.
    if (cur == &arrow && isUnitDomain(d) &&
        cur->kids[1]->kind != NodeKind::ArrowType)
      continue;
    mlir::Type t = types.resolve(*d.kids[1]);
    if (!t)
      return {};
    if (!scalar(t) && !scalarArray(t)) {
      diags.error(d.loc, "a stored function reference takes integers, bools, "
                         "floats, and fixed arrays and slices of them, for "
                         "now (ADR 0071)");
      return {};
    }
    inputs.push_back(t);
  }
  mlir::Type r = types.resolve(*cur);
  if (!r)
    return {};
  if (!scalar(r) && !types.isUnit(r)) {
    diags.error(cur->loc, "a stored function reference returns an integer, a "
                          "bool, a float or unit for now (ADR 0071)");
    return {};
  }
  if (!types.isUnit(r))
    results.push_back(r);
  return mlir::FunctionType::get(types.boolType().getContext(), inputs,
                                 results);
}

}  // namespace

// The type a `type <body>` value denotes, named `name`: a record, a
// variant, or another type. An instance's constructors are not global.
static mlir::Type buildType(const std::string &name, const Node &value,
                     TypeResolver &types, syntax::Diagnostics &diags,
                     bool instance, mlir::Type rec = {}) {
  const Node &body = *value.kids[0];
  // `@linear` (#56) is read by IRGen; `@derive` is expanded before this.
  // `@lower` is read once the record is built.
  const Node *lower = nullptr;
  const Node *fp = nullptr;
  for (const syntax::NodePtr &attr : value.kids[1]->kids) {
    if (attr->text == "lower" && body.kind == NodeKind::RecordType) {
      lower = attr.get();
      continue;
    }
    if (attr->text == "fp") {
      fp = attr.get();
      continue;
    }
    if (attr->text == "lower")
      diags.error(attr->loc, "@lower on a type is for a record whose field "
                             "holds its elements, as in 'type { data : "
                             "[i8; 16] } @lower(\"memref<4x4xi8>\", data)'");
    else if (attr->text != "linear" && attr->text != "sealed" &&
             attr->text != "secret" && attr->text != "concurrent" &&
             attr->text != "sendable" && attr->text != "shareable" &&
             attr->text != "local" && attr->text != "migrates" &&
             attr->text != "waits" && attr->text != "side")
      diags.error(attr->loc, cat("the attribute @", attr->text,
                                 " on a type is not supported yet"));
  }
  // `type { ... } where p` on a record is its invariant over all its
  // fields (ADR 0074, step 1); on any other type it is not built yet.
  const Node *invariant = nullptr;
  if (value.kids.size() > 2 && value.kids[2]->kind != NodeKind::None) {
    if (body.kind != NodeKind::RecordType) {
      diags.error(value.kids[2]->loc,
                  "refinements ('where') are not supported yet");
      return {};
    }
    invariant = value.kids[2].get();
  }
  mlir::MLIRContext *ctx = types.boolType().getContext();
  if (body.kind == NodeKind::Variants)
    return buildVariant(name, body, types, diags, instance, rec);
  if (body.kind != NodeKind::RecordType) return types.resolve(body);
  llvm::SmallVector<mlir::StringAttr> names;
  llvm::SmallVector<mlir::Type> fieldTypes;
  llvm::SmallVector<unsigned> spec; // spec fields (ADR 0058)
  llvm::SmallVector<unsigned> lent; // fields that hold a loan (ADR 0105)
  std::vector<std::pair<std::string, const Node *>> refined;
  for (const syntax::NodePtr &f : body.kids) {
    // `p : real where 0.0 <= p && p <= 1.0`: the predicate holds of every
    // value of the record, with the field's name standing for the field.
    const Node &annot = *f->kids[0];
    bool where = annot.kids.size() > 2 && annot.kids[2]->kind != NodeKind::None;
    if (where) refined.emplace_back(f->text, annot.kids[2].get());
    const Node &ftype = *annot.kids[1];
    mlir::Type t;
    if (ftype.kind == NodeKind::ArrowType && !where) {
      // `op : (x : u8) -> u8 requires x < 50`: the field holds a function
      // reference (ADR 0071), the address of a function checked against
      // the arrow where it is stored.
      t = functionReferenceType(ftype, types, diags);
      if (t)
        types.setFieldArrow(name, f->text, &ftype);
    } else {
      t = where ? types.resolve(ftype) : types.resolveAnnot(annot);
    }
    if (!t) return {};
    // `src : borrowed c`: the field holds a shared, read-only loan of a
    // value its record does not own (ADR 0105, step 3). It is the only
    // modifier a field takes.
    const std::string &mods = f->kids[0]->kids[0]->text;
    bool lentField = mods == "borrowed";
    if (!mods.empty() && !lentField) {
      diags.error(f->loc, mods.rfind("borrowed", 0) == 0
                              ? cat("a field holds a loan only as 'borrowed', "
                                    "read-only, with no lender named, as in "
                                    "'src : borrowed c'; '",
                                    mods, "' is not supported")
                              : "a field cannot have modifiers other than "
                                "'borrowed', as in 'src : borrowed c'");
      return {};
    }
    if (lentField && f->flags == "spec") {
      diags.error(f->loc, "a spec field cannot hold a loan");
      return {};
    }
    if (lentField && (mlir::isa<mlir::FunctionType, ArrayType, AtomicType>(t) ||
                      ftype.kind == NodeKind::ArrowType)) {
      diags.error(f->loc,
                  cat("a field holds a loan of a value, such as a record "
                      "or a container, not of ",
                      typeName(t)));
      return {};
    }
    if (types.isUnit(t)) {
      diags.error(f->loc, "a field cannot have type unit");
      return {};
    }
    if (mlir::isa<AtomicType>(t)) {
      diags.error(f->loc, "a record field cannot be an atomic cell yet "
                          "(ADR 0052); pass the cell as a borrowed "
                          "parameter beside the record");
      return {};
    }
    for (mlir::StringAttr n : names)
      if (n.getValue() == f->text) {
        diags.error(f->loc,
                    cat("the field '", f->text, "' is already declared"));
        return {};
      }
    if (f->flags == "spec")
      spec.push_back(names.size());
    if (lentField)
      lent.push_back(names.size());
    names.push_back(mlir::StringAttr::get(ctx, f->text));
    fieldTypes.push_back(t);
  }
  if (names.empty()) {
    diags.error(body.loc, "a record needs at least one field");
    return {};
  }
  // The invariant goes last, after the fields' own refinements, so a field
  // bound it relies on, such as `rows : usize where rows <= 65536`, is
  // assumed first. Its empty name means every field is in scope.
  // Constraints on the arguments, `where supports t k`, are checked here,
  // once per instance, and leave the invariant (ADR 0087).
  if (invariant && instance) {
    bool ok = true;
    invariant = types.checkTypeConstraints(name, *invariant, ok);
    if (!ok)
      return {};
  }
  if (invariant)
    refined.emplace_back("", invariant);
  if (!refined.empty()) types.refine(name, std::move(refined));
  if (lower && !lowerRecord(name, *lower, names, fieldTypes, types, diags))
    return {};
  // A wrong licence is reported, and the type is still the record, so
  // its uses say nothing more.
  if (fp)
    licenseRecord(name, *fp, names, fieldTypes, types, diags);
  return RecordType::get(ctx, name, names, fieldTypes, spec, lent);
}

const Node *TypeResolver::checkTypeConstraints(const std::string &instance,
                                               const Node &p, bool &ok) {
  auto isAnd = [](const Node &n) {
    return n.kind == NodeKind::Apply && n.kids.size() == 3 &&
           n.kids[0]->kind == NodeKind::Name && n.kids[0]->text == "and";
  };
  std::vector<const Node *> conjuncts, kept;
  std::function<void(const Node &)> split = [&](const Node &n) {
    if (isAnd(n)) {
      split(*n.kids[1]);
      split(*n.kids[2]);
      return;
    }
    conjuncts.push_back(&n);
  };
  split(p);
  // The arguments: type parameters as types, value parameters as
  // int{v..v}.
  std::map<std::string, mlir::Type> bound;
  std::set<std::string> valueNames;
  if (!typeScopes_.empty())
    bound = typeScopes_.back();
  for (const auto &[name, arg] : values_) {
    if (arg.isShape)
      continue;
    bound[name] = IntType::get(&ctx_, arg.value, arg.value);
    valueNames.insert(name);
  }
  for (const Node *c : conjuncts) {
    bool constraint = c->kind == NodeKind::Apply && !c->kids.empty() &&
                      c->kids[0]->kind == NodeKind::Name &&
                      isTypePredicate(c->kids[0]->text);
    if (!constraint) {
      kept.push_back(c);
      continue;
    }
    if (std::optional<std::string> why =
            checkTypePredicate_(*c, bound, valueNames)) {
      // At the use that forms the instance, which is what is wrong.
      diags_.error(formedAt_.line ? formedAt_ : c->loc,
                   cat("'", instance, "' cannot be formed: ", *why));
      ok = false;
    }
  }
  if (kept.size() == conjuncts.size())
    return &p;
  if (kept.empty())
    return nullptr;
  syntax::NodePtr rest = syntax::clone(*kept[0]);
  for (size_t i = 1; i < kept.size(); ++i) {
    syntax::NodePtr both = syntax::makeNode(NodeKind::Apply, kept[i]->loc);
    both->add(syntax::makeNode(NodeKind::Name, kept[i]->loc, "and"));
    both->add(std::move(rest));
    both->add(syntax::clone(*kept[i]));
    rest = std::move(both);
  }
  residues_.push_back(std::move(rest));
  return residues_.back().get();
}

mlir::Type TypeResolver::instantiate(const std::string &name,
                                     llvm::ArrayRef<mlir::Type> args,
                                     syntax::SourceLoc at) {
  const Generic *g = generic(name);
  if (!g) return {};
  bool hasValues = std::any_of(g->valueTypes.begin(), g->valueTypes.end(),
                               [](const Node *v) { return v != nullptr; });
  if (args.size() != g->params.size()) {
    diags_.error(at, cat("'", name, "' takes ", g->params.size(),
                         (hasValues ? " argument" : " type argument"),
                         (g->params.size() == 1 ? "" : "s"), ", given ",
                         args.size()));
    return {};
  }
  // A value argument is int{v..v}, and is spelled v: `vec<u8, 4>`.
  ValueArgs values;
  std::string key = cat(name, "<");
  for (size_t i = 0; i < args.size(); ++i) {
    const Node *valueType =
        i < g->valueTypes.size() ? g->valueTypes[i] : nullptr;
    if (!valueType) {
      key += (i ? ", " : "") + typeName(args[i]);
      continue;
    }
    if (valueType->text == "shape") {
      std::optional<std::string> spelled = spellShape(args[i]);
      if (!spelled) {
        diags_.error(at, cat("'", g->params[i], "' of '", name,
                             "' is a shape: give its extents, as in '[4; 4]'"));
        return {};
      }
      key += (i ? ", " : "") + *spelled;
      ValueArg arg{usize(), llvm::APInt(kWidth, 0)};
      arg.isShape = true;
      auto tuple = mlir::cast<mlir::TupleType>(args[i]);
      for (mlir::Type e : tuple.getTypes())
        arg.shape.push_back(mlir::cast<IntType>(e).getLo().sextOrTrunc(kWidth));
      values[g->params[i]] = std::move(arg);
      continue;
    }
    auto single = mlir::dyn_cast<IntType>(args[i]);
    if (!single || single.getLo() != single.getHi()) {
      diags_.error(at, cat("'", g->params[i], "' of '", name,
                           "' is a value: give an integer, not ",
                           typeName(args[i])));
      return {};
    }
    mlir::Type want = resolve(*valueType);
    if (!want)
      return {};
    llvm::APInt v = single.getLo().sextOrTrunc(kWidth);
    key += (i ? ", " : "") + llvm::toString(v, 10, true);
    values[g->params[i]] = ValueArg{want, v};
  }
  key += ">";
  if (auto it = instances_.find(key); it != instances_.end()) return it->second;
  if (instantiating_.count(key)) {
    diags_.error(at, cat("the generic type '", name,
                         "' contains itself; "
                         "recursive types are not supported yet"));
    return {};
  }
  instantiating_.insert(key);
  // An instance of a recursive variant is a leaf, known before its body
  // is built, so the body can refer to it (ADR 0047).
  mlir::Type rec;
  if (g->rec && g->value->kids[0]->kind == NodeKind::Variants) {
    rec = RecType::get(context(), key);
    instances_[key] = rec;
    instanceOf_.try_emplace(
        rec, Instance{name, std::vector<mlir::Type>(args.begin(), args.end())});
  }
  std::map<std::string, mlir::Type> scope;
  for (size_t i = 0; i < args.size(); ++i)
    if (!values.count(g->params[i]))
      scope[g->params[i]] = args[i];
  // The body sees only its parameters and top-level names.
  std::vector<std::map<std::string, mlir::Type>> saved;
  saved.swap(typeScopes_);
  if (!scope.empty())
    instanceTypes_[key] = scope;
  pushTypeScope(std::move(scope));
  if (!values.empty())
    valueArgs_[key] = values;
  ValueArgs savedValues = std::move(values_);
  values_ = std::move(values);
  syntax::SourceLoc savedAt = formedAt_;
  formedAt_ = at;
  // A sort of a theory over types (#1404), `let T.s = let (k : type) =>
  // type #sort`: one uninterpreted sort per list of arguments.
  const Node &body = *g->value->kids[0];
  bool sort = body.kind == NodeKind::TypeName && body.text == "#sort";
  mlir::Type t =
      sort ? SortType::get(context(), key)
           : buildType(key, *g->value, *this, diags_, /*instance=*/true, rec);
  formedAt_ = savedAt;
  values_ = std::move(savedValues);
  typeScopes_.swap(saved);
  instantiating_.erase(key);
  if (!t) {
    if (rec) {
      instances_.erase(key);
      instanceOf_.erase(rec);
    }
    return {};
  }
  instances_[key] = t;
  // An alias such as `let id = let (t : type) => type t` makes no new type.
  if (auto r = mlir::dyn_cast<RecordType>(t); (r && r.getName() == key) || sort)
    instanceOf_.try_emplace(
        t, Instance{name, std::vector<mlir::Type>(args.begin(), args.end())});
  if (g->value->kids.size() > 3 && onTypeTheory_)
    onTypeTheory_(*g, args, at);
  return t;
}

namespace {

// `let name = type <body>`: a record, or another name for a type.
void defineType(const Node &item, TypeResolver &types,
                syntax::Diagnostics &diags) {
  if (types.named(item.text) || types.builtin(item.text) ||
      types.generic(item.text)) {
    diags.error(item.loc, cat("the type '", item.text, "' is already defined"));
    return;
  }
  // A theory's `let sort s` (ADR 0036): an uninterpreted sort, which the
  // theory pass writes as a type item whose body is `#sort`.
  const Node &body = *item.kids[3]->kids[0];
  if (body.kind == NodeKind::TypeName && body.text == "#sort") {
    types.define(item.text, SortType::get(types.context(), item.text));
    return;
  }
  mlir::Type t = buildType(item.text, *item.kids[3], types, diags, false);
  if (t) types.define(item.text, t);
}

// `let name = let (t : type) ... => type <body>`: recorded, and made
// for each list of arguments it is used with. Its constructors are known
// by name now, so a constructor can choose the instance from its payload.
void defineGenericType(const Node &item, TypeResolver &types,
                       syntax::Diagnostics &diags) {
  if (types.named(item.text) || types.builtin(item.text) ||
      types.generic(item.text)) {
    diags.error(item.loc, cat("the type '", item.text, "' is already defined"));
    return;
  }
  const Node &value = *item.kids[3]->kids.back();
  Generic g{item.text, genericParams(item), &value, item.loc};
  g.rec = item.flags.find("rec") != std::string::npos;
  // `(n : usize)`: a value parameter (ADR 0074, section 2), of an integer
  // type, so that its arguments are literals that instances compare.
  const Node &lambda = *item.kids[3];
  for (size_t i = 0; i + 1 < lambda.kids.size(); ++i) {
    const Node &annot = *lambda.kids[i]->kids[1];
    if (annot.kids[1]->kind == NodeKind::TypeKind) {
      g.valueTypes.push_back(nullptr);
      continue;
    }
    // `(s : shape)`: a list of extents, `[4; 4]`, whose length is its rank.
    if (annot.kids[1]->text == "shape") {
      g.valueTypes.push_back(annot.kids[1].get());
      continue;
    }
    mlir::Type t = types.builtin(annot.kids[1]->text);
    if (!t || !mlir::isa<IntType>(t)) {
      diags.error(annot.loc, cat("the value parameter '", g.params[i],
                                 "' must have an integer type, such as "
                                 "usize, or be a shape, for now"));
      return;
    }
    g.valueTypes.push_back(annot.kids[1].get());
  }
  std::set<std::string> seen;
  for (const std::string &p : g.params)
    if (!seen.insert(p).second) {
      diags.error(item.loc,
                  cat("the type parameter '", p, "' is declared twice"));
      return;
    }
  const Node &body = *value.kids[0];
  if (body.kind == NodeKind::Variants) {
    for (size_t i = 0; i < body.kids.size(); ++i) {
      const Node &c = *body.kids[i];
      if (types.isCtorName(c.text)) {
        diags.error(c.loc, cat("the constructor '", c.text,
                               "' is already defined by another type"));
        return;
      }
      const Node *payload = !c.kids.empty() && c.kids[0]->kind != NodeKind::None
                                ? c.kids[0].get()
                                : nullptr;
      types.defineGenericCtor(
          GenericCtor{c.text, item.text, static_cast<unsigned>(i), payload});
    }
  }
  types.defineGeneric(std::move(g));
}

void typeNames(const Node &n, std::set<std::string> &out) {
  if (n.kind == NodeKind::TypeName) out.insert(n.text);
  for (const syntax::NodePtr &k : n.kids) typeNames(*k, out);
}

// `uses` and what the generic types among them mention: an instance of a
// generic type is built where it is first used, so what its body names has to
// be defined by then (#1865).
void throughGenerics(std::set<std::string> &uses, TypeResolver &types) {
  std::vector<std::string> work(uses.begin(), uses.end());
  while (!work.empty()) {
    const Generic *g = types.generic(work.back());
    work.pop_back();
    if (!g)
      continue;
    std::set<std::string> body;
    typeNames(*g->value, body);
    for (const std::string &p : g->params)
      body.erase(p);
    for (const std::string &u : body)
      if (uses.insert(u).second)
        work.push_back(u);
  }
}

// Defines each type after the types it mentions, so a type may use one
// defined later in the file, as metaprograms often produce. Types left in a
// cycle are defined in source order, which reports the unknown name.
namespace {

// The last part of a qualified name: `box` of `Pia.Mem.Box.box`.
std::string lastPart(const std::string &n) {
  size_t dot = n.rfind('.');
  return dot == std::string::npos ? n : n.substr(dot + 1);
}

// The indirections a recursive occurrence may sit in (ADR 0047, section
// 2): they hold their argument behind a pointer, so the type's size is
// known. The prelude's `Indirect` concept over type constructors waits for
// concepts on them; until then these are the ones.
bool isIndirect(const std::string &n) {
  std::string b = lastPart(n);
  return b == "box" || b == "vec" || b == "ref" || b == "weak";
}

// ADR 0047, step 1: explicit, regular, guarded and inhabited recursion.
// Returns the names of the recursive types that pass, which are not built
// yet.
std::set<std::string> checkRecursion(const Node &program,
                                     syntax::Diagnostics &diags) {
  std::vector<syntax::TypeItem> items = syntax::typeItems(program);
  std::set<std::string> out;
  for (const std::vector<const syntax::TypeItem *> &group :
       syntax::typeCycles(items)) {
    std::set<std::string> names;
    for (const syntax::TypeItem *t : group) names.insert(t->item->text);
    auto list = [&] {
      std::string s;
      for (size_t i = 0; i < group.size(); ++i)
        s += (i == 0 ? "'" : i + 1 == group.size() ? "' and '" : "', '") +
             group[i]->item->text;
      return cat(s, "'");
    };
    bool ok = true;
    // 1. Explicit: every type in the cycle is marked.
    for (const syntax::TypeItem *t : group)
      if (!t->rec) {
        ok = false;
        if (group.size() == 1)
          diags.error(t->item->loc, cat("'", t->item->text,
                                        "' refers to itself; declare it "
                                        "'let rec ",
                                        t->item->text, " = ...' (ADR 0047)"));
        else
          diags.error(t->item->loc,
                      cat(list(), " refer to each other; declare '",
                          t->item->text,
                          "' with 'let rec' too, as every "
                          "type in the cycle must be (ADR 0047)"));
      }
    // 2. Guarded and regular: every cycle goes through an indirection, so
    // each type has a size, and a generic occurrence applies the type to
    // its own parameters, in order. An occurrence outside an indirection
    // is an edge of the "holds directly" graph, which must have no cycle.
    struct Direct {
      std::string from, to;
      syntax::SourceLoc at;
    };
    std::vector<Direct> direct;
    for (const syntax::TypeItem *t : group) {
      std::function<void(const Node &, bool)> walk = [&](const Node &n,
                                                         bool guarded) {
        if (n.kind == NodeKind::TypeApp && !n.kids.empty() &&
            n.kids[0]->kind == NodeKind::TypeName) {
          const std::string &head = n.kids[0]->text;
          if (names.count(head)) {
            if (!guarded) direct.push_back({t->item->text, head, n.loc});
            bool regular = n.kids.size() == t->params.size() + 1;
            for (size_t i = 1; regular && i < n.kids.size(); ++i)
              regular = n.kids[i]->kind == NodeKind::TypeName &&
                        n.kids[i]->text == t->params[i - 1];
            if (!regular) {
              ok = false;
              std::string own = head;
              for (const std::string &p : t->params)
                own += cat(" ", p);
              diags.error(n.loc, cat("the recursive occurrence of '", head,
                                     "' must apply it to its own parameters "
                                     "in order, as '",
                                     own, "' (regular recursion, ADR 0047)"));
            }
            for (size_t i = 1; i < n.kids.size(); ++i) walk(*n.kids[i], guarded);
            return;
          }
          bool inner = guarded || isIndirect(head);
          for (size_t i = 1; i < n.kids.size(); ++i) walk(*n.kids[i], inner);
          return;
        }
        if (n.kind == NodeKind::TypeName && names.count(n.text)) {
          if (!t->params.empty()) {
            ok = false;
            std::string own = n.text;
            for (const std::string &p : t->params)
              own += cat(" ", p);
            diags.error(n.loc, cat("the recursive occurrence of '", n.text,
                                   "' must apply it to its own parameters "
                                   "in order, as '",
                                   own, "' (regular recursion, ADR 0047)"));
          } else if (!guarded) {
            direct.push_back({t->item->text, n.text, n.loc});
          }
          return;
        }
        for (const syntax::NodePtr &k : n.kids) walk(*k, guarded);
      };
      walk(*t->body->kids[0], false);
    }
    // A direct edge from a to b on a cycle of direct edges: b reaches a.
    auto reaches = [&](const std::string &from, const std::string &to) {
      std::set<std::string> seen;
      std::vector<std::string> todo{from};
      while (!todo.empty()) {
        std::string v = todo.back();
        todo.pop_back();
        if (v == to) return true;
        if (!seen.insert(v).second) continue;
        for (const Direct &d : direct)
          if (d.from == v) todo.push_back(d.to);
      }
      return false;
    };
    for (const Direct &d : direct)
      if (reaches(d.to, d.from)) {
        ok = false;
        if (d.from == d.to)
          diags.error(d.at, cat("'", d.from, "' holds '", d.to,
                                "' directly here, so it would have no size; "
                                "a recursive occurrence must be inside an "
                                "indirection, such as 'box ",
                                d.to, "' or 'vec ", d.to, "' (ADR 0047)"));
        else
          diags.error(d.at,
                      cat("'", d.from, "' holds '", d.to,
                          "' directly here, and '", d.to, "' holds '", d.from,
                          "' the same way, so neither would "
                          "have a size; put one inside an indirection, "
                          "such as 'box ",
                          d.to, "' (ADR 0047)"));
      }
    // 3. Inhabited: some value can be built without already having one.
    // A least fixed point over the group; outside types are inhabited.
    std::map<std::string, bool> inhabited;
    for (const std::string &n : names) inhabited[n] = false;
    std::function<bool(const Node &)> inh = [&](const Node &n) -> bool {
      switch (n.kind) {
        case NodeKind::TypeName:
          return names.count(n.text) ? inhabited[n.text] : true;
        case NodeKind::TypeApp: {
          if (n.kids.empty() || n.kids[0]->kind != NodeKind::TypeName) return true;
          const std::string &head = n.kids[0]->text;
          if (names.count(head)) return inhabited[head];
          std::string b = lastPart(head);
          // An empty vector, None and a dangling weak need nothing.
          if (b == "vec" || b == "option" || b == "weak") return true;
          for (size_t i = 1; i < n.kids.size(); ++i)
            if (!inh(*n.kids[i])) return false;
          return true;
        }
        case NodeKind::Variants:
          for (const syntax::NodePtr &c : n.kids)
            if (c->kids.empty() || c->kids[0]->kind == NodeKind::None ||
                inh(*c->kids[0]))
              return true;
          return false;
        default:
          for (const syntax::NodePtr &k : n.kids)
            if (!inh(*k)) return false;
          return true;
      }
    };
    for (bool changed = true; changed;) {
      changed = false;
      for (const syntax::TypeItem *t : group)
        if (!inhabited[t->item->text] && inh(*t->body->kids[0])) {
          inhabited[t->item->text] = true;
          changed = true;
        }
    }
    for (const syntax::TypeItem *t : group)
      if (!inhabited[t->item->text]) {
        ok = false;
        // A lifted payload record's variant says it.
        if (t->item->flags.find("payload") != std::string::npos) continue;
        diags.error(
            t->item->loc,
            cat("'", t->item->text,
                "' has no values: each of its "
                "constructors needs a value of a recursive type to build "
                "one, and a box is never empty; add a constructor without "
                "one, or hold it in 'option' or 'vec' (ADR 0047)"));
      }
    if (ok)
      for (const std::string &n : names) out.insert(n);
  }
  return out;
}

}  // namespace

void defineTypes(const Node &program, TypeResolver &types,
                 syntax::Diagnostics &diags) {
  // A type's attributes come after it, where this reads them; one before
  // the '=' would be dropped, and @linear with it (#1741).
  for (const syntax::NodePtr &item : program.kids) {
    if (!isTypeItem(*item) && !isGenericTypeItem(*item))
      continue;
    for (const syntax::NodePtr &k : item->kids[1]->kids)
      if (k->kind == NodeKind::Attrs)
        for (const syntax::NodePtr &attr : k->kids)
          diags.error(attr->loc,
                      "a type's attributes come after it, as in 'let " +
                          item->text + " = type ... @" + attr->text + "'");
  }
  // Recursive types (ADR 0047): a group of `let rec` types that passes
  // step 1's checks is built if it has a variant. Each variant of the
  // group is a leaf type, !pia.rec<"name">, defined first, so the
  // records of the group (such as lifted payloads) can hold it inside a
  // box or vec; the variants' constructors are built last. A group that
  // fails, or holds only records, is set aside.
  std::set<std::string> asideNames, leafNames;
  std::vector<const Node *> leaves;
  std::vector<syntax::TypeItem> items = syntax::typeItems(program);
  std::set<std::string> passing = checkRecursion(program, diags);
  auto isVariantItem = [](const Node &item) {
    const Node &value = isGenericTypeItem(item) ? *item.kids[3]->kids.back()
                                                : *item.kids[3];
    return value.kids[0]->kind == NodeKind::Variants;
  };
  for (const std::vector<const syntax::TypeItem *> &g : syntax::typeCycles(items)) {
    bool pass = true, variant = false;
    for (const syntax::TypeItem *t : g) {
      if (!passing.count(t->item->text)) pass = false;
      if (isVariantItem(*t->item)) variant = true;
    }
    for (const syntax::TypeItem *t : g) {
      if (!pass || !variant) {
        asideNames.insert(t->item->text);
        if (pass) types.markRecursive(t->item->text);
      } else if (isTypeItem(*t->item) && isVariantItem(*t->item)) {
        leafNames.insert(t->item->text);
      }
    }
  }
  for (const syntax::NodePtr &item : program.kids)
    if (leafNames.count(item->text)) {
      if (types.named(item->text) || types.builtin(item->text) ||
          types.generic(item->text)) {
        diags.error(item->loc,
                    cat("the type '", item->text, "' is already defined"));
        continue;
      }
      types.define(item->text, RecType::get(types.context(), item->text));
      leaves.push_back(item.get());
    }
  for (const syntax::NodePtr &item : program.kids)
    if (isGenericTypeItem(*item) && !asideNames.count(item->text))
      defineGenericType(*item, types, diags);
  std::vector<const Node *> pending;
  std::set<std::string> declared;
  for (const syntax::NodePtr &item : program.kids)
    if (isTypeItem(*item) && !asideNames.count(item->text) &&
        !leafNames.count(item->text)) {
      pending.push_back(item.get());
      declared.insert(item->text);
    }
  std::set<std::string> done;
  while (!pending.empty()) {
    std::vector<const Node *> blocked;
    for (const Node *item : pending) {
      std::set<std::string> uses;
      typeNames(*item->kids[3], uses);
      throughGenerics(uses, types);
      bool ready = true;
      for (const std::string &u : uses)
        if (u != item->text && declared.count(u) && !done.count(u))
          ready = false;
      if (ready) {
        defineType(*item, types, diags);
        done.insert(item->text);
      } else {
        blocked.push_back(item);
      }
    }
    if (blocked.size() == pending.size()) {
      for (const Node *item : blocked) defineType(*item, types, diags);
      break;
    }
    pending = std::move(blocked);
  }
  for (const Node *item : leaves)
    buildType(item->text, *item->kids[3], types, diags, false,
              types.named(item->text));
}

}  // namespace

void defineTypeItems(const Node &program, TypeResolver &types,
                     syntax::Diagnostics &diags) {
  defineTypes(program, types, diags);
}

// The names in a value parameter's place in `t`, `n` in `vec u8 n`, that
// are no parameter of `sig`'s function: its implicit value parameters
// (ADR 0074), added to its type parameters.
static void valueParamsIn(const Node &t, TypeResolver &types,
                          const std::set<std::string> &declared, FuncSig &sig) {
  if (t.kind == NodeKind::TypeApp && !t.kids.empty() &&
      t.kids[0]->kind == NodeKind::TypeName)
    if (const Generic *g = types.generic(t.kids[0]->text))
      for (size_t i = 1; i < t.kids.size() && i - 1 < g->valueTypes.size();
           ++i) {
        const Node &arg = *t.kids[i];
        // `[m; k]` in a shape's place names one value parameter per extent;
        // a single name, `s`, names the whole shape.
        std::vector<const Node *> names{&arg};
        if (g->valueTypes[i - 1] && g->valueTypes[i - 1]->text == "shape")
          if (auto elements = shapeElements(arg))
            names = *elements;
        for (const Node *n : names) {
          const Node &a = *n;
          if (!g->valueTypes[i - 1] ||
              (a.kind != NodeKind::TypeName && a.kind != NodeKind::Name) ||
              declared.count(a.text) ||
              // A type's name stays a type, and is an error here.
              types.builtin(a.text) || types.named(a.text) ||
              types.generic(a.text) ||
              std::find(sig.typeParams.begin(), sig.typeParams.end(), a.text) !=
                  sig.typeParams.end())
            continue;
          sig.typeParams.push_back(a.text);
          sig.valueParams.push_back(a.text);
        }
      }
  for (const syntax::NodePtr &k : t.kids)
    valueParamsIn(*k, types, declared, sig);
}

bool isLiteral(const Node &annot, const TypeResolver &types) {
  const Node &t = annot.kind == NodeKind::Annot ? *annot.kids[1] : annot;
  return t.kind == NodeKind::TypeName && t.text == "literal" &&
         (t.flags == "core" ||
          (!types.named(t.text) && !types.generic(t.text) &&
           !types.typeParam(t.text)));
}

std::string literalParam(std::string_view name) {
  return cat(name, "'literal");
}

bool isLiteralParam(std::string_view name) {
  return name.ends_with("'literal");
}

static void implicitValueParams(const Node &item, TypeResolver &types,
                                FuncSig &sig) {
  for (const syntax::NodePtr &p : item.kids[0]->kids)
    if (p->kind == NodeKind::Param && !p->kids.empty() &&
        p->kids[0]->kind == NodeKind::Annot && isLiteral(*p->kids[0], types)) {
      sig.typeParams.push_back(literalParam(p->text));
      sig.valueParams.push_back(literalParam(p->text));
    }
  std::set<std::string> declared;
  for (const syntax::NodePtr &p : item.kids[0]->kids)
    declared.insert(p->text);
  for (const syntax::NodePtr &p : item.kids[0]->kids)
    valueParamsIn(*p, types, declared, sig);
  valueParamsIn(*item.kids[1], types, declared, sig);
}

// Checks where `item` writes the type `literal`, and says whether its result
// is one.
static bool checkLiterals(const Node &item, const TypeResolver &types,
                          FuncSig &sig, syntax::Diagnostics &diags) {
  bool ok = true;
  bool all = true;
  for (const syntax::NodePtr &p : item.kids[0]->kids) {
    if (p->kind != NodeKind::Param)
      continue;
    bool literal = !p->kids.empty() && isLiteral(*p->kids[0], types);
    all &= literal;
    if (literal && (!p->kids[0]->kids[0]->text.empty() || p->flags == "spec")) {
      diags.error(p->loc,
                  cat("a literal is never written or moved, so '", p->text,
                      "' is written '(", p->text, " : literal)'"));
      ok = false;
    }
  }
  const Node &ret = *item.kids[1];
  sig.literalResult = ret.kind == NodeKind::RetAnnot && !ret.kids.empty() &&
                      isLiteral(*ret.kids[0], types);
  if (sig.literalResult && (!all || !item.kids[2]->kids.empty())) {
    diags.error(ret.loc, cat("'", item.text,
                             "' returns a literal, which is made while "
                             "compiling, so it takes only literals and has no "
                             "contract"));
    ok = false;
  }
  return ok;
}

bool takesValueParams(const Node &type, TypeResolver &types) {
  std::set<std::string> declared;
  const Node *cur = &type;
  for (; cur->kind == NodeKind::ArrowType; cur = cur->kids[1].get())
    declared.insert(cur->kids[0]->text);
  FuncSig sig;
  valueParamsIn(type, types, declared, sig);
  return !sig.valueParams.empty();
}

// "regions:r,s" (irgen/Regions.cpp) -> {r, s}.
static std::vector<std::string> regionsOf(llvm::StringRef flags) {
  std::vector<std::string> out;
  flags.consume_front("keeps;");
  if (!flags.consume_front("regions:")) return out;
  llvm::SmallVector<llvm::StringRef> names;
  flags.split(names, ',', -1, false);
  for (llvm::StringRef n : names) out.push_back(n.str());
  return out;
}

bool isTypeParam(const Node &p) {
  return p.kind == NodeKind::Param && !p.kids.empty() &&
         p.kids[0]->kind == NodeKind::Annot &&
         p.kids[0]->kids[1]->kind == NodeKind::TypeKind;
}

bool isUnitDomain(const Node &domain) {
  return domain.text.empty() && domain.kids.size() > 1 &&
         domain.kids[1]->kind == NodeKind::UnitType;
}

bool isFunctionParam(const Node &p) {
  // `(f : borrowed (u8 -> u8))` takes a reference, so the function has
  // one instance for every argument (ADR 0071, section 2).
  return p.kind == NodeKind::Param && !p.kids.empty() &&
         p.kids[0]->kind == NodeKind::Annot &&
         p.kids[0]->kids[1]->kind == NodeKind::ArrowType &&
         !hasModifier(p.kids[0]->kids[0]->text, "borrowed") &&
         p.flags.find(syntax::kByReference) == std::string::npos;
}

mlir::Type TypeResolver::borrowedReference(mlir::Type ref, const Node *arrow) {
  auto ft = mlir::dyn_cast_or_null<mlir::FunctionType>(ref);
  std::string name;
  if (auto rt = mlir::dyn_cast_or_null<RecordType>(ref)) {
    // A distinct arrow type is a record of one `raw#` field.
    if (rt.getFieldNames().size() != 1 ||
        !rt.getFieldNames()[0].getValue().starts_with("raw#"))
      return {};
    ft = mlir::dyn_cast<mlir::FunctionType>(rt.getFieldTypes()[0]);
    arrow = fieldArrow(rt.getName().str(), rt.getFieldNames()[0].str());
    name = rt.getName().str();
  }
  if (!ft || !arrow)
    return {};
  // Every bare arrow of one function type says the same, nothing, so they
  // share one borrowed type.
  if (name.empty()) {
    for (mlir::Type in : ft.getInputs())
      name += cat(typeName(in), " -> ");
    name += ft.getNumResults() ? typeName(ft.getResult(0)) : "unit";
  }
  llvm::SmallVector<mlir::Type> inputs{usize()};
  inputs.append(ft.getInputs().begin(), ft.getInputs().end());
  auto code = mlir::FunctionType::get(&ctx_, inputs, ft.getResults());
  mlir::MLIRContext *ctx = &ctx_;
  llvm::SmallVector<mlir::StringAttr> names{mlir::StringAttr::get(ctx, "code"),
                                            mlir::StringAttr::get(ctx, "env")};
  llvm::SmallVector<mlir::Type> fieldTypes{code, usize()};
  mlir::Type t =
      RecordType::get(ctx, cat("borrowed#", name), names, fieldTypes);
  borrowedArrows_.emplace(t.getAsOpaquePointer(), arrow);
  return t;
}

mlir::Type TypeResolver::rangeType() {
  mlir::MLIRContext *ctx = &ctx_;
  llvm::SmallVector<mlir::StringAttr> names{mlir::StringAttr::get(ctx, "lo"),
                                            mlir::StringAttr::get(ctx, "hi")};
  llvm::SmallVector<mlir::Type> fieldTypes{usize(), usize()};
  return RecordType::get(ctx, "range", names, fieldTypes);
}

// Whether a `t` is a number, a bool, or a record or variant of them, and so
// lends nothing of its own.
static bool onlyNumbers(mlir::Type t, TypeResolver &types) {
  if (auto rt = mlir::dyn_cast<RecordType>(t))
    return !rt.getFieldTypes().empty() &&
           llvm::all_of(rt.getFieldTypes(),
                        [&](mlir::Type f) { return onlyNumbers(f, types); });
  return mlir::isa<IntType, mlir::FloatType>(t) || t == types.boolType();
}

bool resolveSignature(FuncSig &sig, TypeResolver &types,
                      syntax::Diagnostics &diags) {
  const Node &item = *sig.item;
  sig.params.clear();
  // `(r : range)`, which `[t; r]` may name (ADR 0086).
  std::set<std::string> ranges;
  for (const syntax::NodePtr &p : item.kids[0]->kids)
    if (p->kind == NodeKind::Param && !p->kids.empty() &&
        p->kids[0]->kind == NodeKind::Annot &&
        p->kids[0]->kids[1]->kind == NodeKind::TypeName &&
        p->kids[0]->kids[1]->text == "range")
      ranges.insert(p->text);
  types.setRangeParams(ranges);
  struct ClearRanges {
    TypeResolver &types;
    ~ClearRanges() { types.setRangeParams({}); }
  } clearRanges{types};
  std::vector<std::map<std::string, mlir::Type>> saved;
  if (!sig.typeArgs.empty()) saved = types.replaceTypeScopes({sig.typeArgs});
  bool ok = true;
  for (const syntax::NodePtr &p : item.kids[0]->kids) {
    if (p->kind == NodeKind::ParamUnit) continue;
    if (isTypeParam(*p)) continue;
    if (p->kind != NodeKind::Param) {
      diags.error(p->loc, "this parameter form is not supported yet");
      ok = false;
      continue;
    }
    if (p->kids.empty() || p->kids[0]->kind == NodeKind::None) {
      diags.error(p->loc, cat("parameter '", p->text,
                              "' needs a type annotation for now"));
      ok = false;
      continue;
    }
    const Node &annot = *p->kids[0];
    Param param;
    param.regions = regionsOf(p->flags);
    param.spec = p->flags == "spec";
    param.keeps = llvm::StringRef(p->flags).starts_with("keeps");
    if (param.keeps && !sema::hasModifier(annot.kids[0]->text, "inout")) {
      diags.error(p->loc, cat("'@keeps' is for an 'inout' parameter, whose "
                              "loans it promises survive the call; '",
                              p->text, "' is not 'inout' (ADR 0103)"));
      ok = false;
    }
    // `(w : borrowed(r) [u8])` says a read-only parameter's slices are in
    // the region `r`, as a field's `borrowed(r)` does (#1469).
    if (const Node *l = findLender(annot); l && l->flags == "region") {
      param.inRegion = true;
      if (findLentAnnot(annot) != &annot) {
        diags.error(l->loc,
                    cat("'borrowed(", l->text,
                        ")' on a parameter says "
                        "what the new value of an 'inout' or 'out' "
                        "parameter borrows; this one is just 'borrowed'"));
        ok = false;
        continue;
      }
    } else if (const Node *l = findLender(annot)) {
      const std::string &mods = annot.kids[0]->text;
      if (findLentAnnot(annot) != &annot ||
          !(hasModifier(mods, "inout") || hasModifier(mods, "out"))) {
        diags.error(l->loc,
                    cat("'borrowed(", l->text,
                        ")' on a parameter says "
                        "what the new value of an 'inout' or 'out' "
                        "parameter borrows; this one is just 'borrowed'"));
        ok = false;
        continue;
      }
      param.lender = l->text;
    }
    param.name = p->text;
    param.modifiers = annot.kids[0]->text;
    param.loc = p->loc;
    param.literal = isLiteral(annot, types);
    param.type = param.literal
                     ? SliceType::get(types.context(), types.builtin("u8"))
                     : types.resolveAnnot(annot);
    if (!param.type) {
      ok = false;
      continue;
    }
    // A read-only slice of numbers, or of records of them, is in a region only
    // where it says so, by `borrowed(r)`: that a container keeps its `t`s in
    // `r` puts a slice of strings there, whose elements it may keep, and not
    // `(xs : [t])` at u32, whose elements it copies (#1956).
    if (auto st = mlir::dyn_cast<SliceType>(param.type);
        st && !findLender(annot) &&
        (param.modifiers.empty() || param.modifiers == "borrowed") &&
        onlyNumbers(st.getElementType(), types))
      param.regions.clear();
    // `(f : borrowed op)` may hold a closure (ADR 0071, section 4).
    if (hasModifier(param.modifiers, "borrowed"))
      if (mlir::Type b =
              types.borrowedReference(param.type, annot.kids[1].get()))
        param.type = b;
    // `(x : moved t)` in a generic's instance at unit is a plain unit.
    if (types.isUnit(param.type) && types.standsForUnit() &&
        (param.modifiers == "moved" || param.modifiers == "borrowed"))
      param.modifiers.clear();
    if (types.isUnit(param.type) && !param.modifiers.empty()) {
      diags.error(p->loc, cat("a parameter of type unit holds nothing, so it "
                              "cannot be '",
                              param.modifiers, "'"));
      ok = false;
      continue;
    }
    sig.params.push_back(std::move(param));
  }
  for (const Param &q : sig.params) {
    if (q.lender.empty()) continue;
    auto p = std::find_if(sig.params.begin(), sig.params.end(),
                          [&](const Param &r) { return r.name == q.lender; });
    if (p == sig.params.end() || p->name == q.name) {
      diags.error(q.loc,
                  cat("'borrowed(", q.lender, ")' on '", q.name, "': '",
                      item.text, "' has no other parameter '", q.lender, "'"));
      ok = false;
    }
  }
  const Node &ret = *item.kids[1];
  // A result written as a function type is the type of the function the
  // body returns, which IRGen infers (ADR 0044, step 7).
  if (ret.kind == NodeKind::RetAnnot && !ret.kids.empty() &&
      ret.kids[0]->kind == NodeKind::Annot &&
      ret.kids[0]->kids[1]->kind == NodeKind::ArrowType) {
    sig.result = mlir::Type();
    sig.arrowResult = true;
  } else if (ret.kind == NodeKind::RetAnnot && !ret.kids.empty() &&
      ret.kids[0]->kind == NodeKind::Annot) {
    // `: borrowed(m) view`: a Pia.Range view whose type, which names its
    // stages' closures, is the one the body builds, inferred by IRGen as
    // an arrow result is (ADR 0105, section 5).
    const Node *inner = ret.kids[0].get();
    while (inner->kind == NodeKind::Annot && inner->kids.size() > 1 &&
           inner->kids[1]->kind == NodeKind::Annot)
      inner = inner->kids[1].get();
    const Node &written = *inner->kids[1];
    // `view e` names the entries' type too (ADR 0105, views as boxes):
    // within a module it is still the view the body builds.
    const Node *entry = nullptr;
    const Node *head = &written;
    if (written.kind == NodeKind::TypeApp && written.kids.size() == 2) {
      head = written.kids[0].get();
      entry = written.kids[1].get();
    }
    bool view = head->kind == NodeKind::TypeName && head->text == "view" &&
                head->kids.empty() && !types.named("view") &&
                !types.generic("view");
    if (view) {
      sig.result = mlir::Type();
      sig.viewResult = true;
      if (entry) {
        sig.viewEntry = types.resolve(*entry);
        if (!sig.viewEntry)
          ok = false;
      }
    } else if (isLiteral(*ret.kids[0], types)) {
      sig.result = SliceType::get(types.context(), types.builtin("u8"));
    } else {
      sig.result = types.resolveAnnot(*ret.kids[0]);
    }
    if (!sig.result && !view)
      ok = false;
    // A local cell lives in its function's frame, so it cannot outlive the
    // call (ADR 0052).
    if (mlir::isa_and_nonnull<AtomicType>(sig.result)) {
      diags.error(ret.kids[0]->loc,
                  "a function cannot return an atomic cell yet; create it "
                  "in the caller and pass it as a borrowed parameter");
      ok = false;
    }
    sig.resultLender.clear();
    sig.lenderMoved = false;
    sig.moreLenders.clear();
    sig.lentModifiers.clear();
    sig.resultRegions = regionsOf(ret.flags);
    sig.lentFromRegion = false;
    if (const Node *l = findLender(*ret.kids[0]); l && l->flags == "region") {
      const Node &lent = *findLentAnnot(*ret.kids[0]);
      sig.lentType = view ? mlir::Type() : types.resolveAnnot(lent);
      sig.lentModifiers = lent.kids[0]->text;
      sig.lentFromRegion = true;
    } else if (const Node *l = findLender(*ret.kids[0])) {
      auto p = std::find_if(sig.params.begin(), sig.params.end(),
                            [&](const Param &q) { return q.name == l->text; });
      if (p == sig.params.end()) {
        diags.error(l->loc,
                    cat("'borrowed(", l->text,
                        ")': the result is "
                        "borrowed from a parameter, and '",
                        item.text, "' has no parameter '", l->text, "'"));
        ok = false;
      } else {
        sig.resultLender = l->text;
        sig.lenderMoved = hasModifier(p->modifiers, "moved");
        const Node &lent = *findLentAnnot(*ret.kids[0]);
        sig.lentType = view ? mlir::Type() : types.resolveAnnot(lent);
        sig.lentModifiers = lent.kids[0]->text;
        for (size_t i = 1; i < lent.kids[0]->kids.size(); ++i)
          sig.moreLenders.push_back(lent.kids[0]->kids[i]->text);
      }
    }
  }
  if (!sig.typeArgs.empty()) types.replaceTypeScopes(std::move(saved));
  return ok;
}

// Adds the record types that the written type `n` names to `out`. `lent` is
// the type parameter that the lender's type is, or empty.
static void recordNames(const Node &n, const FuncSig &sig,
                        const TypeResolver &types, llvm::StringRef lent,
                        std::map<std::string, bool> &out) {
  if (n.kind == NodeKind::Annot) {
    recordNames(*n.kids[1], sig, types, lent, out);
    return;
  }
  // `box t` names its type in its first kid, `box<t>` in its text.
  bool applied = n.kind == NodeKind::TypeApp && !n.kids.empty() &&
                 n.kids[0]->kind == NodeKind::TypeName;
  const std::string &name = applied ? n.kids[0]->text : n.text;
  llvm::ArrayRef<syntax::NodePtr> args(n.kids);
  if (applied)
    args = args.drop_front();
  if ((applied || n.kind == NodeKind::TypeName ||
       n.kind == NodeKind::TypeInst) &&
      !llvm::is_contained(sig.typeParams, name)) {
    // A variant holds what its payloads do, and `result (coro y v d) e`
    // names the one that hides a loan.
    const Generic *g = types.generic(name);
    mlir::Type t = g ? mlir::Type() : types.named(name);
    bool variant = g ? g->value && !g->value->kids.empty() &&
                           g->value->kids[0]->kind == NodeKind::Variants
                     : t && types.isVariant(t);
    auto rt = mlir::dyn_cast_or_null<RecordType>(t);
    bool always =
        lent.empty() || llvm::none_of(args, [&](const syntax::NodePtr &k) {
          return k && k->kind == NodeKind::TypeName && k->text == lent;
        });
    // A name that means nothing here, as an importer may not know every type
    // its interfaces name, stands for each type whose last name it is.
    if (g && !variant)
      out[g->name] |= always;
    else if (rt && !variant)
      out[rt.getName().split('<').first.str()] |= always;
    else if (!g && !t)
      out[name.substr(name.rfind('.') + 1)] |= always;
  }
  for (const syntax::NodePtr &k : args)
    if (k)
      recordNames(*k, sig, types, lent, out);
}

// The type parameter of `sig` that the type of its parameter `name` is, or
// empty where it is any other type.
static llvm::StringRef typeParamOf(const FuncSig &sig, llvm::StringRef name) {
  for (const syntax::NodePtr &p : sig.item->kids[0]->kids) {
    if (p->text != name || p->kids.empty())
      continue;
    const Node *t = p->kids[0].get();
    while (t && t->kind == NodeKind::Annot)
      t = t->kids[1].get();
    if (t && t->kind == NodeKind::TypeName &&
        llvm::is_contained(sig.typeParams, t->text))
      return t->text;
  }
  return "";
}

std::map<std::string, bool>
typesThatHideLoans(const std::map<std::string, FuncSig> &sigs,
                   const TypeResolver &types) {
  std::map<std::string, bool> out;
  for (const auto &entry : sigs) {
    const FuncSig &sig = entry.second;
    if (!sig.item || sig.item->kids.size() < 2)
      continue;
    auto lent = [&](const Node &annot) {
      const Node *a = findLentAnnot(annot);
      const Node *lender = a ? a->kids[0]->kids[0].get() : nullptr;
      if (lender && lender->flags != "region" && lender->text != "program")
        recordNames(*a, sig, types, typeParamOf(sig, lender->text), out);
    };
    const Node &ret = *sig.item->kids[1];
    if (ret.kind == NodeKind::RetAnnot && !ret.kids.empty())
      lent(*ret.kids[0]);
    for (const syntax::NodePtr &p : sig.item->kids[0]->kids)
      if (!p->kids.empty())
        lent(*p->kids[0]);
  }
  return out;
}

std::map<std::string, FuncSig> collectSignatures(const Node &program,
                                                 TypeResolver &types,
                                                 syntax::Diagnostics &diags) {
  defineTypes(program, types, diags);
  std::vector<FuncSig> all;
  // An adapter's functions are named after it, `by_red.same`.
  std::vector<std::pair<const Node *, std::string>> items;
  for (const syntax::NodePtr &item : program.kids) {
    if (item->kind != NodeKind::Adapter) {
      items.emplace_back(item.get(), "");
      continue;
    }
    for (size_t i = 1; i < item->kids.size(); ++i)
      items.emplace_back(item->kids[i].get(), item->text);
  }
  for (auto &[itemPtr, adapter] : items) {
    const Node *item = itemPtr;
    if (isTypeItem(*item) || isGenericTypeItem(*item)) {
      if (!adapter.empty())
        diags.error(item->loc, "an adapter holds functions; define types "
                               "outside it");
      continue;
    }
    // A module header and its interfaces are checked by IRGen (ADR 0039).
    if ((item->kind == NodeKind::ModuleHeader ||
         item->kind == NodeKind::Interface) &&
        adapter.empty())
      continue;
    if (item->kind != NodeKind::LetItem) {
      diags.error(item->loc,
                  cat(std::string("'"), syntax::nodeKindName(item->kind),
                      "' items are not supported yet"));
      continue;
    }
    // Concepts are checked by IRGen, at each use (ADR 0034).
    if (syntax::isConceptItem(*item) && adapter.empty()) continue;
    // Type-level metaprograms run in IRGen, when a type or a `where`
    // predicate calls them (ADR 0035).
    if (syntax::isTypeLevelMetaItem(*item) && adapter.empty()) continue;
    // Theory-building metaprograms kept for generic type `with` clauses run
    // before IRGen flattens theories (ADR 0088, section 3).
    if (item->flags.find("theory_gen") != std::string::npos && adapter.empty())
      continue;
    if (const Node *embedAttr = syntax::findEmbedAttr(*item)) {
      if (!adapter.empty()) {
        diags.error(embedAttr->loc, "@embed is not allowed inside an adapter");
        continue;
      }
      if (!item->flags.empty() && item->flags.rfind("import", 0) != 0) {
        diags.error(item->loc,
                    "an @embed binding cannot be 'rec', 'spec', 'lemma' or "
                    "'meta'");
        continue;
      }
      if (syntax::countEmbedAttrs(*item) > 1) {
        diags.error(embedAttr->loc,
                    "a binding cannot have more than one @embed attribute");
        continue;
      }
      if (!item->kids[0]->kids.empty()) {
        diags.error(item->kids[0]->loc,
                    "an @embed binding cannot take parameters");
        continue;
      }
      if (!item->kids[2]->kids.empty()) {
        diags.error(item->kids[2]->loc,
                    "an @embed binding cannot have contracts");
        continue;
      }
      const Node &ret = *item->kids[1];
      if (ret.kind != NodeKind::RetAnnot || ret.kids.empty() ||
          ret.kids[0]->kind != NodeKind::Annot) {
        diags.error(embedAttr->loc,
                    "an @embed binding must declare type '[u8]'");
        continue;
      }
      const std::string &mods = ret.kids[0]->kids[0]->text;
      if (hasModifier(mods, "mutable")) {
        diags.error(ret.kids[0]->loc,
                    "an @embed binding is always 'fixed'; remove 'mutable'");
        continue;
      }
      if (!mods.empty() && mods != "fixed") {
        diags.error(ret.kids[0]->loc,
                    cat("an @embed binding cannot have modifier '", mods, "'"));
        continue;
      }
    }
    if (item->flags.find("meta") != std::string::npos) {
      diags.error(item->loc, "metaprograms are not supported yet");
      continue;
    }
    FuncSig sig;
    sig.name = adapter.empty() ? item->text : cat(adapter, ".", item->text);
    sig.item = item;
    sig.adapter = adapter;
    for (const syntax::NodePtr &p : item->kids[0]->kids)
      if (isTypeParam(*p)) {
        if (std::find(sig.typeParams.begin(), sig.typeParams.end(), p->text) !=
            sig.typeParams.end())
          diags.error(p->loc, cat("the type parameter '", p->text,
                                  "' is declared twice"));
        sig.typeParams.push_back(p->text);
      }
    for (const syntax::NodePtr &p : item->kids[0]->kids)
      if (isFunctionParam(*p)) sig.fnParams.push_back(p->text);
    implicitValueParams(*item, types, sig);
    if (!checkLiterals(*item, types, sig, diags))
      continue;
    // A generic function's types are resolved for each instance, and a
    // higher-order function's for each specialisation (ADR 0044).
    bool ok = sig.isGeneric() || sig.isHigherOrder() ||
              resolveSignature(sig, types, diags);
    if (ok && syntax::findEmbedAttr(*item)) {
      auto slice = mlir::dyn_cast_or_null<SliceType>(sig.result);
      auto elem =
          slice ? mlir::dyn_cast<IntType>(slice.getElementType()) : IntType();
      if (!slice || !elem || elem.getLo() != 0 || elem.getHi() != 255) {
        diags.error(
            item->kids[1]->loc,
            cat("an @embed binding must have type '[u8]', found ",
                (sig.result ? typeName(sig.result) : std::string("?"))));
        ok = false;
      }
    }
    if (isCoreBuiltin(sig.name)) {
      diags.error(item->loc, cat("'", sig.name,
                                 "' is a core builtin; Pia does "
                                 "not allow shadowing (ADR 0022), so rename it "
                                 "to ",
                                 sig.name, "'"));
      continue;
    }
    if (types.named(sig.name) || types.generic(sig.name)) {
      diags.error(item->loc, cat("'", sig.name, "' is already defined"));
      continue;
    }
    if (ok) all.push_back(std::move(sig));
  }

  // Functions that share a name are overloads (ADR 0034). Each needs its
  // own parameter types, and values, definitions with no parameters, their
  // own types. Overloads are named after their parameter
  // types, `eq(u8, u8)`; a lone function keeps its name, and so does the
  // generic overload, whose instances are named after their arguments.
  std::map<std::string, std::vector<size_t>> byName;
  for (size_t i = 0; i < all.size(); ++i) byName[all[i].name].push_back(i);
  std::vector<bool> drop(all.size(), false);
  // Reported in source order once every set is checked.
  std::vector<std::pair<syntax::SourceLoc, std::string>> errors;
  auto error = [&](syntax::SourceLoc at, std::string message) {
    errors.emplace_back(at, std::move(message));
  };
  for (auto &[name, group] : byName) {
    if (group.size() == 1) continue;
    unsigned generics = 0;
    std::set<std::string> hofNames;
    for (size_t k = 0; k < group.size(); ++k) {
      FuncSig &sig = all[group[k]];
      const Node &item = *sig.item;
      bool valueLike = true;
      for (const syntax::NodePtr &p : item.kids[0]->kids)
        if (p->kind != NodeKind::ParamUnit) valueLike = false;
      // Values are told apart by their types, as each monoid's `empty`
      // is (ADR 0106, section 4), and named after them, `empty:least`.
      // A use picks the one its context expects.
      if (valueLike && item.kids[0]->kids.empty()) {
        bool twin = !sig.result;
        for (size_t j = 0; j < k && !twin; ++j) {
          const FuncSig &other = all[group[j]];
          twin = !drop[group[j]] && other.params.empty() &&
                 !other.isGeneric() && other.result == sig.result;
        }
        if (twin) {
          error(item.loc, cat("'", name,
                              "' is already defined; values "
                              "with no parameters are told apart only "
                              "by their types"));
          drop[group[k]] = true;
          continue;
        }
        sig.name = cat(name, ":", typeName(sig.result));
        continue;
      }
      // A higher-order overload is chosen by which arguments are functions
      // (ADR 0044), and named after its line, `find#line12`. The functions
      // of an imported module all sit at its import, so a second one on a
      // line is numbered too, `find#line3#2`.
      if (sig.isHigherOrder()) {
        std::string base = cat(name, "#line", item.loc.line);
        sig.name = base;
        for (unsigned n = 2; !hofNames.insert(sig.name).second; ++n)
          sig.name = cat(base, "#", n);
        continue;
      }
      // Generic overloads are told apart by their parameter patterns and
      // constraints (ADR 0034); the first keeps the name, the others are
      // numbered, `sort#2`, and their instances are named after that.
      if (sig.isGeneric()) {
        if (++generics > 1)
          sig.name = cat(name, "#", generics);
        continue;
      }
      // Overloads with the same parameter types are told apart by their
      // preconditions (ADR 0034); IRGen checks that they can be. The
      // second and later are numbered, `copy(out [u8], [u8])#2`.
      unsigned twins = 0;
      for (size_t j = 0; j < k; ++j) {
        const FuncSig &other = all[group[j]];
        if (drop[group[j]] || other.isGeneric() || other.isHigherOrder() ||
            other.params.size() != sig.params.size())
          continue;
        bool same = true;
        for (size_t i = 0; i < sig.params.size(); ++i)
          same = same && sig.params[i].type == other.params[i].type;
        twins += same;
        // With no precondition on either, nothing could tell them apart.
        auto hasRequires = [](const Node &it) {
          for (const syntax::NodePtr &c : it.kids[2]->kids)
            if (c->kind == NodeKind::Requires) return true;
          return false;
        };
        // A type boxed as two concepts has a `make` for each, told apart by
        // the box the call's context expects (ADR 0046, #2312).
        auto boxes = [](const Node &it) {
          return (" " + it.flags + " ").find(" box_widen ") !=
                 std::string::npos;
        };
        if (boxes(item) && boxes(*other.item) && sig.result != other.result)
          continue;
        if (same && !hasRequires(item) && !hasRequires(*other.item)) {
          error(item.loc, cat("'", name,
                              "' is already defined with these "
                              "parameter types, and neither has a "
                              "precondition to tell them apart"));
          drop[group[k]] = true;
          break;
        }
      }
      if (drop[group[k]]) continue;
      std::string symbol = cat(name, "(");
      for (size_t i = 0; i < sig.params.size(); ++i)
        symbol += (i ? ", " : "") + typeName(sig.params[i].type);
      sig.name = cat(symbol, ")");
      if (twins)
        sig.name += cat("#", twins + 1);
    }
    for (size_t k : group) all[k].overloaded = true;
  }
  std::stable_sort(errors.begin(), errors.end(), [](auto &a, auto &b) {
    return std::make_pair(a.first.line, a.first.column) <
           std::make_pair(b.first.line, b.first.column);
  });
  for (auto &[at, message] : errors) diags.error(at, message);
  std::map<std::string, FuncSig> sigs;
  for (size_t i = 0; i < all.size(); ++i)
    if (!drop[i]) sigs.emplace(all[i].name, std::move(all[i]));
  return sigs;
}

}  // namespace pia::sema
