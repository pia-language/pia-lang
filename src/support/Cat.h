#ifndef PIA_SYNTAX_CAT_H
#define PIA_SYNTAX_CAT_H

#include <charconv>
#include <string>
#include <string_view>
#include <type_traits>

namespace pia {

// `cat("the module '", name, "' has no '", member, "'")` joins its pieces
// into one string, sized once and written once (docs/style.md, "Build a
// string in one buffer"). A chain of `+` makes a temporary at each step
// and may grow the buffer at each; this does neither. A piece is anything
// a std::string_view can be made from (std::string, llvm::StringRef, a
// literal), a char, or an integer, which is written in decimal. It needs
// only the standard library and sits in no stage of the compiler, so
// src/syntax, which does not link LLVM, and the solving library, which may
// not depend on the front end (ADR 0115), can both use it.
namespace cat_detail {

// An integer in decimal, held in place so its view outlives the call.
struct Decimal {
  char digits[24];
  std::size_t size = 0;
  template <typename T> explicit Decimal(T v) {
    auto r = std::to_chars(digits, digits + sizeof(digits), v);
    size = static_cast<std::size_t>(r.ptr - digits);
  }
  std::string_view view() const { return {digits, size}; }
};

template <typename T>
using Plain = std::remove_cv_t<std::remove_reference_t<T>>;

template <typename T>
constexpr bool isInteger =
    std::is_integral_v<Plain<T>> && !std::is_same_v<Plain<T>, char> &&
    !std::is_same_v<Plain<T>, bool>;

// The piece as a view, or as the digits that spell it.
template <typename T> decltype(auto) piece(const T &v) {
  // A byte is ambiguous, a character or a number: say which with a char
  // or a wider integer.
  static_assert(!std::is_same_v<Plain<T>, signed char> &&
                    !std::is_same_v<Plain<T>, unsigned char>,
                "cat: pass a byte as char or as a wider integer");
  if constexpr (isInteger<T>)
    return Decimal(v);
  else if constexpr (std::is_same_v<Plain<T>, char>)
    return std::string_view(&v, 1);
  else
    return std::string_view(v);
}

inline std::string_view view(std::string_view v) { return v; }
inline std::string_view view(const Decimal &d) { return d.view(); }

template <typename... Views> std::string join(const Views &...views) {
  std::string out;
  out.reserve((std::size_t{0} + ... + view(views).size()));
  (out.append(view(views)), ...);
  return out;
}

} // namespace cat_detail

template <typename... Ts> std::string cat(const Ts &...pieces) {
  return cat_detail::join(cat_detail::piece(pieces)...);
}

} // namespace pia

#endif // PIA_SYNTAX_CAT_H
