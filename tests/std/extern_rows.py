#!/usr/bin/env python3
"""Writes a C++ file that compiles only if each `extern` of a Pia module has
the types of the C function it names (#1685).

    extern_rows.py Boring.pia <prefix> [header ...] > rows.cc

Every extern of the file must start with the prefix, which the headers put on
each name themselves. A [u8] that Pia only reads must be a pointer to const in
C, and a buffer that C writes must not be. An address that Pia has as a u64 may
be any pointer, and so may a u64 that is no address, if C's is 64 bits wide.
"""

import re
import sys

KINDS = {"u64": "p", "usize": "z", "isize": "s", "i32": "i", "u32": "u",
         "u16": "h", "unit": "v"}
PROLOGUE = """
#include <cstddef>
#include <cstdint>
#include <type_traits>

namespace {
template <class T>
constexpr bool is(char k) {
  using E = std::remove_pointer_t<T>;
  if constexpr (std::is_void_v<T>)
    return k == 'v';
  else switch (k) {
  case 'p': return std::is_pointer_v<T> || (std::is_unsigned_v<T> && sizeof(T) == 8);
  case 'c': return std::is_pointer_v<T> && std::is_const_v<E>;
  case 'm': return std::is_pointer_v<T> && !std::is_const_v<E>;
  case 'z': return std::is_unsigned_v<T> && sizeof(T) == sizeof(size_t);
  case 's': return std::is_signed_v<T> && sizeof(T) == sizeof(size_t);
  case 'i': return (std::is_signed_v<T> || std::is_enum_v<T>) && sizeof(T) == 4;
  case 'u': return std::is_unsigned_v<T> && sizeof(T) == 4;
  case 'h': return std::is_unsigned_v<T> && sizeof(T) == 2;
  }
  return false;
}
template <class R, class... A>
constexpr bool same(R (*)(A...), const char *row) {
  const char *k = row + 1;
  bool good = is<R>(row[0]);
  ((good = good && *k && is<A>(*k++)), ...);
  return good && *k == 0;
}
} // namespace
"""


def kind(t: str) -> str:
    t = t.strip()
    if re.match(r"(out|inout) mutable \[", t):
        return "m"
    if re.match(r"(borrowed\(program\) )?\[u8\]$", t):
        return "c"
    if t == "picker":  # a function type of the module's own
        return "p"
    return KINDS[t]


def main() -> int:
    source, prefix, headers = sys.argv[1], sys.argv[2], sys.argv[3:]
    text = re.sub(r"\(\*.*?\*\)", "", open(source).read(), flags=re.S)
    body = text[text.index("\nend\n"):]
    rows = re.findall(
        r"^let (\w+) ((?:\([^()]*(?:\(program\)[^()]*)?\) ?)+): (\w+)[^=]*?"
        r"(?:\n  [^\n]*)*\n= extern \"(\w+)\"", body, re.M)
    if not rows or len(rows) != len(re.findall(r"= extern ", body)):
        sys.exit(f"read {len(rows)} of the externs of {source}")
    for h in headers:
        print(f"#include <{h}>")
    print(PROLOGUE)
    for name, params, result, symbol in rows:
        if not symbol.startswith(prefix):
            sys.exit(f"{name}: {symbol} does not start with {prefix}")
        kinds = "".join(
            kind(t) for t in re.findall(r"\(\w+'? : ((?:[^()]|\(program\))*)\)", params))
        c = symbol[len(prefix):]
        print(f'static_assert(same(&{c}, "{kind(result)}{kinds}"), "{name}");')
    return 0


if __name__ == "__main__":
    sys.exit(main())
