// The Pia lexer: the lexical grammar of docs/grammar.md, including the
// adjacency rules (`name<`, `name{`, `. `) and the column-1 layout rule.

#ifndef PIA_SYNTAX_LEXER_H
#define PIA_SYNTAX_LEXER_H

#include <string>
#include <string_view>
#include <vector>

#include "syntax/Diagnostics.h"
#include "syntax/Token.h"

namespace pia::syntax {

struct LexOptions {
  // Read the buffer as a literate `.pia.md` file: Markdown prose, with code
  // only in fenced `pia` blocks (ADR 0029).
  bool literate = false;
  // Read the buffer as REPL cells, where a line at column 1 can also start
  // with a statement such as `if` or `match`, or with a `-`, so it begins a
  // new item.
  bool cells = false;
  // Where to keep the comments (and, in a literate file, the prose). Null
  // drops them.
  std::vector<RawComment> *comments = nullptr;
};

// Tokenizes the whole buffer. The result always ends with an Eof token.
// Errors are reported to `diags`; lexing stops at the first one.
std::vector<Token> tokenize(std::string_view source, Diagnostics &diags,
                            const LexOptions &options = {});

// How long the raw string literal that `text` starts with is, `R"(...)"` or
// `R"re(...)re"`: 0 where there is none, and npos where it has no end. The
// word is as in C++, at most 16 characters and none of them a blank, a quote,
// a parenthesis or a backslash.
size_t rawStringSize(std::string_view text);

// Whether a file name names a literate Pia file (`*.pia.md`).
bool isLiterateFileName(std::string_view path);

// The code of a literate file with its prose and fences blanked out, so
// offsets, lines and columns stay those of the Markdown.
std::string literateCode(std::string_view text);

} // namespace pia::syntax

#endif // PIA_SYNTAX_LEXER_H
