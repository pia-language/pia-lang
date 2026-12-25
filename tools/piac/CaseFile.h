// Case files (ADR 0056, section 5; ADR 0101, section 4): with --cases=DIR,
// `piac --test` writes each row that broke a property to
// DIR/<file>.cases.pia and reads the rows back on every later build. A row
// is one call of the function it is for, `middle 1 4294967295`, so a file
// can be read, reviewed and added to by hand:
//
//   (* Rows for check.pia ... *)
//   middle 1 4294967295
//   total { lo = 1; hi = 2 } [0; 4]
//
// The k-th row of f becomes the item ``Pia.Test.Gen.check_row f k `( f ... )``,
// which writes a property of that one row (lib/Pia/Test/Gen.pia).
//
// A row with a value that has no literal, such as a box, is kept as the
// choices the property drew it from, with the size it drew them at:
//
//   Pia.Test.Gen.replay depth 3 [1; 0; 5]

#ifndef PIA_TOOLS_PIAC_CASEFILE_H
#define PIA_TOOLS_PIAC_CASEFILE_H

#include <optional>
#include <ostream>
#include <string>
#include <vector>

#include "TestMode.h"
#include "syntax/Diagnostics.h"
#include "syntax/Syntax.h"

namespace pia::testmode {

// DIR/check.cases.pia, for the test file a/check.pia or a/check.pia.md.
std::string caseFilePath(const std::string &dir, const std::string &file);

// Adds the rows in `text`, the case file at `path`, to the program. A row is
// placed at the item of the program that tests its function, or at the first
// item, and its origin is its line of the case file. Errors in the text go
// to `diags`, at its own lines, and nothing is added. Gives the rows kept as
// their choices, for runCases to run.
std::vector<Replay> addRows(syntax::Node &program, const std::string &text,
                            const std::string &path,
                            syntax::Diagnostics &diags);

// Prints the program's errors: one in a row at its line of the case file at
// `path`, with contents `text`, and any other as usual.
void printErrors(std::ostream &os, const syntax::Diagnostics &diags,
                 const std::string &file, const std::string &source,
                 const std::string &path, const std::string &text);

// The row that broke a case, as a call of its function or, when a value has
// no literal, as the choices of a property. Nothing when it has no
// parameters or neither can be written.
std::optional<std::string> failingCall(const RunCase &c);

// The same call to paste into the REPL, where an `inout` argument must be a
// variable: `let n : mutable u8 = 99 in bump n 2`. Nothing when a value has
// no literal.
std::optional<std::string> callToPaste(const RunCase &c);

// `text`, the case file's contents for the test file `file` or "" for none
// yet, with a line for each of `calls` it does not have. Returns how many
// lines it added.
size_t appendRows(std::string &text, const std::string &file,
                  const std::vector<std::string> &calls);

} // namespace pia::testmode

#endif // PIA_TOOLS_PIAC_CASEFILE_H
