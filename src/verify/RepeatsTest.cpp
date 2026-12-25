// A query's script is the same bytes whether or not its repeated assertions
// were exported (#1320): Z3's search changes with them.
#include "verify/Repeats.h"

#include <string>

#include "mlir/Dialect/SMT/IR/SMTDialect.h"
#include "mlir/IR/BuiltinOps.h"
#include "mlir/IR/MLIRContext.h"
#include "mlir/IR/OwningOpRef.h"
#include "mlir/Parser/Parser.h"
#include "mlir/Target/SMTLIB/ExportSMTLIB.h"
#include "llvm/Support/raw_ostream.h"
#include "gtest/gtest.h"

namespace smt = mlir::smt;

namespace {

// `x < y`, `y < x + x` with the sum shared, and the same with the sum made
// twice, which is another text.
std::string facts(int n) {
  std::string i = std::to_string(n);
  return "%a" + i + " = smt.bv.cmp slt %x, %y : !smt.bv<8>\n" +
         "smt.assert %a" + i + "\n" + "%s" + i +
         " = smt.bv.add %x, %x : !smt.bv<8>\n" + "%b" + i +
         " = smt.bv.cmp slt %s" + i + ", %s" + i + " : !smt.bv<8>\n" +
         "smt.assert %b" + i + "\n" + "%t" + i +
         " = smt.bv.add %x, %x : !smt.bv<8>\n" + "%u" + i +
         " = smt.bv.add %x, %x : !smt.bv<8>\n" + "%c" + i +
         " = smt.bv.cmp slt %t" + i + ", %u" + i + " : !smt.bv<8>\n" +
         "smt.assert %c" + i + "\n";
}

// A quantifier, whose lines are indented by the width of the name it gets,
// with an assertion made while it was being built.
std::string quantifier(int n) {
  std::string i = std::to_string(n);
  return "%q" + i + " = smt.forall {\n^bb0(%k: !smt.bv<8>):\n" +
         "%in = smt.bv.cmp slt %x, %y : !smt.bv<8>\nsmt.assert %in\n" +
         "%j = smt.exists {\n^bb0(%m: !smt.bv<8>):\n" +
         "%e = smt.eq %k, %m : !smt.bv<8>\nsmt.yield %e : !smt.bool\n}\n" +
         "%l = smt.bv.cmp slt %k, %x : !smt.bv<8>\n" +
         "%o = smt.or %l, %j\nsmt.yield %o : !smt.bool\n}\n" + "%z" + i +
         " = smt.not %q" + i + "\nsmt.assert %z" + i + "\n";
}

std::string query(const std::string &x, const std::string &body) {
  return "smt.solver() : () -> () {\n%x = smt.declare_fun \"" + x +
         "\" : !smt.bv<8>\n%y = smt.declare_fun \"y\" : !smt.bv<8>\n" + body +
         "}\n";
}

std::string exported(mlir::ModuleOp module) {
  std::string text;
  llvm::raw_string_ostream os(text);
  smt::SMTEmissionOptions options;
  options.emitReset = false;
  EXPECT_TRUE(mlir::succeeded(smt::exportSMTLIB(module, os, options)));
  return text;
}

size_t count(const std::string &text, const std::string &what) {
  size_t n = 0;
  for (size_t at = text.find(what); at != std::string::npos;
       at = text.find(what, at + 1))
    ++n;
  return n;
}

// Folds and expands the query, and gives how many assertions were left out.
size_t roundTrip(const std::string &source) {
  mlir::MLIRContext ctx;
  ctx.loadDialect<smt::SMTDialect>();
  auto module = mlir::parseSourceString<mlir::ModuleOp>(source, &ctx);
  EXPECT_TRUE(module);
  if (!module)
    return 0;
  std::string whole = exported(*module);
  auto solver = *module->getOps<smt::SolverOp>().begin();
  pia::verify::Repeats repeats =
      pia::verify::foldRepeats(*solver.getBody(), smt::AssertOp());
  std::string folded = exported(*module);
  EXPECT_EQ(pia::verify::expandRepeats(folded, repeats), whole);
  EXPECT_EQ(count(folded, "(assert "), count(whole, "(assert "));
  return count(folded, "(assert true)");
}

TEST(Repeats, NoneIsLeftAlone) {
  EXPECT_EQ(roundTrip(query("x", facts(0))), 0u);
}

TEST(Repeats, ExpandToTheSameBytes) {
  std::string body;
  for (int i = 0; i < 40; ++i)
    body += facts(i);
  // Every one after the first three, past `tmp_9` and `tmp_99`.
  EXPECT_EQ(roundTrip(query("x", body)), 117u);
}

TEST(Repeats, QuantifiersKeepTheirLines) {
  std::string body = facts(0) + quantifier(0);
  for (int i = 1; i < 40; ++i)
    body += facts(i) + quantifier(i);
  // The quantified ones stay, and so does the one inside each.
  EXPECT_EQ(roundTrip(query("x", body)), 117u);
}

TEST(Repeats, OneInsideAQuantifierDoesNotStandForAnother) {
  // `x < y` is first inside the quantifier, then twice outside it.
  EXPECT_EQ(roundTrip(query("x", quantifier(0) + facts(0) + facts(1))), 3u);
}

TEST(Repeats, ASymbolNamedAsALetFoldsNothing) {
  EXPECT_EQ(roundTrip(query("tmp_3", facts(0) + facts(1))), 0u);
}

} // namespace
