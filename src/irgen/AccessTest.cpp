// The walk (Access.h) under an analysis of its own, which knows nothing of
// reading and writing: `taint` marks the memory it is given, and each `sink`
// that may be given marked memory is noted.
#include "irgen/Access.h"

#include <string>

#include "mlir/Dialect/Arith/IR/Arith.h"
#include "mlir/IR/BuiltinOps.h"
#include "mlir/IR/MLIRContext.h"
#include "mlir/IR/OwningOpRef.h"
#include "mlir/Parser/Parser.h"
#include "llvm/ADT/MapVector.h"
#include "gtest/gtest.h"

namespace {

struct Taint {
  struct State {
    bool marked = false;
  };
  llvm::DenseMap<mlir::Value, llvm::SmallVector<mlir::Value>> lent;
  // Each sink, and whether any walk of it gave it marked memory.
  llvm::MapVector<mlir::Operation *, bool> sinks;

  bool join(State &into, const State &from) {
    bool was = into.marked;
    into.marked |= from.marked;
    return into.marked != was;
  }
  void nextRound(State &) {}
  void onlyThere(const State *, const State &,
                 std::set<mlir::Operation *> &) const {}
  mlir::Value castSource(mlir::Value) const { return {}; }
  bool isSlot(mlir::Value v) const {
    return v.getDefiningOp() && v.getDefiningOp()->hasAttr("slot");
  }
  bool mayMove(mlir::Value, mlir::Value) const { return true; }
  llvm::ArrayRef<mlir::Value> lentFrom(mlir::Value v) const {
    auto it = lent.find(v);
    return it == lent.end() ? llvm::ArrayRef<mlir::Value>()
                            : llvm::ArrayRef<mlir::Value>(it->second);
  }
  bool repeats(mlir::Operation *) const { return true; }
  bool followsPlaces() const { return false; }
  void placed(pia::irgen::access::Walk<Taint> &, mlir::Operation *, mlir::Value,
              const pia::irgen::access::Path &,
              const pia::irgen::access::Memory &) {}
  void atEdge(mlir::Operation *, pia::irgen::access::Walk<Taint> &, bool) {}
  void atExit(mlir::Operation *, pia::irgen::access::Walk<Taint> &) {}

  void step(mlir::Operation *op, pia::irgen::access::Walk<Taint> &walk,
            bool report) {
    auto call = mlir::dyn_cast<mlir::func::CallOp>(op);
    if (!call)
      return;
    if (call.getCallee() == "same")
      lent[call.getResult(0)] = {call.getOperand(0)};
    bool marked = false;
    for (mlir::Value v : call.getOperands())
      for (const auto &path : pia::irgen::access::buffersIn(v.getType()))
        for (const auto &r : walk.reach(v, path)) {
          if (call.getCallee() == "taint")
            walk.state(r.memory).marked = true;
          const State *s = walk.find(r.memory);
          marked |= s && s->marked;
        }
    if (report && call.getCallee() == "sink")
      sinks[op] |= marked;
  }
};

// What each `sink` in a function with the body `body` was given.
std::vector<std::string> sinks(const std::string &body) {
  mlir::MLIRContext context;
  context.loadDialect<pia::PiaDialect, mlir::func::FuncDialect,
                      mlir::scf::SCFDialect, mlir::arith::ArithDialect>();
  std::string text = R"(
!s = !pia.slice<!pia.int<0, 255>>
!ss = !pia.slice<!s>
module {
  func.func private @make() -> !s
  func.func private @same(!s) -> !s
  func.func private @taint(!s)
  func.func private @sink(!s)
  func.func private @slot() -> !ss
  func.func private @move(!ss, !ss)
  func.func @f(%a: !s, %b: !s, %c: i1, %i: index, %j: index, %k: index) {
)" + body + "\nreturn\n}\n}\n";
  mlir::OwningOpRef<mlir::ModuleOp> module =
      mlir::parseSourceString<mlir::ModuleOp>(text, &context);
  if (!module)
    return {"does not parse"};
  Taint taint;
  pia::irgen::access::Walk<Taint> walk(taint);
  walk.run(module->lookupSymbol<mlir::func::FuncOp>("f").getBody());
  std::vector<std::string> out;
  for (auto [op, marked] : taint.sinks)
    out.emplace_back(marked ? "marked" : "clean");
  return out;
}

using Sinks = std::vector<std::string>;

TEST(Access, FollowsSlicesAndCalls) {
  EXPECT_EQ(sinks(R"(
    %x = pia.slice %a[%i, %j] : !s -> <!pia.int<0, 255>>
    func.call @taint(%x) : (!s) -> ()
    func.call @sink(%a) : (!s) -> ()
    func.call @sink(%b) : (!s) -> ()
    %y = func.call @same(%a) : (!s) -> !s
    func.call @sink(%y) : (!s) -> ())"),
            (Sinks{"marked", "clean", "marked"}));
}

// What %p may write moves from the one slot to the other: %x, read before, may
// be what either holds after, and these two are apart.
TEST(Access, ACallMayMoveWhatASlotHolds) {
  EXPECT_EQ(sinks(R"(
    %u = func.call @slot() {slot} : () -> !ss
    %v = func.call @slot() {slot} : () -> !ss
    %x = pia.load %u[%i] : !ss
    func.call @move(%u, %v) : (!ss, !ss) -> ()
    %y = pia.load %u[%i] : !ss
    %z = pia.load %v[%i] : !ss
    func.call @taint(%z) : (!s) -> ()
    func.call @sink(%y) : (!s) -> ()
    func.call @sink(%x) : (!s) -> ())"),
            (Sinks{"clean", "marked"}));
}

TEST(Access, EitherArmMayHaveRun) {
  EXPECT_EQ(sinks(R"(
    %x = scf.if %c -> (!s) {
      func.call @taint(%a) : (!s) -> ()
      scf.yield %b : !s
    } else {
      func.call @sink(%a) : (!s) -> ()
      scf.yield %a : !s
    }
    func.call @sink(%b) : (!s) -> ()
    func.call @sink(%x) : (!s) -> ())"),
            (Sinks{"clean", "clean", "marked"}));
}

TEST(Access, ALoopComesRound) {
  EXPECT_EQ(sinks(R"(
    scf.for %n = %i to %j step %k {
      func.call @sink(%a) : (!s) -> ()
      func.call @taint(%a) : (!s) -> ()
    })"),
            (Sinks{"marked"}));
}

TEST(Access, EachRoundMakesItsOwn) {
  EXPECT_EQ(sinks(R"(
    scf.for %n = %i to %j step %k {
      %x = func.call @make() : () -> !s
      func.call @sink(%x) : (!s) -> ()
      func.call @taint(%x) : (!s) -> ()
    })"),
            (Sinks{"clean"}));
}

// The first round is given %a, marked in it, and each other one what the round
// before it made, which nothing marked. After the loop the walk no longer
// tells no rounds from some, so %r may be %a, which may be marked.
TEST(Access, WhatALoopCarriesIsWhatTheRoundBeforeLeft) {
  EXPECT_EQ(sinks(R"(
    %r = scf.for %n = %i to %j step %k iter_args(%x = %a) -> (!s) {
      func.call @sink(%x) : (!s) -> ()
      func.call @taint(%x) : (!s) -> ()
      %y = func.call @make() : () -> !s
      scf.yield %y : !s
    }
    func.call @sink(%r) : (!s) -> ()
    func.call @sink(%a) : (!s) -> ())"),
            (Sinks{"clean", "marked", "marked"}));
  // Marked by the round before, it is marked in this one.
  EXPECT_EQ(sinks(R"(
    %r = scf.for %n = %i to %j step %k iter_args(%x = %a) -> (!s) {
      func.call @sink(%x) : (!s) -> ()
      %y = func.call @make() : () -> !s
      func.call @taint(%y) : (!s) -> ()
      scf.yield %y : !s
    })"),
            (Sinks{"marked"}));
}

TEST(Access, AWhileLoopsConditionRunsFirstAndLast) {
  EXPECT_EQ(sinks(R"(
    %r = scf.while (%x = %a) : (!s) -> !s {
      func.call @sink(%x) : (!s) -> ()
      scf.condition(%c) %x : !s
    } do {
    ^bb0(%y: !s):
      func.call @taint(%y) : (!s) -> ()
      scf.yield %b : !s
    }
    func.call @sink(%r) : (!s) -> ()
    func.call @sink(%b) : (!s) -> ())"),
            (Sinks{"marked", "marked", "marked"}));
}

} // namespace
