// Z3 searches a query the same way whatever its memory held before, so a
// proof costs the same, and passes or fails, on every run (#2586). Each test
// here solves one query with freed and fresh heap blocks filled with
// different bytes, where the C library can do that (glibc's M_PERTURB).
#include "gtest/gtest.h"
#include "z3++.h"
#include <cstdint>
#include <string>
#if defined(__GLIBC__)
#include <malloc.h>
#endif

namespace {

// Glibc fills a fresh block with the complement of `byte`, and a freed one
// with `byte`; 0 leaves them alone.
void fillHeap(int byte) {
#if defined(__GLIBC__)
  mallopt(M_PERTURB, byte);
#else
  (void)byte;
#endif
}

struct Outcome {
  z3::check_result result;
  uint64_t rlimit;
};

// Solves as piac's SAT-core attempt does (Solve.cpp, #2561).
Outcome solveInSatCore(const char *query) {
  z3::context ctx;
  z3::params sat(ctx);
  sat.set("euf", true);
  sat.set("bv.solver", 2u);
  z3::solver s = z3::with(z3::tactic(ctx, "sat"), sat).mk_solver();
  z3::params limits(ctx);
  limits.set("rlimit", 50000u);
  s.set(limits);
  s.from_string(query);
  Outcome out{s.check(), 0};
  z3::stats stats = s.statistics();
  for (unsigned i = 0; i < stats.size(); ++i)
    if (stats.key(i) == "rlimit count")
      out.rlimit = stats.uint_value(i);
  return out;
}

// The pattern's root is a sum, which the matcher tries in each order. Going
// back for the second order, it read a generation that nothing had set, and
// a large one delayed the instance that decides this query: 425 units of
// rlimit became 15,997 (third_party/z3/mam_ac_generation.patch).
TEST(Z3Memory, SumPatternSearchesAlike) {
  const char *query = R"(
    (declare-const a (_ BitVec 8))
    (declare-const b (_ BitVec 8))
    (declare-const c (_ BitVec 8))
    (declare-fun g ((_ BitVec 8)) (_ BitVec 8))
    (declare-fun f ((_ BitVec 8)) (_ BitVec 8))
    (declare-fun p ((_ BitVec 8) (_ BitVec 8)) Bool)
    (assert (forall ((x (_ BitVec 8)) (y (_ BitVec 8)))
      (! (or (p x y) (= (g (f x)) (bvadd (g x) y)))
         :pattern ((bvadd (g x) y)))))
    (assert (= (bvadd (g a) b) c))
    (assert (not (p a b)))
    (assert (not (p b a)))
    (assert (not (p a (g a))))
    (assert (= (bvadd (g a) (g b)) (f c)))
    (assert (not (= (g (f a)) c)))
  )";
  fillHeap(255); // fresh blocks hold zeros
  Outcome zeros = solveInSatCore(query);
  fillHeap(1); // fresh blocks hold 0xfe
  Outcome ones = solveInSatCore(query);
  fillHeap(0);
  EXPECT_EQ(zeros.result, z3::unsat);
  EXPECT_EQ(ones.result, z3::unsat);
  EXPECT_GT(zeros.rlimit, 0u);
  EXPECT_EQ(zeros.rlimit, ones.rlimit);
}

} // namespace
