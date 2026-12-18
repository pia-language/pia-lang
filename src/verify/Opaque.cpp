#include "verify/Opaque.h"

#include <map>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace pia::verify::solve {
namespace {

// Whether `s` is an array sort with more values than any model of an
// uninterpreted sort uses: a wide index and at least two values per
// element give 2^256 or more. A narrow one, such as an array of bool by
// bool, has four, so two opaque values a model keeps apart could be the
// same array. An array of such arrays, as a buffer of slices or a pool's
// segment directory is, has more values still; left as arrays, they are
// the ones whose extensionality axioms multiply fastest (#1135).
bool roomy(const z3::sort &s) {
  if (!s.is_array() || Z3_get_array_arity(s.ctx(), s) != 1)
    return false;
  z3::sort d = s.array_domain(), r = s.array_range();
  bool wide = (d.is_bv() && d.bv_size() >= 8) || d.is_int() || d.is_real();
  return wide &&
         (r.is_bool() || r.is_bv() || r.is_int() || r.is_real() || roomy(r));
}

bool isUninterpreted(const z3::expr &e) {
  return e.is_app() && e.decl().decl_kind() == Z3_OP_UNINTERPRETED;
}

// The terms `e` is made of: an application's arguments, and a
// quantifier's body and its patterns' terms, which can apply a spec
// function to a bound variable.
void childrenOf(const z3::expr &e, std::vector<z3::expr> &out) {
  z3::context &ctx = e.ctx();
  if (e.is_app()) {
    for (unsigned i = 0; i < e.num_args(); ++i)
      out.push_back(e.arg(i));
    return;
  }
  if (!e.is_quantifier())
    return;
  out.push_back(e.body());
  for (unsigned i = 0, n = Z3_get_quantifier_num_patterns(ctx, e); i < n; ++i) {
    Z3_pattern p = Z3_get_quantifier_pattern_ast(ctx, e, i);
    for (unsigned j = 0, m = Z3_get_pattern_num_terms(ctx, p); j < m; ++j)
      out.emplace_back(ctx, Z3_get_pattern(ctx, p, j));
  }
  for (unsigned i = 0, n = Z3_get_quantifier_num_no_patterns(ctx, e); i < n;
       ++i)
    out.emplace_back(ctx, Z3_get_quantifier_no_pattern_ast(ctx, e, i));
}

using Slot = std::pair<unsigned, unsigned>; // a function's id, a parameter

// The fewest arrays worth making opaque.
constexpr size_t kMinOpaque = 32;

} // namespace

std::optional<z3::expr_vector> opaqueArrays(z3::context &ctx,
                                            const z3::expr_vector &assertions) {
  // Every distinct term, once.
  std::vector<z3::expr> nodes;
  {
    std::unordered_set<unsigned> seen;
    std::vector<z3::expr> work;
    work.reserve(assertions.size());
    for (const z3::expr &a : assertions)
      work.push_back(a);
    while (!work.empty()) {
      z3::expr e = work.back();
      work.pop_back();
      if (!seen.insert(e.id()).second)
        continue;
      // A lambda is an array that is read: leave the query as it is.
      if (e.is_lambda())
        return std::nullopt;
      nodes.push_back(e);
      childrenOf(e, work);
    }
  }
  // The candidates: array constants, and the array parameters of
  // uninterpreted functions.
  std::unordered_set<unsigned> opaque;
  std::map<Slot, bool> slots;
  for (const z3::expr &e : nodes) {
    if (!isUninterpreted(e))
      continue;
    z3::func_decl d = e.decl();
    if (d.arity() == 0) {
      if (roomy(e.get_sort()))
        opaque.insert(d.id());
      continue;
    }
    for (unsigned i = 0; i < d.arity(); ++i)
      if (roomy(d.domain(i)))
        slots.emplace(Slot{d.id(), i}, true);
  }
  if (opaque.empty())
    return std::nullopt;
  // An `ite` between two candidates is one too, as the path merge after a
  // call that may write a map is (#1556): it chooses between two opaque
  // values as well as between two arrays.
  std::unordered_set<unsigned> choices;
  for (const z3::expr &e : nodes)
    if (e.is_app() && e.decl().decl_kind() == Z3_OP_ITE && roomy(e.get_sort()))
      choices.insert(e.id());
  auto isOpaque = [&](const z3::expr &a) {
    if (isUninterpreted(a) && a.num_args() == 0)
      return opaque.count(a.decl().id()) > 0;
    return a.is_app() && a.decl().decl_kind() == Z3_OP_ITE &&
           choices.count(a.id()) > 0;
  };
  auto demote = [&](const z3::expr &a) {
    if (isUninterpreted(a) && a.num_args() == 0)
      return opaque.erase(a.decl().id()) > 0;
    return choices.erase(a.id()) > 0;
  };
  // A candidate stays one while every use of it is as an argument in a
  // function's slot that only ever gets candidates, in `=` or `distinct`
  // with only candidates, or as a branch of an `ite` that stays one. Any
  // other use (a read, a write, a bound variable or a term in the slot)
  // reads it as an array, and the slot and its other arguments stay
  // arrays with it.
  for (bool changed = true; changed;) {
    changed = false;
    for (const z3::expr &e : nodes) {
      if (!e.is_app() || e.num_args() == 0)
        continue;
      z3::func_decl d = e.decl();
      Z3_decl_kind kind = d.decl_kind();
      bool function = kind == Z3_OP_UNINTERPRETED;
      bool equality = kind == Z3_OP_EQ || kind == Z3_OP_DISTINCT;
      bool choice = kind == Z3_OP_ITE && isOpaque(e);
      if (choice && !(isOpaque(e.arg(1)) && isOpaque(e.arg(2)))) {
        demote(e);
        choice = false;
        changed = true;
      }
      bool allOpaque = equality || choice;
      for (unsigned i = 0; equality && i < e.num_args(); ++i)
        allOpaque = allOpaque && isOpaque(e.arg(i));
      for (unsigned i = 0; i < e.num_args(); ++i) {
        z3::expr a = e.arg(i);
        if (!roomy(a.get_sort()))
          continue;
        auto slot = function ? slots.find(Slot{d.id(), i}) : slots.end();
        bool inSlot = slot != slots.end() && slot->second;
        if ((inSlot && isOpaque(a)) || allOpaque)
          continue;
        if (demote(a))
          changed = true;
        if (inSlot) {
          slot->second = false;
          changed = true;
        }
      }
    }
  }
  // A few arrays cost Z3 only a few pairs to split, and their structure
  // can guide its search: a generic B+ tree goal over eleven such arrays
  // went from proved to given up. The square of the arrays is what hurts,
  // and one map over three heaps already passes 80 of them.
  if (opaque.size() < kMinOpaque)
    return std::nullopt;

  // One uninterpreted sort per array sort.
  std::unordered_map<unsigned, z3::sort> sorts;
  auto opaqueSort = [&](const z3::sort &s) {
    auto it = sorts.find(s.id());
    if (it != sorts.end())
      return it->second;
    std::string name = "pia.opaque." + std::to_string(sorts.size());
    z3::sort u = ctx.uninterpreted_sort(name.c_str());
    sorts.emplace(s.id(), u);
    return u;
  };
  // The functions with an opaque slot, declared again over the opaque
  // sorts under the same name.
  std::unordered_map<unsigned, z3::func_decl> decls;
  for (const z3::expr &e : nodes) {
    if (!isUninterpreted(e))
      continue;
    z3::func_decl d = e.decl();
    if (decls.count(d.id()))
      continue;
    if (d.arity() == 0) {
      if (opaque.count(d.id()))
        decls.emplace(d.id(),
                      ctx.constant(d.name(), opaqueSort(d.range())).decl());
      continue;
    }
    bool any = false;
    z3::sort_vector domain(ctx);
    for (unsigned i = 0; i < d.arity(); ++i) {
      auto slot = slots.find(Slot{d.id(), i});
      bool on = slot != slots.end() && slot->second;
      any = any || on;
      domain.push_back(on ? opaqueSort(d.domain(i)) : d.domain(i));
    }
    if (any)
      decls.emplace(d.id(), ctx.function(d.name(), domain, d.range()));
  }

  // Each term again, bottom up, without recursion: an assertion's terms
  // can nest thousands deep, past a solver thread's stack.
  std::unordered_map<unsigned, z3::expr> made;
  auto at = [&](const z3::expr &e) { return made.at(e.id()); };
  auto remake = [&](const z3::expr &e) -> z3::expr {
    if (e.is_app()) {
      z3::func_decl d = e.decl();
      auto nd = decls.find(d.id());
      z3::expr_vector args(ctx);
      bool same = true;
      for (unsigned i = 0; i < e.num_args(); ++i) {
        z3::expr a = at(e.arg(i));
        same = same && a.id() == e.arg(i).id();
        args.push_back(a);
      }
      if (nd != decls.end())
        return nd->second(args);
      if (same)
        return e;
      if (d.decl_kind() == Z3_OP_EQ)
        return args[0] == args[1];
      if (d.decl_kind() == Z3_OP_DISTINCT)
        return z3::distinct(args);
      if (d.decl_kind() == Z3_OP_ITE)
        return z3::ite(args[0], args[1], args[2]);
      // Any other operator's arguments keep their sorts.
      std::vector<Z3_ast> raw(args.size());
      for (unsigned i = 0; i < args.size(); ++i)
        raw[i] = args[i];
      z3::expr r(ctx, Z3_update_term(ctx, e, raw.size(), raw.data()));
      ctx.check_error();
      return r;
    }
    if (!e.is_quantifier())
      return e;
    z3::expr body = at(e.body());
    // A context counts references, so each new pattern is held until the
    // quantifier holds it.
    std::vector<Z3_pattern> patterns;
    std::vector<z3::ast> held;
    for (unsigned i = 0, n = Z3_get_quantifier_num_patterns(ctx, e); i < n;
         ++i) {
      Z3_pattern p = Z3_get_quantifier_pattern_ast(ctx, e, i);
      std::vector<Z3_ast> terms;
      for (unsigned j = 0, m = Z3_get_pattern_num_terms(ctx, p); j < m; ++j)
        terms.push_back(at(z3::expr(ctx, Z3_get_pattern(ctx, p, j))));
      Z3_pattern pat = Z3_mk_pattern(ctx, terms.size(), terms.data());
      ctx.check_error();
      held.emplace_back(ctx, Z3_pattern_to_ast(ctx, pat));
      patterns.push_back(pat);
    }
    std::vector<Z3_ast> noPatterns;
    for (unsigned i = 0, n = Z3_get_quantifier_num_no_patterns(ctx, e); i < n;
         ++i)
      noPatterns.push_back(
          at(z3::expr(ctx, Z3_get_quantifier_no_pattern_ast(ctx, e, i))));
    unsigned bound = Z3_get_quantifier_num_bound(ctx, e);
    std::vector<Z3_sort> boundSorts(bound);
    std::vector<Z3_symbol> boundNames(bound);
    for (unsigned i = 0; i < bound; ++i) {
      boundSorts[i] = Z3_get_quantifier_bound_sort(ctx, e, i);
      boundNames[i] = Z3_get_quantifier_bound_name(ctx, e, i);
    }
    z3::expr r(ctx, Z3_mk_quantifier_ex(
                        ctx, Z3_is_quantifier_forall(ctx, e),
                        Z3_get_quantifier_weight(ctx, e),
                        Z3_get_quantifier_id(ctx, e),
                        Z3_get_quantifier_skolem_id(ctx, e), patterns.size(),
                        patterns.data(), noPatterns.size(), noPatterns.data(),
                        bound, boundSorts.data(), boundNames.data(), body));
    ctx.check_error();
    return r;
  };
  std::vector<std::pair<z3::expr, bool>> work;
  work.reserve(assertions.size());
  for (const z3::expr &a : assertions)
    work.emplace_back(a, false);
  std::vector<z3::expr> kids;
  while (!work.empty()) {
    auto [e, ready] = work.back();
    work.pop_back();
    if (made.count(e.id()))
      continue;
    if (!ready) {
      work.emplace_back(e, true);
      kids.clear();
      childrenOf(e, kids);
      for (const z3::expr &k : kids)
        if (!made.count(k.id()))
          work.emplace_back(k, false);
      continue;
    }
    made.emplace(e.id(), remake(e));
  }
  z3::expr_vector out(ctx);
  for (const z3::expr &a : assertions)
    out.push_back(at(a));
  return out;
}

} // namespace pia::verify::solve
