// Encoder's methods for assumptions, goals and value ranges.
#include "verify/Encoder.h"
#include "llvm/ADT/SmallSet.h"
#include "llvm/ADT/StringMap.h"

namespace pia::verify {

// Zero of an element's sort: a spec array may hold `int` or `bool` (ADR
// 0058), and a float array holds bit patterns of the float's width, whose
// zero is +0.0.
Value Encoder::zeroOf(Type sort) {
  if (mlir::isa<mlir::smt::IntType>(sort))
    return intConst(APInt(64, 0));
  if (mlir::isa<mlir::smt::BoolType>(sort))
    return boolConst(false);
  if (auto b = mlir::dyn_cast<mlir::smt::BitVectorType>(sort))
    return bvConst(APInt(b.getWidth(), 0));
  if (auto a = mlir::dyn_cast<mlir::smt::ArrayType>(sort))
    return create<mlir::smt::ArrayBroadcastOp>(a, zeroOf(a.getRangeType()));
  // A sort with no zero, such as a theory's: some value of it.
  if (sort)
    return declare(sort, "", false);
  return bv(0);
}

// What an array literal of elements of type t holds past its last one: 0 where
// t has it, else `first`, the first element. Facts put each element of a buffer
// in its type's range, and do not ask whether the index is below the length, so
// 0 in an array of `int{1..4}` would contradict them (#2477).
Value Encoder::fillOf(Type t, Value first) {
  Type in = t;
  while (auto a = mlir::dyn_cast<ArrayType>(in))
    in = a.getElementType();
  auto it = mlir::dyn_cast<IntType>(in);
  if (it && (it.getLo().isStrictlyPositive() || it.getHi().isNegative()))
    return first ? first : declare(sortOf(t), "", false);
  return zeroOf(sortOf(t));
}

// Element lengths with every element empty.
Value Encoder::emptyLengths() {
  return create<mlir::smt::ArrayBroadcastOp>(
      mlir::smt::ArrayType::get(ctx_, bvType(), bvType()), bv(0));
}

Value Encoder::heldBaseline(Value root, const llvm::DenseSet<Value> &written) {
  auto sort = mlir::smt::ArrayType::get(ctx_, bvType(), bvType());
  if (written.contains(root))
    return declare(sort, "", false);
  if (outFresh_.contains(root))
    return emptyLengths();
  // A cast of bytes holds nothing live: every element comes out moved
  // out of its slot, as its slices come out empty (#1141). What an `unsafe
  // view` finds at an address is not known, nor what a C function gives
  // back, so which of their slots are full is not either (#2572).
  if (auto v = root.getDefiningOp<ViewOp>();
      v && !v->hasAttr("pia.unsafe") && !v->hasAttr("pia.may_fail"))
    return emptyLengths();
  // Nor does an array's storage before anything is stored in it (#1986).
  if (root.getDefiningOp<RegionOp>())
    return emptyLengths();
  if (Value v = heldEntry_.lookup(root))
    return v;
  auto arg = mlir::dyn_cast<mlir::BlockArgument>(root);
  bool param = arg && arg.getOwner() == &fn_.getBody().front();
  Value v =
      param && isWritable(arg) && !hasModifier(arg.getArgNumber(), "inout")
          ? emptyLengths()
          : declare(sort, "", false);
  heldEntry_[root] = v;
  if (param)
    entryInner_[root] = v;
  return v;
}

// Which slots of `root` are full now.
Value Encoder::heldOf(Value root) {
  if (Value v = innerLengths_.lookup(root))
    return v;
  Value v = heldBaseline(root);
  innerLengths_[root] = v;
  return v;
}

// `heldOf` as a callee sees it, through a view.
Value Encoder::calleeHeld(Value actual) {
  heldOf(rootOf(actual));
  return calleeInner(actual);
}

// Whether the callee's contracts or body test `moved` of anything,
// themselves or through a spec function they call (a map's `valid`).
// Cached: it is asked at every call that returns a buffer.
bool Encoder::testsAnySlot(mlir::func::FuncOp callee) {
  Operation *key = callee.getOperation();
  if (auto it = anySlot_.find(key); it != anySlot_.end())
    return it->second;
  // Inserted before the walk, so a recursive call sees what is known.
  anySlot_[key] = false;
  if (callee.isExternal())
    return false;
  bool found = false;
  callee.walk([&](Operation *op) {
    if (mlir::isa<MovedOp>(op)) {
      found = true;
      return mlir::WalkResult::interrupt();
    }
    auto call = mlir::dyn_cast<mlir::func::CallOp>(op);
    if (!call)
      return mlir::WalkResult::advance();
    // calleeOf, not lookupNearestSymbolFrom: the module's lookup scans
    // every operation, and this walk meets every call of every callee.
    auto g = calleeOf(call);
    if (g && g->hasAttr("pia.spec") && testsAnySlot(g)) {
      found = true;
      return mlir::WalkResult::interrupt();
    }
    return mlir::WalkResult::advance();
  });
  anySlot_[key] = found;
  return found;
}

// Whether the callee's contracts or body test `moved` of parameter `i`.
bool Encoder::testsMoved(mlir::func::FuncOp callee, unsigned i) {
  Operation *key = callee.getOperation();
  if (!movedParams_.count(key)) {
    llvm::SmallVector<bool> tests(callee.getNumArguments(), false);
    // Inserted before the walk, so a recursive call sees what is known.
    movedParams_[key] = tests;
    // rootBuf, not rootOf: a view in the callee is no face of this
    // function's.
    auto param = [&](Value buffer) -> int {
      auto a = mlir::dyn_cast<mlir::BlockArgument>(rootBuf(buffer));
      if (!a || a.getOwner() != &callee.getBody().front())
        return -1;
      return a.getArgNumber();
    };
    if (!callee.isExternal())
      callee.walk([&](Operation *op) {
        if (auto m = mlir::dyn_cast<MovedOp>(op)) {
          if (int a = param(m.getBuffer()); a >= 0)
            tests[a] = true;
          return;
        }
        // A spec function it passes the buffer to may test it, as a
        // map's `vacant` does through `vacant_at` (#1141).
        auto call = mlir::dyn_cast<mlir::func::CallOp>(op);
        if (!call)
          return;
        // calleeOf: a module lookup scans every operation, and
        // declareSpecFunctions asks this of every spec function in
        // every query, which made it over a third of BtreeMap's encode.
        auto g = calleeOf(call);
        if (!g || g.isExternal() || !g->hasAttr("pia.spec"))
          return;
        for (auto [j, operand] : llvm::enumerate(call.getOperands()))
          if (mlir::isa<ArrayType, SliceType>(operand.getType()))
            if (int a = param(operand); a >= 0 && testsMoved(g, j))
              tests[a] = true;
      });
    movedParams_[key] = tests;
  }
  const llvm::SmallVector<bool> &tests = movedParams_[key];
  return i < tests.size() && tests[i];
}

bool Encoder::hasModifier(unsigned index, llvm::StringRef modifier) {
  auto mods = fn_.getArgAttrOfType<mlir::StringAttr>(
      index, PiaDialect::getModifiersAttrName());
  return mods && sema::hasModifier(mods.getValue(), modifier.str());
}

bool Encoder::isWritable(Value buffer) {
  auto arg = mlir::dyn_cast<mlir::BlockArgument>(buffer);
  if (!arg || arg.getOwner() != &fn_.getBody().front())
    return false;
  auto mods = fn_.getArgAttrOfType<mlir::StringAttr>(
      arg.getArgNumber(), PiaDialect::getModifiersAttrName());
  return mods && (sema::hasModifier(mods.getValue(), "out") ||
                  sema::hasModifier(mods.getValue(), "inout"));
}

Value Encoder::pathCondition() {
  Value pc = boolConst(true);
  for (Value c : pc_)
    pc = andOf(pc, c);
  return pc;
}

Operation *Encoder::assume(Value t) {
  if (pc_.empty())
    return assertTerm(t);
  return assertTerm(implies(pathCondition(), t));
}

// Names an assumption by what justifies it, `goal k`, `invariant n` or
// `contract f`, when premises are tracked (#758). `#m` keeps two
// assertions of the same premise apart, as for an `assume`.
void Encoder::labelPremise(Operation *as, const std::string &premise) {
  if (!trackPremises_ || !as)
    return;
  as->setAttr("pia.premise",
              b_.getStringAttr(cat(premise, "#", ++premiseLabels_)));
}

// A loop invariant assumed in or after its loop rests on the goals that
// prove it on entry and after each iteration, which may come later in
// the walk: it is named by its index among the function's invariants.
void Encoder::assumeInvariant(contract::InvariantOp inv, Value p) {
  Operation *as = assume(p);
  if (!trackPremises_)
    return;
  if (invariantIds_.empty())
    for (auto [k, op] : llvm::enumerate(invariantOps(fn_)))
      invariantIds_[op] = k;
  labelPremise(as, cat("invariant ", invariantIds_.lookup(inv)));
}

// `t`, a goal, with each `forall` the negated goal makes an `exists` (a
// `forall` where `t` is not negated, an `exists` where it is) replaced
// by its body at constants of its own: Z3 does the same, but this way
// the constants are ours, so a counterexample shows the value that
// breaks the claim, `z = 3`, and the value of each call in the body that
// reads it, `holds a z = true`, rather than only the parameters, which
// for a container are its allocators' fields (#1264).
Value Encoder::witnessed(Value t, bool positive) {
  Operation *def = t.getDefiningOp();
  if (!def)
    return t;
  auto rebuilt = [&](llvm::ArrayRef<bool> polarity) -> Value {
    llvm::SmallVector<Value> parts;
    bool changed = false;
    for (auto [o, p] : llvm::zip(def->getOperands(), polarity)) {
      parts.push_back(witnessed(o, p));
      changed = changed || parts.back() != o;
    }
    if (!changed)
      return t;
    if (mlir::isa<mlir::smt::AndOp>(def))
      return create<mlir::smt::AndOp>(boolType(), parts);
    if (mlir::isa<mlir::smt::OrOp>(def))
      return create<mlir::smt::OrOp>(boolType(), parts);
    if (mlir::isa<mlir::smt::ImpliesOp>(def))
      return implies(parts[0], parts[1]);
    if (mlir::isa<mlir::smt::NotOp>(def))
      return notOf(parts[0]);
    return create<mlir::smt::IteOp>(parts[0], parts[1], parts[2]);
  };
  if (mlir::isa<mlir::smt::AndOp, mlir::smt::OrOp>(def))
    return rebuilt(llvm::SmallVector<bool>(def->getNumOperands(), positive));
  if (mlir::isa<mlir::smt::ImpliesOp>(def))
    return rebuilt({!positive, positive});
  if (mlir::isa<mlir::smt::NotOp>(def))
    return rebuilt({!positive});
  if (auto ite = mlir::dyn_cast<mlir::smt::IteOp>(def)) {
    if (ite.getType() != boolType())
      return t;
    // The condition is read both ways; only the branches keep the sign.
    llvm::SmallVector<Value> parts{ite.getCond(),
                                   witnessed(ite.getThenValue(), positive),
                                   witnessed(ite.getElseValue(), positive)};
    if (parts[1] == ite.getThenValue() && parts[2] == ite.getElseValue())
      return t;
    return create<mlir::smt::IteOp>(parts[0], parts[1], parts[2]);
  }
  bool forall = mlir::isa<mlir::smt::ForallOp>(def);
  if (!(forall && positive) &&
      !(mlir::isa<mlir::smt::ExistsOp>(def) && !positive))
    return t;
  // At most a few levels, `forall (i in ..) (j in ..)`, and never one
  // nested in a term another witness's body copies.
  if (witnessDepth_ >= 4)
    return t;
  mlir::Block &body = def->getRegion(0).front();
  auto binder = def->getAttrOfType<mlir::StringAttr>("pia.binder");
  mlir::IRMapping map;
  // What reads a witness, this one or an enclosing quantifier's: `holds s
  // i` is in the body of `forall (j : u16)` nested in `forall (i : u16)`.
  llvm::DenseSet<Value> &reads = witnessReads_;
  for (mlir::BlockArgument a : body.getArguments()) {
    Value c = declare(a.getType(), "", false);
    map.map(a, c);
    reads.insert(c);
    std::string name = binder ? binder.getValue().str() : "witness";
    leads_.push_back({mlir::cast<mlir::smt::DeclareFunOp>(c.getDefiningOp())
                          .getNamePrefix()
                          ->str(),
                      name, sortKind(a.getType()), /*lead=*/true});
  }
  // The body's calls on the witness, by their source text, each once.
  llvm::SmallVector<std::pair<std::string, Value>> calls;
  llvm::StringSet<> shown;
  for (Operation &o : body.without_terminator()) {
    Operation *c = b_.clone(o, map);
    bool readsWitness = llvm::any_of(
        c->getOperands(), [&](Value v) { return reads.contains(v); });
    if (!readsWitness)
      continue;
    for (Value r : c->getResults())
      reads.insert(r);
    auto text = c->getAttrOfType<mlir::StringAttr>("pia.text");
    if (text && c->getNumResults() == 1 && shown.insert(text.getValue()).second)
      calls.push_back({text.getValue().str(), c->getResult(0)});
  }
  for (auto &[label, value] : calls) {
    Value w = declare(value.getType(), "", false);
    leads_.push_back({mlir::cast<mlir::smt::DeclareFunOp>(w.getDefiningOp())
                          .getNamePrefix()
                          ->str(),
                      label, sortKind(value.getType()), /*lead=*/true});
    leadValues_.push_back(eq(w, value));
  }
  Value inner = map.lookupOrDefault(body.getTerminator()->getOperand(0));
  ++witnessDepth_;
  Value out = witnessed(inner, positive);
  --witnessDepth_;
  return out;
}

void Encoder::recordAccess(contract::AssertOp a) {
  if (target_ < 0 || done_ || replay_ || a.getAccess().empty())
    return;
  Access x{a, term(a.getAccess()[0]), term(a.getAccess()[1]), Value(), pc_};
  if (a.getAccess().size() > 2)
    x.to = term(a.getAccess()[2]);
  if (x.iv && x.from && (x.to || a.getAccess().size() == 2) &&
      spreadStart_.count(x.iv))
    accesses_.push_back(std::move(x));
}

// The parameter whose contents `array` is, as the program names it.
std::string Encoder::parameterOf(Value array) {
  for (mlir::BlockArgument p : fn_.getArguments())
    if (entryArrays_.lookup(p) == array)
      return argName(p.getArgNumber());
  return "";
}

// A second iteration of the spread whose access `op` is the goal, which
// reaches a cell that `op` does, one of the two writing it (#76). The
// iteration is a copy of all that the query says of the first since its
// body began, with constants of its own, so both run from the same
// state, and under the same hypotheses. Null for any other goal.
Value Encoder::raceWitness(Operation *op, Value negated) {
  using P = mlir::smt::BVCmpPredicate;
  if (accesses_.empty() || accesses_.back().op != op)
    return Value();
  const Access here = accesses_.back();
  Operation *start = spreadStart_.lookup(here.iv);
  mlir::Block *block = b_.getInsertionBlock();
  if (!start || start->getBlock() != block)
    return Value();
  auto name = here.op->getAttrOfType<mlir::StringAttr>("pia.races");
  bool writes = here.op->hasAttr("pia.writes");
  llvm::SmallVector<const Access *> others;
  for (const Access &x : accesses_)
    if (x.iv == here.iv &&
        x.op->getAttrOfType<mlir::StringAttr>("pia.races") == name &&
        (writes || x.op->hasAttr("pia.writes")))
      others.push_back(&x);
  if (others.empty())
    return Value();

  llvm::SmallVector<Operation *> made;
  for (Operation *o = start; o && !(b_.getInsertionPoint() != block->end() &&
                                    o == &*b_.getInsertionPoint());
       o = o->getNextNode())
    made.push_back(o);
  mlir::IRMapping map;
  Value race = negated;
  for (Operation *o : made) {
    if (auto d = mlir::dyn_cast<mlir::smt::DeclareFunOp>(o)) {
      map.map(d.getResult(), declare(d.getType(), "", false));
      continue;
    }
    if (auto a = mlir::dyn_cast<mlir::smt::AssertOp>(o)) {
      race = andOf(race, map.lookupOrDefault(a.getInput()));
      continue;
    }
    b_.clone(*o, map);
  }
  auto copy = [&](Value v) { return map.lookupOrDefault(v); };
  Value otherIv = copy(here.iv);
  race = andOf(race, notOf(eq(here.iv, otherIv)));

  // The cell, in both ranges, and the other iteration's access.
  Value cell = declare(bvType(), "", false);
  Value which = declare(bvType(), "", false);
  auto reaches = [&](Value from, Value to) {
    return to ? andOf(cmp(P::sle, from, cell), cmp(P::slt, cell, to))
              : eq(cell, from);
  };
  race = andOf(race, reaches(here.from, here.to));
  Value any = boolConst(false);
  for (auto [k, x] : llvm::enumerate(others)) {
    Value path = eq(which, bv(k));
    for (Value c : x->path)
      path = andOf(path, copy(c));
    any = orOf(any, andOf(path, reaches(copy(x->from),
                                        x->to ? copy(x->to) : Value())));
    race_.others.push_back(kindOf(x->op));
  }
  race = andOf(race, any);

  auto show = [&](Value v, const std::string &as) {
    leads_.push_back({mlir::cast<mlir::smt::DeclareFunOp>(v.getDefiningOp())
                          .getNamePrefix()
                          ->str(),
                      as, sortKind(v.getType()), /*lead=*/true});
  };
  race_.buffer = name.getValue().str();
  race_.var = here.op->getAttrOfType<mlir::StringAttr>("pia.var").str();
  race_.here = kindOf(here.op);
  leads_.clear();
  show(here.iv, race_.var);
  show(otherIv, race_.var + "'");
  show(cell, "c");
  // What each iteration reads of a parameter at its own variable, when
  // the cell depends on it: the histogram's pixel.
  llvm::SmallVector<Value> work{here.from};
  llvm::SmallPtrSet<Operation *, 16> seen;
  llvm::StringSet<> shown;
  while (!work.empty()) {
    Operation *d = work.pop_back_val().getDefiningOp();
    if (!d || !seen.insert(d).second)
      continue;
    work.append(d->operand_begin(), d->operand_end());
    auto read = mlir::dyn_cast<mlir::smt::ArraySelectOp>(d);
    if (!read || read.getIndex() != here.iv)
      continue;
    std::string of = parameterOf(read.getArray());
    if (of.empty() || !shown.insert(of).second)
      continue;
    for (Value v : {read.getResult(), copy(read.getResult())}) {
      Value w = declare(v.getType(), "", false);
      race = andOf(race, eq(w, v));
      show(w, cat(of, ".[", race_.var, v == read.getResult() ? "]" : "']"));
    }
  }
  show(which, "");
  return race;
}

Encoder::Told Encoder::toldOf(Value v) {
  if (mlir::isa<ArrayType, SliceType>(v.getType()))
    return {calleeArray(v), lengths_.lookup(v), {}};
  return {term(v), Value(), {}};
}

// The goal that `told` is the same in two runs of the function that have the
// same public arguments and in which what it says it tells is the same
// (ADR 0104, section 2).
void Encoder::toldGoal(Operation *op, std::string claim,
                       std::vector<Told> told) {
  if (replay_)
    return;
  {
    llvm::SaveAndRestore<const std::vector<Told> *> asks(asksTold_, &told);
    goal(ObligationKind::told, op, std::move(claim), boolConst(true), false);
  }
  if (done_)
    return;
  for (Told &t : told) {
    t.path.assign(pc_.begin(), pc_.end());
    earlierTold_.push_back(std::move(t));
  }
}

// Another run of the function up to here: a copy of all that the query says,
// with constants of its own for what the two runs do not have in common
// (bothRuns_), and its hypotheses asserted beside the first's. A constant
// that they do have in common and that is not in the set only makes a goal
// harder to prove.
mlir::IRMapping Encoder::secondRun() {
  mlir::IRMapping second;
  llvm::SmallVector<Operation *> made;
  for (auto o = solverBlock_->begin(); o != b_.getInsertionPoint(); ++o)
    made.push_back(&*o);
  llvm::StringMap<const Decl *> shown;
  std::vector<Decl> own = decls_;
  for (const Decl &d : own)
    shown[d.exported] = &d;
  for (Operation *o : made) {
    if (auto d = mlir::dyn_cast<mlir::smt::DeclareFunOp>(o)) {
      if (bothRuns_.contains(d.getResult()))
        continue;
      auto as = shown.find(d.getNamePrefix().value_or(""));
      Value other = as == shown.end()
                        ? declare(d.getType(), "", false)
                        : declare(d.getType(),
                                  cat(as->second->display, " in another run"));
      second.map(d.getResult(), other);
      firstRuns_[other] = d.getResult();
      continue;
    }
    bool differs = false;
    o->walk([&](Operation *in) {
      for (Value v : in->getOperands())
        differs = differs || second.contains(v);
    });
    if (!differs)
      continue;
    Operation *copy = b_.clone(*o, second);
    // Each assertion of a premise has a name of its own.
    for (llvm::StringRef label : {"pia.axiom", "pia.premise"})
      if (auto n = copy->getAttrOfType<mlir::StringAttr>(label))
        copy->setAttr(label,
                      b_.getStringAttr(cat(n.getValue().str(), "#again")));
  }
  return second;
}

// That `t` is the same in both runs, or null when it is not known what it is.
Value Encoder::sameTold(const Told &t, const mlir::IRMapping &second) {
  if (!t.value)
    return Value();
  Value other = second.lookupOrDefault(t.value);
  if (other == t.value)
    return boolConst(true);
  auto at = mlir::dyn_cast<mlir::smt::ArrayType>(t.value.getType());
  if (!at || !t.length)
    return eq(t.value, other);
  using P = mlir::smt::BVCmpPredicate;
  Value same = forallIndex([&](Value c) {
    return implies(
        andOf(cmp(P::sge, c, bv(0)), cmp(P::slt, c, t.length)),
        eq(create<mlir::smt::ArraySelectOp>(at.getRangeType(), t.value, c),
           create<mlir::smt::ArraySelectOp>(at.getRangeType(), other, c)));
  });
  Value length = second.lookupOrDefault(t.length);
  return length == t.length ? same : andOf(eq(t.length, length), same);
}

// What a counterexample to `asksTold_` meets: two runs that reach here, in
// which all that the function tells and all it told before is the same, and
// what it is about to tell is not.
Value Encoder::toldNegated(Value path) {
  if (b_.getInsertionBlock() != solverBlock_)
    return path;
  mlir::IRMapping second = secondRun();
  auto pathOf = [&](llvm::ArrayRef<Value> conditions) {
    Value both = boolConst(true);
    for (Value c : conditions) {
      both = andOf(both, c);
      if (Value other = second.lookupOrDefault(c); other != c)
        both = andOf(both, other);
    }
    return both;
  };
  for (const Told &t : ownTells_)
    if (Value same = sameTold(t, second)) {
      Operation *a = assertTerm(same);
      if (trackSteps_ && t.by)
        steps_[a] = t.by;
    }
  for (const Told &t : earlierTold_)
    if (Value same = sameTold(t, second))
      assertTerm(t.path.empty() ? same : implies(pathOf(t.path), same));
  Value differs = boolConst(false);
  for (const Told &t : *asksTold_) {
    Value same = sameTold(t, second);
    Value one = t.value, two = same ? second.lookupOrDefault(one) : Value();
    // Nothing tells one run from the other, so of two answers that differ
    // the first is `true`.
    if (same && one != two && one.getType() == boolType() &&
        asksTold_->size() == 1) {
      differs = andOf(one, notOf(two));
      one = boolConst(true);
      two = boolConst(false);
    } else {
      differs = orOf(differs, same ? notOf(same) : boolConst(true));
    }
    // A counterexample shows what each run tells.
    if (!same || t.length)
      continue;
    for (auto [value, as] : {std::pair(one, "what one run tells"),
                             std::pair(two, "what another tells")}) {
      Value w = declare(value.getType(), "", false);
      witnesses_.push_back(
          {mlir::cast<mlir::smt::DeclareFunOp>(w.getDefiningOp())
               .getNamePrefix()
               ->str(),
           as, sortKind(value.getType())});
      // A name for the counterexample alone, so no fact of the goal's.
      assertTerm(eq(w, value))->setAttr("pia.shown", b_.getUnitAttr());
    }
  }
  return andOf(andOf(path, pathOf(pc_)), differs);
}

// Registers goal number `counter_`. In the listing walk it records the
// goal; in a query it asserts the negation at the target and assumes
// the goal everywhere before it, and nothing after.
void Encoder::goal(ObligationKind kind, Operation *op, std::string claim,
                   Value term, bool byIntervals,
                   const std::vector<std::pair<std::string, Value>> &witnesses,
                   int probeArm) {
  // A replayed walk asks nothing: its goals were asked where it was
  // first walked (stepWhile).
  if (replay_) {
    if (probeArm < 0)
      assume(assumeAs_ ? assumeAs_ : term);
    return;
  }
  // Once the target is asked, the query is built: a later goal of the
  // same op, such as the next operand's, must not be assumed, or a goal
  // that fails would prove the one asked before it (#1352).
  if (done_)
    return;
  int index = counter_++;
  // A probe's `false` is what is asked, never what holds.
  bool probe = probeArm >= 0;
  if (target_ < 0) {
    Goal g{kind, op, std::move(claim)};
    g.byIntervals = byIntervals;
    g.probeArm = probeArm;
    g.guarded = guardDepth_ > 0;
    goals_.push_back(std::move(g));
    if (!probe)
      assume(assumeAs_ ? assumeAs_ : term);
    return;
  }
  if (index != target_) {
    if (!probe) {
      llvm::SaveAndRestore<Operation *> from(origin_, op);
      labelPremise(assume(assumeAs_ ? assumeAs_ : term), cat("goal ", index));
    }
    return;
  }
  ownNames_ = nextName_;
  // A cost goal's query, alone, holds the definitions of its counter's
  // sums (costSum).
  if (llvm::StringRef(claim).starts_with("the cost on"))
    for (Value d : costDefs_)
      assertTerm(d);
  for (auto &[label, value] : witnesses) {
    Value w = declare(value.getType(), "", false);
    witnesses_.push_back({mlir::cast<mlir::smt::DeclareFunOp>(w.getDefiningOp())
                              .getNamePrefix()
                              ->str(),
                          label, sortKind(value.getType())});
    assertTerm(eq(w, value));
  }
  // The vacuity check (ADR 0036, step 7) asks whether the hypotheses
  // hold at all, so it asserts them without the negated goal.
  if (vacuity_) {
    goalAssert_ =
        create<mlir::smt::AssertOp>(andOf(pathCondition(), boolConst(true)));
    done_ = true;
    return;
  }
  // The attempt with definitions over parameters is for a claim that
  // applies such a spec itself, as #618's does: one that only assumes
  // facts about it is proved as before.
  wantsParamDefs_ = !definedApps_.empty() && readsAny(term, definedApps_);
  Value path = pathCondition();
  leftUnshown_ = hasUnshown(term);
  if (asksTold_) {
    goalAssert_ = create<mlir::smt::AssertOp>(toldNegated(path));
    done_ = true;
    findUnrelated(op);
    dropUnusedDefinitions();
    return;
  }
  Value asked = goalTerm(term);
  Value negated = andOf(path, notOf(asked));
  // The negated goal with its quantifiers' witnesses named (witnessed),
  // for the counterexample alone: solved only once the goal has failed,
  // so a proof's query, and its cost, stay what they were (#1264). Its
  // terms are the ops built from here to the goal's assertion, which
  // buildQuery exports and then erases.
  mlir::Block *block = b_.getInsertionBlock();
  mlir::Block::iterator at = b_.getInsertionPoint();
  Operation *before = at == block->begin() ? nullptr : &*std::prev(at);
  Value race = raceWitness(op, negated);
  Value shown = race ? Value() : witnessed(asked, true);
  if (race) {
    leadTerm_ = race;
    for (Operation *o = before ? before->getNextNode() : &block->front();
         o && (at == block->end() || o != &*at); o = o->getNextNode())
      leadOps_.push_back(o);
  } else if (!leads_.empty()) {
    Value led = andOf(path, notOf(shown));
    for (Value e : leadValues_)
      led = andOf(led, e);
    leadTerm_ = led;
    for (Operation *o = before ? before->getNextNode() : &block->front();
         o && (at == block->end() || o != &*at); o = o->getNextNode())
      leadOps_.push_back(o);
  }
  goalAssert_ = create<mlir::smt::AssertOp>(negated);
  done_ = true;
  findUnrelated(op);
  dropUnusedDefinitions();
}

// The assertions that speak only of default heaps the goal does not reach
// (#2112). A function that boxes values of n types takes n heaps as hidden
// buffers, and each of its goals would carry every heap's state. Statics
// the goal reads, and those read by what writes them or computes a value
// it reads, are reached; an op whose operands reach only other statics,
// that is not around the goal and computes nothing it reads, says nothing
// the goal needs. Leaving its assertions out only weakens the hypotheses.
void Encoder::findUnrelated(Operation *goalOp) {
  if (vacuity_ || !goalOp)
    return;
  // A default heap is passed as one buffer per field, each named
  // `<static>$<field>`: its fields are one static here.
  mlir::Block &entry = fn_.getBody().front();
  llvm::DenseMap<Value, unsigned> staticOf;
  llvm::StringMap<unsigned> keys;
  for (unsigned i = 0; i < entry.getNumArguments(); ++i)
    if (fn_.getArgAttr(i, "pia.static")) {
      auto key = fn_.getArgAttrOfType<mlir::StringAttr>(i, "pia.per_thread");
      llvm::StringRef k = key ? key.getValue().split('$').first : "";
      staticOf[entry.getArgument(i)] =
          keys.try_emplace(k, keys.size()).first->second;
    }
  if (keys.size() < 2)
    return;
  // The statics an op reads, through its operands' definitions and the ops
  // nested in it, kept per op, since the definitions are shared. An op
  // around the goal is read only for its own operands: its body is what
  // the goal is in.
  using Statics = llvm::SmallVector<unsigned, 2>;
  llvm::DenseMap<Operation *, Statics> staticsOf;
  auto operandsOf = [&](Operation *o, bool withBody,
                        llvm::function_ref<void(Value)> each) {
    for (Value v : o->getOperands())
      each(v);
    if (withBody)
      o->walk([&](Operation *in) {
        if (in != o)
          for (Value v : in->getOperands())
            if (Operation *d = v.getDefiningOp(); !d || !o->isAncestor(d))
              each(v);
      });
  };
  // Worked out after the ops it reads, without recursion: a chain of
  // definitions can be thousands of ops long.
  auto statics = [&](Operation *root) -> const Statics & {
    if (auto at = staticsOf.find(root); at != staticsOf.end())
      return at->second;
    llvm::SmallVector<std::pair<Operation *, bool>> stack{{root, false}};
    while (!stack.empty()) {
      auto [o, ready] = stack.pop_back_val();
      if (staticsOf.count(o))
        continue;
      bool around = o->isAncestor(goalOp) && o != goalOp;
      if (!ready) {
        stack.push_back({o, true});
        operandsOf(o, !around, [&](Value v) {
          if (Operation *d = v.getDefiningOp();
              d && !staticOf.count(v) && !staticsOf.count(d))
            stack.push_back({d, false});
        });
        continue;
      }
      llvm::SmallSet<unsigned, 4> found;
      operandsOf(o, !around, [&](Value v) {
        if (auto s = staticOf.find(v); s != staticOf.end())
          found.insert(s->second);
        else if (Operation *d = v.getDefiningOp())
          if (auto at = staticsOf.find(d); at != staticsOf.end())
            found.insert(at->second.begin(), at->second.end());
      });
      Statics out(found.begin(), found.end());
      llvm::sort(out);
      staticsOf[o] = std::move(out);
    }
    return staticsOf[root];
  };
  llvm::SmallSet<unsigned, 8> reached;
  llvm::DenseSet<Value> read;
  auto take = [&](Operation *o) {
    for (unsigned k : statics(o))
      reached.insert(k);
    llvm::SmallVector<Value> work;
    bool around = o->isAncestor(goalOp) && o != goalOp;
    operandsOf(o, !around, [&](Value v) { work.push_back(v); });
    while (!work.empty()) {
      Value v = work.pop_back_val();
      if (!read.insert(v).second)
        continue;
      if (Operation *d = v.getDefiningOp())
        operandsOf(d, true, [&](Value u) { work.push_back(u); });
    }
  };
  take(goalOp);
  llvm::SetVector<Operation *> open;
  for (auto &[a, o] : origins_)
    open.insert(o);
  llvm::DenseSet<Operation *> kept;
  for (bool grew = true; grew;) {
    grew = false;
    for (Operation *o : open) {
      if (kept.contains(o))
        continue;
      const Statics &own = statics(o);
      bool keep =
          own.empty() || o->isAncestor(goalOp) ||
          llvm::any_of(own, [&](unsigned s) { return reached.count(s); }) ||
          llvm::any_of(o->getResults(),
                       [&](Value r) { return read.contains(r); });
      if (!keep)
        continue;
      kept.insert(o);
      take(o);
      grew = true;
    }
  }
  for (auto &[a, o] : origins_)
    if (!kept.contains(o))
      unrelated_.push_back(a);
}

// Whether an assertion other than `except` reads `v`.
bool Encoder::readElsewhere(Value v, Operation *except) {
  llvm::SmallVector<Value> work{v};
  llvm::SmallPtrSet<Operation *, 16> seen;
  while (!work.empty())
    for (Operation *user : work.pop_back_val().getUsers())
      // A use under a quantifier is a use of the quantifier's value.
      for (Operation *o = user; o && !mlir::isa<mlir::smt::SolverOp>(o);
           o = o->getParentOp()) {
        if (!seen.insert(o).second)
          break;
        if (mlir::isa<mlir::smt::AssertOp>(o) && o != except)
          return true;
        work.append(o->result_begin(), o->result_end());
      }
  return false;
}

void Encoder::dropUnusedDefinitions() {
  // The last first: an array's definition reads the ends of its tile.
  for (auto &[value, made] : llvm::reverse(definitions_))
    if (made && value.getDefiningOp<mlir::smt::DeclareFunOp>() &&
        !readElsewhere(value, made)) {
      // A loop whose facts end with this one has them end before it.
      for (LoopTerms &l : loops_)
        for (Operation **end : {&l.enter, &l.again})
          if (*end == made)
            do
              *end = (*end)->getPrevNode();
            while (*end && !mlir::isa<mlir::smt::AssertOp>(*end));
      // Nor does anything erase it again, or take a later one for it.
      llvm::erase(unrelated_, made);
      origins_.erase(made);
      steps_.erase(made);
      made->erase();
    }
  definitions_.clear();
}

std::string Encoder::overflowClaim(Operation *op) {
  std::string type = sema::typeName(op->getResult(0).getType());
  if (yields(op))
    return cat("the number of values yielded fits in ", type);
  return cat(opSpelling(op), " does not overflow ", type);
}

// A move of a linear element out of its slot, or a store of one into
// it, whose slot's state the verifier keeps (#1227); an element that
// owns slices keeps its state in their lengths instead.
bool Encoder::movesOwner(StoreOp store) {
  return !mlir::isa<SliceType>(store.getValue().getType()) &&
         (store->hasAttr("pia.moved_out") || store->hasAttr("pia.fills"));
}

// The state, before this fill, of the slot a slice store of a whole
// element fills, as the element's first store keeps it: the store of
// the same element into the same slot, next to it in the block.
Value Encoder::slotBeforeFill(StoreOp slice, Value at) {
  auto sibling = [&](Operation &o) {
    auto s = mlir::dyn_cast<StoreOp>(&o);
    return s && s != slice && movesOwner(s) && !boundsShared(s) &&
                   s->hasAttr("pia.fills") &&
                   s.getIndex() == slice.getIndex() &&
                   s->getLoc() == slice->getLoc()
               ? s
               : StoreOp();
  };
  for (Operation *o = slice->getPrevNode(); o; o = o->getPrevNode()) {
    if (StoreOp s = sibling(*o))
      return heldBeforeFill_.lookup(s.getOperation());
    if (!mlir::isa<StoreOp>(o) || o->getLoc() != slice->getLoc())
      break;
  }
  for (Operation *o = slice->getNextNode(); o; o = o->getNextNode()) {
    if (StoreOp s = sibling(*o))
      return create<mlir::smt::ArraySelectOp>(heldOf(rootOf(s.getBuffer())),
                                              at);
    if (!mlir::isa<StoreOp>(o) || o->getLoc() != slice->getLoc())
      break;
  }
  return Value();
}

// Whether the slot that `slice`, a slice of an element that owns it, was read
// from held the element: what the slot's state says, where the element's
// first field keeps one, or that this slice is not empty, as a move leaves
// it (#2060).
Value Encoder::slotFull(LoadOp slice) {
  Value len = lengths_.lookup(slice.getResult());
  Value some = len ? notOf(eq(len, bv(0))) : Value();
  for (Operation *o = slice; o; o = o->getPrevNode()) {
    auto l = mlir::dyn_cast<LoadOp>(o);
    if (!l || l.getIndex() != slice.getIndex() ||
        l->getLoc() != slice->getLoc())
      break;
    if (boundsShared(l))
      continue;
    Value held = heldWhenRead_.lookup(l);
    if (!held)
      break;
    Value full = notOf(eq(held, bv(0)));
    return some ? orOf(some, full) : full;
  }
  return some;
}

// A bounds goal, or only its assumption on an op whose bound is shared.
void Encoder::boundsGoal(
    Operation *op, std::string claim, Value term, bool byIntervals,
    const std::vector<std::pair<std::string, Value>> &witnesses) {
  // A generator's sequence has no end (#77): nothing to prove or to know.
  if (yields(op))
    return;
  if (boundsShared(op)) {
    assume(term);
    return;
  }
  goal(ObligationKind::inbounds, op, std::move(claim), term, byIntervals,
       witnesses);
}

void Encoder::skipped(ObligationKind kind, Operation *op, std::string claim,
                      std::string reason) {
  if (replay_)
    return;
  counter_++;
  if (target_ < 0) {
    Goal g{kind, op, std::move(claim)};
    g.skipped = true;
    g.reason = std::move(reason);
    goals_.push_back(std::move(g));
  }
}

// A loop the encoding cannot follow, such as one whose bounds it cannot
// encode: every goal inside is skipped, and what the loop computes or
// writes is unknown afterwards.
bool Encoder::skipLoop(Operation *loop) {
  loop->walk([&](Operation *op) {
    if (op == loop)
      return;
    for (auto &[kind, claim] : describe(op))
      skipped(kind, op, claim, "the loop could not be encoded");
  });
  for (Value r : loop->getResults())
    if (auto v = havocFor(r))
      env_[r] = *v;
  for (Value buffer : writtenBuffers(loop))
    havocArray(buffer);
  return true;
}

// The goals an op raises, without their terms.
std::vector<std::pair<ObligationKind, std::string>>
Encoder::describe(Operation *op) {
  std::vector<std::pair<ObligationKind, std::string>> out;
  if (mlir::isa<contract::InvariantOp>(op)) {
    out.emplace_back(ObligationKind::invariant,
                     "the loop invariant holds on entry");
    out.emplace_back(ObligationKind::invariant,
                     "the loop invariant holds after each iteration");
  }
  if (mlir::isa<contract::DecreasesOp>(op) &&
      !mlir::isa<mlir::func::FuncOp>(op->getParentOp()))
    out.emplace_back(ObligationKind::decreases, "the measure decreases");
  if (spec_.contains(op) || insideQuantifier(op))
    return out;
  if (auto m = arithMode(op)) {
    if (mlir::isa<DivOp, RemOp>(op))
      out.emplace_back(ObligationKind::nonzero, "the divisor is not zero");
    if (mlir::isa<ShlOp, ShrOp>(op))
      out.emplace_back(ObligationKind::shift, shiftClaim(op));
    if (*m == OverflowMode::proof && !mlir::isa<RemOp>(op))
      out.emplace_back(ObligationKind::nooverflow, overflowClaim(op));
  }
  if (mlir::isa<RotlOp, RotrOp>(op))
    out.emplace_back(ObligationKind::shift, shiftClaim(op));
  if (auto c = mlir::dyn_cast<ConvertOp>(op))
    if (c.getOverflow() == OverflowMode::proof && !c.isWidening())
      out.emplace_back(ObligationKind::nooverflow,
                       cat("the value fits in ", sema::typeName(c.getType())));
  if (auto c = mlir::dyn_cast<FloatToIntOp>(op))
    out.emplace_back(ObligationKind::nooverflow, floatFitsClaim(c));
  if (auto t = mlir::dyn_cast<ToIndexOp>(op))
    if (t.getInput().getType().isSigned() && !t.getLoopBound())
      out.emplace_back(ObligationKind::nooverflow, "the index is not negative");
  if (auto f = mlir::dyn_cast<FromIndexOp>(op))
    if (!f.getType().contains(APInt::getMaxValue(64).zext(kBoundWidth)))
      out.emplace_back(ObligationKind::nooverflow,
                       cat("the index fits in ", sema::typeName(f.getType())));
  if (mlir::isa<LoadOp, StoreOp>(op) && !boundsShared(op) && !yields(op))
    out.emplace_back(ObligationKind::inbounds, "the index is within bounds");
  if (auto store = mlir::dyn_cast<StoreOp>(op);
      store && store->hasAttr("pia.fills") &&
      mlir::isa<SliceType>(store.getValue().getType()))
    out.emplace_back(ObligationKind::emptyslot,
                     "the element written over owns nothing");
  if (auto store = mlir::dyn_cast<StoreOp>(op);
      store && movesOwner(store) && !boundsShared(op))
    out.emplace_back(ObligationKind::emptyslot,
                     store->hasAttr("pia.fills")
                         ? "the slot it fills was moved out of"
                         : "the element is in its slot");
  if (mlir::isa<SliceOp>(op) && !boundsShared(op))
    out.emplace_back(ObligationKind::inbounds, "the slice is within bounds");
  if (mlir::isa<AbortOp>(op))
    out.emplace_back(ObligationKind::assert_, "'abort' is never reached");
  if (mlir::isa<contract::AssertOp>(op)) {
    auto claim = op->getAttrOfType<mlir::StringAttr>("pia.claim");
    out.emplace_back(ObligationKind::assert_,
                     claim ? claim.getValue().str() : "the assertion holds");
  }
  if (mlir::isa<contract::EnsuresOp>(op)) {
    auto claim = op->getAttrOfType<mlir::StringAttr>("pia.claim");
    out.emplace_back(ObligationKind::ensures, claim
                                                  ? claim.getValue().str()
                                                  : "the postcondition holds");
  }
  if (auto o = mlir::dyn_cast<contract::ObligationOp>(op)) {
    auto claim = o->getAttrOfType<mlir::StringAttr>("pia.claim");
    out.emplace_back(o.getKind(),
                     claim ? claim.getValue().str() : "the obligation holds");
  }
  if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op))
    if (auto callee = calleeOf(call))
      if (!callee.isExternal())
        for (auto r : callee.getBody().front().getOps<contract::RequiresOp>()) {
          (void)r;
          out.emplace_back(ObligationKind::requires_,
                           cat("the precondition of '",
                               shownCallee(call.getCallee()), "' holds"));
        }
  return out;
}

bool Encoder::within(const Interval &i, IntType t) {
  Interval r = rangeOf(t);
  // An interval may come at another width, as exactArithRange's do, and
  // comparing APInts of two widths reads past the narrower one (#2133).
  unsigned w = std::max(i.first.getBitWidth(), kRangeBits);
  return r.first.sext(w).sle(i.first.sext(w)) &&
         i.second.sext(w).sle(r.second.sext(w));
}

// The values `v` can take, from its type, looking through widening
// conversions and constants: `a + b` on u8 values widened to u16 adds
// ranges [0, 255], not [0, 65535].
Encoder::Interval Encoder::valueRange(Value v) {
  Interval type = rangeOf(mlir::cast<IntType>(v.getType()));
  if (auto c = v.getDefiningOp<ConvertOp>())
    if (c.isWidening())
      return valueRange(c.getInput());
  if (auto k = v.getDefiningOp<ConstantOp>()) {
    APInt x = k.getValue().sextOrTrunc(kRangeBits);
    return {x, x};
  }
  // A proof-mode result is exact, and its own goal keeps it in its type,
  // so its range is the exact range clipped to the type.
  Operation *op = v.getDefiningOp();
  if (op && arithMode(op) == OverflowMode::proof)
    if (auto exact = exactRange(op))
      return clip(*exact, type);
  return type;
}

Encoder::Interval Encoder::clip(const Interval &i, const Interval &to) {
  return {i.first.slt(to.first) ? to.first : i.first,
          i.second.sgt(to.second) ? to.second : i.second};
}

// The exact result range of an arithmetic op on its operand ranges.
std::optional<Encoder::Interval> Encoder::exactRange(Operation *op) {
  if (!mlir::isa<IntType>(op->getOperand(0).getType()) ||
      !mlir::isa<IntType>(op->getOperand(1).getType()))
    return std::nullopt;
  return exactRange(op, valueRange(op->getOperand(0)),
                    valueRange(op->getOperand(1)));
}

std::optional<Encoder::Interval>
Encoder::exactRange(Operation *op, const Interval &a, const Interval &c,
                    std::optional<unsigned> most) {
  if (mlir::isa<AddOp>(op))
    return Interval{a.first + c.first, a.second + c.second};
  if (mlir::isa<SubOp>(op))
    return Interval{a.first - c.second, a.second - c.first};
  if (mlir::isa<MulOp>(op)) {
    APInt ps[] = {a.first * c.first, a.first * c.second, a.second * c.first,
                  a.second * c.second};
    APInt lo = ps[0], hi = ps[0];
    for (const APInt &p : ps) {
      if (p.slt(lo))
        lo = p;
      if (p.sgt(hi))
        hi = p;
    }
    return Interval{lo, hi};
  }
  // Non-negative operands: the quotient lies in [0, a]. Division by zero
  // is its own goal.
  if (mlir::isa<DivOp>(op) && !a.first.isNegative() && !c.first.isNegative())
    return Interval{APInt(kRangeBits, 0), a.second};
  if (mlir::isa<BAndOp, BOrOp, BXorOp>(op)) {
    bool nonneg = !a.first.isNegative() && !c.first.isNegative();
    if (nonneg && mlir::isa<BAndOp>(op))
      return Interval{APInt(kRangeBits, 0),
                      a.second.slt(c.second) ? a.second : c.second};
    // Both operands fit k signed bits, so the result does too; with no
    // sign bit set on either side, it is not negative.
    unsigned k =
        std::max({a.first.getSignificantBits(), a.second.getSignificantBits(),
                  c.first.getSignificantBits(), c.second.getSignificantBits()});
    APInt hi = APInt::getSignedMaxValue(k).sext(kRangeBits);
    APInt lo = nonneg ? APInt(kRangeBits, 0)
                      : APInt::getSignedMinValue(k).sext(kRangeBits);
    return Interval{lo, hi};
  }
  // a >> b lies between a and 0, whatever b is.
  if (mlir::isa<ShrOp>(op)) {
    APInt zero(kRangeBits, 0);
    return Interval{a.first.slt(zero) ? a.first : zero,
                    a.second.sgt(zero) ? a.second : zero};
  }
  // a << b is a * 2^b, for the amounts its own goal allows. A contract has no
  // such goal: it may shift by a constant past them, and by a number up to
  // `most` (contractShift).
  if (mlir::isa<ShlOp>(op)) {
    if (c.second.isNegative())
      return std::nullopt;
    if (c.first == c.second) {
      unsigned bits =
          std::max(a.first.getSignificantBits(), a.second.getSignificantBits());
      // Wider than any encoding, so the goals that need it are refused.
      if (c.first.uge(kRangeBits - bits))
        return Interval{APInt::getSignedMinValue(kRangeBits),
                        APInt::getSignedMaxValue(kRangeBits)};
      unsigned by = c.first.getZExtValue();
      return Interval{a.first.shl(by), a.second.shl(by)};
    }
    uint64_t lo = c.first.isNegative() ? 0 : c.first.getLimitedValue();
    uint64_t hi = std::min<uint64_t>(
        c.second.getActiveBits() > 16 ? 1u << 16 : c.second.getZExtValue(),
        most.value_or(shiftWidth(op) - 1));
    if (lo > hi)
      return std::nullopt;
    APInt ps[] = {a.first.shl(lo), a.first.shl(hi), a.second.shl(lo),
                  a.second.shl(hi)};
    APInt rlo = ps[0], rhi = ps[0];
    for (const APInt &p : ps) {
      if (p.slt(rlo))
        rlo = p;
      if (p.sgt(rhi))
        rhi = p;
    }
    return Interval{rlo, rhi};
  }
  return std::nullopt;
}

// Whether the operand ranges alone prove that `op` does not overflow.
bool Encoder::arithByIntervals(Operation *op) {
  auto res = mlir::cast<IntType>(op->getResult(0).getType());
  auto exact = exactRange(op);
  if (exact && within(*exact, res))
    return true;
  // Arithmetic on range types has the exact range of its result as its
  // type (#151), which for a quotient is tighter than the range above.
  if (!mlir::isa<DivOp, ShrOp>(op))
    return false;
  Interval a = valueRange(op->getOperand(0));
  Interval c = valueRange(op->getOperand(1));
  auto tight = exactArithRange(op->getName().stripDialect(), a.first, a.second,
                               c.first, c.second, shiftWidth(op));
  return tight && within(*tight, res);
}

bool Encoder::indexByIntervals(Value buffer, Value index) {
  auto arr = mlir::dyn_cast<ArrayType>(buffer.getType());
  if (!arr || arr.getLength() == 0)
    return false;
  IntType valid = IntType::get(ctx_, APInt(kBoundWidth, 0),
                               APInt(kBoundWidth, arr.getLength() - 1));
  if (auto t = index.getDefiningOp<ToIndexOp>())
    return within(valueRange(t.getInput()), valid);
  if (auto c = index.getDefiningOp<mlir::arith::ConstantIndexOp>())
    return c.value() >= 0 && static_cast<uint64_t>(c.value()) < arr.getLength();
  return false;
}

} // namespace pia::verify
