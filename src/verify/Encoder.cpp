// Encoder's methods for the query, sorts, terms and declarations.
#include "verify/Encoder.h"

#include "verify/Varying.h"

namespace pia::verify {

std::string formatLoc(Location loc) {
  std::string out = "?";
  loc->walk([&](Location l) {
    if (auto f = mlir::dyn_cast<mlir::FileLineColLoc>(l)) {
      out = cat(f.getFilename().str(), ":", f.getLine(), ":", f.getColumn());
      return mlir::WalkResult::interrupt();
    }
    return mlir::WalkResult::advance();
  });
  return out;
}

// A callee as the program names it: a function that takes module state is
// `__pia_stateful_<name>` behind its entry wrapper (ADR 0120), and one that
// names a `@locked` state is behind the wrapper that holds the lock.
std::string shownCallee(llvm::StringRef callee) {
  return std::string(sema::behindWrapper(callee));
}

llvm::SmallVector<Operation *> invariantOps(mlir::func::FuncOp fn) {
  llvm::SmallVector<Operation *> out;
  fn.walk([&](contract::InvariantOp inv) { out.push_back(inv); });
  return out;
}

// A spec function is declared when a query asks for it, but one the query
// never applies is dropped before export. Z3's search depends on
// what a query declares, so a function a library adds must not change the
// cost of a proof that never uses it.
void dropUnusedSpecFuns(mlir::Block &block) {
  llvm::SmallVector<Operation *> dead;
  for (Operation &op : block)
    if (op.hasAttr(kSpecFunAttr) && op.use_empty())
      dead.push_back(&op);
  for (Operation *op : dead)
    op->erase();
}

// The symbols of `text`, an SMT-LIB script: what lies between whitespace
// and parentheses, with a `|quoted|` symbol taken whole.
void addSymbols(llvm::StringRef text, llvm::StringSet<> &out) {
  size_t i = 0;
  while (i < text.size()) {
    char c = text[i];
    if (c == '(' || c == ')' || llvm::isSpace(c)) {
      ++i;
      continue;
    }
    size_t start = i;
    if (c == '|') {
      size_t close = text.find('|', i + 1);
      i = close == llvm::StringRef::npos ? text.size() : close + 1;
    } else {
      while (i < text.size() && text[i] != '(' && text[i] != ')' &&
             !llvm::isSpace(text[i]))
        ++i;
    }
    out.insert(text.slice(start, i));
  }
}

// `script` without the declarations of Real-valued functions and constants
// it never uses. The encoder declares every spec function of a module that
// uses a theory, and the constants of facts a slice left out, and an unused
// symbol of sort Real still makes Z3 treat a bit-vector goal as one over
// reals: `real (c + 1) = real c + 1.0` on a usize cost 33.7M rlimit in
// Pia.Float.Attention, which imports Pia.Float.Exp's theory, and 3k
// without them.
std::string withoutUnusedSymbols(const std::string &script) {
  static constexpr llvm::StringLiteral kDecls[] = {"(declare-fun ",
                                                   "(declare-const "};
  auto declPrefix = [](llvm::StringRef line) -> size_t {
    for (llvm::StringRef d : kDecls)
      if (line.starts_with(d))
        return d.size();
    return 0;
  };
  llvm::StringSet<> used;
  llvm::SmallVector<llvm::StringRef> lines;
  llvm::StringRef(script).split(lines, '\n');
  for (llvm::StringRef line : lines)
    if (!declPrefix(line))
      addSymbols(line, used);
  std::string out;
  out.reserve(script.size());
  for (size_t k = 0; k < lines.size(); ++k) {
    llvm::StringRef line = lines[k];
    if (size_t at = declPrefix(line)) {
      llvm::StringRef rest = line.drop_front(at);
      llvm::StringRef name = rest.starts_with("|")
                                 ? rest.take_front(rest.find('|', 1) + 1)
                                 : rest.take_until([](char c) {
                                     return c == ' ' || c == '(' || c == ')';
                                   });
      // Only the Real ones: dropping an unused bit-vector or array
      // declaration changes nothing they decide but Z3's search, which
      // made Pia.Compress.Huffman 79% costlier.
      if (!name.empty() && !used.count(name) && rest.contains(kRealSort))
        continue;
    }
    out.append(line.begin(), line.end());
    if (k + 1 < lines.size())
      out.push_back('\n');
  }
  return out;
}

// The exported query with the declarations of interpreted functions and of
// the Real sort removed, so that Z3 reads them as SMT-LIB's own.
std::string interpretedSMTLIB(const std::string &smtlib) {
  std::string out;
  size_t pos = 0;
  while (pos < smtlib.size()) {
    size_t end = smtlib.find('\n', pos);
    if (end == std::string::npos)
      end = smtlib.size();
    llvm::StringRef line(smtlib.data() + pos, end - pos);
    pos = end + 1;
    // Every line is looked at, and most are assertions, so the declarations
    // are matched without building a string per line: building them was
    // half the time of exporting a query.
    llvm::StringRef rest = line;
    bool drop = false;
    if (rest.consume_front("(declare-sort ")) {
      drop = (rest.starts_with(kRealSort) &&
              rest.drop_front(kRealSort.size()) == " 0)") ||
             rest.starts_with(kRecPrefix);
    } else if (rest.consume_front("(declare-fun ")) {
      // A datatype and its functions are declared together (withDatatypes).
      drop = rest.starts_with(kRecPrefix);
      for (llvm::StringRef f : kInterpreted)
        if (rest.starts_with(f) && rest.drop_front(f.size()).starts_with(" ("))
          drop = true;
    } else if (rest.consume_front("(declare-const ")) {
      drop = rest.starts_with(kRecPrefix);
    }
    if (drop)
      continue;
    out.append(line.begin(), line.end()).push_back('\n');
  }
  return withoutUnusedSymbols(out);
}

std::string opSpelling(Operation *op) {
  if (mlir::isa<AddOp>(op))
    return "'+'";
  if (mlir::isa<SubOp>(op))
    return "'-'";
  if (mlir::isa<MulOp>(op))
    return "'*'";
  if (mlir::isa<DivOp>(op))
    return "'/'";
  if (mlir::isa<RemOp>(op))
    return "'%'";
  if (mlir::isa<BAndOp>(op))
    return "'&'";
  if (mlir::isa<BOrOp>(op))
    return "'|'";
  if (mlir::isa<BXorOp>(op))
    return "'^'";
  if (mlir::isa<ShlOp>(op))
    return "'<<'";
  if (mlir::isa<ShrOp>(op))
    return "'>>'";
  return cat("'", op->getName().getStringRef().str(), "'");
}

std::optional<OverflowMode> arithMode(Operation *op) {
  if (auto m = overflowMode<AddOp>(op))
    return m;
  if (auto m = overflowMode<SubOp>(op))
    return m;
  if (auto m = overflowMode<MulOp>(op))
    return m;
  if (auto m = overflowMode<DivOp>(op))
    return m;
  if (auto m = overflowMode<RemOp>(op))
    return m;
  if (auto m = overflowMode<BAndOp>(op))
    return m;
  if (auto m = overflowMode<BOrOp>(op))
    return m;
  if (auto m = overflowMode<BXorOp>(op))
    return m;
  if (auto m = overflowMode<ShlOp>(op))
    return m;
  if (auto m = overflowMode<ShrOp>(op))
    return m;
  return std::nullopt;
}

// The buffer whose storage a value views: itself, unless it is a slice.
Value rootBuffer(Value buffer) {
  while (auto s = buffer.getDefiningOp<SliceOp>())
    buffer = s.getBuffer();
  return buffer;
}

// The buffer whose array `arrays` holds for a value's storage: as
// rootBuffer, but stopping at a slice that has an array of its own, as a
// callee's returned slice has at a call (#1287).
Value anchoredBuffer(Value buffer, const llvm::DenseMap<Value, Value> &arrays) {
  while (auto s = buffer.getDefiningOp<SliceOp>()) {
    if (arrays.count(buffer))
      break;
    buffer = s.getBuffer();
  }
  return buffer;
}

// `i32 x` of a float: the claim of its goal (Encoder::floatFits).
std::string floatFitsClaim(FloatToIntOp op) {
  return cat("the float is a number that fits in ",
             sema::typeName(op.getType()), " when truncated");
}

bool isContractSink(Operation *op) {
  return mlir::isa<contract::RequiresOp, contract::EnsuresOp, contract::CheckOp,
                   contract::HoldsOp, contract::InvariantOp,
                   contract::DecreasesOp, contract::AssertOp,
                   contract::AssumeOp, contract::ObligationOp, contract::OldOp,
                   contract::YieldOp, contract::TriggerOp, contract::TellsOp>(
      op);
}

bool insideQuantifier(Operation *op) {
  return op->getParentOfType<contract::ForallOp>() ||
         op->getParentOfType<contract::ExistsOp>();
}

// A symbol as an SMT-LIB simple symbol: a concept's requirement in a
// generic proof is `Function<f, t, bool>.apply`, and a generated theory
// instance is `M.gen<f32, 4>.vec`; commas, spaces or quotes would end it.
std::string smtSymbol(llvm::StringRef name) {
  std::string out;
  for (char c : name) {
    if (c == ' ')
      continue;
    // A function parameter's stand-in type, `p#type` (ADR 0044, step 6).
    if (c == ',')
      out += '.';
    else if (c == '#')
      out += '!';
    else if (c == ':')
      out += '$';
    else if (std::isalnum(static_cast<unsigned char>(c)) ||
             std::strchr("~!@$%^&*_-+=<>.?/", c))
      out += c;
    else
      out += '_';
  }
  return out;
}

// A lambda passed as a function object is its closure's `apply`, whose
// first parameter is the closure. One that captures nothing is a record
// with no fields, which has one value (ADR 0044).
bool closureParam(mlir::func::FuncOp f, Type t) {
  auto r = mlir::dyn_cast<RecordType>(t);
  return r && r.getFieldTypes().empty() &&
         f.getSymName().starts_with("apply[lambda@");
}

// An imported function of scalars whose calls with the same arguments give
// the same: to the solver, an uninterpreted function with the interface's
// contract, wherever it is called. A concept's requirement that writes a
// parameter is imported into a generic's proof, and may be met by a function
// that varies (#2305).
bool contractOnly(mlir::func::FuncOp f) {
  if (!f || f.isExternal() || !f->hasAttr(PiaDialect::getImportAttrName()) ||
      f.getNumResults() != 1 || saidToVary(f) || f->hasAttr("pia.requirement"))
    return false;
  auto scalar = [](Type t) { return mlir::isa<IntType>(t) || t.isInteger(1); };
  if (!scalar(f.getFunctionType().getResult(0)))
    return false;
  // A float parameter is its bits, as in pureScalar.
  for (Type t : f.getFunctionType().getInputs())
    if (!scalar(t) && !mlir::isa<mlir::FloatType>(t))
      return false;
  return true;
}

// Whether a function returns numbers and booleans that its body may define: one
// of them, or the fields of a record of them (#2276). A record's float field
// is known by the function's contract alone, as a float result is.
bool returnsScalars(mlir::func::FuncOp f) {
  auto scalar = [](Type t) { return mlir::isa<IntType>(t) || t.isInteger(1); };
  llvm::ArrayRef<Type> results = f.getFunctionType().getResults();
  return llvm::any_of(results, scalar) && llvm::all_of(results, [&](Type t) {
           return scalar(t) || mlir::isa<mlir::FloatType>(t);
         });
}

// An ordinary function whose body is a definition: scalar results,
// scalar parameters, and a body of arithmetic, comparisons, pure `if`s and
// calls of such functions, with no loop, buffer or abort and no recursion.
// It always returns, with exactly the value its body computes. A lambda
// passed to a higher-order function is usually one (ADR 0044), and so is
// the wrapper that gives a named function an arrow's contract.
bool pureScalar(mlir::func::FuncOp f, llvm::DenseMap<Operation *, bool> &memo,
                const FunctionIndex *index) {
  // An imported function's body is in its module: here it is an
  // arbitrary value with the interface's contract, which is not a
  // definition (ADR 0039).
  if (!f || f.isExternal() || f->hasAttr(PiaDialect::getSpecAttrName()) ||
      f->hasAttr(PiaDialect::getImportAttrName()) || f->hasAttr("pia.extern") ||
      f->hasAttr(PiaDialect::getAbstractAttrName()) ||
      f->hasAttr("pia.lemma") || f->hasAttr("pia.generic_eq") ||
      f->hasAttr("pia.reference") || f->hasAttr("pia.proxy") ||
      !returnsScalars(f))
    return false;
  auto scalar = [](Type t) { return mlir::isa<IntType>(t) || t.isInteger(1); };
  // A float parameter is its bits, a term like an integer's, so a test of
  // floats such as `to_bits a = to_bits b` is a definition too.
  for (auto [i, t] : llvm::enumerate(f.getFunctionType().getInputs()))
    if (!scalar(t) && !mlir::isa<mlir::FloatType>(t) &&
        !(i == 0 && closureParam(f, t)))
      return false;
  if (auto it = memo.find(f.getOperation()); it != memo.end())
    return it->second;
  memo[f.getOperation()] = false; // a cycle is recursion
  bool ok = true;
  f.walk([&](Operation *op) {
    if (auto c = mlir::dyn_cast<mlir::func::CallOp>(op)) {
      auto callee = FunctionIndex::callee(index, c);
      if (!contractOnly(callee) && !pureScalar(callee, memo, index))
        ok = false;
    } else if (mlir::isa<mlir::scf::ForOp, mlir::scf::WhileOp, AbortOp, LoadOp,
                         StoreOp>(op) ||
               mayVary(op)) {
      ok = false;
    }
    for (Type t : op->getResultTypes())
      if (mlir::isa<ArrayType, SliceType>(t))
        ok = false;
  });
  memo[f.getOperation()] = ok;
  return ok;
}

// A call in a contract of a pure function without a precondition raises
// no goal, so it is specification like the arithmetic around it, and its
// arguments may be guarded: `result < len xs ==> p xs.[result]`.
bool specCall(mlir::func::CallOp call, mlir::func::FuncOp caller,
              llvm::DenseMap<Operation *, bool> &memo,
              const FunctionIndex *index) {
  auto callee = FunctionIndex::callee(index, call);
  if (!callee || callee == caller)
    return false;
  // A theory's or a generic proof's abstract function is a term too.
  bool abstract = callee->hasAttr(PiaDialect::getAbstractAttrName());
  if (!abstract && !pureScalar(callee, memo, index))
    return false;
  if (!abstract &&
      !callee.getBody().front().getOps<contract::RequiresOp>().empty())
    return false;
  // Arithmetic in an argument stays code, with its goals: exact, it could
  // pass a value outside the parameter's type.
  for (Value a : call.getOperands())
    if (Operation *d = a.getDefiningOp())
      if (!mlir::isa<LoadOp, mlir::func::CallOp>(d) &&
          !d->hasTrait<mlir::OpTrait::ConstantLike>())
        return false;
  return true;
}

// Specification ops compute only what contracts read. They have exact
// semantics and no obligations of their own: `ensures result <= a + b`
// means the mathematical sum, and a guarded `xs.[i]` in a contract may
// read past the end without failing.
// Whether `op` calls a function that only computes a value: a spec
// function, a theory's or a concept's uninterpreted function, or a pure
// function of scalars (no loop, call, buffer or abort). In a contract such
// a call is specification like any other op, so a guarded `less xs.[i] v`
// reads xs.[i] only where the guard holds.
bool pureCallUncached(Operation *op, const FunctionIndex *index) {
  auto call = mlir::dyn_cast<mlir::func::CallOp>(op);
  if (!call)
    return false;
  auto f = FunctionIndex::callee(index, call);
  if (!f || f->hasAttr(PiaDialect::getLemmaAttrName()))
    return false;
  if (f->hasAttr(PiaDialect::getSpecAttrName()) ||
      f->hasAttr(PiaDialect::getAbstractAttrName()) ||
      f->hasAttr("pia.generic_eq"))
    return true;
  if (f.isExternal() || f.getNumResults() != 1)
    return false;
  auto scalar = [](Type t) { return mlir::isa<IntType>(t) || t.isInteger(1); };
  if (!scalar(f.getFunctionType().getResult(0)))
    return false;
  for (Type t : f.getFunctionType().getInputs())
    if (!scalar(t))
      return false;
  bool ok = true;
  f.walk([&](Operation *inner) {
    if (mlir::isa<mlir::func::CallOp, mlir::scf::ForOp, mlir::scf::WhileOp,
                  AbortOp, LoadOp, StoreOp>(inner) ||
        mayVary(inner))
      ok = false;
  });
  return ok;
}

// specOps asks once per call per round, and a symbol lookup scans the
// module, so the answer is kept per call.
bool pureCall(Operation *op, llvm::DenseMap<Operation *, bool> &memo,
              const FunctionIndex *index) {
  auto it = memo.find(op);
  if (it != memo.end())
    return it->second;
  bool r = pureCallUncached(op, index);
  memo[op] = r;
  return r;
}

llvm::DenseSet<Operation *> specOps(mlir::func::FuncOp fn,
                                    const FunctionIndex *index) {
  llvm::DenseSet<Operation *> spec;
  llvm::DenseMap<Operation *, bool> pure, pureCalls;
  bool changed = true;
  while (changed) {
    changed = false;
    // Users before what they use, so a chain of n ops, each used only by
    // the next, settles in one round rather than n (#642). The rounds still
    // run to the same fixed point, since each rule only adds.
    fn.walk<mlir::WalkOrder::PostOrder, mlir::ReverseIterator>(
        [&](Operation *op) {
          if (spec.contains(op))
            return;
          bool isSpec = false;
          if (insideQuantifier(op)) {
            isSpec = true;
          } else if (auto y = mlir::dyn_cast<mlir::scf::YieldOp>(op)) {
            isSpec = mlir::isa<mlir::scf::IfOp>(y->getParentOp()) &&
                     spec.contains(y->getParentOp());
          } else if (op->getNumResults() > 0 &&
                     !mlir::isa<mlir::scf::ForOp, mlir::scf::WhileOp>(op) &&
                     (!mlir::isa<mlir::func::CallOp>(op) ||
                      pureCall(op, pureCalls, index) ||
                      specCall(mlir::cast<mlir::func::CallOp>(op), fn, pure,
                               index))) {
            isSpec = true;
            bool anyUser = false;
            for (Value r : op->getResults())
              for (Operation *u : r.getUsers()) {
                anyUser = true;
                if (!isContractSink(u) && !spec.contains(u))
                  isSpec = false;
              }
            if (!anyUser)
              isSpec = false;
            if (auto ifOp = mlir::dyn_cast<mlir::scf::IfOp>(op)) {
              // Only a pure `if` is a specification.
              ifOp.walk([&](Operation *inner) {
                if (mlir::isa<StoreOp, mlir::func::CallOp>(inner))
                  isSpec = false;
              });
            }
          }
          if (isSpec) {
            spec.insert(op);
            changed = true;
          }
        });
  }
  return spec;
}

// The function at the heart of the verifier: a symbolic walk of one
// function that encodes its ops in the smt dialect.
// Whether `t` is, or holds, a value of a recursive type (ADR 0047).
bool holdsRecursive(Type t) {
  if (mlir::isa<RecType>(t))
    return true;
  if (auto a = mlir::dyn_cast<ArrayType>(t))
    return holdsRecursive(a.getElementType());
  if (auto sl = mlir::dyn_cast<SliceType>(t))
    return holdsRecursive(sl.getElementType());
  if (auto r = mlir::dyn_cast<RecordType>(t))
    return llvm::any_of(r.getFieldTypes(), holdsRecursive);
  return false;
}

// Whether a function takes, makes or returns a recursive value.
bool touchesRecursive(mlir::func::FuncOp fn) {
  auto ft = fn.getFunctionType();
  if (llvm::any_of(ft.getInputs(), holdsRecursive) ||
      llvm::any_of(ft.getResults(), holdsRecursive))
    return true;
  return fn
      .walk([](Operation *op) {
        for (Type t : op->getResultTypes())
          if (holdsRecursive(t))
            return mlir::WalkResult::interrupt();
        for (Type t : op->getOperandTypes())
          if (holdsRecursive(t))
            return mlir::WalkResult::interrupt();
        return mlir::WalkResult::advance();
      })
      .wasInterrupted();
}

// The buffers an op writes: a store's, a copy's destination, and those a
// call passes as `out` or `inout`, or lends to be written.
llvm::SmallVector<Value> buffersWritten(mlir::ModuleOp module, Operation *op) {
  llvm::SmallVector<Value> out;
  if (auto st = mlir::dyn_cast<StoreOp>(op))
    out.push_back(st.getBuffer());
  if (auto cp = mlir::dyn_cast<CopyOp>(op))
    out.push_back(cp.getDst());
  if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op))
    if (auto callee = module.lookupSymbol<mlir::func::FuncOp>(call.getCallee()))
      for (unsigned i = 0; i < call.getNumOperands(); ++i) {
        if (!mlir::isa<ArrayType, SliceType>(call.getOperand(i).getType()))
          continue;
        auto mods = callee.getArgAttrOfType<mlir::StringAttr>(
            i, PiaDialect::getModifiersAttrName());
        // What is moved to the call, as a box is, its caller reads no more.
        bool lends = callee.getArgAttr(i, "pia.may_write") &&
                     !(mods && sema::hasModifier(mods.getValue(), "moved"));
        if (lends || (mods && (sema::hasModifier(mods.getValue(), "out") ||
                               sema::hasModifier(mods.getValue(), "inout"))))
          out.push_back(call.getOperand(i));
      }
  return out;
}

// The proof sees a recursive value as a value (ADR 0047, section 3): a
// buffer in its payload, such as a box's slot, holds what it held when
// the value was built. That is what the memory holds while the buffer is
// owned only by the value, which is why the function may not write a
// buffer after building a value with it, nor write a buffer taken out of
// one. Why a function does, or nothing.
std::optional<std::string> recursiveAliasing(mlir::ModuleOp module,
                                             mlir::func::FuncOp fn) {
  llvm::SmallVector<RecMakeOp> makes;
  fn.walk([&](RecMakeOp m) { makes.push_back(m); });
  std::optional<std::string> why;
  mlir::DominanceInfo dom(fn);
  fn.walk([&](Operation *op) {
    for (Value b : buffersWritten(module, op)) {
      Value root = rootBuffer(b);
      if (root.getDefiningOp<RecPayloadOp>()) {
        why = "it writes a buffer taken out of a recursive value, which "
              "the verifier sees as a value; write a copy instead";
        return mlir::WalkResult::interrupt();
      }
      // A view of the buffer's storage counts as the buffer. A write in a
      // loop that also builds the value comes after the value of an
      // earlier iteration, even where it comes first in the body.
      auto inSameLoop = [&](Operation *m) {
        for (Operation *l = op->getParentOp(); l && l != fn.getOperation();
             l = l->getParentOp())
          if (mlir::isa<mlir::scf::ForOp, mlir::scf::WhileOp,
                        mlir::scf::ParallelOp>(l) &&
              l->isAncestor(m))
            return true;
        return false;
      };
      // A write comes first when it dominates the value's construction,
      // or when it is nested in an op that comes before the construction
      // in the construction's block, as a write in a loop that fills a
      // buffer before the value is built from it.
      auto before = [&](Operation *m) {
        if (dom.properlyDominates(op, m))
          return true;
        // The innermost block that holds both: there, the op holding the
        // write must come before the op holding the construction.
        for (Operation *mm = m; mm && mm != fn.getOperation();
             mm = mm->getParentOp())
          if (Operation *a = mm->getBlock()->findAncestorOpInBlock(*op))
            return a != mm && a->isBeforeInBlock(mm);
        return false;
      };
      for (RecMakeOp m : makes)
        if (llvm::any_of(m.getPayload(),
                         [&](Value p) { return rootBuffer(p) == root; }) &&
            (!before(m.getOperation()) || inSameLoop(m.getOperation()))) {
          why = "it writes a buffer after building a recursive value "
                "with it, which the verifier sees as the buffer's contents "
                "when it was built";
          return mlir::WalkResult::interrupt();
        }
    }
    return mlir::WalkResult::advance();
  });
  return why;
}

void Encoder::run() {
  // A narrower encoding would wrap (#2078).
  if (width_ > kMaxWidth) {
    fn_.walk([&](Operation *op) {
      for (auto &[kind, claim] : describe(op))
        skipped(kind, op, claim,
                cat("not verified: a contract here, or of a function it "
                    "calls, computes a number that may need more than ",
                    kMaxWidth, " bits"));
    });
    return;
  }
  // Recursive values are datatypes (ADR 0047, step 2). Where their
  // encoding does not hold, every goal of the function is unproved,
  // which is a compile error unless --allow-unproved accepts it.
  if (touchesRecursive(fn_)) {
    std::optional<std::string> why = recursiveAliasing(module_, fn_);
    if (!why && fn_->hasAttr("pia.generic_proof"))
      why = "a generic's proof over recursive values is not supported "
            "yet (ADR 0047)";
    if (!why)
      for (auto d : module_.getOps<DatatypeOp>())
        if (const RecInfo *ri = recInfo(d.getSymName()); !ri || !ri->ok) {
          why = cat("the payload of a constructor of '", d.getSymName().str(),
                    "' cannot be encoded yet");
          break;
        }
    if (why) {
      fn_.walk([&](Operation *op) {
        for (auto &[kind, claim] : describe(op))
          skipped(kind, op, claim, cat("not verified: ", *why));
      });
      return;
    }
  }
  declareSpecFunctions();
  mlir::Block &entry = fn_.getBody().front();
  for (unsigned i = 0; i < entry.getNumArguments(); ++i)
    declareParam(entry.getArgument(i), i);
  recFacts_ = fn_.walk([&](Operation *op) {
                   if (mlir::isa<RecMeasureOp>(op))
                     return mlir::WalkResult::interrupt();
                   if (auto c = mlir::dyn_cast<mlir::func::CallOp>(op);
                       c && c.getCallee() == fn_.getSymName())
                     return mlir::WalkResult::interrupt();
                   return mlir::WalkResult::advance();
                 })
                  .wasInterrupted();
  if (recFacts_)
    for (mlir::BlockArgument a : entry.getArguments())
      if (auto rt = mlir::dyn_cast<RecType>(a.getType()))
        if (Value v = term(a))
          recLeast(v, rt);
  entryArrays_ = arrays_;
  entryInner_ = innerLengths_;
  walkBlock(entry, nullptr);
}

// Asserts the function's contract as stepCall reads it at a call, over
// constants for the parameters, the results and what the call leaves in
// the buffers it writes, each clause marked `requires` or `ensures`, or
// `always` where a call's facts say it on any path: the range of a result,
// that it is the parameter returned, or another result, and that a function
// in a specification gives the value it means there (--core-file). A
// precondition with no term is stated as `false`, which no call meets; a
// postcondition with none is one no call assumes. What a parameter's type says
// is marked `typed`, and what it says of each element of a buffer `cells`; of
// one that a call makes, that is `always` so.
void Encoder::runContract(const Buffers &read) {
  declareSpecFunctions();
  mlir::Block &entry = fn_.getBody().front();
  Demand pre;
  pre.call = true;
  // What the parameters' types say, which the goals of the body assume too.
  const size_t before = facts_.size();
  auto typed = [&] {
    for (mlir::smt::AssertOp a : solverBlock_->getOps<mlir::smt::AssertOp>())
      if (llvm::is_contained(llvm::ArrayRef(facts_).drop_front(before),
                             a.getInput()))
        a->setAttr("pia.axiom", b_.getStringAttr("typed"));
  };
  for (unsigned i = 0; i < entry.getNumArguments(); ++i) {
    mlir::BlockArgument a = entry.getArgument(i);
    declareParam(a, i);
    if (mlir::isa<ArrayType, SliceType>(a.getType())) {
      pre.arrays[a] = arrays_.lookup(a);
      pre.lengths[a] = lengths_.lookup(a);
      if (holdsSlices(a.getType()))
        pre.inner[a] = innerLengths_.lookup(a);
    } else {
      pre.values[a] = term(a);
    }
  }
  // Which slots are full comes after the parameters, as in the body's goals:
  // a constant there has the name of the one here that it is.
  for (unsigned i = 0; i < entry.getNumArguments(); ++i)
    if (mlir::BlockArgument a = entry.getArgument(i);
        pre.arrays.count(a) && !holdsSlices(a.getType()) && testsMoved(fn_, i))
      pre.inner[a] = heldOf(a);
  typed();
  auto state = [&](Value p, llvm::StringRef what) {
    assertTerm(p)->setAttr("pia.axiom", b_.getStringAttr(what));
  };
  // One that is compiled for a target only has the constants of that target's
  // model for its theory's (abstractCall).
  if (fn_->hasAttr("pia.target"))
    for (auto f : module_.getOps<mlir::func::FuncOp>())
      if (f.getNumArguments() == 0)
        if (auto def = targetConstant(f))
          for (unsigned k = 0; k < f.getNumResults(); ++k) {
            Demand none;
            Value v = specCall(def, k, none);
            if (auto *funs = specFunsOf(f); v && funs && k < funs->size())
              state(eq((*funs)[k], v), "typed");
          }
  for (auto r : entry.getOps<contract::RequiresOp>()) {
    Value p = demand(r.getPredicate(), pre);
    state(p ? p : boolConst(false), "requires");
  }
  auto stands = [&](mlir::BlockArgument a, const Demand &at) {
    const bool buffer = at.arrays.count(a) != 0;
    stated_.push_back(
        {a.getType(), buffer ? at.arrays.lookup(a) : at.values.lookup(a),
         buffer ? at.lengths.lookup(a) : Value(), at.inner.lookup(a)});
  };
  for (mlir::BlockArgument a : entry.getArguments())
    stands(a, pre);
  // What a call makes has names that nothing in the body's goals has.
  prefix_ = "pia_made_";
  Demand post = pre;
  post.memo.clear();
  post.oldArrays = pre.arrays;
  post.oldInner = pre.inner;
  for (unsigned i = 0; i < entry.getNumArguments(); ++i) {
    mlir::BlockArgument a = entry.getArgument(i);
    if (pre.arrays.count(a) && isWritable(a)) {
      havocArray(a);
      made_.push_back(post.arrays[a] = arrays_.lookup(a));
      if (pre.inner.count(a))
        made_.push_back(post.inner[a] = holdsSlices(a.getType())
                                            ? innerLengths_.lookup(a)
                                            : heldOf(a));
    }
  }
  // What a call makes for a result, with its range.
  auto scalar = [&](Type t) {
    std::optional<Value> v = havoc(t);
    if (!v)
      return Value();
    made_.push_back(*v);
    if (auto it = mlir::dyn_cast<IntType>(t))
      state(inRange(*v, it), "always");
    else if (mlir::isa<mlir::IndexType>(t))
      state(inRange(*v, indexRange()), "always");
    return *v;
  };
  // The length of the k-th result, a slice's: that of an earlier one where a
  // slice of records has one for all its fields (#2001).
  auto shares =
      fn_->getAttrOfType<mlir::DenseI64ArrayAttr>("pia.result_lengths");
  size_t results = 0;
  fn_.walk([&](mlir::func::ReturnOp ret) {
    llvm::SmallVector<Value> given, lengths(ret.getNumOperands());
    auto lengthOf = [&](size_t k) {
      if (shares && size_t(shares.size()) == lengths.size() && shares[k] >= 0)
        return lengths[k] = lengths[shares[k]];
      made_.push_back(lengths[k] = declare(bvType(), "", false));
      state(inRange(lengths[k], indexRange()), "always");
      return lengths[k];
    };
    for (auto [i, v] : llvm::enumerate(ret.getOperands())) {
      if (post.arrays.count(v)) {
        given.push_back(Value());
        // Known for a parameter's or an earlier result's only after the call
        // gives it a length of its own.
        if (mlir::isa<SliceType>(v.getType()))
          (void)lengthOf(i);
      } else if (post.values.count(v)) {
        // A parameter's value, or another result's, is a new one at a call,
        // which says that they are equal.
        given.push_back(scalar(v.getType()));
        if (Value first = post.values.lookup(v); first && given.back())
          state(eq(given.back(), first), "always");
      } else if (mlir::isa<ArrayType, SliceType>(v.getType())) {
        given.push_back(Value());
        Type sort = sortOf(v.getType());
        if (!sort)
          continue;
        made_.push_back(post.arrays[v] = declare(sort, "", false));
        if (auto t = mlir::dyn_cast<ArrayType>(v.getType())) {
          post.lengths[v] = bv(APInt(64, t.getLength()));
          given.back() = post.arrays[v];
        } else {
          post.lengths[v] = lengthOf(i);
        }
        post.values[v] = bv(0);
      } else {
        given.push_back(scalar(v.getType()));
        if (given.back())
          post.values[v] = given.back();
      }
    }
    results = stated_.size();
    for (auto [i, v] : llvm::enumerate(ret.getOperands()))
      stated_.push_back({v.getType(),
                         given[i] ? given[i] : post.arrays.lookup(v),
                         lengths[i], post.inner.lookup(v)});
    stateValue(given, pre);
  });
  for (mlir::BlockArgument a : entry.getArguments())
    stands(a, post);
  fn_.walk([&](contract::EnsuresOp e) {
    if (Value p = demand(e.getPredicate(), post))
      state(p, "ensures");
  });
  // Which slots of a result are full is made when a clause first asks.
  fn_.walk([&](mlir::func::ReturnOp ret) {
    for (auto [i, v] : llvm::enumerate(ret.getOperands()))
      if (Value &inner = stated_[results + i].inner; !inner)
        inner = innerLengths_.lookup(v);
  });
  // Each element of a buffer it is given is in its type's range, and each of
  // one that a call makes: stated after the constants that the goals of the
  // body have too.
  for (mlir::BlockArgument a : entry.getArguments()) {
    if (Value p = anyElement(a.getType(), pre.arrays.lookup(a)))
      state(p, "cells");
    if (holdsSlices(a.getType()))
      if (Value p = anyLength(pre.inner.lookup(a)))
        state(p, "cells");
  }
  // And each of one that the body's goals read and that no contract speaks of,
  // such as a view of other bytes or a buffer as a loop leaves it, by its name
  // there.
  llvm::StringMap<Value> given;
  for (const auto &[a, buffer] : pre.arrays)
    if (auto d = buffer.getDefiningOp<mlir::smt::DeclareFunOp>())
      given[d.getNamePrefix().value_or("")] = buffer;
  for (const auto &[key, element] : read)
    if (!given.count(key.first))
      if (Type sort = sortOf(element))
        state(
            anyOf(element, create<mlir::smt::DeclareFunOp>(
                               mlir::smt::ArrayType::get(ctx_, bvType(), sort),
                               b_.getStringAttr(key.first))),
            "cells");
  for (mlir::BlockArgument a : entry.getArguments())
    if (Value after = post.arrays.lookup(a);
        after && after != pre.arrays.lookup(a))
      if (Value p = anyElement(a.getType(), after))
        state(p, "always");
  for (mlir::BlockArgument a : entry.getArguments())
    if (Value after = post.inner.lookup(a);
        holdsSlices(a.getType()) && after != pre.inner.lookup(a))
      if (Value p = anyLength(after))
        state(p, "always");
  llvm::SmallDenseSet<Value> seen;
  fn_.walk([&](mlir::func::ReturnOp ret) {
    for (Value v : ret.getOperands())
      if (!pre.arrays.count(v) && seen.insert(v).second)
        if (Value p = anyElement(v.getType(), post.arrays.lookup(v)))
          state(p, "always");
  });
}

// That an element of `buffer`, of type `t`, is in its type's range, at an
// index that any may be put for; null where the type gives it none.
Value Encoder::anyElement(Type t, Value buffer) {
  Type element;
  if (auto a = mlir::dyn_cast<ArrayType>(t))
    element = a.getElementType();
  else if (auto s = mlir::dyn_cast<SliceType>(t))
    element = s.getElementType();
  return element && buffer ? anyOf(element, buffer) : Value();
}

// The same of a buffer whose elements are of type `element`.
Value Encoder::anyOf(Type element, Value buffer) {
  auto range = mlir::dyn_cast<IntType>(element);
  if (!range && mlir::isa<mlir::IndexType>(element))
    range = indexRange();
  if (!range)
    return Value();
  if (!anyIndex_)
    anyIndex_ = declare(bvType(), "", false);
  return inRange(
      create<mlir::smt::ArraySelectOp>(sortOf(element), buffer, anyIndex_),
      range);
}

// Keeps that `buffer`, or what it was before elements of it were stored, holds
// elements of type `element`.
void Encoder::noteElements(Value buffer, Type element) {
  if (!mlir::isa<IntType, mlir::IndexType>(element))
    return;
  while (auto s = buffer.getDefiningOp<mlir::smt::ArrayStoreOp>())
    buffer = s.getArray();
  auto d = buffer.getDefiningOp<mlir::smt::DeclareFunOp>();
  if (!d)
    return;
  std::string type;
  llvm::raw_string_ostream(type) << element;
  buffers_.try_emplace({d.getNamePrefix().value_or("").str(), std::move(type)},
                       element);
}

// The same of the length of a slice that a buffer of slices holds.
Value Encoder::anyLength(Value lengths) {
  if (!lengths)
    return Value();
  if (!anyIndex_)
    anyIndex_ = declare(bvType(), "", false);
  return inRange(create<mlir::smt::ArraySelectOp>(bvType(), lengths, anyIndex_),
                 indexRange());
}

// Asserts what calls of the function in a specification state of its
// value, over constants for the parameters (--core-file): `always` for its
// range, which holds of every argument, and `ensures` for its
// postconditions and its body, which hold where each clause marked
// `requires` does: the ranges of the parameters and its preconditions.
void Encoder::runMeaning(const CalledAs &calls, const CalledAs &of,
                         bool known) {
  declareSpecFunctions();
  mlir::Block &entry = fn_.getBody().front();
  Demand args;
  args.call = true;
  for (unsigned i = 0; i < entry.getNumArguments(); ++i) {
    mlir::BlockArgument a = entry.getArgument(i);
    declareParam(a, i);
    args.computed.insert(a);
    if (mlir::isa<ArrayType, SliceType>(a.getType())) {
      args.arrays[a] = arrays_.lookup(a);
      args.lengths[a] = lengths_.lookup(a);
      if (holdsSlices(a.getType()))
        args.inner[a] = innerLengths_.lookup(a);
      else if (testsMoved(fn_, i))
        args.inner[a] = heldOf(a);
    } else {
      args.values[a] = term(a);
    }
    const bool buffer = args.arrays.count(a) != 0;
    stated_.push_back(
        {a.getType(), buffer ? args.arrays.lookup(a) : args.values.lookup(a),
         buffer ? args.lengths.lookup(a) : Value(), args.inner.lookup(a)});
  }
  // A function that only a contract calls has a name there too.
  if (!calls.empty() && isPureFunction(fn_))
    (void)ensurePureSpecFun(fn_);
  // Each result is what the function's own name gives for them.
  llvm::SmallVector<Value> flat;
  const bool named = specFunsOf(fn_) && flatSpecArgs(fn_, args, flat);
  for (unsigned k = 0; k < fn_.getNumResults(); ++k)
    stated_.push_back({fn_.getFunctionType().getResult(k),
                       named ? applySpecFun(fn_, k, flat) : Value(), Value(),
                       Value()});
  auto state = [&](const Demand &with) {
    for (unsigned k = 0; k < fn_.getNumResults(); ++k) {
      Demand call = with;
      meaningOf_ = fn_.getOperation();
      (void)specCallAnew(fn_, k, call);
      meaningOf_ = nullptr;
    }
  };
  if (known)
    state(args);
  // The calls inside are under guards that say which arguments are in their
  // types, by how those were made: stated once for each way that the goals
  // have, all where each argument is in its type.
  for (const std::string &how : of) {
    Demand with = args;
    with.path = boolConst(true);
    for (unsigned i = 0; i < entry.getNumArguments(); ++i) {
      if (how[i] == '-')
        with.computed.erase(entry.getArgument(i));
      else if (how[i] == 'p')
        with.onPath.insert(entry.getArgument(i));
      else if (how[i] == 'l')
        with.loose.insert(entry.getArgument(i));
    }
    state(with);
    // Such a guard is dropped where the argument is known to be in its type.
    // A row of its own has to say so: of any numbers it could be false.
    if (known || how.find('l') != std::string::npos)
      continue;
    for (unsigned i = 0; i < entry.getNumArguments(); ++i) {
      mlir::BlockArgument a = entry.getArgument(i);
      if (how[i] == 'c')
        continue;
      if (auto it = mlir::dyn_cast<IntType>(a.getType()))
        stateMeaning(inRange(args.values.lookup(a), it), Value());
      else if (Value len = args.lengths.lookup(a);
               len && mlir::isa<SliceType>(a.getType()))
        stateMeaning(inRange(len, indexRange()), Value());
    }
  }
}

// What runContract and, if `meaning`, runMeaning state, for a function with
// no body: a requirement of a concept or a function of a theory. Of it a call
// says only that a result is in its type's range and is what the function
// gives for the arguments.
void Encoder::runAbstract(bool meaning) {
  declareSpecFunctions();
  auto state = [&](Value p) {
    assertTerm(p)->setAttr("pia.axiom", b_.getStringAttr("always"));
  };
  auto ranged = [&](Value v, Type t) {
    if (auto it = mlir::dyn_cast<IntType>(t))
      state(inRange(v, it));
    else if (mlir::isa<mlir::IndexType, SliceType>(t))
      state(inRange(v, indexRange()));
  };
  llvm::SmallVector<Value> args;
  for (Type t : fn_.getFunctionType().getInputs()) {
    if (!mlir::isa<ArrayType, SliceType>(t)) {
      args.push_back(havoc(t).value_or(Value()));
      stated_.push_back({t, args.back(), Value(), Value()});
      continue;
    }
    Type sort = sortOf(t);
    args.push_back(sort ? declare(sort, "", false) : Value());
    if (auto a = mlir::dyn_cast<ArrayType>(t))
      args.push_back(bv(APInt(64, a.getLength())));
    else
      args.push_back(declare(bvType(), "", false));
    stated_.push_back({t, args[args.size() - 2], args.back(), Value()});
    if (holdsSlices(t)) {
      args.push_back(declare(
          mlir::smt::ArrayType::get(ctx_, bvType(), bvType()), "", false));
      stated_.back().inner = args.back();
    }
  }
  // A call of an abstract function leaves its arguments as they are.
  llvm::SmallVector<Stated> after(stated_);
  for (unsigned k = 0; k < fn_.getNumResults(); ++k) {
    Type t = fn_.getFunctionType().getResult(k);
    if (meaning) {
      Value app = abstractCall(fn_, args, k);
      Value len = abstractLen(fn_, args, k);
      if (app && !mlir::isa<SliceType>(t))
        ranged(app, t);
      if (len)
        ranged(len, t);
      stated_.push_back({t, app, len, Value()});
      continue;
    }
    Result made;
    auto make = [&](Type sort) {
      made_.push_back(declare(sort, "", false));
      return made_.back();
    };
    Type sort = sortOf(t);
    if (!sort) {
      stated_.push_back({t, Value(), Value(), Value()});
      continue;
    }
    if (!mlir::isa<ArrayType, SliceType>(t)) {
      ranged(made.value = make(sort), t);
    } else {
      made.array = make(sort);
      if (mlir::isa<SliceType>(t))
        ranged(made.length = make(bvType()), t);
    }
    stated_.push_back(
        {t, made.value ? made.value : made.array, made.length, Value()});
    abstractResult(fn_, args, k, made, state);
    if (Value p = made.array ? anyElement(t, made.array) : Value())
      state(p);
  }
  // What it means says nothing of a state after a call.
  if (!meaning)
    stated_.append(after);
}

// Whether only the target goal's query has the constant `name`: a later
// goal's may have another by that name.
bool Encoder::ownName(llvm::StringRef name) const {
  int n = 0;
  return name.consume_front("pia_") && !name.getAsInteger(10, n) &&
         n >= ownNames_;
}

// Erases the lead query's own ops, once it is exported, so the goal's
// query is the one it was without it.
void Encoder::dropLeads() {
  for (Operation *o : llvm::reverse(leadOps_))
    if (o->use_empty())
      o->erase();
  leadOps_.clear();
  leadTerm_ = Value();
}

// Asserts `axioms` as the queries that use them do, each marked with its name
// alone, whichever trigger's copy it is (--core-file).
void Encoder::runLaws(llvm::ArrayRef<mlir::func::FuncOp> axioms) {
  declareSpecFunctions();
  goalAssert_ = create<mlir::smt::AssertOp>(boolConst(true));
  for (auto f : axioms) {
    f.walk([&](mlir::func::CallOp c) {
      if (auto callee = calleeOf(c))
        noteTheoryUse(callee);
    });
    assertAxiom(f, scan_.triggersOf(module_, f));
    mlir::StringAttr name = b_.getStringAttr(f.getSymName());
    for (auto a : solverBlock_->getOps<mlir::smt::AssertOp>())
      if (auto label = a->getAttrOfType<mlir::StringAttr>("pia.axiom");
          label && solve::axiomOf(label.getValue()) == name.getValue())
        a->setAttr("pia.axiom", name);
  }
}

// The consistency check of a trusted theory (ADR 0036): every axiom of
// `theory`, and, by the relevance closure, the axioms of the theories
// they use, with nothing to prove. Satisfiable means consistent.
void Encoder::assertTheory(const std::string &theory) {
  declareSpecFunctions();
  goalAssert_ = create<mlir::smt::AssertOp>(boolConst(true));
  for (auto f : module_.getOps<mlir::func::FuncOp>())
    if (f->hasAttr(PiaDialect::getAxiomAttrName()) && theoryOf(f) == theory) {
      // Its functions count as used, so the closure sees them.
      f.walk([&](mlir::func::CallOp c) {
        if (auto callee = calleeOf(c))
          noteTheoryUse(callee);
      });
      assertAxiom(f, scan_.triggersOf(module_, f));
    }
  addAxioms(false);
}

// The axioms a query gets (ADR 0036, "Build time"). With `all` unset,
// the relevance closure: an axiom is added when every function of one of
// its triggers is in the query, and the functions it brings can fire
// more, to a fixed point. With `all`, every axiom of every theory the
// query mentions, for the fallback. A query that applies no theory
// function gets none, so it is exactly what it was without theories.
void Encoder::addAxioms(bool all) {
  if (theoryFuns_.empty() || !goalAssert_)
    return;
  std::vector<mlir::func::FuncOp> axioms;
  for (auto f : module_.getOps<mlir::func::FuncOp>())
    if (f->hasAttr(PiaDialect::getAxiomAttrName()))
      axioms.push_back(f);
  std::vector<const AxiomTriggers *> triggers;
  triggers.reserve(axioms.size());
  for (auto f : axioms)
    triggers.push_back(&scan_.triggersOf(module_, f));
  // Whether an axiom can apply is asked of the theory's others: with
  // itself, one that denies its own `requires` would never apply.
  auto asked = fn_ ? fn_->getAttrOfType<mlir::StringAttr>("pia.applies")
                   : mlir::StringAttr();
  // Whether an axiom keeps to its steps' guards is asked of those before it
  // (ADR 0144, section 1).
  auto without = fn_ ? fn_->getAttrOfType<mlir::ArrayAttr>("pia.guards_without")
                     : mlir::ArrayAttr();
  auto keptOut = [&](mlir::func::FuncOp axiom) {
    return without &&
           llvm::is_contained(
               without, b_.getStringAttr(axiom.getSymName().split('<').first));
  };
  std::vector<bool> sent(axioms.size(), false);
  for (size_t i = 0; i < axioms.size(); ++i)
    sent[i] = llvm::is_contained(sentAxioms_, axioms[i].getSymName().str()) ||
              (asked && axioms[i].getSymName() == asked.getValue()) ||
              keptOut(axioms[i]);
  // A generic's proof (ADR 0043) may use only the theories of the
  // concepts its own constraints promise.
  std::set<std::string> allowed;
  if (fn_)
    if (auto cs = fn_->getAttrOfType<mlir::ArrayAttr>("pia.concepts"))
      for (mlir::Attribute a : cs)
        allowed.insert(mlir::cast<mlir::StringAttr>(a).getValue().str());
  for (bool changed = true; changed;) {
    changed = false;
    std::set<std::string> theories;
    for (const std::string &f : theoryFuns_) {
      theories.insert(llvm::StringRef(f).split('.').first.str());
      if (auto g = funcNamed(f))
        if (!theoryOf(g).empty())
          theories.insert(theoryOf(g));
    }
    for (size_t i = 0; i < axioms.size(); ++i) {
      if (sent[i])
        continue;
      // A theory over types' axioms (#1404) hold at every argument.
      if (fn_ && fn_->hasAttr("pia.generic_proof") &&
          axioms[i]->hasAttr("pia.generic_proof") &&
          !axioms[i]->hasAttr("pia.theory_over_types") &&
          !allowed.count(theoryOf(axioms[i])))
        continue;
      bool fire = false;
      if (all) {
        fire = theories.count(theoryOf(axioms[i])) > 0;
        // A fact with no parameters that shares no function with the
        // query, as it stands or as other axioms grow it, constrains
        // only its own constants: the theory's model meets it, so it
        // cannot make the goal or its counterexample change. Leave it
        // out until a function it names comes in (#1571).
        if (fire && triggers[i]->triggers.empty()) {
          // Only the theory's abstract functions tie it to the query;
          // a defined helper such as `is_pow2` ties nothing.
          bool shares = false, names = false;
          axioms[i].walk([&](mlir::func::CallOp c) {
            std::string callee = c.getCallee().str();
            auto g = funcNamed(callee);
            if (!g || theoryOf(g).empty() || !g.isExternal())
              return;
            names = true;
            if (theoryFuns_.count(callee))
              shares = true;
          });
          fire = shares || !names;
        }
      } else if (triggers[i]->triggers.empty()) {
        // No parameters: it is a plain fact about its functions.
        fire = true;
        axioms[i].walk([&](mlir::func::CallOp c) {
          if (!theoryFuns_.count(c.getCallee().str()))
            fire = false;
        });
      } else {
        for (const Trigger &t : triggers[i]->triggers) {
          bool covered = true;
          for (const std::string &f : t.functions)
            covered &= theoryFuns_.count(f) > 0;
          fire |= covered;
        }
      }
      if (!fire)
        continue;
      sent[i] = true;
      changed = true;
      assertAxiom(axioms[i], *triggers[i]);
    }
  }
}

// Puts the constants before everything that uses them: a declaration or a
// fact added at the query's start since goes ahead of those made earlier.
void Encoder::constantsFirst() {
  for (auto &[value, c] : constants_)
    c.getDefiningOp()->moveBefore(solverBlock_, solverBlock_->begin());
}

// Where a quantifier written in Pia comes from: a theory's axiom, a spec
// function's body, or a contract.
llvm::StringRef Encoder::writtenIn(Operation *quantifier) {
  auto f = quantifier->getParentOfType<mlir::func::FuncOp>();
  if (!f)
    return kFromContract;
  if (f->hasAttr(PiaDialect::getAxiomAttrName()))
    return kFromLaw;
  return f->hasAttr(PiaDialect::getSpecAttrName()) ? kFromSpec : kFromContract;
}

// The query's constant for `value`, made by `make` the first time it is
// asked for. The export writes a constant's value wherever it is used, so
// one op says what a new one at each use did, and an application of a
// spec over a container's fields takes a hundred (#1320).
Value Encoder::constant(mlir::Attribute value,
                        llvm::function_ref<Value()> make) {
  Value &c = constants_[value];
  if (!c) {
    OpBuilder::InsertionGuard g(b_);
    b_.setInsertionPointToStart(solverBlock_);
    c = make();
  }
  return c;
}

Value Encoder::bvConst(const APInt &v) {
  auto a = mlir::smt::BitVectorAttr::get(ctx_, v);
  return constant(a, [&] { return create<mlir::smt::BVConstantOp>(a); });
}

Value Encoder::intConst(mlir::IntegerAttr a) {
  return constant(
      a, [&] { return create<mlir::smt::IntConstantOp>(intType(), a); });
}

Encoder::Sort Encoder::sortKind(Type sort) {
  if (mlir::isa<mlir::smt::BoolType>(sort))
    return Sort::Bool;
  if (mlir::isa<mlir::smt::IntType>(sort))
    return Sort::Int;
  if (auto s = mlir::dyn_cast<mlir::smt::SortType>(sort))
    return s.getIdentifier().getValue() == kRealSort ? Sort::Real
                                                     : Sort::Uninterpreted;
  return Sort::BitVector;
}

Type Encoder::sortOf(Type t) {
  if (mlir::isa<IntType, mlir::IndexType>(t))
    return bvType();
  if (t.isInteger(1))
    return boolType();
  // A float is its IEEE bit pattern, a bit-vector of its own width
  // (floatSemantics).
  if (auto f = mlir::dyn_cast<mlir::FloatType>(t))
    return mlir::smt::BitVectorType::get(ctx_, f.getWidth());
  if (mlir::isa<UnboundedIntType>(t))
    return intType();
  if (mlir::isa<RealType>(t))
    return realType();
  // A theory's sort is an uninterpreted SMT sort of the same name.
  if (auto so = mlir::dyn_cast<SortType>(t)) {
    std::string name = smtSymbol(so.getName());
    sorts_.insert(name);
    return mlir::smt::SortType::get(ctx_, name);
  }
  // The states with a name of their own (ADR 0144): one value per integer.
  if (auto n = mlir::dyn_cast<NamesType>(t)) {
    Type e = sortOf(n.getValueType());
    return e ? mlir::smt::ArrayType::get(ctx_, intType(), e) : Type();
  }
  // A type parameter in a generic's proof (ADR 0043) is a record with no
  // fields, which ScalarizeRecords leaves there: an uninterpreted sort.
  if (auto r = mlir::dyn_cast<RecordType>(t))
    if (r.getFieldTypes().empty() && fn_ && fn_->hasAttr("pia.generic_proof")) {
      std::string name = cat("generic.", smtSymbol(r.getName()));
      sorts_.insert(name);
      return mlir::smt::SortType::get(ctx_, name);
    }
  // Any other record left with no fields, such as the closure of a
  // lambda that captures nothing passed as a function object (ADR 0044),
  // has one value; as an uninterpreted sort, a spec function can still
  // take it, and nothing is claimed about it.
  if (auto r = mlir::dyn_cast<RecordType>(t))
    if (r.getFieldTypes().empty()) {
      std::string name = cat("unit.", smtSymbol(r.getName()));
      sorts_.insert(name);
      return mlir::smt::SortType::get(ctx_, name);
    }
  // A recursive value is a datatype, declared with its constructors
  // when the query is exported.
  if (auto r = mlir::dyn_cast<RecType>(t)) {
    recUsed_.insert(r.getName().str());
    return mlir::smt::SortType::get(ctx_, recSort(r.getName()));
  }
  // A function reference (ADR 0071) is an address the proof never looks
  // into: calls through it go to its proxy, whose contract is the arrow's.
  if (mlir::isa<mlir::FunctionType>(t)) {
    sorts_.insert("pia.fnref");
    return mlir::smt::SortType::get(ctx_, "pia.fnref");
  }
  if (auto a = mlir::dyn_cast<ArrayType>(t)) {
    Type e = sortOf(a.getElementType());
    return e ? mlir::smt::ArrayType::get(ctx_, bvType(), e) : Type();
  }
  if (auto s = mlir::dyn_cast<SliceType>(t)) {
    // Nothing reads an atomic cell but the atomic ops, whose results are
    // fresh, so what the array holds for one is never asked.
    auto cell = mlir::dyn_cast<AtomicType>(s.getElementType());
    Type e = sortOf(cell ? cell.getElementType() : s.getElementType());
    return e ? mlir::smt::ArrayType::get(ctx_, bvType(), e) : Type();
  }
  return {};
}

// The groups of `t`'s leaves, in the order transforms::recordLeaves
// gives them: the field buffers of a buffer of records are one group.
void Encoder::leafGroups(Type t, llvm::SmallVectorImpl<int> &out, int &next) {
  auto elementRecord = [](Type b) -> RecordType {
    if (auto a = mlir::dyn_cast<ArrayType>(b))
      return mlir::dyn_cast<RecordType>(a.getElementType());
    if (auto sl = mlir::dyn_cast<SliceType>(b))
      return mlir::dyn_cast<RecordType>(sl.getElementType());
    return {};
  };
  if (auto r = mlir::dyn_cast<RecordType>(t)) {
    for (Type f : r.getFieldTypes())
      leafGroups(f, out, next);
    return;
  }
  if (elementRecord(t)) {
    llvm::SmallVector<Type> fields;
    transforms::recordLeaves(t, fields);
    int g = next++;
    for (size_t i = 0; i < fields.size(); ++i)
      out.push_back(g);
    return;
  }
  out.push_back(-1);
}

// The handle sort of buffers whose array is `wide`, one per array sort.
std::string Encoder::bufSort(Type wide) {
  auto it = llvm::find(bufSorts_, wide);
  size_t n = it - bufSorts_.begin();
  if (it == bufSorts_.end())
    bufSorts_.push_back(wide);
  return (kRecPrefix + "buf" + llvm::Twine(n)).str();
}

// The constructors of the datatype `name` at this query's width.
const Encoder::RecInfo *Encoder::recInfo(llvm::StringRef name) {
  auto it = recs_.find(name.str());
  if (it != recs_.end())
    return &it->second;
  DatatypeOp d;
  for (auto op : module_.getOps<DatatypeOp>())
    if (op.getSymName() == name)
      d = op;
  if (!d)
    return nullptr;
  // Working out the fields uses no datatype: the query still uses only
  // those it did.
  std::set<std::string> used = recUsed_;
  RecInfo info;
  info.sort = recSort(name);
  auto wheres = d->getAttrOfType<mlir::ArrayAttr>("pia.wheres");
  auto owns = d->getAttrOfType<mlir::ArrayAttr>("pia.owns");
  info.quantified = static_cast<bool>(wheres);
  for (auto [i, c] :
       llvm::enumerate(d.getCtors().getAsValueRange<mlir::StringAttr>())) {
    RecCtor rc;
    rc.name = cat(info.sort, ".", smtSymbol(c));
    rc.where = wheres && !mlir::cast<mlir::StringAttr>(wheres[i]).empty();
    rc.own = owns && !mlir::cast<mlir::StringAttr>(owns[i]).empty();
    if (Type p = d.payloadOf(i)) {
      if (mlir::isa<RecordType>(p))
        transforms::recordLeaves(p, rc.leaves);
      else
        rc.leaves.push_back(p);
      int next = 0;
      leafGroups(p, rc.group, next);
    }
    for (Type leaf : rc.leaves) {
      std::set<std::string> before = recUsed_;
      Type sort = sortOf(leaf);
      for (const std::string &u : recUsed_)
        if (!before.count(u))
          info.holds.insert(u);
      if (auto r = mlir::dyn_cast<RecType>(leaf))
        info.holds.insert(r.getName().str());
      if (auto r = recElement(leaf))
        info.holds.insert(r.getName().str());
      if (!sort) {
        info.ok = false;
        continue;
      }
      auto narrow = [&](Type wide) -> Type {
        return mlir::smt::SortType::get(ctx_, bufSort(wide));
      };
      if (mlir::isa<ArrayType, SliceType>(leaf)) {
        rc.sorts.push_back(narrow(sort));
        rc.wide.push_back(sort);
        rc.sorts.push_back(bvType());
        rc.wide.push_back(Type());
        if (holdsSlices(leaf)) {
          Type lens = mlir::smt::ArrayType::get(ctx_, bvType(), bvType());
          rc.sorts.push_back(narrow(lens));
          rc.wide.push_back(lens);
        }
      } else {
        rc.sorts.push_back(sort);
        rc.wide.push_back(Type());
      }
    }
    info.ctors.push_back(std::move(rc));
  }
  recUsed_ = std::move(used);
  return &recs_.emplace(name.str(), std::move(info)).first->second;
}

RecType Encoder::recElement(Type t) {
  if (auto a = mlir::dyn_cast<ArrayType>(t))
    return mlir::dyn_cast<RecType>(a.getElementType());
  if (auto sl = mlir::dyn_cast<SliceType>(t))
    return mlir::dyn_cast<RecType>(sl.getElementType());
  return {};
}

// A function of a datatype, declared once per query and replaced by the
// datatype's own declaration when the query is exported.
Value Encoder::recApply(const std::string &name, llvm::ArrayRef<Value> args,
                        Type range) {
  if (args.empty()) {
    auto it = interpreted_.find(name);
    if (it != interpreted_.end())
      return it->second;
    OpBuilder::InsertionGuard guard(b_);
    b_.setInsertionPointToStart(solverBlock_);
    Value c = create<mlir::smt::DeclareFunOp>(range, b_.getStringAttr(name));
    interpreted_[name] = c;
    bothRuns_.insert(c);
    return c;
  }
  return apply(name, args, range);
}

// The constructor `ctor` of `t`, its position and its fields.
const Encoder::RecCtor *Encoder::recCtor(RecType t, llvm::StringRef ctor,
                                         unsigned &tag) {
  const RecInfo *ri = recInfo(t.getName());
  if (!ri || !ri->ok)
    return nullptr;
  for (auto op : module_.getOps<DatatypeOp>())
    if (op.getSymName() == t.getName())
      if (auto k = op.tagOf(ctor)) {
        tag = *k;
        return &ri->ctors[*k];
      }
  return nullptr;
}

// `depth v` or `size v`: an Int, of which the query knows only the
// facts the walk asserts, all ground: a parameter's depth is at least 0
// and its size at least 1, and a component's are smaller than its
// holder's. That is what a measure needs, and true of every value,
// since datatypes are well founded. Ground facts keep a failed goal's
// query as quick as a proved one's; quantified axioms did not.
Value Encoder::recMeasure(llvm::StringRef kind, Value v, RecType t) {
  (kind == "size" ? recSize_ : recDepth_) = true;
  return recApply(cat(recSort(t.getName()), ".", kind.str()), {v}, intType());
}

// Whether a quantifier or an axiom ranges over `t`.
bool Encoder::recQuantified(RecType t) {
  const RecInfo *ri = recInfo(t.getName());
  return ri && ri->ok && ri->quantified;
}

// That `v` is a value of `t`: its integers and lengths are in their ranges,
// its records' `where`s hold, and so on for every value it holds (#2221).
// The datatype has other terms, `Leaf 256` of a u8, which no program makes.
// `rec.tree.ok` is defined with the datatype (printOk).
Value Encoder::recOk(Value v, RecType t) {
  defineOk(t);
  return recApply(cat(recSort(t.getName()), ".ok"), {v}, boolType());
}

// Defines what `ok` and `lent` say of `t` and of each type it holds, once per
// query.
void Encoder::defineOk(RecType t) {
  llvm::SmallVector<std::string> work{t.getName().str()};
  while (!work.empty()) {
    std::string name = work.pop_back_val();
    const RecInfo *ri = recInfo(name);
    if (!ri || !recOk_.insert(name).second)
      continue;
    work.append(ri->holds.begin(), ri->holds.end());
    for (auto d : module_.getOps<DatatypeOp>())
      if (d.getSymName() == name && d->hasAttr("pia.wheres")) {
        defineWheres(d, /*own=*/false);
        defineWheres(d, /*own=*/true);
        defineAlls(d);
      }
  }
}

// What holds of any value whose buffers are memory: their elements are values.
// A contract may make `Node { left = b; key = 300 }`, of which `ok` is false.
Value Encoder::recLent(Value v, RecType t) {
  defineOk(t);
  return recApply(cat(recSort(t.getName()), ".lent"), {v}, boolType());
}

// What the constructors' spec functions say, each once per query:
// `forall x. rec.tree.Node.own x = <the body, of x's fields>`. One the
// encoding cannot model stays unknown. Without `own` it is what follows from
// `rec.tree.Node.where x`, of the elements of buffers too. As in defineAlls, no
// query has to prove that, and with an `=` some that fail never ended.
void Encoder::defineWheres(DatatypeOp d, bool own) {
  auto wheres =
      d->getAttrOfType<mlir::ArrayAttr>(own ? "pia.owns" : "pia.wheres");
  const char *said = own ? ".own" : ".where";
  RecType t = RecType::get(ctx_, d.getSymName());
  for (auto [i, name] :
       llvm::enumerate(wheres.getAsValueRange<mlir::StringAttr>())) {
    if (name.empty())
      continue;
    auto fn = module_.lookupSymbol<mlir::func::FuncOp>(name);
    const RecInfo *ri = recInfo(d.getSymName());
    if (!fn || fn.isExternal() || !ri || !ri->ok)
      continue;
    const RecCtor &c = ri->ctors[i];
    mlir::Block &entry = fn.getBody().front();
    if (entry.getNumArguments() != c.leaves.size())
      continue;
    unsigned before = unknowns_;
    bool failed = false;
    llvm::SmallVector<Value> applied;
    auto body = [&](OpBuilder &ob, Location, mlir::ValueRange vars) -> Value {
      OpBuilder::InsertionGuard g(b_);
      b_.setInsertionPoint(ob.getInsertionBlock(), ob.getInsertionPoint());
      ++quantifierDepth_;
      Demand args;
      unsigned k = 0;
      auto field = [&](unsigned at) {
        Value f = recApply(cat(c.name, ".", at), {vars[0]}, c.sorts[at]);
        return c.wide[at]
                   ? recApply(cat(bufSort(c.wide[at]), ".at"), {f}, c.wide[at])
                   : f;
      };
      for (auto [arg, leaf] : llvm::zip(entry.getArguments(), c.leaves)) {
        if (!mlir::isa<ArrayType, SliceType>(leaf)) {
          args.values[arg] = field(k++);
          continue;
        }
        args.arrays[arg] = field(k);
        args.lengths[arg] = field(k + 1);
        if (holdsSlices(leaf))
          args.inner[arg] = field(k + 2);
        k += holdsSlices(leaf) ? 3 : 2;
      }
      size_t mark = pendingDefs_.size();
      auto ret = mlir::cast<mlir::func::ReturnOp>(entry.getTerminator());
      Value p = demand(ret.getOperand(0), args);
      if (!p) {
        failed = true;
        p = boolConst(true);
      }
      Value holds = recApply(cat(c.name, said), {vars[0]}, boolType());
      Value says = own ? eq(holds, p) : implies(holds, p);
      for (size_t k = mark; k < pendingDefs_.size(); ++k) {
        nestedDefs_.erase(pendingDefs_[k]);
        says = andOf(says, pendingDefs_[k]);
      }
      pendingDefs_.resize(mark);
      --quantifierDepth_;
      return says;
    };
    auto patterns = [&](OpBuilder &ob, Location,
                        mlir::ValueRange vars) -> mlir::ValueRange {
      OpBuilder::InsertionGuard g(b_);
      b_.setInsertionPoint(ob.getInsertionBlock(), ob.getInsertionPoint());
      applied.push_back(recApply(cat(c.name, said), {vars[0]}, boolType()));
      return mlir::ValueRange(applied);
    };
    OpBuilder::InsertionGuard guard(b_);
    b_.setInsertionPointToEnd(solverBlock_);
    auto q = create<mlir::smt::ForallOp>(mlir::TypeRange{sortOf(t)}, body,
                                         llvm::ArrayRef<llvm::StringRef>{"x"},
                                         patterns);
    markOrigin(q, kFromData);
    if (failed || unknowns_ != before) {
      eraseTerm(q);
      continue;
    }
    assertTerm(q.getResult());
  }
}

// What `rec.tree.Node.0.all h n` gives, for each buffer of a constructor: the
// first n elements of the handle h are values of their type. It holds of a
// buffer with none.
void Encoder::defineAlls(DatatypeOp d) {
  using P = mlir::smt::BVCmpPredicate;
  const RecInfo *ri = recInfo(d.getSymName());
  if (!ri || !ri->ok)
    return;
  for (const RecCtor &c : ri->ctors) {
    unsigned k = 0;
    for (auto [at, leaf] : llvm::enumerate(c.leaves)) {
      Type element = bufferElement(leaf), wide = c.wide[k];
      if (element && typedElement(element)) {
        std::string all = cat(c.name, ".", k, ".all");
        Type handle = c.sorts[k];
        auto cell = [&](mlir::ValueRange vars) -> Value {
          return create<mlir::smt::ArraySelectOp>(
              sortOf(element),
              recApply(cat(bufSort(wide), ".at"), {vars[0]}, wide), vars[2]);
        };
        auto held = [&](mlir::ValueRange vars) {
          return recApply(all, {vars[0], vars[1]}, boolType());
        };
        auto state = [&](llvm::ArrayRef<Type> sorts,
                         llvm::ArrayRef<llvm::StringRef> names, auto says,
                         auto triggers) {
          llvm::SmallVector<Value> terms;
          auto body = [&](OpBuilder &ob, Location, mlir::ValueRange vars) {
            OpBuilder::InsertionGuard guard(b_);
            b_.setInsertionPoint(ob.getInsertionBlock(),
                                 ob.getInsertionPoint());
            return says(vars);
          };
          auto patterns = [&](OpBuilder &ob, Location, mlir::ValueRange vars) {
            OpBuilder::InsertionGuard guard(b_);
            b_.setInsertionPoint(ob.getInsertionBlock(),
                                 ob.getInsertionPoint());
            triggers(vars, terms);
            return mlir::ValueRange(terms);
          };
          OpBuilder::InsertionGuard guard(b_);
          b_.setInsertionPointToEnd(solverBlock_);
          auto q = create<mlir::smt::ForallOp>(mlir::TypeRange(sorts), body,
                                               names, patterns);
          markOrigin(q, kFromData);
          assertTerm(q.getResult());
        };
        state(
            {handle, bvType(), bvType()}, {"h", "n", "i"},
            [&](mlir::ValueRange vars) -> Value {
              Value x = cell(vars);
              Value inside =
                  andOf(held(vars), andOf(cmp(P::sge, vars[2], bv(0)),
                                          cmp(P::slt, vars[2], vars[1])));
              auto rt = mlir::dyn_cast<RecType>(element);
              auto it = mlir::dyn_cast<IntType>(element);
              return implies(inside, rt ? recOk(x, rt)
                                        : inRange(x, it ? it : indexRange()));
            },
            [&](mlir::ValueRange vars, llvm::SmallVectorImpl<Value> &terms) {
              terms.push_back(held(vars));
              terms.push_back(cell(vars));
            });
        state(
            {handle, bvType()}, {"h", "n"},
            [&](mlir::ValueRange vars) -> Value {
              return implies(eq(vars[1], bv(0)), held(vars));
            },
            [&](mlir::ValueRange vars, llvm::SmallVectorImpl<Value> &terms) {
              terms.push_back(held(vars));
            });
      }
      k += !element ? 1 : holdsSlices(leaf) ? 3 : 2;
    }
  }
}

// The definitions of `rec.tree.ok` for the datatypes of `order`. Of a buffer
// it says `rec.tree.Node.0.all h n` (defineAlls). The walk says `ok` of each
// value that code makes or reads, so no query has to prove `all`. A definition
// of it, by a `forall` in `ok` itself, made claims that do not hold run for
// minutes where this gives up in a second or two.
void Encoder::printOk(llvm::raw_ostream &os,
                      llvm::ArrayRef<std::string> order) {
  auto number = [&](const APInt &v) {
    llvm::SmallString<24> digits;
    v.sextOrTrunc(width_).toStringUnsigned(digits);
    return cat("(_ bv", digits.str().str(), " ", width_, ")");
  };
  auto ranged = [&](const std::string &x, IntType t) {
    return cat(" (bvsle ", number(t.getLo()), " ", x, ") (bvsle ", x, " ",
               number(t.getHi()), ")");
  };
  // That `x`, a field or an element of type `t`, is a value of it.
  auto holds = [&](const std::string &x, Type t) -> std::string {
    if (auto it = mlir::dyn_cast<IntType>(t))
      return ranged(x, it);
    if (mlir::isa<mlir::IndexType>(t))
      return ranged(x, indexRange());
    if (auto r = mlir::dyn_cast<RecType>(t))
      return cat(" (", recSort(r.getName()), ".ok ", x, ")");
    return "";
  };
  std::set<std::string> done;
  std::function<void(const std::string &)> define = [&](const std::string &n) {
    if (!done.insert(n).second)
      return;
    const RecInfo &ri = recs_.at(n);
    // And what is so of any whose buffers are memory (recLent).
    std::string body, lent;
    auto both = [&](const std::string &s) {
      body += s;
      lent += s;
    };
    for (auto [i, c] : llvm::enumerate(ri.ctors)) {
      if (i + 1 < ri.ctors.size())
        both(cat("(ite ((_ is ", c.name, ") x) "));
      both("(and true");
      if (c.where) {
        os << "(declare-fun " << c.name << ".where (" << ri.sort << ") Bool)\n";
        body += cat(" (", c.name, ".where x)");
      }
      if (c.own) {
        os << "(declare-fun " << c.name << ".own (" << ri.sort << ") Bool)\n";
        body += cat(" (", c.name, ".own x)");
      }
      unsigned k = 0;
      // Its own records' `where`, and that its lengths are lengths.
      std::string own = c.own ? cat(" (", c.name, ".own x)") : "";
      std::map<int, std::string> lengths;
      for (const auto &[at, leaf, group] : llvm::enumerate(c.leaves, c.group)) {
        std::string field = cat("(", c.name, ".", k, " x)");
        Type element = bufferElement(leaf);
        if (!element) {
          // One held with no buffer between is of another type, declared
          // first: a type holds its own values through a buffer.
          if (auto r = mlir::dyn_cast<RecType>(leaf))
            define(r.getName().str());
          body += holds(field, leaf);
          ++k;
          continue;
        }
        std::string len = cat("(", c.name, ".", k + 1, " x)");
        if (auto a = mlir::dyn_cast<ArrayType>(leaf))
          body += cat(" (= ", len, " ",
                      number(APInt(kBoundWidth, a.getLength())), ")");
        else
          body += ranged(len, indexRange());
        own += ranged(len, indexRange());
        // The field buffers of one buffer of records share its length.
        if (group >= 0)
          if (auto [first, added] = lengths.try_emplace(group, len); !added)
            body += cat(" (= ", first->second, " ", len, ")");
        if (typedElement(element)) {
          std::string all = cat(c.name, ".", k, ".all");
          os << "(declare-fun " << all << " (" << bufSort(c.wide[k])
             << " (_ BitVec " << width_ << ")) Bool)\n";
          std::string elements = cat(" (", all, " ", field, " ", len, ")");
          body += elements;
          lent +=
              cat(" (=> (and", ranged(len, indexRange()), ")", elements, ")");
        }
        k += holdsSlices(leaf) ? 3 : 2;
      }
      if (c.where)
        lent += cat(" (=> (and true", own, ") (", c.name, ".where x))");
      both(")");
      if (i + 1 < ri.ctors.size())
        both(" ");
    }
    both(std::string(ri.ctors.size() - 1, ')'));
    os << "(define-fun " << ri.sort << ".ok ((x " << ri.sort << ")) Bool "
       << body << ")\n";
    os << "(define-fun " << ri.sort << ".lent ((x " << ri.sort << ")) Bool "
       << lent << ")\n";
  };
  for (const std::string &n : order)
    if (recOk_.contains(n))
      define(n);
}

Type Encoder::bufferElement(Type t) {
  if (auto a = mlir::dyn_cast<ArrayType>(t))
    return a.getElementType();
  if (auto s = mlir::dyn_cast<SliceType>(t))
    return s.getElementType();
  return {};
}

// Whether a type has fewer values than its sort.
bool Encoder::typedElement(Type t) {
  return mlir::isa<IntType, mlir::IndexType, RecType>(t);
}

// The facts that `child`, a component of `holder`, is smaller, when
// `cond` holds.
void Encoder::recSmaller(Value child, RecType ct, Value holder, RecType ht,
                         Value cond) {
  using IP = mlir::smt::IntPredicate;
  for (const char *kind : {"depth", "size"}) {
    Value lt = intCmp(IP::lt, recMeasure(kind, child, ct),
                      recMeasure(kind, holder, ht));
    assertTerm(cond ? implies(cond, lt) : lt);
  }
}

// A value's depth is at least 0 and its size at least 1.
void Encoder::recLeast(Value v, RecType t) {
  using IP = mlir::smt::IntPredicate;
  assertTerm(intCmp(IP::ge, recMeasure("depth", v, t), intConst(APInt(64, 0))));
  assertTerm(intCmp(IP::ge, recMeasure("size", v, t), intConst(APInt(64, 1))));
}

// That `ctor` made v, or nothing where no other could. What a value holds
// is read on every path, and one that another constructor made has nothing
// there that is smaller than it.
Value Encoder::recIs(Value v, RecType t, llvm::StringRef ctor) {
  unsigned tag = 0;
  const RecInfo *ri = recInfo(t.getName());
  if (!recCtor(t, ctor, tag) || ri->ctors.size() < 2)
    return {};
  return eq(recApply(cat(ri->sort, ".tag"), {v}, bvType()), bv(tag));
}

// What the walk says of a value of a recursive type and of what it holds,
// over a constant for the value (--core-file): its least depth and size, that
// its tag, integers and lengths are in their ranges, and that each value it
// holds is smaller. tests/lean/Recursive.lean proves it of trees.
void Encoder::runRecursive(RecType t) {
  using P = mlir::smt::BVCmpPredicate;
  // The buffers' sorts are numbered as they are first met: as in `run`.
  for (auto d : module_.getOps<DatatypeOp>())
    recInfo(d.getSymName());
  const RecInfo *ri = recInfo(t.getName());
  if (!ri || !ri->ok)
    return;
  Value x = declare(sortOf(t), "", false);
  Value i = declare(bvType(), "", false);
  mlir::Block *block = b_.getInsertionBlock();
  Operation *last = block->empty() ? nullptr : &block->back();
  recLeast(x, t);
  auto size = static_cast<int64_t>(ri->ctors.size());
  assertTerm(inRange(
      recApply(cat(ri->sort, ".tag"), {x}, bvType()),
      IntType::get(ctx_, APInt(kBoundWidth, 0), APInt(kBoundWidth, size - 1))));
  std::vector<Type> wide;
  DatatypeOp d;
  for (auto op : module_.getOps<DatatypeOp>())
    if (op.getSymName() == t.getName())
      d = op;
  for (auto [c, name] :
       llvm::zip(ri->ctors, d.getCtors().getAsValueRange<mlir::StringAttr>())) {
    unsigned k = 0;
    std::map<int, Value> lengths;
    for (auto [leaf, group] : llvm::zip(c.leaves, c.group)) {
      Value field = recApply(cat(c.name, ".", k), {x}, c.sorts[k]);
      if (auto it = mlir::dyn_cast<IntType>(leaf))
        assertTerm(inRange(field, it));
      if (auto ct = mlir::dyn_cast<RecType>(leaf))
        recSmaller(field, ct, x, t, recIs(x, t, name));
      if (!mlir::isa<ArrayType, SliceType>(leaf)) {
        ++k;
        continue;
      }
      Value len = recApply(cat(c.name, ".", k + 1), {x}, c.sorts[k + 1]);
      assertTerm(inRange(len, indexRange()));
      if (group >= 0)
        if (auto [first, added] = lengths.try_emplace(group, len); !added)
          assertTerm(eq(first->second, len));
      Value held = recApply(cat(bufSort(c.wide[k]), ".at"), {field}, c.wide[k]);
      if (RecType ct = recElement(leaf))
        recSmaller(create<mlir::smt::ArraySelectOp>(sortOf(ct), held, i), ct, x,
                   t, andOf(cmp(P::sge, i, bv(0)), cmp(P::slt, i, len)));
      for (unsigned end = k + (holdsSlices(leaf) ? 3 : 2); k < end; ++k)
        if (c.wide[k] && !llvm::is_contained(wide, c.wide[k]))
          wide.push_back(c.wide[k]);
    }
  }
  // A buffer put in a value is the array of its handle.
  for (Type w : wide) {
    std::string so = bufSort(w);
    Value a = declare(w, "", false);
    Value h = recApply(cat(so, ".of"), {a}, mlir::smt::SortType::get(ctx_, so));
    assertTerm(eq(recApply(cat(so, ".at"), {h}, w), a));
  }
  for (Operation &op :
       llvm::make_range(last ? std::next(last->getIterator()) : block->begin(),
                        block->end()))
    if (mlir::isa<mlir::smt::AssertOp>(op))
      op.setAttr("pia.axiom", b_.getStringAttr("always"));
}

// The datatypes the query uses and those they hold, declared as one
// group, each with its tag function, and the measures it uses with
// their axioms. Empty when it uses none.
std::string Encoder::recDecls() {
  if (recUsed_.empty())
    return "";
  std::vector<std::string> order;
  std::set<std::string> seen;
  std::vector<std::string> work(recUsed_.begin(), recUsed_.end());
  while (!work.empty()) {
    std::string n = work.back();
    work.pop_back();
    if (!seen.insert(n).second)
      continue;
    const RecInfo *ri = recInfo(n);
    if (!ri)
      continue;
    order.push_back(n);
    for (const std::string &h : ri->holds)
      work.push_back(h);
  }
  std::sort(order.begin(), order.end());
  unsigned w = width_;
  // The buffer handles the fields of these datatypes use.
  std::vector<Type> bufs;
  for (const std::string &n : order)
    for (const RecCtor &c : recs_.at(n).ctors)
      for (Type wide : c.wide)
        if (wide && !llvm::is_contained(bufs, wide))
          bufs.push_back(wide);
  std::string out;
  llvm::raw_string_ostream os(out);
  for (Type wide : bufs)
    os << "(declare-sort " << bufSort(wide) << " 0)\n";
  os << "(declare-datatypes (";
  for (const std::string &n : order)
    os << "(" << recSort(n) << " 0) ";
  os << ") (";
  for (const std::string &n : order) {
    os << "(";
    for (const RecCtor &c : recs_.at(n).ctors) {
      os << "(" << c.name;
      for (auto [k, so] : llvm::enumerate(c.sorts)) {
        os << " (" << c.name << "." << k << " ";
        printSort(os, so);
        os << ")";
      }
      os << ")";
    }
    os << ")";
  }
  os << "))\n";
  for (Type wide : bufs) {
    std::string so = bufSort(wide);
    os << "(declare-fun " << so << ".at (" << so << ") ";
    printSort(os, wide);
    os << ")\n(declare-fun " << so << ".of (";
    printSort(os, wide);
    os << ") " << so << ")\n";
  }
  for (const std::string &n : order) {
    const RecInfo &ri = recs_.at(n);
    // The tag as nested `ite`s, opened left to right and closed at the
    // end, so the body is written once rather than rebuilt per ctor.
    size_t last = ri.ctors.size() - 1;
    os << "(define-fun " << ri.sort << ".tag ((x " << ri.sort << ")) (_ BitVec "
       << w << ") ";
    for (size_t i = 0; i < last; ++i)
      os << "(ite ((_ is " << ri.ctors[i].name << ") x) (_ bv" << i << " " << w
         << ") ";
    os << "(_ bv" << last << " " << w << ")";
    for (size_t i = 0; i < last; ++i)
      os << ")";
    os << ")\n";
  }
  if (!recOk_.empty())
    printOk(os, order);
  // The measures, whose facts the walk asserts (recSmaller).
  for (llvm::StringRef kind : {"depth", "size"}) {
    if (kind == "depth" ? !recDepth_ : !recSize_)
      continue;
    for (const std::string &n : order)
      os << "(declare-fun " << recs_.at(n).sort << "." << kind << " ("
         << recs_.at(n).sort << ") Int)\n";
  }
  return out;
}

void Encoder::printSort(llvm::raw_ostream &os, Type so) {
  if (mlir::isa<mlir::smt::IntType>(so)) {
    os << "Int";
  } else if (auto b = mlir::dyn_cast<mlir::smt::BitVectorType>(so)) {
    os << "(_ BitVec " << b.getWidth() << ")";
  } else if (auto a = mlir::dyn_cast<mlir::smt::ArrayType>(so)) {
    os << "(Array ";
    printSort(os, a.getDomainType());
    os << " ";
    printSort(os, a.getRangeType());
    os << ")";
  } else if (auto u = mlir::dyn_cast<mlir::smt::SortType>(so)) {
    os << u.getIdentifier().getValue();
  } else {
    os << "Bool";
  }
}

Value Encoder::boolConst(bool v) {
  mlir::BoolAttr a = b_.getBoolAttr(v);
  return constant(
      a, [&] { return create<mlir::smt::BoolConstantOp>(boolType(), a); });
}

Value Encoder::bvBin(mlir::StringRef which, Value a, Value c) {
  Type t = bvType();
  if (which == "add")
    return create<mlir::smt::BVAddOp>(t, a, c);
  if (which == "mul")
    return create<mlir::smt::BVMulOp>(t, a, c);
  if (which == "sdiv")
    return create<mlir::smt::BVSDivOp>(t, a, c);
  if (which == "srem")
    return create<mlir::smt::BVSRemOp>(t, a, c);
  if (which == "smod")
    return create<mlir::smt::BVSModOp>(t, a, c);
  // On sign-extended operands these are exact: the encoding is wide
  // enough for every shifted value (encodingWidth).
  if (which == "and")
    return create<mlir::smt::BVAndOp>(t, a, c);
  if (which == "or")
    return create<mlir::smt::BVOrOp>(t, a, c);
  if (which == "xor")
    return create<mlir::smt::BVXOrOp>(t, a, c);
  if (which == "shl")
    return create<mlir::smt::BVShlOp>(t, a, c);
  if (which == "ashr")
    return create<mlir::smt::BVAShrOp>(t, a, c);
  Value neg = create<mlir::smt::BVNegOp>(t, c); // "sub"
  return create<mlir::smt::BVAddOp>(t, a, neg);
}

// `part <= whole`, unsigned on bit vectors, as a counter is.
Value Encoder::boundAtMost(Value part, Value whole) {
  if (mlir::isa<mlir::smt::IntType>(part.getType()))
    return intCmp(mlir::smt::IntPredicate::le, part, whole);
  return cmp(mlir::smt::BVCmpPredicate::ule, part, whole);
}

Operation *Encoder::assertTerm(Value t) {
  facts_.push_back(t);
  auto a = create<mlir::smt::AssertOp>(t);
  if (Operation *o = origin_ ? origin_ : step_)
    origins_[a] = o;
  if (trackSteps_ && step_)
    steps_[a] = step_;
  lastAssert_ = a;
  return a;
}

Value Encoder::inRange(Value t, IntType ty) {
  using P = mlir::smt::BVCmpPredicate;
  return andOf(cmp(P::sle, bv(ty.getLo()), t), cmp(P::sle, t, bv(ty.getHi())));
}

// A spec function's SMT name comes from its own symbol, `spec.M.f`, not
// the query's counter. Z3's search depends on the names in a query, so a
// counter would rename every later term whenever a module or an import
// gained a function, and change the cost of proofs that never use it.
std::string Encoder::specSymbol(mlir::func::FuncOp f, size_t result) {
  std::string name = cat("spec.", smtSymbol(f.getSymName()));
  if (result > 0)
    name += cat("!", result);
  return name;
}

Value Encoder::declareSpec(mlir::func::FuncOp f, size_t result, Type sort,
                           llvm::StringRef len) {
  // A theory's functions keep their names, `Lip.lip`, so queries that combine
  // theories never confuse them (ADR 0036).
  const bool theory = !theoryOf(f).empty();
  std::string name = theory ? smtSymbol(f.getSymName()) : specSymbol(f, result);
  Value fun = create<mlir::smt::DeclareFunOp>(
      sort, b_.getStringAttr(cat(name, len.str())));
  std::string own = cat(theory ? "" : "spec.", f.getSymName().str());
  if (result > 0)
    own += cat("!", result);
  coreNames_[fun] = own + len.str();
  bothRuns_.insert(fun);
  return fun;
}

std::string Encoder::coreName(Value v) const {
  if (auto it = coreNames_.find(v); it != coreNames_.end())
    return it->second;
  auto d = v.getDefiningOp<mlir::smt::DeclareFunOp>();
  return d ? d.getNamePrefix().value_or("").str() : "";
}

Value Encoder::declare(Type sort, const std::string &display, bool record) {
  std::string name = cat(prefix_, nextName_++);
  Value v = create<mlir::smt::DeclareFunOp>(sort, b_.getStringAttr(name));
  if (record && !display.empty())
    decls_.push_back({name, display, sortKind(sort)});
  return v;
}

// An SMT-LIB function that the smt dialect has no op for, such as Real
// addition: declared under its SMT-LIB name, once per query, at the top
// of the solver block. interpretedSMTLIB drops the declaration from the
// exported text, so Z3 reads each use as the interpreted function.
Value Encoder::interpreted(llvm::StringRef name, llvm::ArrayRef<Type> domain,
                           Type range) {
  auto it = interpreted_.find(name);
  if (it != interpreted_.end())
    return it->second;
  OpBuilder::InsertionGuard guard(b_);
  b_.setInsertionPointToStart(solverBlock_);
  Value f = create<mlir::smt::DeclareFunOp>(
      mlir::smt::SMTFuncType::get(ctx_, domain, range), b_.getStringAttr(name));
  interpreted_[name] = f;
  bothRuns_.insert(f);
  return f;
}

Value Encoder::apply(llvm::StringRef name, llvm::ArrayRef<Value> args,
                     Type range) {
  llvm::SmallVector<Type> domain;
  for (Value a : args)
    domain.push_back(a.getType());
  return create<mlir::smt::ApplyFuncOp>(range, interpreted(name, domain, range),
                                        mlir::ValueRange(args));
}

Value Encoder::intConst(const APInt &v) {
  unsigned bits = std::max(64u, v.getBitWidth() + 1);
  APInt w = v.sext(bits);
  // SMT-LIB numerals are never negative: -n is (- 0 n).
  APInt mag = w.isNegative() ? -w : w;
  Value c = intConst(b_.getIntegerAttr(b_.getIntegerType(bits), mag));
  if (!w.isNegative())
    return c;
  Value zero = intConst(b_.getIntegerAttr(b_.getIntegerType(bits), 0));
  return create<mlir::smt::IntSubOp>(intType(), zero, c);
}

// `n` or `n/d` (pia.exact.constant) as an Int or Real term.
Value Encoder::exactConst(llvm::StringRef text, bool real) {
  auto [num, den] = text.split('/');
  unsigned bits = 8 + 4 * static_cast<unsigned>(text.size());
  APInt n(bits, num, 10);
  if (!real)
    return intConst(n);
  Value r = toReal(intConst(n));
  if (den.empty())
    return r;
  return apply("/", {r, toReal(intConst(APInt(bits, den, 10)))}, realType());
}

// A signed bit-vector as the Int it stands for. A product of two
// non-constant terms is taken apart into the product of their Ints
// wherever they are small enough that the bit-vector cannot wrap (#1004).
// The machine operands of a goal always are, since the encoding is wider
// than any product of two of them (encodingWidth), but through bv2int the
// solver has to find that out itself: for a signed product it splits on
// both signs and reasons about a product modulo 2^w, which timed out
// where the same goal on unsigned operands took 33 ms. Taking it apart is
// exact either way, since outside the bound the term converts as before.
// Only products: taking sums apart too gave the bit-blaster more `Int`
// terms to relate to their bit-vectors, and a Pia.Time goal that took
// 5 ms timed out.
Value Encoder::bvToInt(Value x) {
  llvm::DenseMap<Value, Value> done;
  return bvToInt(x, kIntPushDepth, done);
}

Value Encoder::bvToInt(Value x, unsigned depth,
                       llvm::DenseMap<Value, Value> &done) {
  if (Value seen = done.lookup(x))
    return seen;
  Value whole = wrappedToInt(x);
  if (depth > 0)
    if (auto m = x.getDefiningOp<mlir::smt::BVMulOp>())
      whole = productToInt(m, whole, depth - 1, done);
  done[x] = whole;
  return whole;
}

// Z3's bv2int reads a bit-vector unsigned, so 2^w is taken off a negative
// value.
Value Encoder::wrappedToInt(Value x) {
  using P = mlir::smt::BVCmpPredicate;
  Value u = apply("bv2int", {x}, intType());
  Value neg = cmp(P::slt, x, bv(0));
  Value two = intConst(APInt::getOneBitSet(width_ + 2, width_));
  Value zero = intConst(APInt(64, 0));
  return create<mlir::smt::IntSubOp>(intType(), u, ite(neg, two, zero));
}

// -2^bits <= v < 2^bits.
Value Encoder::within(Value v, unsigned bits) {
  using P = mlir::smt::BVCmpPredicate;
  APInt top = APInt::getOneBitSet(width_, bits);
  return andOf(cmp(P::sle, bv(-top), v), cmp(P::slt, v, bv(top)));
}

// The Int of `m`, a product, given `whole`, its Int through bv2int. With
// both factors within 2^((w-2)/2), the product is within 2^(w-2) and does
// not wrap, so it is the product of the factors' Ints. A product by a
// constant is linear, which the solvers decide well through bv2int, so it
// is left as it is.
Value Encoder::productToInt(mlir::smt::BVMulOp m, Value whole, unsigned depth,
                            llvm::DenseMap<Value, Value> &done) {
  Value a = m.getLhs(), c = m.getRhs();
  if (width_ < 8 || a.getDefiningOp<mlir::smt::BVConstantOp>() ||
      c.getDefiningOp<mlir::smt::BVConstantOp>())
    return whole;
  unsigned half = (width_ - 2) / 2;
  Value guard = andOf(within(a, half), within(c, half));
  Value exact = create<mlir::smt::IntMulOp>(
      intType(),
      mlir::ValueRange{bvToInt(a, depth, done), bvToInt(c, depth, done)});
  return ite(guard, exact, whole);
}

Value Encoder::exactArith(Operation *op, Value a, Value c, bool real) {
  if (real) {
    llvm::StringRef name = mlir::isa<ExactAddOp>(op)   ? "+"
                           : mlir::isa<ExactSubOp>(op) ? "-"
                           : mlir::isa<ExactMulOp>(op) ? "*"
                                                       : "/";
    return apply(name, {a, c}, realType());
  }
  if (mlir::isa<ExactAddOp>(op))
    return create<mlir::smt::IntAddOp>(intType(), mlir::ValueRange{a, c});
  if (mlir::isa<ExactMulOp>(op))
    return create<mlir::smt::IntMulOp>(intType(), mlir::ValueRange{a, c});
  return create<mlir::smt::IntSubOp>(intType(), a, c);
}

Value Encoder::exactCmp(CmpPredicate p, Value a, Value c, bool real) {
  if (p == CmpPredicate::eq)
    return eq(a, c);
  if (p == CmpPredicate::ne)
    return notOf(eq(a, c));
  if (real) {
    llvm::StringRef name = p == CmpPredicate::lt   ? "<"
                           : p == CmpPredicate::le ? "<="
                           : p == CmpPredicate::gt ? ">"
                                                   : ">=";
    return apply(name, {a, c}, boolType());
  }
  using IP = mlir::smt::IntPredicate;
  IP ip = p == CmpPredicate::lt   ? IP::lt
          : p == CmpPredicate::le ? IP::le
          : p == CmpPredicate::gt ? IP::gt
                                  : IP::ge;
  return create<mlir::smt::IntCmpOp>(boolType(), ip, a, c);
}

// A fresh value of a Pia type, with its range assumed: that of `of`, if given,
// which says whether one of a recursive type was checked.
std::optional<Value> Encoder::havoc(Type t, const std::string &display,
                                    Value of) {
  Type sort = sortOf(t);
  if (!sort)
    return std::nullopt;
  Value v = declare(sort, display, !display.empty());
  // A float's counterexample value is read from its bits as a float.
  if (!display.empty() && mlir::isa<mlir::FloatType>(t))
    decls_.back().sort = t.isF32() ? Sort::F32 : Sort::F64;
  if (auto it = mlir::dyn_cast<IntType>(t))
    assertTerm(inRange(v, it));
  if (mlir::isa<mlir::IndexType>(t))
    assertTerm(inRange(v, indexRange()));
  if (auto rt = mlir::dyn_cast<RecType>(t); rt && recQuantified(rt)) {
    assertTerm(of ? recFact(of, v) : recLent(v, rt));
  }
  return v;
}

std::optional<Value> Encoder::havocFor(Value v, const std::string &display) {
  return havoc(v.getType(), display, v);
}

// What is known of `term`, the value `v` of a recursive type.
Value Encoder::recFact(Value v, Value term) {
  auto rt = mlir::cast<RecType>(v.getType());
  return recKept(v) ? recOk(term, rt) : recLent(term, rt);
}

// Whether every way to `v`, of a recursive type, starts at a value that code
// made, that a caller gave or that a buffer held: `rec.tree.ok` holds of it,
// since a goal asks it of what goes there (Gen::keepsType, Gen::refine). What
// a contract, a spec function or a lemma makes in place is any term of the
// datatype, also when a loop carries it.
bool Encoder::recKept(Value v) {
  if (!mlir::isa<RecType>(v.getType()))
    return true;
  llvm::SmallVector<Value> work{v};
  llvm::DenseSet<Value> seen;
  while (!work.empty()) {
    Value x = work.pop_back_val();
    if (!seen.insert(x).second)
      continue;
    if (auto arg = mlir::dyn_cast<mlir::BlockArgument>(x)) {
      mlir::Operation *at = arg.getOwner()->getParentOp();
      unsigned k = arg.getArgNumber();
      if (auto loop = mlir::dyn_cast<mlir::scf::ForOp>(at)) {
        if (k < loop.getNumInductionVars())
          return false;
        work.push_back(loop.getInitArgs()[k - 1]);
        work.push_back(loop.getBody()->getTerminator()->getOperand(k - 1));
      } else if (auto loop = mlir::dyn_cast<mlir::scf::WhileOp>(at)) {
        if (arg.getOwner() == loop.getBeforeBody()) {
          work.push_back(loop.getInits()[k]);
          work.push_back(loop.getYieldOp().getOperand(k));
        } else {
          work.push_back(loop.getConditionOp().getArgs()[k]);
        }
      } else if (!mlir::isa<mlir::func::FuncOp, contract::ForallOp,
                            contract::ExistsOp>(at)) {
        return false;
      }
      continue;
    }
    mlir::Operation *op = x.getDefiningOp();
    unsigned k = mlir::cast<mlir::OpResult>(x).getResultNumber();
    if (mlir::isa<RecMakeOp>(op)) {
      if (!op->hasAttr("pia.kept"))
        return false;
    } else if (auto p = mlir::dyn_cast<RecPayloadOp>(op)) {
      work.push_back(p.getInput());
    } else if (auto old = mlir::dyn_cast<contract::OldOp>(op)) {
      work.push_back(old.getValue());
    } else if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op)) {
      auto f = calleeOf(call);
      if (!f || isSpecFunction(f))
        return false;
    } else if (auto branch = mlir::dyn_cast<mlir::scf::IfOp>(op)) {
      work.push_back(branch.thenYield().getOperand(k));
      work.push_back(branch.elseYield().getOperand(k));
    } else if (auto loop = mlir::dyn_cast<mlir::scf::ForOp>(op)) {
      work.push_back(loop.getInitArgs()[k]);
      work.push_back(loop.getBody()->getTerminator()->getOperand(k));
    } else if (auto loop = mlir::dyn_cast<mlir::scf::WhileOp>(op)) {
      work.push_back(loop.getConditionOp().getArgs()[k]);
    } else if (auto pick = mlir::dyn_cast<mlir::arith::SelectOp>(op)) {
      work.push_back(pick.getTrueValue());
      work.push_back(pick.getFalseValue());
    } else if (!mlir::isa<LoadOp>(op)) {
      return false;
    }
  }
  return true;
}

// Whether `claim`, which says that recursive values are of their types, says
// it only of ones that are known to be (recKept): with `call`, of the
// arguments that its callee's parameters stand for.
bool Encoder::recsKept(Value claim, mlir::func::CallOp call) {
  llvm::SmallVector<Value> work{claim};
  llvm::DenseSet<Value> seen;
  bool found = false;
  while (!work.empty()) {
    Value x = work.pop_back_val();
    mlir::Operation *op = x.getDefiningOp();
    if (!op || !seen.insert(x).second)
      continue;
    bool kept = true;
    op->walk([&](mlir::Operation *in) {
      if (!mlir::isa<RecTagOp, RecPayloadOp>(in))
        return;
      found = true;
      Value v = in->getOperand(0);
      while (auto p = v.getDefiningOp<RecPayloadOp>())
        v = p.getInput();
      if (auto arg = mlir::dyn_cast<mlir::BlockArgument>(v);
          arg && call &&
          mlir::isa<mlir::func::FuncOp>(arg.getOwner()->getParentOp()))
        v = call.getOperand(arg.getArgNumber());
      kept &= recKept(v);
    });
    if (!kept)
      return false;
    op->walk([&](mlir::Operation *in) {
      work.append(in->operand_begin(), in->operand_end());
    });
  }
  return found;
}

IntType Encoder::indexRange() {
  return IntType::get(ctx_, APInt(kBoundWidth, 0),
                      APInt::getMaxValue(64).zext(kBoundWidth));
}

// A parameter's name, as the source spells it.
std::string Encoder::argName(unsigned index) {
  mlir::BlockArgument arg = fn_.getArgument(index);
  if (auto n = mlir::dyn_cast<mlir::NameLoc>(arg.getLoc()))
    return n.getName().str();
  return cat("arg", index);
}

void Encoder::declareParam(mlir::BlockArgument arg, unsigned index) {
  std::string name = cat("arg", index);
  if (auto n = mlir::dyn_cast<mlir::NameLoc>(arg.getLoc()))
    name = n.getName().str();
  Type t = arg.getType();
  if (mlir::isa<ArrayType, SliceType>(t)) {
    Type sort = sortOf(t);
    if (!sort)
      return;
    arrays_[arg] = declare(sort, "");
    symbolsOf(index).value = declaredName(arrays_[arg]);
    if (fn_.getArgAttr(index, "pia.public"))
      bothRuns_.insert(arrays_[arg]);
    // An `out` buffer holds nothing yet: every element is empty
    // (ADR 0048, section 6).
    if (holdsSlices(t))
      innerLengths_[arg] =
          isWritable(arg) && !hasModifier(index, "inout")
              ? emptyLengths()
              : declare(mlir::smt::ArrayType::get(ctx_, bvType(), bvType()),
                        cat("lens ", name));
    if (holdsSlices(t))
      symbolsOf(index).lengths = declaredName(innerLengths_[arg]);
    auto shared = fn_.getArgAttrOfType<mlir::IntegerAttr>(
        index, PiaDialect::getLengthOfAttrName());
    if (auto a = mlir::dyn_cast<ArrayType>(t)) {
      lengths_[arg] = bv(APInt(64, a.getLength()));
    } else if (shared) {
      // A field buffer of a slice of records: the record slice has one
      // length, which every field shares. Read it by value first: the
      // insert below can grow the map and free the bucket a reference
      // would point into (#1191).
      Value len = lengths_.lookup(fn_.getArgument(shared.getInt()));
      lengths_[arg] = len;
      symbolsOf(index).length = declaredName(len);
    } else {
      Value len = declare(bvType(), cat("len ", name));
      assertTerm(inRange(len, indexRange()));
      lengths_[arg] = len;
      symbolsOf(index).length = declaredName(len);
      bothRuns_.insert(len);
    }
    return;
  }
  if (auto v = havocFor(arg, name)) {
    env_[arg] = *v;
    symbolsOf(index).value = declaredName(*v);
    if (fn_.getArgAttr(index, "pia.public"))
      bothRuns_.insert(*v);
  }
}

// The name `v` is declared with, or "" when it is no declared constant.
std::string Encoder::declaredName(Value v) {
  auto d = v ? v.getDefiningOp<mlir::smt::DeclareFunOp>()
             : mlir::smt::DeclareFunOp();
  return d && d.getNamePrefix() ? d.getNamePrefix()->str() : "";
}

ParamSymbols &Encoder::symbolsOf(unsigned index) {
  if (params_.size() <= index)
    params_.resize(index + 1);
  return params_[index];
}

// Whether `t` is a buffer whose elements are slices (ADR 0048).
bool Encoder::holdsSlices(Type t) {
  if (auto s = mlir::dyn_cast<SliceType>(t))
    return mlir::isa<SliceType>(s.getElementType());
  if (auto a = mlir::dyn_cast<ArrayType>(t))
    return mlir::isa<SliceType>(a.getElementType());
  return false;
}

// Element `at` of a buffer of slices. When the buffer was last written at
// the same index, the element is the slice written there, the same term:
// a call's ensures about a piece of `d.[s]`, `d.[s].[o .. o + 8]`, is
// then about the piece a later `d.[s]` reads, not an equal-element copy
// a spec function could tell apart (#1156).
Value Encoder::selectElement(Type sort, Value arr, Value at) {
  if (auto st = arr.getDefiningOp<mlir::smt::ArrayStoreOp>())
    if (sameTerm(st.getIndex(), at))
      return st.getValue();
  return create<mlir::smt::ArraySelectOp>(sort, arr, at);
}

// Sets a root buffer's contents. When it is a slice loaded from a buffer
// of slices, the write goes back into that buffer's element, and every
// other slice loaded from the buffer is read again from it.
void Encoder::setArray(Value root, Value arr) {
  writeArray(root, arr);
  aliasWritten(root);
}

// setArray, but for the buffers that may be `root` under another value.
void Encoder::writeArray(Value root, Value arr) {
  arrays_[root] = arr;
  heldWritten_.insert(root);
  for (Value child = root;;) {
    auto it = parent_.find(child);
    if (it == parent_.end())
      break;
    auto [p, at] = it->second;
    Value parr = arrays_.lookup(p);
    Value carr = arrays_.lookup(child);
    if (!parr || !carr)
      break;
    parr = create<mlir::smt::ArrayStoreOp>(parr.getType(), parr, at, carr);
    arrays_[p] = parr;
    refreshChildren(p, child);
    refreshAliases(p, Value());
    child = p;
  }
  refreshChildren(root, Value());
  // A write that does not say where it fell leaves a byte buffer's faces,
  // or a face's bytes, unknown (ADR 0130); stores and calls say where.
  if (!preciseWrite_)
    forgetFacesOf(root);
}

// The slices loaded from the buffer of slices `p`, but `except`, read
// again from its contents.
void Encoder::refreshChildren(Value p, Value except) {
  auto it = children_.find(p);
  if (it == children_.end())
    return;
  Value parr = arrays_.lookup(p);
  if (!parr)
    return;
  for (Value c : it->second) {
    if (c == except)
      continue;
    Value at = parent_.lookup(c).second;
    auto at2 = mlir::cast<mlir::smt::ArrayType>(parr.getType());
    arrays_[c] = selectElement(at2.getRangeType(), parr, at);
    refreshChildren(c, Value());
    refreshAliases(c, Value());
  }
}

// Whether what `u` computes is read only by an `old`, as the load in
// `old (xs.[i])` is: it then reads memory as it was on entry.
// Kept for each op: what it computes may reach a user along many paths.
bool Encoder::onlyInOld(Operation *u, unsigned depth) {
  if (mlir::isa<contract::OldOp>(u))
    return true;
  if (depth > 256)
    return false;
  if (auto it = onlyInOld_.find(u); it != onlyInOld_.end())
    return it->second;
  bool only = usersOnlyInOld(u, depth);
  onlyInOld_[u] = only;
  return only;
}

bool Encoder::usersOnlyInOld(Operation *u, unsigned depth) {
  if (auto call = mlir::dyn_cast<mlir::func::CallOp>(u)) {
    for (unsigned i = 0; i < call.getNumOperands(); ++i)
      if (callWrites(call, i))
        return false;
  } else if (u->hasTrait<mlir::OpTrait::IsTerminator>()) {
    u = u->getParentOp();
    if (mlir::isa<mlir::func::FuncOp>(u))
      return false;
  } else if (!mlir::isa<LoadOp, SliceOp>(u) && !mlir::isMemoryEffectFree(u)) {
    return false;
  }
  return !u->use_empty() && llvm::all_of(u->getUsers(), [&](Operation *user) {
    return onlyInOld(user, depth + 1);
  });
}

// The uses of this function's buffers that read or write their storage.
// Its length never changes, and `old` reads it as it was.
ModuleScan::BufferUses &Encoder::bufferUses() {
  if (bufferUses_)
    return *bufferUses_;
  std::lock_guard<std::mutex> lock(scan_.usesMutex);
  std::unique_ptr<ModuleScan::BufferUses> &found =
      scan_.uses[fn_.getOperation()];
  if (!found) {
    found = std::make_unique<ModuleScan::BufferUses>(fn_);
    auto isBuffer = [](Value v) {
      return mlir::isa<ArrayType, SliceType>(v.getType());
    };
    llvm::SmallVector<Value> todo;
    auto add = [&](mlir::ValueRange values) {
      llvm::copy_if(values, std::back_inserter(todo), isBuffer);
    };
    fn_->walk([&](Operation *op) {
      add(op->getResults());
      for (mlir::Region &region : op->getRegions())
        for (mlir::Block &block : region)
          add(block.getArguments());
    });
    while (!todo.empty()) {
      Value v = todo.pop_back_val();
      if (!found->buffers.insert(v).second)
        continue;
      for (Operation *u : v.getUsers()) {
        if (mlir::isa<LenOp>(u) || u->hasAttr("pia.lent") || onlyInOld(u))
          continue;
        ModuleScan::BufferUse use{v, u, {}};
        auto make = [&](mlir::ValueRange values, bool any = false) {
          llvm::copy_if(values, std::back_inserter(use.makes),
                        [&](Value r) { return any || isBuffer(r); });
        };
        if (u->hasTrait<mlir::OpTrait::IsTerminator>()) {
          if (!mlir::isa<mlir::func::FuncOp>(u->getParentOp()))
            make(u->getParentOp()->getResults());
        } else {
          for (mlir::Region &region : u->getRegions())
            for (mlir::Block &block : region)
              make(block.getArguments());
          make(u->getResults(), mlir::isa<AddressOp, FromIndexOp>(u));
        }
        todo.append(use.makes.begin(), use.makes.end());
        found->uses.push_back(std::move(use));
      }
    }
    llvm::stable_sort(found->uses, [&](const ModuleScan::BufferUse &a,
                                       const ModuleScan::BufferUse &b) {
      return found->order.before(a.user, b.user);
    });
  }
  bufferUses_ = found.get();
  return *bufferUses_;
}

// Whether the storage of `b` may be read or written once `at` has run,
// or in `at` when it is a loop, other than through `at`'s own results.
bool Encoder::usedAfter(Value b, Operation *at) {
  ModuleScan::BufferUses &code = bufferUses();
  if (!code.buffers.contains(b))
    return true;
  // The outermost loop around `at` that `b` comes from outside of: all of
  // it may run again after `at`, in a later iteration.
  Operation *again = nullptr;
  for (Operation *p = at->getParentOp();
       p && !mlir::isa<mlir::func::FuncOp>(p) &&
       !p->isAncestor(b.getParentBlock()->getParentOp());
       p = p->getParentOp())
    if (mlir::isa<mlir::scf::ForOp, mlir::scf::WhileOp>(p))
      again = p;
  {
    std::lock_guard<std::mutex> lock(code.mutex);
    if (auto it = code.live.find({at, again}); it != code.live.end())
      return it->second.contains(b);
  }
  llvm::DenseSet<Value> live = liveAfter(code, at, again);
  std::lock_guard<std::mutex> lock(code.mutex);
  return code.live.try_emplace({at, again}, std::move(live))
      .first->second.contains(b);
}

// The buffers in use after `at`, of those from outside the loop `again`.
llvm::DenseSet<Value> Encoder::liveAfter(const ModuleScan::BufferUses &code,
                                         Operation *at, Operation *again) {
  const ModuleScan::CodeOrder &order = code.order;
  bool loop = mlir::isa<mlir::scf::ForOp, mlir::scf::WhileOp>(at);
  auto runsAgain = [&](Operation *u) {
    return again && order.encloses(again, u);
  };
  // Whether `u`, which is not in `at`, may run after it.
  auto runsAfter = [&](Operation *u) {
    if (runsAgain(u))
      return true;
    if (order.before(u, at))
      return false;
    Operation *a = at;
    while (!order.inBlockOf(a, u))
      a = a->getParentOp();
    // `a` is around `at` in the innermost block around both. If it is
    // around `u` too, they are in two of its regions, and only one branch
    // of an `if` runs.
    return !mlir::isa<mlir::scf::IfOp>(a) || !order.encloses(a, u);
  };
  // Whether `u` ends the branch of an `if` that is not taken when `at`
  // runs, in the other one.
  auto otherBranch = [&](Operation *u) {
    Operation *ifOp = u->getParentOp();
    return u->hasTrait<mlir::OpTrait::IsTerminator>() &&
           mlir::isa<mlir::scf::IfOp>(ifOp) && ifOp != at &&
           order.encloses(ifOp, at) && !order.inBlockOf(u, at) && !runsAgain(u);
  };
  llvm::DenseSet<Value> live;
  // What is made of a buffer mostly comes after it, so that few passes
  // from the end find them all.
  for (bool more = true; more;) {
    more = false;
    for (const ModuleScan::BufferUse &use : llvm::reverse(code.uses)) {
      Operation *u = use.user;
      if (u == at || live.contains(use.buffer))
        continue;
      bool used = order.encloses(at, u) ? loop : runsAfter(u);
      if (!used && !(u->hasTrait<mlir::OpTrait::IsTerminator>() &&
                     u->getParentOp() == at))
        used = llvm::any_of(use.makes,
                            [&](Value v) { return live.contains(v); }) &&
               !otherBranch(u);
      if (used) {
        live.insert(use.buffer);
        more = true;
      }
    }
  }
  return live;
}

} // namespace pia::verify
