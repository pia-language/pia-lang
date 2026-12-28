#include "codegen/SecretCheck.h"

#include <map>
#include <set>

#include "codegen/Stages.h"
#include "dialect/PiaDialect.h"
#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/Dialect/LLVMIR/LLVMDialect.h"
#include "mlir/IR/Dominance.h"
#include "mlir/Transforms/DialectConversion.h"
#include "support/Cat.h"
#include "llvm/ADT/BitVector.h"
#include "llvm/ADT/PostOrderIterator.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/CodeGen/MachineFrameInfo.h"
#include "llvm/CodeGen/MachineFunctionPass.h"
#include "llvm/CodeGen/MachineInstr.h"
#include "llvm/CodeGen/PseudoSourceValue.h"
#include "llvm/CodeGen/TargetInstrInfo.h"
#include "llvm/CodeGen/TargetLowering.h"
#include "llvm/CodeGen/TargetRegisterInfo.h"
#include "llvm/CodeGen/TargetSubtargetInfo.h"
#include "llvm/IR/DebugInfoMetadata.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/InlineAsm.h"
#include "llvm/IR/InstIterator.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/VFABIDemangler.h"
#include "llvm/Passes/PassBuilder.h"
#include "llvm/Target/TargetMachine.h"
#include "llvm/Transforms/InstCombine/InstCombine.h"
#include "llvm/Transforms/Scalar/EarlyCSE.h"
#include "llvm/Transforms/Utils/ModuleUtils.h"

namespace pia::codegen {

using mlir::Value;

static constexpr llvm::StringLiteral kSecret = "pia.secret.";
static constexpr llvm::StringLiteral kPublic = "pia.public.";
static constexpr llvm::StringLiteral kSecretAsm = "/* pia.secret */";
static constexpr llvm::StringLiteral kPublicAsm = "/* pia.public */";

// --- in MLIR --------------------------------------------------------------

void placeSecretMarks(mlir::ModuleOp module) {
  module.walk([](mlir::func::FuncOp f) {
    llvm::SmallVector<MarkOp> marks;
    f.walk([&](MarkOp m) { marks.push_back(m); });
    if (marks.empty())
      return;
    mlir::DominanceInfo dom(f);
    // In order, so that a later mark of a value is of the marked one.
    for (MarkOp m : marks) {
      mlir::OpBuilder b(m);
      for (Value v : llvm::to_vector(m.getValues())) {
        mlir::Type t = v.getType();
        if (!mlir::isa<IntType, mlir::FloatType>(t) && !t.isInteger(1))
          continue;
        Value to = make<MarkedOp>(b, m.getLoc(), v, m.getReleased());
        v.replaceUsesWithIf(to, [&](mlir::OpOperand &use) {
          mlir::Operation *user = use.getOwner();
          return user != to.getDefiningOp() && user != m &&
                 dom.properlyDominates(m, user);
        });
      }
      m.erase();
    }
  });
}

namespace {

std::string typeSuffix(mlir::Type t) {
  std::string s;
  llvm::raw_string_ostream(s) << t; // i8, f32
  return s;
}

struct MarkedLowering : mlir::OpConversionPattern<MarkedOp> {
  using OpConversionPattern::OpConversionPattern;
  llvm::LogicalResult
  matchAndRewrite(MarkedOp op, OpAdaptor adaptor,
                  mlir::ConversionPatternRewriter &rw) const override {
    mlir::Type t = adaptor.getInput().getType();
    if (!t.isSignlessInteger() && !mlir::isa<mlir::FloatType>(t))
      return mlir::failure();
    auto module = op->getParentOfType<mlir::ModuleOp>();
    std::string name =
        cat((op.getReleased() ? kPublic : kSecret).str(), typeSuffix(t));
    auto type = mlir::LLVM::LLVMFunctionType::get(t, {t});
    if (!module.lookupSymbol(name)) {
      mlir::OpBuilder::InsertionGuard guard(rw);
      rw.setInsertionPointToEnd(module.getBody());
      make<mlir::LLVM::LLVMFuncOp>(rw, op.getLoc(), name, type);
    }
    rw.replaceOpWithNewOp<mlir::LLVM::CallOp>(
        op, type, mlir::FlatSymbolRefAttr::get(rw.getStringAttr(name)),
        mlir::ValueRange{adaptor.getInput()});
    return mlir::success();
  }
};

} // namespace

void addMarkedPatterns(mlir::TypeConverter &types,
                       mlir::RewritePatternSet &patterns) {
  patterns.add<MarkedLowering>(types, patterns.getContext());
}

// --- in LLVM IR -----------------------------------------------------------

static bool isSecretMark(const llvm::Function &f) {
  return f.isDeclaration() && f.getName().starts_with(kSecret);
}

static bool isPublicMark(const llvm::Function &f) {
  return f.isDeclaration() && f.getName().starts_with(kPublic);
}

// The marked value, if `v` is a call of a mark.
static llvm::CallInst *markCall(llvm::Value *v, bool secret) {
  auto *call = llvm::dyn_cast<llvm::CallInst>(v);
  llvm::Function *f = call ? call->getCalledFunction() : nullptr;
  return f && (secret ? isSecretMark(*f) : isPublicMark(*f)) ? call : nullptr;
}

bool hasSecretMarks(const llvm::Module &m) {
  return llvm::any_of(m, [](const llvm::Function &f) {
    return (isSecretMark(f) || isPublicMark(f)) && !f.use_empty();
  });
}

void declareSecretMarks(llvm::Module &m) {
  llvm::SmallVector<llvm::Function *> marks;
  for (llvm::Function &f : m)
    if (isSecretMark(f) || isPublicMark(f))
      marks.push_back(&f);
  llvm::SmallVector<llvm::GlobalValue *> kept;
  for (llvm::Function *f : marks) {
    auto pure = [](llvm::Function *g) {
      g->setMemoryEffects(llvm::MemoryEffects::none());
      g->setDoesNotThrow();
      g->setWillReturn();
      g->addFnAttr(llvm::Attribute::NoSync);
      g->addFnAttr(llvm::Attribute::NoFree);
      g->addFnAttr(llvm::Attribute::Speculatable);
    };
    pure(f);
    // A loop of marks is vectorised by calling the same mark of a vector.
    llvm::Type *t = f->getReturnType();
    llvm::SmallVector<std::string> variants;
    for (unsigned n : {2, 4, 8, 16, 32, 64}) {
      if (n * std::max(8u, t->getScalarSizeInBits()) > 512)
        break;
      auto *v = llvm::FixedVectorType::get(t, n);
      auto [prefix, type] = f->getName().rsplit('.');
      std::string name = cat(prefix.str(), ".v", std::to_string(n), type.str());
      auto *g = llvm::cast<llvm::Function>(
          m.getOrInsertFunction(name, llvm::FunctionType::get(v, {v}, false))
              .getCallee());
      pure(g);
      kept.push_back(g);
      variants.push_back(cat("_ZGV_LLVM_N", std::to_string(n), "v_",
                             f->getName().str(), "(", name, ")"));
    }
    for (llvm::User *u : f->users())
      if (auto *call = llvm::dyn_cast<llvm::CallInst>(u))
        llvm::VFABI::setVectorVariantNames(call, variants);
  }
  // Until settleSecretMarks: a loop may still be vectorised at the link.
  llvm::appendToCompilerUsed(m, kept);
}

// Whether each value is known to be made from what a mark gave, so that the
// check follows it with no mark of its own.
static llvm::DenseSet<llvm::Value *> knownSecret(llvm::Function &f) {
  llvm::DenseSet<llvm::Value *> known;
  auto carries = [](llvm::Instruction &i) {
    return llvm::isa<llvm::BinaryOperator, llvm::UnaryOperator, llvm::CastInst,
                     llvm::CmpInst, llvm::FreezeInst>(i);
  };
  // Either side of these may be the value, as whichever moved it in.
  auto chooses = [](llvm::Instruction &i) {
    return llvm::isa<llvm::PHINode, llvm::SelectInst, llvm::ShuffleVectorInst,
                     llvm::InsertElementInst, llvm::ExtractElementInst>(i);
  };
  for (llvm::Instruction &i : llvm::instructions(f))
    if (markCall(&i, true) || carries(i) || chooses(i))
      known.insert(&i);
  // To the largest set in which each follows from the others, around loops
  // too.
  for (bool changed = true; changed;) {
    changed = false;
    for (llvm::Instruction &i : llvm::instructions(f)) {
      if (!known.contains(&i) || markCall(&i, true))
        continue;
      auto holds = [&](llvm::Value *v) { return known.contains(v); };
      auto unset = [&](llvm::Value *v) {
        return holds(v) || llvm::isa<llvm::UndefValue>(v);
      };
      bool ok = false;
      if (carries(i))
        ok = llvm::any_of(i.operand_values(), holds);
      else if (auto *phi = llvm::dyn_cast<llvm::PHINode>(&i))
        ok = llvm::all_of(phi->incoming_values(), holds);
      else if (auto *s = llvm::dyn_cast<llvm::SelectInst>(&i))
        ok = holds(s->getTrueValue()) && holds(s->getFalseValue());
      else if (llvm::isa<llvm::ExtractElementInst>(i))
        ok = holds(i.getOperand(0));
      else
        ok = unset(i.getOperand(0)) && unset(i.getOperand(1)) &&
             (holds(i.getOperand(0)) || holds(i.getOperand(1)));
      if (!ok) {
        known.erase(&i);
        changed = true;
      }
    }
  }
  return known;
}

// `v` through the empty piece of assembly `text`, in registers.
static llvm::Value *through(llvm::IRBuilder<> &b, llvm::Value *v,
                            llvm::StringRef text, bool aarch64) {
  auto pass = [&](llvm::Value *x, llvm::StringRef reg) {
    auto *type = llvm::FunctionType::get(x->getType(), {x->getType()}, false);
    auto *a = llvm::InlineAsm::get(type, text, cat("=", reg.str(), ",0"),
                                   /*hasSideEffects=*/false);
    auto *call = b.CreateCall(type, a, {x});
    call->setDoesNotThrow();
    call->setMemoryEffects(llvm::MemoryEffects::none());
    return call;
  };
  llvm::Type *t = v->getType();
  const char *vector = aarch64 ? "w" : "x";
  if (t->isIntegerTy(1))
    return b.CreateTrunc(pass(b.CreateZExt(v, b.getInt32Ty()), "r"), t);
  if (!t->isVectorTy())
    return pass(v, t->isIntegerTy() ? "r" : vector);
  auto *whole = llvm::cast<llvm::FixedVectorType>(t);
  if (whole->getScalarSizeInBits() == 1) {
    auto *bytes = llvm::FixedVectorType::get(b.getInt8Ty(), whole);
    return b.CreateTrunc(through(b, b.CreateZExt(v, bytes), text, aarch64), t);
  }
  // 128 bits at a time, which every target has a register for.
  unsigned n = whole->getNumElements();
  unsigned lanes = 128 / whole->getScalarSizeInBits();
  auto *part = llvm::FixedVectorType::get(b.getInt64Ty(), 2);
  llvm::Value *out = llvm::PoisonValue::get(t);
  for (unsigned at = 0; at < n; at += lanes) {
    llvm::SmallVector<int> take, put;
    for (unsigned k = 0; k < lanes; ++k)
      take.push_back(at + k < n ? int(at + k) : -1);
    llvm::Value *x = b.CreateShuffleVector(v, take);
    llvm::Type *own = x->getType();
    x = b.CreateBitCast(pass(b.CreateBitCast(x, part), vector), own);
    for (unsigned k = 0; k < n; ++k)
      put.push_back(k < lanes ? int(k) : -1);
    llvm::Value *wide = b.CreateShuffleVector(x, put);
    for (unsigned k = 0; k < n; ++k)
      put[k] = k >= at && k < at + lanes ? int(n + k - at) : int(k);
    out = b.CreateShuffleVector(out, wide, put);
  }
  return out;
}

void settleSecretMarks(llvm::Module &m, llvm::TargetMachine &tm,
                       bool optimise) {
  llvm::removeFromUsedLists(m, [](llvm::Constant *c) {
    auto *f = llvm::dyn_cast<llvm::Function>(c->stripPointerCasts());
    return f && (isSecretMark(*f) || isPublicMark(*f));
  });
  const bool aarch64 = tm.getTargetTriple().isAArch64();
  std::vector<llvm::Function *> touched;
  for (llvm::Function &f : m) {
    llvm::SmallVector<llvm::CallInst *> marks;
    for (llvm::Instruction &i : llvm::instructions(f))
      if (markCall(&i, true) || markCall(&i, false))
        marks.push_back(llvm::cast<llvm::CallInst>(&i));
    if (marks.empty())
      continue;
    touched.push_back(&f);
    llvm::DenseSet<llvm::Value *> known = knownSecret(f);
    for (llvm::CallInst *call : marks) {
      llvm::Value *v = call->getArgOperand(0);
      bool secret = markCall(call, true) != nullptr;
      if (!secret || !known.contains(v)) {
        llvm::IRBuilder<> b(call);
        v = through(b, v, secret ? kSecretAsm : kPublicAsm, aarch64);
      }
      call->replaceAllUsesWith(v);
      // A later mark of this one's value asks about what replaced it.
      if (secret)
        known.insert(v);
      known.erase(call);
      call->eraseFromParent();
    }
  }
  llvm::SmallVector<llvm::Function *> gone;
  for (llvm::Function &f : m)
    if ((isSecretMark(f) || isPublicMark(f)) && f.use_empty())
      gone.push_back(&f);
  for (llvm::Function *f : gone)
    f->eraseFromParent();
  if (!optimise || touched.empty())
    return;
  // The marks hid each operation from the next.
  llvm::LoopAnalysisManager lam;
  llvm::FunctionAnalysisManager fam;
  llvm::CGSCCAnalysisManager cgam;
  llvm::ModuleAnalysisManager mam;
  llvm::PassBuilder pb(m.getContext(), &tm);
  pb.registerModuleAnalyses(mam);
  pb.registerCGSCCAnalyses(cgam);
  pb.registerFunctionAnalyses(fam);
  pb.registerLoopAnalyses(lam);
  pb.crossRegisterProxies(lam, fam, cgam, mam);
  llvm::FunctionPassManager fpm;
  fpm.addPass(llvm::EarlyCSEPass(/*UseMemorySSA=*/true));
  fpm.addPass(llvm::InstCombinePass());
  for (llvm::Function *f : touched)
    fpm.run(*f, fam);
}

// --- in machine code ------------------------------------------------------

namespace {

// `Bad.find` for `__pia$Bad$find`, a function's own code, and `pia$Bad$find`,
// what other languages call it by.
std::string shownName(llvm::StringRef symbol) {
  symbol.consume_front("__");
  if (!symbol.consume_front("pia$"))
    symbol.consume_front("pia_");
  std::string name = symbol.str();
  llvm::replace(name, '$', '.');
  return name;
}

// What may hold a secret at a point: register units, and the stack slots the
// code generator keeps values in. One the program made, an alloca, is read
// through a mark like any memory.
struct Holding {
  llvm::BitVector units;
  std::set<int> slots;

  bool join(const Holding &o) {
    bool changed = o.units.test(units);
    units |= o.units;
    for (int s : o.slots)
      changed |= slots.insert(s).second;
    return changed;
  }
};

class SecretCheck : public llvm::MachineFunctionPass {
public:
  // LLVM finds a pass by the address of its ID.
  static char ID; // NOLINT(readability-identifier-naming)
  explicit SecretCheck(std::string &error)
      : llvm::MachineFunctionPass(ID), error_(error) {}

  llvm::StringRef getPassName() const override { return "Pia secrets"; }

  void getAnalysisUsage(llvm::AnalysisUsage &au) const override {
    au.setPreservesAll();
    llvm::MachineFunctionPass::getAnalysisUsage(au);
  }

  bool runOnMachineFunction(llvm::MachineFunction &mf) override {
    bool any = false;
    for (const llvm::MachineBasicBlock &bb : mf)
      for (const llvm::MachineInstr &mi : bb.instrs())
        any |= mi.isInlineAsm() && asmText(mi) == kSecretAsm;
    if (!any)
      return false;
    mf_ = &mf;
    tri_ = mf.getSubtarget().getRegisterInfo();
    tii_ = mf.getSubtarget().getInstrInfo();
    x86_ = mf.getTarget().getTargetTriple().isX86();
    sp_ = mf.getSubtarget()
              .getTargetLowering()
              ->getStackPointerRegisterToSaveRestore();
    Holding none;
    none.units.resize(tri_->getNumRegUnits());
    std::map<const llvm::MachineBasicBlock *, Holding> in;
    for (const llvm::MachineBasicBlock &bb : mf)
      in.emplace(&bb, none);
    llvm::ReversePostOrderTraversal<const llvm::MachineFunction *> order(&mf);
    for (bool changed = true; changed;) {
      changed = false;
      for (const llvm::MachineBasicBlock *bb : order) {
        Holding h = in.at(bb);
        for (const llvm::MachineInstr &mi : bb->instrs())
          step(h, mi);
        for (const llvm::MachineBasicBlock *next : bb->successors())
          changed |= in.at(next).join(h);
      }
    }
    for (const llvm::MachineBasicBlock *bb : order) {
      Holding h = in.at(bb);
      for (const llvm::MachineInstr &mi : bb->instrs()) {
        if (std::string why = tells(h, mi); !why.empty())
          report(mi, why);
        step(h, mi);
      }
    }
    return false;
  }

private:
  static llvm::StringRef asmText(const llvm::MachineInstr &mi) {
    return mi.getOperand(0).getSymbolName();
  }

  bool holds(const Holding &h, llvm::Register r) const {
    return llvm::any_of(tri_->regunits(r.asMCReg()), [&](auto u) {
      return h.units.test(static_cast<unsigned>(u));
    });
  }

  bool holds(const Holding &h, const llvm::MachineOperand &o) const {
    return o.isReg() && o.getReg() && !o.isUndef() && o.readsReg() &&
           holds(h, o.getReg());
  }

  // The stack slot of the code generator's own that `o` is an access of.
  static std::optional<int> slotOf(const llvm::MachineMemOperand *o) {
    auto *fixed = llvm::dyn_cast_or_null<llvm::FixedStackPseudoSourceValue>(
        o->getPseudoValue());
    return fixed ? std::optional<int>(fixed->getFrameIndex()) : std::nullopt;
  }

  // The operands of `mi` that make the address of the memory it reads or
  // writes, or that say how much.
  llvm::SmallVector<const llvm::MachineOperand *>
  addressOf(const llvm::MachineInstr &mi) const {
    llvm::SmallVector<const llvm::MachineOperand *> out;
    if (!mi.mayLoadOrStore() || mi.isCall() || mi.isReturn() ||
        mi.isInlineAsm())
      return out;
    const llvm::MCInstrDesc &d = mi.getDesc();
    llvm::StringRef name = tii_->getName(mi.getOpcode());
    if (x86_) {
      bool named = false;
      for (unsigned i = 0; i < d.getNumOperands(); ++i)
        if (d.operands()[i].OperandType == llvm::MCOI::OPERAND_MEMORY) {
          named = true;
          if (mi.getOperand(i).isReg() && !mi.getOperand(i).isDef())
            out.push_back(&mi.getOperand(i));
        }
      // Which elements a masked access touches is where it goes.
      const bool masked = name.contains("MASKMOV");
      bool found = false;
      for (unsigned i = 0; i < d.getNumOperands(); ++i) {
        const llvm::MachineOperand &o = mi.getOperand(i);
        if (!o.isReg() || o.isDef() || !o.getReg() ||
            d.operands()[i].OperandType == llvm::MCOI::OPERAND_MEMORY)
          continue;
        if (isMask(o.getReg()) || (masked && !found))
          out.push_back(&o);
        found = true;
      }
      // A string instruction's pointers and count are in fixed registers.
      if (!named && !name.starts_with("PUSH") && !name.starts_with("POP"))
        for (const llvm::MachineOperand &o : mi.implicit_operands())
          if (o.isReg() && o.isUse())
            out.push_back(&o);
      return out;
    }
    // On arm64 a store names what it stores first, then where. A load's
    // general registers are all its address, and so are those of an
    // instruction that copies or sets memory.
    unsigned data = 0;
    if (mi.mayStore()) {
      if (name.starts_with("STP") || name.starts_with("STNP") ||
          name.starts_with("CASP"))
        data = 2;
      else if (name.starts_with("CAS"))
        data = 2;
      else if (name.starts_with("ST") || name.starts_with("LD") ||
               name.starts_with("SWP"))
        data = 1;
    }
    for (const llvm::MachineOperand &o : mi.explicit_operands()) {
      if (!o.isReg() || o.isDef() || !o.getReg())
        continue;
      if (data > 0) {
        --data;
        continue;
      }
      // A vector register that a load fills one lane of is no address.
      if (mi.mayStore() || isGeneral(o.getReg()) || isMask(o.getReg()))
        out.push_back(&o);
    }
    return out;
  }

  // Whether `r` is one of AVX-512's mask registers, k0 to k7, or SVE's
  // predicates.
  bool isMask(llvm::Register r) const {
    const llvm::TargetRegisterClass *c = tri_->getMinimalPhysRegClass(r);
    llvm::StringRef name = tri_->getRegClassName(c);
    return x86_ ? name.starts_with("VK")
                : name.starts_with("PPR") || name.starts_with("PNR");
  }

  bool isGeneral(llvm::Register r) const {
    const llvm::TargetRegisterClass *c = tri_->getMinimalPhysRegClass(r);
    return !llvm::StringRef(tri_->getRegClassName(c)).starts_with("FPR") &&
           tri_->getRegSizeInBits(*c) <= 64;
  }

  void set(Holding &h, llvm::Register r, bool secret) const {
    if (r == sp_ || tri_->isSubRegister(sp_, r))
      return;
    for (auto u : tri_->regunits(r.asMCReg())) {
      if (secret)
        h.units.set(static_cast<unsigned>(u));
      else
        h.units.reset(static_cast<unsigned>(u));
    }
  }

  void step(Holding &h, const llvm::MachineInstr &mi) const {
    if (mi.isDebugOrPseudoInstr() || mi.isCFIInstruction())
      return;
    // The caller's registers, saved and put back.
    if (mi.getFlag(llvm::MachineInstr::FrameSetup))
      return;
    if (mi.getFlag(llvm::MachineInstr::FrameDestroy)) {
      for (const llvm::MachineOperand &o : mi.all_defs())
        set(h, o.getReg(), false);
      return;
    }
    if (mi.isCall()) {
      for (const llvm::MachineOperand &o : mi.operands())
        if (o.isRegMask())
          for (unsigned u = 0; u < tri_->getNumRegUnits(); ++u)
            if (h.units.test(u) && clobbers(o.getRegMask(), u))
              h.units.reset(u);
      // What a call gives that is secret is read through a mark.
      for (const llvm::MachineOperand &o : mi.all_defs())
        set(h, o.getReg(), false);
      return;
    }
    if (mi.isInlineAsm() &&
        (asmText(mi) == kSecretAsm || asmText(mi) == kPublicAsm)) {
      for (const llvm::MachineOperand &o : mi.all_defs())
        set(h, o.getReg(), asmText(mi) == kSecretAsm);
      return;
    }
    if (pairOfSlots(h, mi))
      return;
    auto address = addressOf(mi);
    bool data = false, at = false;
    for (const llvm::MachineOperand &o : mi.operands())
      if (o.isReg() && o.isUse() && holds(h, o))
        (llvm::is_contained(address, &o) ? at : data) = true;
    bool loaded = false;
    if (mi.mayLoad()) {
      if (mi.memoperands_empty())
        loaded = !h.slots.empty();
      for (const llvm::MachineMemOperand *m : mi.memoperands())
        if (m->isLoad()) {
          if (std::optional<int> s = slotOf(m))
            loaded |= h.slots.contains(*s);
          else if (auto *p = m->getPseudoValue(); p && p->isStack())
            loaded |= !h.slots.empty();
        }
    }
    if (mi.mayStore())
      for (const llvm::MachineMemOperand *m : mi.memoperands())
        if (m->isStore())
          if (std::optional<int> s = slotOf(m)) {
            if (data || loaded)
              h.slots.insert(*s);
            else if (m->getSize().hasValue() &&
                     int64_t(m->getSize().getValue().getKnownMinValue()) >=
                         mf_->getFrameInfo().getObjectSize(*s))
              h.slots.erase(*s);
          }
    for (const llvm::MachineOperand &o : mi.all_defs()) {
      // An address that the access steps on is made from the address.
      bool stepped = false;
      if (o.isTied() && !o.isImplicit()) {
        const llvm::MachineOperand &from =
            mi.getOperand(mi.findTiedOperandIdx(o.getOperandNo()));
        stepped = llvm::is_contained(address, &from);
      }
      set(h, o.getReg(), stepped ? at : data || at || loaded);
    }
  }

  // arm64 saves two registers next to each other with one instruction, one of
  // which may hold a secret and the other an address: each has its slot.
  bool pairOfSlots(Holding &h, const llvm::MachineInstr &mi) const {
    if (x86_ || mi.getNumMemOperands() != 2)
      return false;
    llvm::StringRef name = tii_->getName(mi.getOpcode());
    if (!(name.starts_with("LDP") || name.starts_with("STP")) ||
        !name.ends_with("i") || name.contains("W_"))
      return false;
    std::optional<int> a = slotOf(mi.memoperands()[0]);
    std::optional<int> b = slotOf(mi.memoperands()[1]);
    if (!a || !b || *a == *b)
      return false;
    const llvm::MachineFrameInfo &mfi = mf_->getFrameInfo();
    if (mfi.getObjectOffset(*a) > mfi.getObjectOffset(*b))
      std::swap(a, b);
    for (auto [i, s] : {std::pair(0u, *a), std::pair(1u, *b)}) {
      const llvm::MachineOperand &o = mi.getOperand(i);
      if (mi.mayLoad())
        set(h, o.getReg(), h.slots.contains(s));
      else if (holds(h, o))
        h.slots.insert(s);
      else
        h.slots.erase(s);
    }
    return true;
  }

  bool clobbers(const uint32_t *mask, unsigned unit) const {
    for (llvm::MCRegUnitRootIterator r(static_cast<llvm::MCRegUnit>(unit),
                                       tri_);
         r.isValid(); ++r)
      if (llvm::MachineOperand::clobbersPhysReg(mask, *r))
        return true;
    return false;
  }

  // What `mi` would tell of a secret by how long it takes, or empty.
  std::string tells(const Holding &h, const llvm::MachineInstr &mi) const {
    if (mi.isDebugOrPseudoInstr() || mi.isInlineAsm())
      return "";
    auto reads = [&](const llvm::MachineOperand &o) {
      return o.isReg() && o.isUse() && holds(h, o);
    };
    if (mi.isCall()) {
      // Where it goes, and whether it is made at all.
      for (const llvm::MachineOperand &o : mi.explicit_operands())
        if (reads(o))
          return "calls an address made from a secret";
      // A routine the code generator calls by itself, such as a division's.
      for (const llvm::MachineOperand &o : mi.operands())
        if (o.isSymbol())
          for (const llvm::MachineOperand &a : mi.implicit_operands())
            if (reads(a))
              return cat("passes a secret to '", o.getSymbolName(),
                         "', whose time is not known");
      return "";
    }
    if (mi.isBranch() && llvm::any_of(mi.operands(), reads))
      return "branches on a secret";
    for (const llvm::MachineOperand *o : addressOf(mi))
      if (holds(h, *o))
        return "uses a secret as an address";
    llvm::StringRef name = tii_->getName(mi.getOpcode());
    name.consume_front("V");
    for (llvm::StringRef slow : {"DIV", "IDIV", "SDIV", "UDIV", "FDIV"})
      if (name.starts_with(slow) && llvm::any_of(mi.operands(), reads))
        return "divides a secret, or by one";
    // A square root is a divider's work too, and some cores run the bit
    // gathering instructions a set bit at a time.
    for (llvm::StringRef slow :
         {"SQRT", "FSQRT", "RSQRT", "PDEP", "PEXT3", "PEXT6"})
      if (name.starts_with(slow) && llvm::any_of(mi.operands(), reads))
        return "gives a secret to an instruction whose time depends on it";
    return "";
  }

  void report(const llvm::MachineInstr &mi, const std::string &why) {
    std::string at;
    if (const llvm::DebugLoc &l = mi.getDebugLoc())
      at = cat(l->getFilename().str(), ":", std::to_string(l->getLine()), ":",
               std::to_string(l->getColumn()), ": ");
    const std::string f = shownName(mf_->getName());
    const std::string text =
        cat(at, "the compiled code of '", f, "' ", why, " (",
            llvm::StringRef(tii_->getName(mi.getOpcode())).lower(),
            "), which its time would tell (ADR 0104)",
            at.empty() ? "; -g gives the line" : "");
    // One of each kind for each function.
    if (llvm::StringRef(error_).contains(cat("'", f, "' ", why)))
      return;
    if (!error_.empty())
      error_ += "\n";
    error_ += text;
  }

  std::string &error_;
  const llvm::MachineFunction *mf_ = nullptr;
  const llvm::TargetRegisterInfo *tri_ = nullptr;
  const llvm::TargetInstrInfo *tii_ = nullptr;
  bool x86_ = false;
  llvm::Register sp_;
};

char SecretCheck::ID = 0;

} // namespace

llvm::FunctionPass *createSecretCheckPass(std::string &error) {
  return new SecretCheck(error);
}

} // namespace pia::codegen
