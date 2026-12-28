// The llvm dialect to an optimised LLVM module, and from there to bitcode,
// objects and assembly: `translate`, `linkBitcode` and `emitObject`, and the
// target they compile for.

#include "cert/Certificate.h"
#include "codegen/Backedges.h"
#include "codegen/Codegen.h"
#include "codegen/DebugInfo.h"
#include "codegen/Erase.h"
#include "codegen/HighProducts.h"
#include "codegen/RowReads.h"
#include "codegen/SecretCheck.h"
#include "codegen/Spreads.h"
#include "codegen/StackCheck.h"
#include "codegen/Stages.h"
#include "codegen/TailReturns.h"
#include "codegen/ThreadSlots.h"
#include "gpu/Place.h"

#include <algorithm>
#include <array>
#include <optional>
#include <set>
#include <string>
#include <utility>
#include <vector>

#include "mlir/Dialect/LLVMIR/LLVMDialect.h"
#include "mlir/IR/BuiltinTypes.h"
#include "mlir/Pass/PassManager.h"
#include "mlir/Target/LLVMIR/Export.h"
#include "support/Cat.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/ADT/StringSet.h"
#include "llvm/Analysis/LoopInfo.h"
#include "llvm/Bitcode/BitcodeReader.h"
#include "llvm/Bitcode/BitcodeWriter.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/Dominators.h"
#include "llvm/IR/GlobalVariable.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/InlineAsm.h"
#include "llvm/IR/InstIterator.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/Intrinsics.h"
#include "llvm/IR/LegacyPassManager.h"
#include "llvm/IR/MDBuilder.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/Operator.h"
#include "llvm/IRReader/IRReader.h"
#include "llvm/Linker/Linker.h"
#include "llvm/MC/MCSubtargetInfo.h"
#include "llvm/MC/TargetRegistry.h"
#include "llvm/Passes/OptimizationLevel.h"
#include "llvm/Passes/PassBuilder.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/SHA256.h"
#include "llvm/Support/SourceMgr.h"
#include "llvm/Support/TargetSelect.h"
#include "llvm/Support/raw_ostream.h"
#include "llvm/Target/TargetMachine.h"
#include "llvm/Target/TargetOptions.h"
#include "llvm/TargetParser/Host.h"
#include "llvm/TargetParser/SubtargetFeature.h"
#include "llvm/TargetParser/Triple.h"
#include "llvm/Transforms/IPO/ThinLTOBitcodeWriter.h"
#include "llvm/Transforms/Utils/Cloning.h"
#include "llvm/Transforms/Utils/Local.h"
#include "llvm/Transforms/Utils/ModuleUtils.h"

namespace pia::codegen {

std::string hostCpu() {
  llvm::StringRef name = llvm::sys::getHostCPUName();
  if (name.empty() || name == "generic")
    return Options().cpu;
  return name.str();
}

std::string hostFeatures() {
  llvm::SubtargetFeatures features;
  for (const auto &f : llvm::sys::getHostCPUFeatures())
    features.AddFeature(f.getKey(), f.getValue());
  return features.getString();
}

std::string defaultCpu(const std::string &triple) {
  llvm::Triple t(triple);
  if (t.isAArch64())
    return t.isOSDarwin() ? kAppleSiliconCpu : "generic";
  if (t.getArch() == llvm::Triple::x86_64)
    return kLinuxX86Cpu;
  return "generic";
}

namespace {

// The features x86-64-v3 adds to x86-64-v2, which an x86_64 CPU must have.
constexpr const char *kX86V3Features =
    "+avx2,+bmi,+bmi2,+f16c,+fma,+lzcnt,+movbe";

std::unique_ptr<llvm::TargetMachine> targetMachine(const Options &options,
                                                   std::string &error) {
  static bool initialised = [] {
    llvm::InitializeAllTargetInfos();
    llvm::InitializeAllTargets();
    llvm::InitializeAllTargetMCs();
    llvm::InitializeAllAsmPrinters();
    // `@ordered` is inline assembly, which the integrated assembler parses,
    // as is `.debug_pia_facts` (DebugInfo.cpp), module assembly.
    llvm::InitializeAllAsmParsers();
    return true;
  }();
  (void)initialised;
  llvm::Triple triple(options.triple);
  const llvm::Target *target =
      llvm::TargetRegistry::lookupTarget(triple, error);
  if (!target)
    return nullptr;
  // -O3, the default, is the backend's aggressive level too: more
  // scheduling and register allocation effort for faster code (Dean,
  // 2026-11-30).
  llvm::CodeGenOptLevel level =
      options.optLevel == 0   ? llvm::CodeGenOptLevel::None
      : options.optLevel >= 3 ? llvm::CodeGenOptLevel::Aggressive
                              : llvm::CodeGenOptLevel::Default;
  // Floats are strict IEEE 754 by default (ADR 0004, ADR 0012). LLVM fuses
  // a multiply and an add into an FMA only when both carry the `contract`
  // fast-math flag, which IRGen never sets, and it never flushes
  // subnormals unless a function asks for it.
  // A CPU the backend does not know would only be a warning from LLVM,
  // which then builds for a target with no features: on AArch64 that has
  // no FP or SIMD, so every float operation becomes a soft-float call
  // (#882). Asking a subtarget with no CPU named does not warn.
  std::unique_ptr<llvm::MCSubtargetInfo> probe(
      target->createMCSubtargetInfo(triple, "", ""));
  if (probe && !probe->isCPUStringValid(options.cpu)) {
    error = cat("'", options.cpu, "' is not a CPU of ", options.triple,
                " (name one with --cpu, or leave --cpu out for the target's "
                "default, ",
                defaultCpu(options.triple), ")");
    return nullptr;
  }
  std::unique_ptr<llvm::TargetMachine> tm(target->createTargetMachine(
      triple, options.cpu, options.features, llvm::TargetOptions(),
      llvm::Reloc::PIC_, std::nullopt, level));
  if (!tm) {
    error = cat("cannot create a target machine for ", options.triple);
    return nullptr;
  }
  // x86-64-v3 is the oldest x86_64 CPU Pia supports (ADR 0049): the
  // vectoriser and the cost model assume AVX2, so code for an older CPU
  // would be slower than promised, or would not run on the machine it was
  // compiled for.
  if (triple.getArch() == llvm::Triple::x86_64 &&
      !tm->getMCSubtargetInfo().checkFeatures(kX86V3Features)) {
    error = cat("the x86_64 CPU '", options.cpu,
                "' is older than x86-64-v3, the oldest Pia supports (it needs "
                "AVX2, BMI1, BMI2, F16C, FMA, LZCNT and MOVBE)");
    return nullptr;
  }
  return tm;
}

} // namespace

std::string witnessSymbol(const std::string &module, const std::string &iface,
                          llvm::StringRef text) {
  std::array<uint8_t, 32> hash = llvm::SHA256::hash(
      llvm::ArrayRef<uint8_t>(text.bytes_begin(), text.bytes_end()));
  // RFC 4648 base32 of the first 16 bytes, lowercase, without padding.
  static constexpr char kAlphabet[] = "abcdefghijklmnopqrstuvwxyz234567";
  std::string code;
  unsigned buffer = 0, bits = 0;
  for (size_t i = 0; i < 16; ++i) {
    buffer = (buffer << 8) | hash[i];
    bits += 8;
    for (; bits >= 5; bits -= 5)
      code += kAlphabet[(buffer >> (bits - 5)) & 31];
  }
  if (bits > 0)
    code += kAlphabet[(buffer << (5 - bits)) & 31];
  // Dots become '$', as in link symbols (`__pia$Image$Pixels$mix`).
  std::string path = module;
  std::replace(path.begin(), path.end(), '.', '$');
  return cat("pia$w$", path, "$", iface, "$", code);
}

namespace {

// Defines the witnesses the module provides and references the ones it
// requires. A reference is a pointer kept by llvm.used, so neither the
// optimiser nor the linker's dead stripping can drop it: the linker, or
// dyld for a shared library, must find the exact hash it names.
void addWitnesses(llvm::Module &m, const Options &options) {
  llvm::Type *byte = llvm::Type::getInt8Ty(m.getContext());
  std::vector<llvm::GlobalValue *> used;
  for (const std::string &name : options.providedWitnesses) {
    if (m.getNamedGlobal(name))
      continue;
    auto *w = new llvm::GlobalVariable(m, byte, /*isConstant=*/true,
                                       llvm::GlobalValue::ExternalLinkage,
                                       llvm::ConstantInt::get(byte, 0), name);
    used.push_back(w);
  }
  for (const std::string &name : options.requiredWitnesses) {
    llvm::GlobalVariable *w = m.getNamedGlobal(name);
    if (!w)
      w = new llvm::GlobalVariable(m, byte, /*isConstant=*/true,
                                   llvm::GlobalValue::ExternalLinkage, nullptr,
                                   name);
    auto *ref = new llvm::GlobalVariable(
        m, llvm::PointerType::getUnqual(m.getContext()), /*isConstant=*/true,
        llvm::GlobalValue::PrivateLinkage, w, cat("pia$uses$", name.substr(6)));
    used.push_back(ref);
  }
  // The certificate, read by `pia-cert` from the object, never by code.
  if (!options.certificate.empty()) {
    llvm::Constant *bytes = llvm::ConstantDataArray::getString(
        m.getContext(), options.certificate, /*AddNull=*/false);
    auto *cert = new llvm::GlobalVariable(
        m, bytes->getType(), /*isConstant=*/true,
        llvm::GlobalValue::PrivateLinkage, bytes, kCertGlobal);
    cert->setSection(cert::sectionFor(options.triple));
    cert->setAlignment(llvm::Align(4));
    used.push_back(cert);
  }
  if (!used.empty())
    llvm::appendToUsed(m, used);
}

// Populates embedded binary blobs (ADR 0070) directly as LLVM
// ConstantDataArrays, bypassing per-element MLIR attributes.
void addEmbeds(llvm::Module &m, const Options &options) {
  if (options.embeds.empty())
    return;
  llvm::LLVMContext &ctx = m.getContext();
  std::vector<llvm::GlobalValue *> used;
  for (const syntax::EmbeddedBlob &blob : options.embeds) {
    llvm::GlobalVariable *g = m.getNamedGlobal(blob.symbol);
    if (!g && !blob.isExternal && blob.section.empty())
      continue;
    llvm::Constant *data =
        llvm::ConstantDataArray::get(ctx, llvm::ArrayRef<uint8_t>(blob.bytes));
    auto linkage = blob.isExternal ? llvm::GlobalValue::ExternalLinkage
                                   : llvm::GlobalValue::PrivateLinkage;
    if (g) {
      g->setInitializer(data);
      g->setConstant(true);
      g->setLinkage(linkage);
    } else {
      g = new llvm::GlobalVariable(m, data->getType(), /*isConstant=*/true,
                                   linkage, data, blob.symbol);
    }
    g->setAlignment(llvm::Align(blob.align));
    if (!blob.section.empty()) {
      g->setSection(blob.section);
      used.push_back(g);
    }
    if (blob.emitLenSymbol) {
      std::string lenName = cat(blob.symbol, "_len");
      if (!m.getNamedGlobal(lenName)) {
        llvm::Type *i64 = llvm::Type::getInt64Ty(ctx);
        auto *lenVar = new llvm::GlobalVariable(
            m, i64, /*isConstant=*/true, llvm::GlobalValue::ExternalLinkage,
            llvm::ConstantInt::get(i64, blob.bytes.size()), lenName);
        lenVar->setAlignment(llvm::Align(8));
      }
    }
  }
  if (!used.empty())
    llvm::appendToUsed(m, used);
}

} // namespace

namespace {

bool isAtomicOp(mlir::Operation *op) {
  if (auto l = mlir::dyn_cast<mlir::LLVM::LoadOp>(op))
    return l.getOrdering() != mlir::LLVM::AtomicOrdering::not_atomic;
  if (auto s = mlir::dyn_cast<mlir::LLVM::StoreOp>(op))
    return s.getOrdering() != mlir::LLVM::AtomicOrdering::not_atomic;
  return mlir::isa<mlir::LLVM::AtomicRMWOp, mlir::LLVM::AtomicCmpXchgOp>(op);
}

bool isAtomic(const llvm::Instruction &i) {
  if (auto *l = llvm::dyn_cast<llvm::LoadInst>(&i))
    return l->isAtomic();
  if (auto *s = llvm::dyn_cast<llvm::StoreInst>(&i))
    return s->isAtomic();
  return llvm::isa<llvm::AtomicRMWInst, llvm::AtomicCmpXchgInst>(&i);
}

// The `pia.tso` tag of each atomic access in the LLVM dialect, in the
// order translation emits them: function by function, block by block.
// An access that does not rely on TSO has an empty tag.
std::vector<std::string> tsoSources(mlir::ModuleOp module) {
  std::vector<std::string> out;
  module.walk([&](mlir::LLVM::LLVMFuncOp f) {
    for (mlir::Block &b : f.getBody())
      for (mlir::Operation &op : b) {
        if (!isAtomicOp(&op))
          continue;
        auto tag = op.getAttrOfType<mlir::StringAttr>(kTsoAttr);
        out.push_back(tag ? tag.getValue().str() : "");
      }
  });
  return out;
}

// Carries the tags over to the LLVM instructions as `!pia.tso` metadata,
// which inlining and unrolling copy with them. `tagged` gets every source
// location tagged.
bool tagTsoAccesses(llvm::Module &m, const std::vector<std::string> &tso,
                    std::set<std::string> &tagged, std::string &error) {
  if (llvm::none_of(tso, [](const std::string &t) { return !t.empty(); }))
    return true;
  size_t next = 0;
  for (llvm::Function &f : m)
    for (llvm::Instruction &i : llvm::instructions(f)) {
      if (!isAtomic(i))
        continue;
      if (next == tso.size()) {
        error = "internal error: more atomic instructions than atomic ops";
        return false;
      }
      const std::string &tag = tso[next++];
      if (tag.empty())
        continue;
      i.setMetadata("pia.tso", llvm::MDNode::get(
                                   m.getContext(),
                                   llvm::MDString::get(m.getContext(), tag)));
      tagged.insert(tag);
    }
  if (next != tso.size()) {
    error = "internal error: fewer atomic instructions than atomic ops";
    return false;
  }
  return true;
}

// After optimisation, every access an item relying on TSO made must still
// be at least acquire or release, and every source location tagged before
// must still have one, so an access the optimiser weakened, merged or
// deleted is noticed. A copy made by inlining is checked like the
// original. The check may be stricter than the proof needs, never weaker.
bool checkTso(llvm::Module &m, const std::set<std::string> &tagged,
              std::string &error) {
  if (tagged.empty())
    return true;
  std::set<std::string> seen;
  for (llvm::Function &f : m)
    for (llvm::Instruction &i : llvm::instructions(f)) {
      llvm::MDNode *md = i.getMetadata("pia.tso");
      if (!md || md->getNumOperands() != 1)
        continue;
      auto *s = llvm::dyn_cast<llvm::MDString>(md->getOperand(0));
      if (!s)
        continue;
      std::string where = s->getString().str();
      llvm::AtomicOrdering o = llvm::AtomicOrdering::NotAtomic;
      if (auto *l = llvm::dyn_cast<llvm::LoadInst>(&i))
        o = l->getOrdering();
      else if (auto *st = llvm::dyn_cast<llvm::StoreInst>(&i))
        o = st->getOrdering();
      else if (auto *r = llvm::dyn_cast<llvm::AtomicRMWInst>(&i))
        o = r->getOrdering();
      else if (auto *c = llvm::dyn_cast<llvm::AtomicCmpXchgInst>(&i))
        o = c->getSuccessOrdering();
      bool strong = o == llvm::AtomicOrdering::Acquire ||
                    o == llvm::AtomicOrdering::Release ||
                    o == llvm::AtomicOrdering::AcquireRelease ||
                    o == llvm::AtomicOrdering::SequentiallyConsistent;
      if (!strong) {
        error =
            cat(where, ": error: the optimiser weakened an atomic access "
                       "that this @target(x86_64_linux) item's proof relies "
                       "on (ADR 0052, section 6)");
        return false;
      }
      seen.insert(where);
    }
  for (const std::string &where : tagged)
    if (!seen.count(where)) {
      error = cat(where, ": error: the optimiser removed or merged away an "
                         "atomic access that this @target(x86_64_linux) "
                         "item's proof relies on (ADR 0052, section 6)");
      return false;
    }
  return true;
}

// The source locations whose accesses carry `!pia.tso` in `m`, as a module
// read back from bitcode has them.
std::set<std::string> tsoTags(const llvm::Module &m) {
  std::set<std::string> tags;
  for (const llvm::Function &f : m)
    for (const llvm::Instruction &i : llvm::instructions(f))
      if (llvm::MDNode *md = i.getMetadata("pia.tso"))
        if (md->getNumOperands() == 1)
          if (auto *s = llvm::dyn_cast<llvm::MDString>(md->getOperand(0)))
            tags.insert(s->getString().str());
  return tags;
}

// `@ordered`'s placeholder as the target's instructions: on arm64 a
// branch on the loaded value to the next instruction, a control
// dependency that orders the load before later stores; on x86_64 nothing,
// since TSO keeps a load before every later access, and the memory clobber
// stops the compiler from reordering.
void lowerOrdered(llvm::Module &m) {
  const llvm::Triple &triple = m.getTargetTriple();
  bool arm = triple.isAArch64();
  for (llvm::Function &f : m)
    for (llvm::Instruction &i : llvm::instructions(f)) {
      auto *call = llvm::dyn_cast<llvm::CallInst>(&i);
      auto *asmv =
          call ? llvm::dyn_cast<llvm::InlineAsm>(call->getCalledOperand())
               : nullptr;
      if (!asmv || asmv->getAsmString() != kOrderedAsm)
        continue;
      call->setCalledOperand(llvm::InlineAsm::get(
          asmv->getFunctionType(), arm ? "cbz $0, 1f\n1:" : "",
          asmv->getConstraintString(), /*hasSideEffects=*/true));
    }
}

} // namespace
// The bodies of the two routines around code that uses a `@locked` state. Who
// wants the lock reads it until it is 0 before trying to swap in a 1, so that
// waiting threads share its cache line and do not take it from each other. Now
// and then it lets another thread run, since the one that has the lock may have
// been stopped.
static void defineStateLock(llvm::Module &m) {
  llvm::Function *take = m.getFunction(kStateTake);
  llvm::Function *give = m.getFunction(kStateGive);
  llvm::LLVMContext &ctx = m.getContext();
  llvm::IRBuilder<> b(m);
  llvm::Type *word = b.getInt32Ty();
  const llvm::Align whole(4);
  auto begin = [&](llvm::Function *f) {
    f->setLinkage(llvm::GlobalValue::InternalLinkage);
    // What -g said of it is of a declaration.
    f->setSubprogram(nullptr);
    b.SetInsertPoint(llvm::BasicBlock::Create(ctx, "entry", f));
  };
  if (take && take->isDeclaration()) {
    // The wait is a function of its own, so that what takes a free lock is
    // short enough to go where it is called.
    llvm::Function *slow = llvm::Function::Create(
        take->getFunctionType(), llvm::GlobalValue::InternalLinkage,
        "__pia_state_wait", m);
    slow->addFnAttr(llvm::Attribute::NoInline);
    slow->addFnAttr(llvm::Attribute::Cold);
    auto swap = [&](llvm::Value *lock) {
      llvm::Value *was =
          b.CreateAtomicRMW(llvm::AtomicRMWInst::Xchg, lock, b.getInt32(1),
                            whole, llvm::AtomicOrdering::Acquire);
      return b.CreateICmpEQ(was, b.getInt32(0));
    };
    begin(take);
    auto *wait = llvm::BasicBlock::Create(ctx, "wait", take);
    auto *mine = llvm::BasicBlock::Create(ctx, "mine", take);
    b.CreateCondBr(swap(take->getArg(0)), mine, wait,
                   llvm::MDBuilder(ctx).createBranchWeights(1000, 1));
    b.SetInsertPoint(wait);
    b.CreateCall(slow, {take->getArg(0)});
    b.CreateBr(mine);
    b.SetInsertPoint(mine);
    b.CreateRetVoid();

    begin(slow);
    llvm::Value *lock = slow->getArg(0);
    auto *entry = b.GetInsertBlock();
    auto *turn = llvm::BasicBlock::Create(ctx, "turn", slow);
    auto *rest = llvm::BasicBlock::Create(ctx, "rest", slow);
    auto *read = llvm::BasicBlock::Create(ctx, "read", slow);
    auto *again = llvm::BasicBlock::Create(ctx, "again", slow);
    auto *done = llvm::BasicBlock::Create(ctx, "done", slow);
    b.CreateBr(turn);
    b.SetInsertPoint(turn);
    llvm::PHINode *turns = b.CreatePHI(word, 3);
    llvm::Value *next = b.CreateAdd(turns, b.getInt32(1));
    turns->addIncoming(b.getInt32(0), entry);
    turns->addIncoming(next, read);
    turns->addIncoming(next, again);
    b.CreateCondBr(
        b.CreateICmpEQ(b.CreateAnd(next, b.getInt32(63)), b.getInt32(0)), rest,
        read);
    b.SetInsertPoint(rest);
    b.CreateCall(m.getOrInsertFunction("sched_yield", word));
    b.CreateBr(read);
    b.SetInsertPoint(read);
    llvm::LoadInst *now = b.CreateAlignedLoad(word, lock, whole);
    now->setAtomic(llvm::AtomicOrdering::Monotonic);
    b.CreateCondBr(b.CreateICmpEQ(now, b.getInt32(0)), again, turn);
    b.SetInsertPoint(again);
    b.CreateCondBr(swap(lock), done, turn);
    b.SetInsertPoint(done);
    b.CreateRetVoid();
  }
  if (give && give->isDeclaration()) {
    begin(give);
    b.CreateAlignedStore(b.getInt32(0), give->getArg(0), whole)
        ->setAtomic(llvm::AtomicOrdering::Release);
    b.CreateRetVoid();
  }
}

// The bodies of the two routines that a call of a `@serial` foreign function
// is between: they take and give back one lock, which every module of the
// program shares. The thread that holds it may take it again, since C may call
// back a Pia function that calls another `@serial` one. pthread's lock that
// allows that has no initialiser in POSIX, so the holder and its depth are kept
// here: only the holder reads itself in `owner`, and only it touches `depth`.
static void defineSerialLock(llvm::Module &m) {
  llvm::Function *enter = m.getFunction(kSerialEnter);
  llvm::Function *leave = m.getFunction(kSerialLeave);
  if (!enter || !leave)
    return;
  llvm::LLVMContext &ctx = m.getContext();
  llvm::IRBuilder<> b(m);
  llvm::Type *word = b.getInt64Ty();
  // Room for either target's pthread_mutex_t, and PTHREAD_MUTEX_INITIALIZER:
  // zeros on Linux, and a signature first on macOS.
  auto *room = llvm::ArrayType::get(word, 8);
  auto *type = llvm::StructType::get(ctx, {room, word, word});
  llvm::SmallVector<uint64_t, 8> start(8, 0);
  if (m.getTargetTriple().isOSDarwin())
    start[0] = 0x32AAABA7;
  auto *lock = new llvm::GlobalVariable(
      m, type, /*isConstant=*/false, llvm::GlobalValue::LinkOnceODRLinkage,
      llvm::ConstantStruct::get(type, {llvm::ConstantDataArray::get(ctx, start),
                                       b.getInt64(0), b.getInt64(0)}),
      "__pia_serial");
  lock->setAlignment(llvm::Align(64));
  if (m.getTargetTriple().supportsCOMDAT())
    lock->setComdat(m.getOrInsertComdat(lock->getName()));
  auto call = [&](llvm::StringRef name, llvm::Type *result,
                  llvm::ArrayRef<llvm::Value *> args) {
    llvm::SmallVector<llvm::Type *> types;
    for (llvm::Value *a : args)
      types.push_back(a->getType());
    return b.CreateCall(m.getOrInsertFunction(name, llvm::FunctionType::get(
                                                        result, types, false)),
                        args);
  };
  auto setOwner = [&](llvm::Value *to) {
    b.CreateAlignedStore(to, b.CreateStructGEP(type, lock, 1), llvm::Align(8))
        ->setAtomic(llvm::AtomicOrdering::Monotonic);
  };
  auto begin = [&](llvm::Function *f) {
    f->setLinkage(llvm::GlobalValue::InternalLinkage);
    // What -g said of it is of a declaration.
    f->setSubprogram(nullptr);
    b.SetInsertPoint(llvm::BasicBlock::Create(ctx, "entry", f));
  };
  {
    begin(enter);
    auto *again = llvm::BasicBlock::Create(ctx, "again", enter);
    auto *take = llvm::BasicBlock::Create(ctx, "take", enter);
    llvm::Value *self = call("pthread_self", word, {});
    llvm::LoadInst *owner = b.CreateAlignedLoad(
        word, b.CreateStructGEP(type, lock, 1), llvm::Align(8));
    owner->setAtomic(llvm::AtomicOrdering::Monotonic);
    b.CreateCondBr(b.CreateICmpEQ(owner, self), again, take);
    b.SetInsertPoint(again);
    llvm::Value *depth = b.CreateStructGEP(type, lock, 2);
    b.CreateStore(b.CreateAdd(b.CreateLoad(word, depth), b.getInt64(1)), depth);
    b.CreateRetVoid();
    b.SetInsertPoint(take);
    call("pthread_mutex_lock", b.getInt32Ty(), {lock});
    setOwner(self);
    b.CreateRetVoid();
  }
  {
    begin(leave);
    auto *inner = llvm::BasicBlock::Create(ctx, "inner", leave);
    auto *give = llvm::BasicBlock::Create(ctx, "give", leave);
    llvm::Value *depth = b.CreateStructGEP(type, lock, 2);
    llvm::Value *was = b.CreateLoad(word, depth);
    b.CreateCondBr(b.CreateICmpEQ(was, b.getInt64(0)), give, inner);
    b.SetInsertPoint(inner);
    b.CreateStore(b.CreateSub(was, b.getInt64(1)), depth);
    b.CreateRetVoid();
    b.SetInsertPoint(give);
    setOwner(b.getInt64(0));
    call("pthread_mutex_unlock", b.getInt32Ty(), {lock});
    b.CreateRetVoid();
  }
}

// What LLVM may assume about every function of a Pia module, before it
// optimises:
//
// - `mustprogress`, for a function marked `pia-ends`: its loops end.
// - `nounwind`. Pia has no exceptions, and its foreign functions are C
//   functions, which do not unwind either, as clang assumes when it
//   compiles C.
// - `willreturn`, for a function marked `pia-ends` whose calls all return:
//   each callee is marked `pia-ends` and returns by the same rule, or LLVM
//   knows it returns, as it knows an intrinsic such as `llvm.memcpy` does.
//   A call through a function reference, an extern, an `abort` (a trap),
//   inline assembly, or a compare-and-swap, whose retry loop ends only
//   when no other thread wins the race, keeps it off. LLVM may then delete
//   a call whose result is unused and hoist one out of a loop, which it
//   cannot for a function with a loop, since it cannot prove the loop ends.
//
// LLVM works out `memory`, `nofree` and the rest from each body itself.
// When a program is linked as one unit, every Pia callee is defined, so
// `willreturn` follows calls across modules (#683).
static void markEffects(llvm::Module &m) {
  llvm::SmallPtrSet<llvm::Function *, 32> ends;
  for (llvm::Function &f : m) {
    if (f.isIntrinsic())
      continue;
    f.setDoesNotThrow();
    if (f.isDeclaration() || !f.hasFnAttribute(kEnds))
      continue;
    // Every loop of the function ends, so each makes progress (#681), and
    // LLVM may delete one that has no effect, or rotate and widen it
    // without proving it ends first.
    f.addFnAttr(llvm::Attribute::MustProgress);
    ends.insert(&f);
  }
  auto returns = [&](llvm::Function &f) {
    for (llvm::Instruction &i : llvm::instructions(f)) {
      if (llvm::isa<llvm::AtomicCmpXchgInst>(i))
        return false;
      auto *call = llvm::dyn_cast<llvm::CallBase>(&i);
      if (!call)
        continue;
      llvm::Function *callee = call->getCalledFunction();
      if (call->isInlineAsm() || !callee)
        return false;
      if (!ends.contains(callee) && !callee->willReturn())
        return false;
    }
    return true;
  };
  // The largest set whose members return: remove each function that calls
  // one outside it until none does.
  for (bool changed = true; changed;) {
    changed = false;
    llvm::SmallVector<llvm::Function *> out;
    for (llvm::Function *f : ends)
      if (!returns(*f))
        out.push_back(f);
    for (llvm::Function *f : out)
      changed |= ends.erase(f);
  }
  for (llvm::Function *f : ends)
    f->setWillReturn();
}

// Each C entry point of an `@abi(c)` function (buildEntry marks them),
// with the name of the function it calls, which the optimiser may delete
// once it has inlined it. The mark has no meaning past piac, so it is
// removed.
using CEntry = std::pair<llvm::Function *, std::string>;
static std::vector<CEntry> takeCEntries(llvm::Module &m) {
  std::vector<CEntry> out;
  for (llvm::Function &f : m) {
    if (!f.hasFnAttribute(kCEntry))
      continue;
    std::string callee = f.getFnAttribute(kCEntry).getValueAsString().str();
    f.removeFnAttr(kCEntry);
    if (!f.isDeclaration())
      out.emplace_back(&f, std::move(callee));
  }
  return out;
}

// How many integer and pointer arguments a call passes in registers on
// the module's target: x86-64 System V has six, AArch64 eight.
static unsigned intArgRegisters(const llvm::Module &m) {
  const llvm::Triple &triple = m.getTargetTriple();
  return triple.isAArch64() ? 8 : 6;
}

// Whether a call passes some of its integer or pointer arguments on the
// stack. Only then does the call cost more than a jump: with every argument
// in a register, LLVM makes the entry point a tail call, and inlining would
// only add a second copy of the body (compiler/nested_if doubled).
static bool spillsArguments(const llvm::CallBase &call, unsigned registers) {
  unsigned ints = 0;
  for (const llvm::Use &arg : call.args())
    if (!arg->getType()->isFloatingPointTy() && !arg->getType()->isVectorTy())
      ++ints;
  return ints > registers;
}

// A list of strings copied to the stack for C can be as long as its caller
// likes, so the functions that make one touch each page as the stack
// grows: a list too long for it faults at the guard page rather than
// writing past it. LLVM gives the mark to whatever inlines them.
static void probeStringLists(llvm::Module &m) {
  llvm::Function *size = m.getFunction(kStringsSize);
  if (!size)
    return;
  for (llvm::User *u : size->users())
    if (auto *call = llvm::dyn_cast<llvm::CallInst>(u))
      call->getFunction()->addFnAttr("probe-stack", "inline-asm");
}

// Inlines an `@abi(c)` function into its C entry point (#991), once the
// pipeline has optimised it. The entry point passes each buffer as two
// words (#1160), so with four buffers or more the call needs the stack; a
// module's export stays callable by its link symbol, and LLVM keeps it and
// judges a large body too costly to inline into its one C caller, so each call
// from C paid a call, a frame and the descriptors spilled to the stack. An
// `@abi(c)` interface says C is the caller, so the entry point gets the body,
// as a C compiler would compile it, at the cost of a second copy beside the
// link symbol's, and only where the call spills arguments (spillsArguments).
// Inlining before the pipeline instead, as `alwaysinline` does, would take the
// body before it is optimised: the `range` of each parameter would be lost, and
// a private function the body calls would have two callers, and stay a
// call in both.
static void inlineCEntries(llvm::Module &m, llvm::ArrayRef<CEntry> entries) {
  unsigned registers = intArgRegisters(m);
  for (const auto &[entry, name] : entries) {
    // None when LLVM inlined it already, as it does a private function.
    llvm::Function *body = m.getFunction(name);
    if (!body || body->isDeclaration())
      continue;
    llvm::SmallVector<llvm::CallBase *> calls;
    for (llvm::Instruction &i : llvm::instructions(*entry))
      if (auto *call = llvm::dyn_cast<llvm::CallBase>(&i))
        if (call->getCalledFunction() == body &&
            spillsArguments(*call, registers))
          calls.push_back(call);
    for (llvm::CallBase *call : calls) {
      llvm::InlineFunctionInfo info;
      (void)llvm::InlineFunction(*call, info);
      if (body->hasFnAttribute(kHoldsSecret))
        entry->addFnAttr(kHoldsSecret);
    }
  }
}

// Whether `i` carries an `@fp` licence (ADR 0012): `reassoc` or
// `contract`, from `@fp(...)` or a licensed type such as `fast f32`.
static bool licensedFloatOp(const llvm::Instruction &i) {
  auto *fp = llvm::dyn_cast<llvm::FPMathOperator>(&i);
  return fp && (fp->hasAllowReassoc() || fp->hasAllowContract());
}

// Puts each float in `v` through `llvm.arithmetic.fence` right after
// `at`, for every use of it but the fence's own. An aggregate, such as a
// record returned by value, has each float that is read out of it fenced.
static void fenceFloats(llvm::Value *v, llvm::Instruction *at,
                        llvm::DebugLoc loc) {
  if (v->use_empty())
    return;
  llvm::Type *t = v->getType();
  if (t->isAggregateType()) {
    llvm::SmallVector<llvm::ExtractValueInst *> reads;
    for (llvm::User *u : v->users())
      if (auto *x = llvm::dyn_cast<llvm::ExtractValueInst>(u))
        reads.push_back(x);
    for (llvm::ExtractValueInst *x : reads)
      fenceFloats(x, x, x->getDebugLoc());
    return;
  }
  if (!t->isFPOrFPVectorTy())
    return;
  llvm::IRBuilder<> b(at->getNextNode());
  b.SetCurrentDebugLocation(loc);
  llvm::Value *fence =
      b.CreateUnaryIntrinsic(llvm::Intrinsic::arithmetic_fence, v);
  v->replaceUsesWithIf(fence,
                       [&](llvm::Use &u) { return u.getUser() != fence; });
}

// Keeps an `@fp` licence inside the function that has it (#627). The
// verifier bounds a licensed operation's error from its operands as
// values: a call's result or a parameter is a leaf, a float already
// rounded. Once LLVM inlines a call, that leaf may be the callee's own
// licensed operation, which LLVM would then fuse or reassociate with the
// caller's, as in `q = prod a b; r = q + c` becoming `fma(a, b, c)` while
// `q` is rounded apart. The proofs hold only for the code they saw, so
// every float crossing a call into or out of a licensed function goes
// through an arithmetic fence, which LLVM never optimises across:
// - in a licensed function, each parameter and each call's result;
// - so in any function, nothing from a licensed callee meets a licensed
//   operation of its caller, and nothing from the caller meets the
//   callee's, however deep the inlining.
// A strict operation never fuses or reassociates, so a function with no
// licensed operation needs no fence, and an unlicensed program has none.
static void fenceLicensedCalls(llvm::Module &m) {
  for (llvm::Function &f : m) {
    if (f.isDeclaration() ||
        llvm::none_of(llvm::instructions(f), licensedFloatOp))
      continue;
    llvm::SmallVector<llvm::CallInst *> calls;
    for (llvm::Instruction &i : llvm::instructions(f))
      if (auto *call = llvm::dyn_cast<llvm::CallInst>(&i))
        if (!call->getCalledFunction() ||
            !call->getCalledFunction()->isIntrinsic())
          calls.push_back(call);
    for (llvm::CallInst *call : calls)
      fenceFloats(call, call, call->getDebugLoc());
    llvm::Instruction *entry = &*f.getEntryBlock().getFirstInsertionPt();
    for (llvm::Argument &arg : f.args()) {
      if (arg.getType()->isAggregateType()) {
        fenceFloats(&arg, entry, entry->getDebugLoc());
        continue;
      }
      if (!arg.getType()->isFPOrFPVectorTy() || arg.use_empty())
        continue;
      llvm::IRBuilder<> b(entry);
      b.SetCurrentDebugLocation(entry->getDebugLoc());
      llvm::Value *fence =
          b.CreateUnaryIntrinsic(llvm::Intrinsic::arithmetic_fence, &arg);
      arg.replaceUsesWithIf(fence,
                            [&](llvm::Use &u) { return u.getUser() != fence; });
    }
  }
}

// LLVM's per-module pipeline at `optLevel`, with every loop and SLP
// transform on. `inlineThreshold`, when positive, replaces the level's
// inlining threshold.
static void runPipeline(llvm::Module &m, llvm::TargetMachine *tm,
                        unsigned optLevel, int inlineThreshold) {
  llvm::OptimizationLevel level = optLevel == 0   ? llvm::OptimizationLevel::O0
                                  : optLevel == 1 ? llvm::OptimizationLevel::O1
                                  : optLevel == 2 ? llvm::OptimizationLevel::O2
                                                  : llvm::OptimizationLevel::O3;
  llvm::PipelineTuningOptions tuning;
  tuning.LoopUnrolling = true;
  tuning.LoopInterleaving = true;
  tuning.LoopVectorization = true;
  tuning.SLPVectorization = true;
  if (inlineThreshold > 0)
    tuning.InlinerThreshold = inlineThreshold;
  llvm::LoopAnalysisManager lam;
  llvm::FunctionAnalysisManager fam;
  llvm::CGSCCAnalysisManager cgam;
  llvm::ModuleAnalysisManager mam;
  llvm::PassBuilder pb(m.getContext(), tm, tuning);
  pb.registerModuleAnalyses(mam);
  pb.registerCGSCCAnalyses(cgam);
  pb.registerFunctionAnalyses(fam);
  pb.registerLoopAnalyses(lam);
  pb.crossRegisterProxies(lam, fam, cgam, mam);
  // The upper half of a 64-bit product stays one instruction (#2266).
  pb.registerVectorizerStartEPCallback(
      [](llvm::FunctionPassManager &fpm, llvm::OptimizationLevel) {
        fpm.addPass(HideHighProductsPass());
      });
  llvm::ModulePassManager mpm = pb.buildPerModuleDefaultPipeline(level);
  // A self call whose result's fields meet in a shared return block
  // becomes a loop (#1082).
  // Rows copied onto the stack are read in place, once inlining has put
  // each read in the arm that makes it (#1583).
  if (optLevel > 0)
    mpm.addPass(llvm::createModuleToFunctionPassAdaptor(rowReadPasses()));
  if (optLevel > 0)
    mpm.addPass(llvm::createModuleToFunctionPassAdaptor(selfTailCallPasses()));
  // Last, so no later fold puts a loop's step back on its compare (#1091).
  if (optLevel > 0)
    mpm.addPass(llvm::createModuleToFunctionPassAdaptor(StepOnBackedgesPass()));
  mpm.run(m, mam);
  showHighProducts(m);
}

// The inlining threshold for a program optimised as one unit: four times
// -O3's 250. Kernels such as exp are small enough to inline into the loop
// that calls them, where they vectorise, and a program is linked once, so
// the larger code is paid once.
static constexpr int kUnitInlineThreshold = 1000;

// At -O0 nothing turns a buffer made in a branch into registers, and LLVM
// gives a buffer made outside the entry block its stack when it gets there,
// so the frame's size is known only then and a stack bound cannot count it
// (ADR 0119, section 8). One that a call makes at most once, or that has no
// bytes, is the same buffer when the entry block makes it.
static void settleFrames(llvm::Module &m) {
  for (llvm::Function &f : m) {
    if (f.isDeclaration())
      continue;
    llvm::DominatorTree dom(f);
    llvm::LoopInfo loops(dom);
    llvm::SmallVector<llvm::AllocaInst *> made;
    for (llvm::BasicBlock &block : llvm::drop_begin(f))
      for (llvm::Instruction &i : block)
        if (auto *a = llvm::dyn_cast<llvm::AllocaInst>(&i))
          if (auto *n = llvm::dyn_cast<llvm::ConstantInt>(a->getArraySize());
              n && (n->isZero() || !loops.getLoopFor(&block)))
            made.push_back(a);
    for (llvm::AllocaInst *a : made)
      a->moveBefore(f.getEntryBlock().getFirstNonPHIOrAlloca());
  }
}

// Gives every function an unwind table, with debug info or without, as a C
// compiler does on x86-64 Linux. Without one a debugger or a profiler has to
// guess where the frames of a library's function end, and the program's own
// below them are lost: a thread that waits for a `spread` sleeps in
// Pia.Sys.Bell, which is built without -g (#2175). A suspended coroutine's
// frames are walked from the memory alone, and an assembly block with unwind
// rules, as Pia.Coro.Switch writes to end a backtrace where a stack starts
// (ADR 0119, section 5), is legal only in a function that has a table.
static void keepUnwindRules(llvm::Module &m) {
  for (llvm::Function &f : m)
    if (!f.isDeclaration() && !f.hasUWTable())
      f.setUWTableKind(llvm::UWTableKind::Async);
}

std::unique_ptr<llvm::Module> translate(mlir::ModuleOp module,
                                        llvm::LLVMContext &llvmCtx,
                                        const Options &options,
                                        std::string &error, bool optimise) {
  std::unique_ptr<llvm::TargetMachine> tm = targetMachine(options, error);
  if (!tm)
    return nullptr;
  // The facts' list is for debug info (ADR 0098, section 6), which
  // finishDebugInfo completes; LLVM IR has no meaning for it. Reading it
  // copies every fact, so only a build with -g does.
  std::vector<Fact> facts;
  if (options.debugInfo)
    facts = readFacts(module);
  module->removeAttr("pia.resolved_facts");
  std::vector<std::string> tso = tsoSources(module);
  std::unique_ptr<llvm::Module> m =
      mlir::translateModuleToLLVMIR(module, llvmCtx);
  if (!m) {
    error = "translation to LLVM IR failed";
    return nullptr;
  }
  std::set<std::string> tagged;
  if (!tagTsoAccesses(*m, tso, tagged, error))
    return nullptr;
  // Kernels placed on the GPU are built in the background from the
  // moment the program loads (ADR 0068, section 9). The constructor is
  // internal, so each object keeps its own.
  if (llvm::Function *warm = m->getFunction(pia::gpu::kWarmSymbol)) {
    warm->setLinkage(llvm::GlobalValue::InternalLinkage);
    llvm::appendToGlobalCtors(*m, warm, /*Priority=*/65535);
  }
  m->setTargetTriple(tm->getTargetTriple());
  m->setDataLayout(tm->createDataLayout());
  lowerOrdered(*m);
  probeStringLists(*m);
  defineSerialLock(*m);
  defineStateLock(*m);
  markEffects(*m);
  markIndirectCalls(*m);
  nameStackDepths(*m);
  declareSecretMarks(*m);
  keepSecretsApart(*m);
  std::vector<CEntry> cEntries = takeCEntries(*m);
  finishDebugInfo(*m, tm->getTargetTriple(), facts);
  fenceLicensedCalls(*m);
  if (optimise) {
    if (options.optLevel == 0)
      settleFrames(*m);
    runPipeline(*m, tm.get(), options.optLevel, /*inlineThreshold=*/0);
    // -O0 keeps the call, for the debugger.
    if (options.optLevel > 0)
      inlineCEntries(*m, cEntries);
    if (!checkTso(*m, tagged, error))
      return nullptr;
  }
  keepUnwindRules(*m);
  addWitnesses(*m, options);
  addEmbeds(*m, options);
  return m;
}

bool writeBitcode(const llvm::Module &module, const std::string &path,
                  std::string &error) {
  std::error_code ec;
  llvm::raw_fd_ostream out(path, ec, llvm::sys::fs::OF_None);
  if (ec) {
    error = cat("cannot write ", path, ": ", ec.message());
    return false;
  }
  llvm::WriteBitcodeToFile(module, out);
  return true;
}

bool printIR(const llvm::Module &module, llvm::raw_ostream &out,
             std::string &error) {
  llvm::SmallVector<char, 0> bitcode;
  llvm::BitcodeWriter writer(bitcode);
  writer.writeModule(module);
  writer.writeSymtab();
  writer.writeStrtab();
  llvm::LLVMContext ctx;
  llvm::Expected<std::unique_ptr<llvm::Module>> copy = llvm::parseBitcodeFile(
      llvm::MemoryBufferRef(llvm::StringRef(bitcode.data(), bitcode.size()),
                            module.getModuleIdentifier()),
      ctx);
  if (!copy) {
    error = llvm::toString(copy.takeError());
    return false;
  }
  (*copy)->print(out, nullptr);
  return true;
}

bool writeThinLTOBitcode(llvm::Module &module, const Options &options,
                         llvm::raw_ostream &out, std::string &error) {
  // The linker's ThinLTO optimises this module again where piac cannot
  // check the accesses a TSO proof relies on (ADR 0052, section 6), so
  // such a module goes through `piac --link`, which checks them.
  if (std::set<std::string> tags = tsoTags(module); !tags.empty()) {
    error =
        cat(*tags.begin(),
            ": error: this @target(x86_64_linux) item's proof relies on TSO, "
            "which piac cannot check after a ThinLTO link; link it with "
            "`piac --link` (ADR 0052, section 6)");
    return false;
  }
  if (hasStackBounds(module)) {
    error = "a stack bound is checked against the frames piac lays out, and "
            "a ThinLTO link lays them out again; link the module with `piac "
            "--link`, which checks them (ADR 0119, section 3)";
    return false;
  }
  if (handlesSecrets(module)) {
    error = "what is done with a secret is checked in the machine code piac "
            "makes, and a ThinLTO link makes it again; link the module with "
            "`piac --link`, which checks it (ADR 0104, section 3)";
    return false;
  }
  keepUnwindRules(module);
  std::unique_ptr<llvm::TargetMachine> tm = targetMachine(options, error);
  if (!tm)
    return false;
  // What clang does for `-flto=thin -c`: the pre-link half of the
  // pipeline at the module's level, which simplifies but leaves inlining
  // across modules and vectorising to the link, then the bitcode with its
  // summary, which the linker's ThinLTO reads to import across objects.
  llvm::OptimizationLevel level =
      options.optLevel == 0   ? llvm::OptimizationLevel::O0
      : options.optLevel == 1 ? llvm::OptimizationLevel::O1
      : options.optLevel == 2 ? llvm::OptimizationLevel::O2
                              : llvm::OptimizationLevel::O3;
  llvm::PipelineTuningOptions tuning;
  tuning.LoopUnrolling = true;
  tuning.LoopInterleaving = true;
  tuning.LoopVectorization = true;
  tuning.SLPVectorization = true;
  llvm::LoopAnalysisManager lam;
  llvm::FunctionAnalysisManager fam;
  llvm::CGSCCAnalysisManager cgam;
  llvm::ModuleAnalysisManager mam;
  llvm::PassBuilder pb(module.getContext(), tm.get(), tuning);
  pb.registerModuleAnalyses(mam);
  pb.registerCGSCCAnalyses(cgam);
  pb.registerFunctionAnalyses(fam);
  pb.registerLoopAnalyses(lam);
  pb.crossRegisterProxies(lam, fam, cgam, mam);
  llvm::ModulePassManager mpm =
      level == llvm::OptimizationLevel::O0
          ? pb.buildO0DefaultPipeline(level,
                                      llvm::ThinOrFullLTOPhase::ThinLTOPreLink)
          : pb.buildThinLTOPreLinkDefaultPipeline(level);
  if (level != llvm::OptimizationLevel::O0) {
    mpm.addPass(llvm::createModuleToFunctionPassAdaptor(rowReadPasses()));
    mpm.addPass(llvm::createModuleToFunctionPassAdaptor(selfTailCallPasses()));
    mpm.addPass(llvm::createModuleToFunctionPassAdaptor(StepOnBackedgesPass()));
  }
  defineThreadSlots(module);
  mpm.addPass(llvm::ThinLTOBitcodeWriterPass(out, /*ThinLinkOS=*/nullptr));
  mpm.run(module, mam);
  return true;
}

// Whether `cond`, an `llvm.assume`'s condition, bounds a value above by a
// constant, such as `len x <= 65536`, or says a remainder is zero, such as
// `n % 4 = 0`: what keeps index arithmetic from wrapping, and a trip
// count's divisor (#682).
static bool boundsOrDivides(llvm::Value *cond) {
  auto *cmp = llvm::dyn_cast<llvm::ICmpInst>(cond);
  if (!cmp)
    return false;
  llvm::Value *a = cmp->getOperand(0), *b = cmp->getOperand(1);
  if (cmp->isEquality()) {
    auto rem = [](llvm::Value *v) {
      auto *op = llvm::dyn_cast<llvm::BinaryOperator>(v);
      return op && (op->getOpcode() == llvm::Instruction::URem ||
                    op->getOpcode() == llvm::Instruction::SRem);
    };
    return cmp->getPredicate() == llvm::CmpInst::ICMP_EQ && (rem(a) || rem(b));
  }
  llvm::CmpInst::Predicate p = cmp->getPredicate();
  if (llvm::isa<llvm::Constant>(a))
    p = llvm::CmpInst::getSwappedPredicate(p);
  else if (!llvm::isa<llvm::Constant>(b))
    return false;
  return llvm::ICmpInst::isLT(p) || llvm::ICmpInst::isLE(p);
}

// Drops the assumes of a program's modules that do not bound or divide
// (boundsOrDivides) before the unit is optimised as one: equalities and
// orders of two values, such as a kernel's `len y = len x`, and lower
// bounds. Inlined from every kernel into its caller, they let GVN and LICM
// merge and hoist values across the whole of it, and those values stay
// live through the hot loops, which spill: Llama's forward pass, with every
// kernel inlined, kept matvec's row loop bounds in stack slots (#682). A
// module compiled alone keeps them, since there they reach one kernel.
static void keepBoundingAssumes(llvm::Module &module) {
  llvm::SmallVector<llvm::AssumeInst *> drop;
  for (llvm::Function &f : module)
    for (llvm::Instruction &i : llvm::instructions(f))
      if (auto *a = llvm::dyn_cast<llvm::AssumeInst>(&i))
        if (!boundsOrDivides(a->getArgOperand(0)))
          drop.push_back(a);
  for (llvm::AssumeInst *a : drop) {
    llvm::Value *cond = a->getArgOperand(0);
    a->eraseFromParent();
    llvm::RecursivelyDeleteTriviallyDeadInstructions(cond);
  }
}

// The text of the certificate a module's bitcode carries, empty when it has
// none.
static llvm::StringRef certificateText(const llvm::Module &m) {
  const llvm::GlobalVariable *g =
      m.getGlobalVariable(kCertGlobal, /*AllowInternal=*/true);
  auto *bytes =
      g && g->hasInitializer()
          ? llvm::dyn_cast<llvm::ConstantDataArray>(g->getInitializer())
          : nullptr;
  return bytes && bytes->isString() ? bytes->getAsString() : llvm::StringRef();
}

bool markBitcodeChecked(const std::string &from, const std::string &to,
                        const std::string &manifest, std::string &error) {
  llvm::LLVMContext llvmCtx;
  llvm::SMDiagnostic diag;
  std::unique_ptr<llvm::Module> m = llvm::parseIRFile(from, diag, llvmCtx);
  if (!m) {
    error = cat(from, ": ", diag.getMessage().str());
    return false;
  }
  std::string text = certificateText(*m).str();
  std::string pending = cert::manifestLine(manifest, /*checked=*/false);
  size_t at = text.find(pending);
  if (at == std::string::npos) {
    error = cat(from,
                ": was not compiled with the object: its certificate "
                "does not name the manifest ",
                manifest, " as pending");
    return false;
  }
  text.replace(at, pending.size(),
               cert::manifestLine(manifest, /*checked=*/true));
  // The two lines are the same length, so the global keeps its type.
  m->getGlobalVariable(kCertGlobal, /*AllowInternal=*/true)
      ->setInitializer(llvm::ConstantDataArray::getString(llvmCtx, text,
                                                          /*AddNull=*/false));
  return writeBitcode(*m, to, error);
}

std::unique_ptr<llvm::Module> linkBitcode(const std::vector<std::string> &paths,
                                          llvm::LLVMContext &llvmCtx,
                                          const Options &options,
                                          std::string &error) {
  std::unique_ptr<llvm::TargetMachine> tm = targetMachine(options, error);
  if (!tm)
    return nullptr;
  auto unit = std::make_unique<llvm::Module>("pia-link", llvmCtx);
  unit->setTargetTriple(tm->getTargetTriple());
  unit->setDataLayout(tm->createDataLayout());
  llvm::Linker linker(*unit);
  // The modules in the unit, by the names in their certificates.
  llvm::StringSet<> present;
  auto add = [&](const std::string &path, bool runtime) {
    llvm::SMDiagnostic diag;
    std::unique_ptr<llvm::Module> m = llvm::parseIRFile(path, diag, llvmCtx);
    if (!m) {
      error = cat(path, ": ", diag.getMessage().str());
      return false;
    }
    // Each module was written for the same target by the same piac.
    if (m->getTargetTriple() != unit->getTargetTriple()) {
      error = cat(path, " was compiled for ", m->getTargetTriple().str(),
                  ", not ", unit->getTargetTriple().str());
      return false;
    }
    // Bitcode compiled before its goals were solved assumes them all, so
    // it is linked only once `--check-proofs` has marked it (#1690).
    if (llvm::StringRef text = certificateText(*m); !text.empty()) {
      std::optional<cert::Certificate> c =
          cert::decode(std::string_view(text.data(), text.size()), error);
      if (!c) {
        error = cat(path, ": ", error);
        return false;
      }
      if (!c->manifest.empty() && !c->manifestChecked) {
        error = cat(path, ": ",
                    c->module.empty() ? "the program"
                                      : cat("module '", c->module, "'"),
                    " was compiled before its goals were proved, and no proof "
                    "of them was checked; run piac --check-proofs with "
                    "--bitcode-from= and --bitcode=, and link what it writes");
        return false;
      }
      if (!c->module.empty() && !present.insert(c->module).second && runtime)
        return true;
    }
    if (linker.linkInModule(std::move(m))) {
      error = cat("cannot link ", path);
      return false;
    }
    return true;
  };
  for (const std::string &path : paths)
    if (!add(path, /*runtime=*/false))
      return nullptr;
  const llvm::Function *spreads = unit->getFunction(kSpreadRuntime);
  if (spreads && spreads->isDeclaration() && !options.spreadRuntime.empty()) {
    llvm::StringSet<> had;
    for (const llvm::GlobalValue &g : unit->global_values())
      if (!g.isDeclaration())
        had.insert(g.getName());
    for (const std::string &path : options.spreadRuntime)
      if (!add(path, /*runtime=*/true))
        return nullptr;
    // They are this unit's own. Another object of the program may have them
    // too, so no name of theirs may be taken twice.
    if (!options.keepLinkSymbols)
      for (llvm::GlobalValue &g : unit->global_values())
        if (g.hasExternalLinkage() && !g.isDeclaration() &&
            !had.contains(g.getName()))
          g.setLinkage(g.getName().starts_with("pia$w$")
                           ? llvm::GlobalValue::WeakODRLinkage
                           : llvm::GlobalValue::InternalLinkage);
  }
  // Every caller of a Pia link symbol is in the unit, so LLVM may inline
  // it, specialise it or drop it once inlined everywhere.
  if (!options.keepLinkSymbols)
    for (llvm::GlobalValue &g : unit->global_values())
      if (!g.isDeclaration() && g.getName().starts_with("__pia$"))
        g.setLinkage(llvm::GlobalValue::InternalLinkage);
  if (!options.optimiseUnit)
    return unit;
  markEffects(*unit);
  keepBoundingAssumes(*unit);
  // Each module's TSO accesses are checked again after the unit's
  // optimiser, which inlines them across modules (ADR 0052, section 6).
  std::set<std::string> tagged = tsoTags(*unit);
  keepSecretsApart(*unit);
  runPipeline(*unit, tm.get(), options.optLevel, kUnitInlineThreshold);
  if (!checkTso(*unit, tagged, error))
    return nullptr;
  return unit;
}

// Drops every `llvm.assume`, and what computed only its condition, once
// the optimiser is done with them (#682). Instruction selection ignores
// them, but loop strength reduction, which runs before it, counts the
// compare an assume reads as a use of the loop's induction variable: an
// assume from a callee's `requires`, inlined into a loop, makes it keep a
// second form of the variable live, and on x86-64 the loop spills
// (Llama's forward pass, +0.6% instructions).
static void dropAssumes(llvm::Module &module) {
  llvm::SmallVector<llvm::AssumeInst *> assumes;
  for (llvm::Function &f : module)
    for (llvm::Instruction &i : llvm::instructions(f))
      if (auto *a = llvm::dyn_cast<llvm::AssumeInst>(&i))
        assumes.push_back(a);
  for (llvm::AssumeInst *a : assumes) {
    llvm::Value *cond = a->getArgOperand(0);
    a->eraseFromParent();
    llvm::RecursivelyDeleteTriviallyDeadInstructions(cond);
  }
}

// Keeps the names of a module's states in a Mach-O object. For arm64, LLVM
// lays the small globals of a module out as one, and only in ELF does it leave
// each its name, by which the debuggers' commands find the memory the heaps
// share (tools/debug/pia_fibres.py). The optimiser is done with them by now.
static void keepStateNames(llvm::Module &module) {
  if (!module.getTargetTriple().isOSBinFormatMachO())
    return;
  llvm::SmallVector<llvm::GlobalValue *> states;
  for (llvm::GlobalVariable &g : module.globals())
    if (!g.isDeclaration() && (g.getName().starts_with("__pia_state_") ||
                               g.getName().starts_with("__pia_static_")))
      states.push_back(&g);
  llvm::appendToCompilerUsed(module, states);
}

std::vector<std::string> trustedTiming(const Options &options) {
  llvm::Triple triple(options.triple);
  std::vector<std::string> out = {
      cat("that no instruction's time shows a secret on the CPU this runs on, "
          "as on those measured: ",
          timedOn(triple))};
  std::string error;
  std::unique_ptr<llvm::TargetMachine> tm = targetMachine(options, error);
  if (tm && triple.isAArch64() &&
      !tm->getMCSubtargetInfo().checkFeatures("+dit"))
    out.push_back(cat("that this holds with data-independent timing off: a '",
                      options.cpu,
                      "' CPU may not have it, so nothing switches it on "
                      "(--cpu names one that has)"));
  return out;
}

bool emitObject(llvm::Module &module, const Options &options,
                llvm::raw_pwrite_stream &os, std::string &error,
                bool assembly) {
  std::unique_ptr<llvm::TargetMachine> tm = targetMachine(options, error);
  if (!tm)
    return false;
  dropAssumes(module);
  dropMisplacedValues(module);
  // A stack bound is checked against the frames as they are laid out (ADR
  // 0119, section 3).
  keepUnwindRules(module);
  defineThreadSlots(module);
  keepStateNames(module);
  // Secrets are followed through the machine code (ADR 0104, section 3).
  const bool secrets = handlesSecrets(module);
  if (secrets)
    settleSecretMarks(module, *tm, options.optLevel > 0);
  if (hasStackBounds(module)) {
    switchForeignCalls(module);
    bindSupportEagerly(module);
    return emitCheckingStacks(module, *tm, os, assembly, error);
  }
  if (secrets)
    return emitCheckingSecrets(module, *tm, os, assembly, error);
  if (hasDebugInfo(module))
    return emitWithDebugInfo(module, *tm, os, assembly, error);
  llvm::legacy::PassManager pm;
  if (tm->addPassesToEmitFile(pm, os, nullptr,
                              assembly ? llvm::CodeGenFileType::AssemblyFile
                                       : llvm::CodeGenFileType::ObjectFile)) {
    error = "the target cannot emit an object file";
    return false;
  }
  pm.run(module);
  return true;
}

} // namespace pia::codegen
