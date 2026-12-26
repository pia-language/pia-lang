#include "codegen/StackCheck.h"

#include <algorithm>
#include <map>
#include <optional>

#include "dialect/PiaDialect.h"
#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/Dialect/LLVMIR/LLVMDialect.h"
#include "mlir/Interfaces/FunctionInterfaces.h"
#include "support/Cat.h"
#include "llvm/ADT/MapVector.h"
#include "llvm/ADT/StringSet.h"
#include "llvm/Analysis/RuntimeLibcallInfo.h"
#include "llvm/Analysis/TargetLibraryInfo.h"
#include "llvm/CodeGen/CodeGenTargetMachineImpl.h"
#include "llvm/CodeGen/MachineFrameInfo.h"
#include "llvm/CodeGen/MachineFunctionPass.h"
#include "llvm/CodeGen/MachineModuleInfo.h"
#include "llvm/CodeGen/Passes.h"
#include "llvm/CodeGen/TargetFrameLowering.h"
#include "llvm/CodeGen/TargetPassConfig.h"
#include "llvm/CodeGen/TargetRegisterInfo.h"
#include "llvm/CodeGen/TargetSubtargetInfo.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/InstIterator.h"
#include "llvm/IR/InstrTypes.h"
#include "llvm/IR/LegacyPassManager.h"
#include "llvm/IR/Module.h"
#include "llvm/Transforms/Utils/ModuleUtils.h"

namespace pia::codegen {

namespace {

constexpr llvm::StringLiteral kSource = "pia-stack-source";
constexpr llvm::StringLiteral kLimit = "pia-stack-limit";
constexpr llvm::StringLiteral kWhere = "pia-stack-where";
constexpr llvm::StringLiteral kFrame = "pia-stack-frame";
constexpr llvm::StringLiteral kFrameWhere = "pia-stack-frame-where";
constexpr llvm::StringLiteral kProved = "pia-stack-proved";
constexpr llvm::StringLiteral kArgs = "pia-stack-args";
constexpr llvm::StringLiteral kExtern = "pia-stack-extern";
// On a proxy, and then on the indirect call it makes: what the reference's
// type, or the box's concept, says that call uses, or -1 for a bound that
// only the verifier evaluates.
constexpr llvm::StringLiteral kThrough = "pia-stack-through";

// Routines the code generator and the optimiser call by themselves.
bool isSupport(llvm::StringRef name) {
  static const llvm::StringSet<> names = {
      "memcpy",    "memmove",         "memset",    "memcmp",    "bcmp",
      "bzero",     "__bzero",         "__multi3",  "__divti3",  "__modti3",
      "__udivti3", "__umodti3",       "__divdi3",  "__udivdi3", "__moddi3",
      "__umoddi3", "__ashlti3",       "__lshrti3", "__ashrti3", "__popcountdi2",
      "__addtf3",  "memset_pattern16"};
  return names.contains(name);
}

struct Frame {
  uint64_t size = 0;
  bool dynamic = false;
  bool indirect = false;
  // What the types of its indirect calls allow them: nothing when one says
  // nothing, or says a bound that is no number.
  std::optional<uint64_t> through;
  bool throughProved = false;
  llvm::SmallVector<std::string> calls;
};

using Frames = std::map<std::string, Frame>;

// Reads each function's frame once nothing changes it any more.
class ReadFrames : public llvm::MachineFunctionPass {
public:
  // LLVM finds a pass by the address of its ID.
  static char ID; // NOLINT(readability-identifier-naming)
  explicit ReadFrames(Frames &frames)
      : llvm::MachineFunctionPass(ID), frames_(frames) {}

  llvm::StringRef getPassName() const override { return "Pia stack frames"; }

  void getAnalysisUsage(llvm::AnalysisUsage &au) const override {
    au.setPreservesAll();
    llvm::MachineFunctionPass::getAnalysisUsage(au);
  }

  bool runOnMachineFunction(llvm::MachineFunction &mf) override {
    const llvm::MachineFrameInfo &mfi = mf.getFrameInfo();
    const llvm::TargetSubtargetInfo &sti = mf.getSubtarget();
    Frame f;
    // The spills, locals and saved registers.
    f.size = mfi.getStackSize();
    // The return address, which x86 pushes at the call.
    if (mf.getTarget().getTargetTriple().isX86())
      f.size += 8;
    // A leaf may keep locals below the stack pointer, in the red zone, which
    // its frame size leaves out. Offsets count from the caller's side.
    for (int i = mfi.getObjectIndexBegin(); i < mfi.getObjectIndexEnd(); ++i)
      if (!mfi.isDeadObjectIndex(i) && mfi.getObjectOffset(i) < 0)
        f.size = std::max(f.size, uint64_t(-mfi.getObjectOffset(i)));
    // Aligning the stack pointer skips up to the alignment.
    if (sti.getRegisterInfo()->hasStackRealignment(mf))
      f.size += mfi.getMaxAlign().value();
    // Outgoing arguments pushed at each call are in no frame.
    if (!sti.getFrameLowering()->hasReservedCallFrame(mf) &&
        mfi.isMaxCallFrameSizeComputed())
      f.size += mfi.getMaxCallFrameSize();
    f.dynamic = mfi.hasVarSizedObjects();
    llvm::StringSet<> seen;
    std::vector<std::string> loaded;
    bool registers = false;
    for (const llvm::MachineBasicBlock &bb : mf)
      for (const llvm::MachineInstr &mi : bb.instrs()) {
        // An assembly block's text is a symbol operand, but names nothing.
        if (mi.isInlineAsm())
          continue;
        std::optional<std::string> named;
        for (const llvm::MachineOperand &o : mi.operands()) {
          if (o.isSymbol())
            named = o.getSymbolName();
          else if (o.isGlobal())
            if (auto *g = llvm::dyn_cast<llvm::Function>(
                    o.getGlobal()->stripPointerCastsAndAliases()))
              named = g->getName().str();
        }
        if (!mi.isCall()) {
          if (named)
            loaded.push_back(*named);
        } else if (!named) {
          registers = true;
        } else if (seen.insert(*named).second) {
          f.calls.push_back(*named);
        }
      }
    if (registers)
      readRegisters(mf.getFunction(), loaded, seen, f);
    frames_[mf.getName().str()] = std::move(f);
    return false;
  }

private:
  // A call through a register is one the source makes through a reference or
  // a box, or a call of a function bound eagerly (bindSupportEagerly) whose
  // address was loaded once for several calls. The second kind's callees are
  // the functions whose addresses the code loads and the IR calls by name,
  // and the support functions, which only the code generator names.
  static void readRegisters(const llvm::Function &fn,
                            const std::vector<std::string> &loaded,
                            llvm::StringSet<> &seen, Frame &f) {
    llvm::StringSet<> direct;
    bool indirect = false;
    for (const llvm::Instruction &i : llvm::instructions(fn))
      if (auto *call = llvm::dyn_cast<llvm::CallBase>(&i)) {
        if (auto *g = llvm::dyn_cast<llvm::Function>(
                call->getCalledOperand()->stripPointerCastsAndAliases()))
          direct.insert(g->getName());
        else
          indirect |= call->isIndirectCall();
      }
    bool any = false;
    for (const std::string &g : loaded) {
      if (fn.getParent()->getFunction(g) && !direct.contains(g))
        continue;
      any = true;
      if (seen.insert(g).second)
        f.calls.push_back(g);
    }
    f.indirect = indirect || !any;
    if (f.indirect)
      readThrough(fn, f);
  }

  // Machine calls carry no attributes, so the function's indirect calls are
  // read from its IR, and the largest bound stands for each.
  static void readThrough(const llvm::Function &fn, Frame &f) {
    uint64_t most = 0;
    bool any = false, numbers = true;
    for (const llvm::Instruction &i : llvm::instructions(fn)) {
      auto *call = llvm::dyn_cast<llvm::CallBase>(&i);
      if (!call || !call->isIndirectCall())
        continue;
      any = true;
      llvm::Attribute a = call->getFnAttr(kThrough);
      int64_t n = 0;
      if (!a.isValid() || a.getValueAsString().getAsInteger(10, n))
        return;
      if (n < 0)
        numbers = false;
      else
        most = std::max(most, uint64_t(n));
    }
    f.throughProved = any;
    if (any && numbers)
      f.through = most;
  }

  Frames &frames_;
};

char ReadFrames::ID = 0;

// The function whose depth the word `g` holds, or null.
const llvm::Function *depthOf(const llvm::GlobalVariable &g) {
  const llvm::MDNode *n = g.getMetadata(kStackDepth);
  if (!n || n->getNumOperands() != 2)
    return nullptr;
  return llvm::mdconst::dyn_extract_or_null<llvm::Function>(n->getOperand(0));
}

// The deepest a run of each function goes below its entry, from the frames
// and the calls of the machine code.
class Depths {
public:
  Depths(const llvm::Module &m, const Frames &frames, bool beside = false)
      : m_(m), frames_(frames), beside_(beside) {}

  // The depth of `name`, or nothing with `why` set.
  std::optional<uint64_t> of(const std::string &name, std::string &why) {
    if (auto it = known_.find(name); it != known_.end())
      return it->second;
    auto it = frames_.find(name);
    if (it == frames_.end())
      return outside(name, why);
    const llvm::Function *f = m_.getFunction(name);
    if (beside_ && f && f->hasFnAttribute(kArgs) && !f->hasFnAttribute(kProved))
      return 0;
    // The check below holds the function to what its proof rests on.
    if (uint64_t n = 0;
        f && f->hasFnAttribute(kProved) &&
        !f->getFnAttribute(kProved).getValueAsString().getAsInteger(10, n))
      return n;
    if (!open_.insert(name).second) {
      why = cat("'", source(name),
                "' is recursive in the object, so its "
                "depth has no number; bound it over its measure with "
                "'costs stack', and size the stack from that bound");
      return std::nullopt;
    }
    std::optional<uint64_t> d = walk(name, it->second, why);
    open_.erase(name);
    if (d && f)
      known_[name] = *d;
    return d;
  }

  // The deepest chain of calls from `name`, for the message of a bound that
  // does not hold.
  std::string chain(const std::string &name) {
    std::string out;
    std::string at = name;
    llvm::StringSet<> seen;
    while (seen.insert(at).second) {
      auto it = frames_.find(at);
      if (it == frames_.end()) {
        std::string why;
        std::optional<uint64_t> d = outside(at, why);
        return cat(out, ", then ", at, " (", d ? *d : 0, ")");
      }
      out += cat(out.empty() ? "" : ", then ", source(at), " (",
                 bytes(it->second), ")");
      auto next = deepest_.find(at);
      if (next == deepest_.end()) {
        if (it->second.through)
          out += cat(", then a call through a reference or a box (",
                     *it->second.through, ")");
        break;
      }
      at = next->second;
    }
    return out;
  }

  static uint64_t bytes(const Frame &f) { return std::max(f.size, kMinFrame); }

  std::string source(const std::string &name) const {
    if (const llvm::Function *f = m_.getFunction(name))
      if (f->hasFnAttribute(kSource))
        return f->getFnAttribute(kSource).getValueAsString().str();
    // The code of a reference is named after its function.
    return name.substr(0, name.find("$borrowed#"));
  }

private:
  // A function whose code is not in this object.
  std::optional<uint64_t> outside(const std::string &name, std::string &why) {
    if (const llvm::Function *f = m_.getFunction(name);
        f && beside_ && f->hasFnAttribute(kArgs))
      return 0;
    if (const llvm::Function *f = m_.getFunction(name))
      for (llvm::StringRef a : {kExtern, kLimit})
        if (uint64_t n = 0;
            f->hasFnAttribute(a) &&
            !f->getFnAttribute(a).getValueAsString().getAsInteger(10, n))
          return n;
    if (isSupport(name))
      return kSupportStack;
    why = cat("it calls '", name, "', whose stack nothing bounds");
    return std::nullopt;
  }

  std::optional<uint64_t> walk(const std::string &name, const Frame &frame,
                               std::string &why) {
    if (frame.dynamic) {
      why = cat("the frame of '", source(name),
                "' has a size known only when it runs");
      return std::nullopt;
    }
    if (bytes(frame) > kMaxFrame) {
      why =
          cat("the frame of '", source(name), "' is ", bytes(frame), " bytes");
      return std::nullopt;
    }
    if (frame.indirect && !frame.through) {
      why = cat("'", source(name),
                "' calls through a function reference or a box, whose stack "
                "no number bounds");
      return std::nullopt;
    }
    uint64_t below = frame.through.value_or(0);
    for (const std::string &g : frame.calls) {
      std::optional<uint64_t> d = of(g, why);
      if (!d)
        return std::nullopt;
      if (*d > below || (!deepest_.count(name) && !frame.through)) {
        below = std::max(below, *d);
        deepest_[name] = g;
      }
    }
    return bytes(frame) + below;
  }

  const llvm::Module &m_;
  const Frames &frames_;
  // A function whose bound is over its arguments counts nothing: whoever
  // asks adds what those need.
  bool beside_;
  std::map<std::string, uint64_t> known_;
  std::map<std::string, std::string> deepest_;
  llvm::StringSet<> open_;
};

bool besideArgs(const llvm::GlobalVariable &g) {
  const llvm::MDNode *n = g.getMetadata(kStackDepth);
  const auto *c =
      llvm::mdconst::dyn_extract_or_null<llvm::ConstantInt>(n->getOperand(1));
  return c && c->isOne();
}

// Writes the words of nameStackDepths before the printer, which finalizes
// after it, writes the module's data.
class WriteDepths : public llvm::MachineFunctionPass {
public:
  static char ID; // NOLINT(readability-identifier-naming)
  WriteDepths(const Frames &frames, std::string &error)
      : llvm::MachineFunctionPass(ID), frames_(frames), error_(error) {}

  llvm::StringRef getPassName() const override { return "Pia stack depths"; }

  void getAnalysisUsage(llvm::AnalysisUsage &au) const override {
    au.setPreservesAll();
    llvm::MachineFunctionPass::getAnalysisUsage(au);
  }

  bool runOnMachineFunction(llvm::MachineFunction &) override { return false; }

  bool doFinalization(llvm::Module &m) override {
    Depths all(m, frames_), beside(m, frames_, /*beside=*/true);
    for (llvm::GlobalVariable &g : m.globals()) {
      if (!g.hasMetadata(kStackDepth))
        continue;
      const llvm::Function *f = depthOf(g);
      Depths &depths = besideArgs(g) ? beside : all;
      std::string why = "the function is not in the object";
      std::optional<uint64_t> d;
      if (f)
        d = depths.of(f->getName().str(), why);
      if (!d)
        error_ += cat(error_.empty() ? "" : "\npiac: ", "error: 'stack ",
                      f ? depths.source(f->getName().str()) : "",
                      "' has no number: ", why);
      settle(g, d.value_or(0));
    }
    return true;
  }

  static void settle(llvm::GlobalVariable &g, uint64_t bytes) {
    g.setInitializer(llvm::ConstantInt::get(g.getValueType(), bytes));
    g.setExternallyInitialized(false);
  }

private:
  const Frames &frames_;
  std::string &error_;
};

char WriteDepths::ID = 0;

bool check(const llvm::Module &m, const Frames &frames, std::string &error) {
  Depths depths(m, frames);
  // One error per bound: an exported function and its C entry share one.
  llvm::StringSet<> wrong;
  auto report = [&](const std::string &where, const std::string &message) {
    if (wrong.insert(where).second)
      error +=
          cat(error.empty() ? "" : "\npiac: ", where, ": error: ", message);
  };
  for (const auto &[name, frame] : frames) {
    const llvm::Function *f = m.getFunction(name);
    if (!f)
      continue;
    // `@frame(n)`. Where the function was inlined, its code is in a frame
    // that keeps its own promise, or none.
    if (uint64_t most = 0;
        f->hasFnAttribute(kFrame) &&
        !f->getFnAttribute(kFrame).getValueAsString().getAsInteger(10, most) &&
        (frame.dynamic || Depths::bytes(frame) > most))
      report(f->getFnAttribute(kFrameWhere).getValueAsString().str(),
             frame.dynamic
                 ? cat("the frame of '", depths.source(name),
                       "' has a size known only when it runs, so @frame(", most,
                       ") cannot hold")
                 : cat("the frame of '", depths.source(name), "' is ",
                       Depths::bytes(frame), " bytes, more than its @frame(",
                       most, ")"));
    std::string where = f->getFnAttribute(kWhere).getValueAsString().str();
    std::string why;
    if (f->hasFnAttribute(kArgs)) {
      // The verifier proved the bound over the frames of the functions the
      // source names. Code the source does not name must close by itself,
      // and is charged to this frame.
      for (const std::string &g : frame.calls) {
        const llvm::Function *callee = m.getFunction(g);
        if (callee && callee->hasFnAttribute(kThrough)) {
          why = cat("the call through '", depths.source(g),
                    "' was not inlined, so its frame is in no bound");
          break;
        }
        if (callee && callee->hasFnAttribute(kArgs))
          continue;
        if (!depths.of(g, why))
          break;
      }
      if (why.empty() && frame.dynamic)
        why = cat("the frame of '", depths.source(name),
                  "' has a size known only when it runs");
      if (why.empty() && frame.indirect && !frame.throughProved)
        why = cat("'", depths.source(name),
                  "' calls through a reference or a box with no bound");
      if (!why.empty()) {
        report(where, cat("the stack bound of '", depths.source(name),
                          "' does not hold in the object: ", why));
        continue;
      }
    }
    uint64_t limit = 0;
    if (!f->hasFnAttribute(kLimit) ||
        f->getFnAttribute(kLimit).getValueAsString().getAsInteger(10, limit))
      continue;
    std::optional<uint64_t> d = depths.of(name, why);
    if (!d) {
      report(where, cat("the stack bound of '", depths.source(name),
                        "' cannot be checked in the object: ", why));
      continue;
    }
    if (*d > limit) {
      report(where, cat("'", depths.source(name), "' uses ", *d,
                        " bytes of stack, more than its bound of ", limit,
                        ": the frames are ", depths.chain(name)));
    }
  }
  return error.empty();
}

} // namespace

bool markStackSources(mlir::ModuleOp module) {
  bool any = false;
  for (auto f : module.getOps<mlir::func::FuncOp>())
    any = any ||
          (!f->hasAttr(PiaDialect::getImportAttrName()) &&
           (f->hasAttr("pia.stack_limit") || f->hasAttr("pia.stack_bound") ||
            f->hasAttr("pia.stack_frame")));
  if (!any)
    any =
        module.walk([](StackDepthOp) { return mlir::WalkResult::interrupt(); })
            .wasInterrupted();
  if (!any)
    return false;
  mlir::Builder b(module.getContext());
  for (auto f : module.getOps<mlir::func::FuncOp>()) {
    // The wrapper a reference to `f` calls it by, `f@m.pia:6:20`, is `f`. A
    // closure's body, `apply[lambda@m.pia:6:20]$...`, is the lambda.
    llvm::StringRef name = f.getSymName();
    if (size_t at = name.find("[lambda@"); at != llvm::StringRef::npos)
      name = name.substr(at + 1).split(']').first;
    else if (!name.starts_with("lambda@"))
      name = name.split('@').first;
    f->setAttr("pia.stack_source", b.getStringAttr(name));
  }
  return true;
}

// `file:line:column` of the clause `loc` is at.
static std::string place(mlir::Location loc) {
  if (auto n = mlir::dyn_cast<mlir::NameLoc>(loc))
    return place(n.getChildLoc());
  if (auto f = mlir::dyn_cast<mlir::FileLineColLoc>(loc))
    return cat(f.getFilename().getValue().str(), ":", f.getLine(), ":",
               f.getColumn());
  return "?";
}

std::vector<StackMark> takeStackMarks(mlir::ModuleOp module) {
  std::vector<StackMark> marks;
  for (auto f : module.getOps<mlir::FunctionOpInterface>()) {
    StackMark m;
    m.function = f.getName().str();
    if (auto s = f->getAttrOfType<mlir::StringAttr>("pia.stack_source"))
      m.attrs.emplace_back(kSource.str(), s.getValue().str());
    if (auto n = f->getAttrOfType<mlir::IntegerAttr>("pia.stack_limit"))
      m.attrs.emplace_back(kLimit.str(), std::to_string(n.getInt()));
    if (auto n = f->getAttrOfType<mlir::IntegerAttr>("pia.stack_proved"))
      m.attrs.emplace_back(kProved.str(), std::to_string(n.getInt()));
    if (auto n = f->getAttrOfType<mlir::IntegerAttr>("pia.stack_frame"))
      m.attrs.emplace_back(kFrame.str(), std::to_string(n.getInt()));
    if (auto w = f->getAttrOfType<mlir::LocationAttr>("pia.stack_frame_where"))
      m.attrs.emplace_back(kFrameWhere.str(), place(w));
    if (auto n = f->getAttrOfType<mlir::IntegerAttr>("pia.stack_extern"))
      m.attrs.emplace_back(kExtern.str(), std::to_string(n.getInt()));
    if (auto n = f->getAttrOfType<mlir::IntegerAttr>("pia.stack_through"))
      m.attrs.emplace_back(kThrough.str(), std::to_string(n.getInt()));
    if (f->hasAttr("pia.stack_bound"))
      m.attrs.emplace_back(kArgs.str(), "");
    if (auto w = f->getAttrOfType<mlir::LocationAttr>("pia.stack_where"))
      m.attrs.emplace_back(kWhere.str(), place(w));
    for (llvm::StringRef a :
         {"pia.stack_source", "pia.stack_limit", "pia.stack_extern",
          "pia.stack_through", "pia.stack_bound", "pia.stack_where",
          "pia.stack_proved", "pia.stack_frame", "pia.stack_frame_where"})
      f->removeAttr(a);
    if (!m.attrs.empty())
      marks.push_back(std::move(m));
  }
  return marks;
}

void putStackMarks(mlir::ModuleOp module, const std::vector<StackMark> &marks) {
  mlir::Builder b(module.getContext());
  for (const StackMark &m : marks) {
    auto f = module.lookupSymbol<mlir::LLVM::LLVMFuncOp>(m.function);
    if (!f)
      continue;
    llvm::SmallVector<mlir::Attribute> through;
    if (mlir::ArrayAttr old = f.getPassthroughAttr())
      through.append(old.begin(), old.end());
    for (const auto &[key, value] : m.attrs) {
      if (value.empty())
        through.push_back(b.getStringAttr(key));
      else
        through.push_back(b.getStrArrayAttr({key, value}));
    }
    f.setPassthroughAttr(b.getArrayAttr(through));
  }
}

void markIndirectCalls(llvm::Module &m) {
  for (llvm::Function &f : m) {
    if (!f.hasFnAttribute(kThrough) || f.isDeclaration())
      continue;
    f.removeFnAttr(llvm::Attribute::NoInline);
    f.removeFnAttr(llvm::Attribute::OptimizeNone);
    f.addFnAttr(llvm::Attribute::AlwaysInline);
    llvm::Attribute bound = f.getFnAttribute(kThrough);
    for (llvm::Instruction &i : llvm::instructions(f))
      if (auto *call = llvm::dyn_cast<llvm::CallBase>(&i);
          call && call->isIndirectCall())
        call->addFnAttr(bound);
  }
}

void nameStackDepths(llvm::Module &m) {
  llvm::Function *read = m.getFunction(kStackDepth);
  if (!read)
    return;
  llvm::MapVector<std::pair<llvm::Function *, llvm::Constant *>,
                  llvm::GlobalVariable *>
      words;
  for (llvm::User *u : llvm::make_early_inc_range(read->users())) {
    auto *call = llvm::cast<llvm::CallInst>(u);
    auto *f = llvm::cast<llvm::Function>(
        call->getArgOperand(0)->stripPointerCastsAndAliases());
    auto *beside = llvm::cast<llvm::Constant>(call->getArgOperand(1));
    llvm::GlobalVariable *&g = words[{f, beside}];
    if (!g) {
      g = new llvm::GlobalVariable(m, call->getType(), /*isConstant=*/true,
                                   llvm::GlobalValue::InternalLinkage,
                                   llvm::ConstantInt::get(call->getType(), 0),
                                   kStackDepth);
      // No optimisation may read the 0.
      g->setExternallyInitialized(true);
      g->setMetadata(kStackDepth, llvm::MDNode::get(
                                      m.getContext(),
                                      {llvm::ConstantAsMetadata::get(f),
                                       llvm::ConstantAsMetadata::get(beside)}));
    }
    llvm::IRBuilder<> b(call);
    call->replaceAllUsesWith(b.CreateLoad(call->getType(), g));
    call->eraseFromParent();
  }
  read->eraseFromParent();
  // A word's function stays in the object, called or not: metadata alone
  // does not keep it.
  llvm::SmallVector<llvm::GlobalValue *> named;
  for (const auto &[f, g] : words)
    named.push_back(f.first);
  llvm::appendToCompilerUsed(m, named);
}

bool readsStackDepths(const llvm::Module &m) {
  return llvm::any_of(m.globals(), [](const llvm::GlobalVariable &g) {
    return g.hasMetadata(kStackDepth);
  });
}

bool hasStackBounds(const llvm::Module &m) {
  return readsStackDepths(m) || llvm::any_of(m, [](const llvm::Function &f) {
           return !f.isDeclaration() &&
                  (f.hasFnAttribute(kLimit) || f.hasFnAttribute(kArgs) ||
                   f.hasFnAttribute(kFrame));
         });
}

void bindSupportEagerly(llvm::Module &m) {
  // Apple's loader binds everything at launch, and AArch64 would turn the
  // call into one through a register, which hides the callee.
  if (!m.getTargetTriple().isX86())
    return;
  m.setRtLibUseGOT();
  for (llvm::Function &f : m)
    if (f.isDeclaration() && !f.isIntrinsic())
      f.addFnAttr(llvm::Attribute::NonLazyBind);
}

// TargetMachine::addPassesToEmitFile, with ReadFrames before the printer and
// WriteDepths after it when `frames` is given, and with debug info without the
// pass that drops repeated records: on x86-64 it does not see the instruction
// references between them, so it drops one that ends an old value (#1858).
static bool emit(llvm::Module &m, llvm::TargetMachine &tm,
                 llvm::raw_pwrite_stream &os, bool assembly, Frames *frames,
                 std::string &error) {
  llvm::legacy::PassManager pm;
  auto *info = new llvm::MachineModuleInfoWrapperPass(&tm);
  auto &impl = static_cast<llvm::CodeGenTargetMachineImpl &>(tm);
  llvm::TargetPassConfig *config = impl.createPassConfig(pm);
  if (hasDebugInfo(m))
    config->disablePass(&llvm::RemoveRedundantDebugValuesID);
  pm.add(config);
  pm.add(info);
  llvm::TargetLibraryInfoImpl tlii(tm.getTargetTriple(), tm.Options.VecLib);
  pm.add(new llvm::TargetLibraryInfoWrapperPass(tlii));
  pm.add(new llvm::RuntimeLibraryInfoWrapper(tm.Options.MCOptions.ABIName,
                                             tm.Options.VecLib));
  if (config->addISelPasses()) {
    error = "the target cannot emit an object file";
    return false;
  }
  config->addMachinePasses();
  config->setInitialized();
  if (frames)
    pm.add(new ReadFrames(*frames));
  if (tm.addAsmPrinter(pm, os, nullptr,
                       assembly ? llvm::CodeGenFileType::AssemblyFile
                                : llvm::CodeGenFileType::ObjectFile,
                       info->getMMI().getContext())) {
    error = "the target cannot emit an object file";
    return false;
  }
  // Finalized before the printer, since a pass manager finalizes its passes
  // last to first.
  if (frames)
    pm.add(new WriteDepths(*frames, error));
  pm.add(llvm::createFreeMachineFunctionPass());
  pm.run(m);
  return true;
}

bool hasDebugInfo(const llvm::Module &m) {
  return m.getNamedMetadata("llvm.dbg.cu") != nullptr;
}

bool emitWithDebugInfo(llvm::Module &m, llvm::TargetMachine &tm,
                       llvm::raw_pwrite_stream &os, bool assembly,
                       std::string &error) {
  return emit(m, tm, os, assembly, nullptr, error);
}

bool emitCheckingStacks(llvm::Module &m, llvm::TargetMachine &tm,
                        llvm::raw_pwrite_stream &os, bool assembly,
                        std::string &error) {
  // Nothing reaches `os` until every bound holds, which is known only once
  // the whole module is laid out.
  Frames frames;
  llvm::SmallVector<char, 0> object;
  llvm::raw_svector_ostream laidOut(object);
  if (!emit(m, tm, laidOut, assembly, &frames, error) ||
      !check(m, frames, error) || !error.empty())
    return false;
  os.write(object.data(), object.size());
  return true;
}

} // namespace pia::codegen
