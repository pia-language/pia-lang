#include "codegen/StackCheck.h"
#include "codegen/Erase.h"
#include "codegen/SecretCheck.h"
#include "codegen/Stages.h"

#include <algorithm>
#include <map>
#include <optional>

#include "cert/Certificate.h"
#include "dialect/PiaDialect.h"
#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/Dialect/LLVMIR/LLVMDialect.h"
#include "mlir/Interfaces/FunctionInterfaces.h"
#include "support/Cat.h"
#include "llvm/ADT/MapVector.h"
#include "llvm/ADT/SmallPtrSet.h"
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
#include "llvm/IR/InlineAsm.h"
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
constexpr llvm::StringLiteral kApart = "pia-stack-apart";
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

// A function that switches arm64's data-independent timing on and calls its
// own code (kDitBody) is one function to the source, so its frame is both.
void joinSwitched(Frames &frames) {
  for (auto &[name, f] : frames) {
    auto body = frames.find(cat(name, kDitBody.str()));
    if (body == frames.end() || !llvm::is_contained(f.calls, body->first))
      continue;
    const uint64_t own = std::max(f.size, kMinFrame);
    f = body->second;
    f.size = own + std::max(f.size, kMinFrame);
  }
}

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
    std::vector<Loaded> loaded;
    bool registers = false;
    for (const llvm::MachineBasicBlock &bb : mf)
      for (const llvm::MachineInstr &mi : bb.instrs()) {
        // An assembly block's text is a symbol operand, but names nothing.
        if (mi.isInlineAsm())
          continue;
        std::optional<std::string> named;
        bool routine = false;
        for (const llvm::MachineOperand &o : mi.operands()) {
          if (o.isSymbol()) {
            named = o.getSymbolName();
            routine = true;
          } else if (o.isGlobal()) {
            if (auto *g = llvm::dyn_cast<llvm::Function>(
                    o.getGlobal()->stripPointerCastsAndAliases())) {
              named = g->getName().str();
              routine = false;
            }
          }
        }
        if (!mi.isCall()) {
          if (named)
            loaded.push_back({*named, routine});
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
  // A function whose address the code loads. The code generator names a
  // routine it calls by itself, such as memcpy for a large copy, by a symbol,
  // and a function of the module by its global.
  struct Loaded {
    std::string name;
    bool routine;
  };

  // A call through a register is one the source makes through a reference or
  // a box, or a call of a function bound eagerly (bindSupportEagerly) whose
  // address was loaded once for several calls. The second kind's callees are
  // the functions whose addresses the code loads and the IR calls by name,
  // and the code generator's own routines, which no call in the IR names,
  // also when the module declares a function of the same name (#2647).
  static void readRegisters(const llvm::Function &fn,
                            const std::vector<Loaded> &loaded,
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
    for (const auto &[g, routine] : loaded) {
      if (!routine && !direct.contains(g))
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
  WriteDepths(Frames &frames, std::string &error)
      : llvm::MachineFunctionPass(ID), frames_(frames), error_(error) {}

  llvm::StringRef getPassName() const override { return "Pia stack depths"; }

  void getAnalysisUsage(llvm::AnalysisUsage &au) const override {
    au.setPreservesAll();
    llvm::MachineFunctionPass::getAnalysisUsage(au);
  }

  bool runOnMachineFunction(llvm::MachineFunction &) override { return false; }

  bool doFinalization(llvm::Module &m) override {
    joinSwitched(frames_);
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
    recordStacks(m, all);
    return true;
  }

  // Adds the stack each exported function with a bound uses to the module's
  // certificate. A linked program's bitcode holds one for each module, and
  // which of them a function belongs to is not known there, so those stay
  // as their own objects had them.
  void recordStacks(llvm::Module &m, Depths &depths) {
    llvm::GlobalVariable *old = m.getGlobalVariable(kCertGlobal, true);
    size_t certs = llvm::count_if(m.globals(), [](const auto &g) {
      return g.getName().starts_with(kCertGlobal);
    });
    if (!old || certs != 1 || !old->hasInitializer())
      return;
    auto *bytes =
        llvm::dyn_cast<llvm::ConstantDataArray>(old->getInitializer());
    std::string error;
    std::optional<cert::Certificate> c;
    if (bytes && bytes->isString())
      c = cert::decode(bytes->getAsString().str(), error);
    if (!c)
      return;
    c->stacks.clear();
    llvm::StringSet<> seen;
    for (const auto &[name, frame] : frames_) {
      const llvm::Function *f = m.getFunction(name);
      if (!f || !f->hasExternalLinkage() || !f->hasFnAttribute(kSource))
        continue;
      cert::StackUse use;
      use.function = depths.source(name);
      std::string why;
      if (f->hasFnAttribute(kArgs)) {
        use.bytes = Depths::bytes(frame);
      } else if (uint64_t limit = 0;
                 f->hasFnAttribute(kLimit) &&
                 !f->getFnAttribute(kLimit).getValueAsString().getAsInteger(
                     10, limit)) {
        std::optional<uint64_t> d = depths.of(name, why);
        if (!d)
          continue; // check() reports it
        use.bytes = *d;
        use.limit = limit;
      } else {
        continue;
      }
      if (seen.insert(use.function).second)
        c->stacks.push_back(std::move(use));
    }
    if (c->stacks.empty())
      return;
    llvm::Constant *text = llvm::ConstantDataArray::getString(
        m.getContext(), cert::encode(*c), /*AddNull=*/false);
    auto *cert = new llvm::GlobalVariable(m, text->getType(), true,
                                          old->getLinkage(), text, "", old);
    cert->copyAttributesFrom(old);
    old->replaceAllUsesWith(cert);
    cert->takeName(old);
    old->eraseFromParent();
  }

  static void settle(llvm::GlobalVariable &g, uint64_t bytes) {
    g.setInitializer(llvm::ConstantInt::get(g.getValueType(), bytes));
    g.setExternallyInitialized(false);
  }

private:
  Frames &frames_;
  std::string &error_;
};

char WriteDepths::ID = 0;

bool check(const llvm::Module &m, Frames &frames, std::string &error) {
  joinSwitched(frames);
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
    if (f->hasAttr("pia.holds_secret"))
      m.attrs.emplace_back(kHoldsSecret.str(), "");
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
    if (f->hasAttr("pia.stack_apart"))
      m.attrs.emplace_back(kApart.str(), "");
    if (auto w = f->getAttrOfType<mlir::LocationAttr>("pia.stack_where"))
      m.attrs.emplace_back(kWhere.str(), place(w));
    for (llvm::StringRef a :
         {"pia.holds_secret", "pia.stack_source", "pia.stack_limit",
          "pia.stack_extern", "pia.stack_through", "pia.stack_bound",
          "pia.stack_where", "pia.stack_proved", "pia.stack_frame",
          "pia.stack_frame_where", "pia.stack_apart"})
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
  // A program may keep the switch to a coroutine's stack, whose routines
  // switchForeignCalls writes, and no function with a bound.
  for (llvm::StringRef name :
       {"__pia_enter_stack", "__pia_leave_stack", "__pia_run_part"})
    if (const llvm::Function *f = m.getFunction(name);
        f && f->isDeclaration() && !f->use_empty())
      return true;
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
  // While the epilogue still follows all that the function does: the passes
  // after this one mix the two.
  config->insertPass(&llvm::PrologEpilogCodeInserterID, createErasePass(error));
  config->addMachinePasses();
  config->setInitialized();
  if (frames)
    pm.add(new ReadFrames(*frames));
  pm.add(createSecretCheckPass(error));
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

// --- foreign calls on the thread's own stack ------------------------------

// 0 while the thread runs on its own stack. On a coroutine's, the address of
// the context (Pia.Coro.Switch) that code on the thread's stack was left in,
// whose first word is its stack pointer.
static constexpr llvm::StringLiteral kThreadStack = "__pia_thread_stack";
static constexpr llvm::StringLiteral kEnter = "__pia_enter_stack";
static constexpr llvm::StringLiteral kLeave = "__pia_leave_stack";
static constexpr llvm::StringLiteral kRunPart = "__pia_run_part";
static constexpr llvm::StringLiteral kOnThread = "__pia_call_on_thread";
static constexpr llvm::StringLiteral kCrossOver = "__pia_cross_over";

// One word for the whole program, whichever objects read it. ELF code reads
// it with no call, and Apple's through a routine that allocates the word on a
// thread's first use of it. `enter` is that first use, on the thread's stack.
static llvm::GlobalVariable *threadStack(llvm::Module &m) {
  if (llvm::GlobalVariable *g = m.getNamedGlobal(kThreadStack))
    return g;
  llvm::Type *word = llvm::Type::getInt64Ty(m.getContext());
  auto *g = new llvm::GlobalVariable(
      m, word, /*isConstant=*/false, llvm::GlobalValue::LinkOnceODRLinkage,
      llvm::ConstantInt::get(word, 0), kThreadStack, nullptr,
      llvm::GlobalValue::InitialExecTLSModel);
  if (m.getTargetTriple().supportsCOMDAT())
    g->setComdat(m.getOrInsertComdat(kThreadStack));
  return g;
}

// Gives `f` its body's first block. Each routine that reads the word is a
// call, since code may go on to another thread at a switch, and the address
// of a thread's word must not be kept across one.
static llvm::BasicBlock *routine(llvm::Function &f) {
  llvm::Module &m = *f.getParent();
  f.setLinkage(llvm::GlobalValue::LinkOnceODRLinkage);
  if (m.getTargetTriple().supportsCOMDAT())
    f.setComdat(m.getOrInsertComdat(f.getName()));
  // What -g said of it is of a declaration.
  f.setSubprogram(nullptr);
  f.removeFnAttr(kExtern);
  f.addFnAttr(llvm::Attribute::NoInline);
  f.addFnAttr(llvm::Attribute::NoUnwind);
  f.setUWTableKind(llvm::UWTableKind::Async);
  // What Apple's routine uses once the thread has the word is not in the
  // object.
  if (m.getTargetTriple().isOSDarwin())
    f.addFnAttr(kProved, std::to_string(kForeignStack));
  return llvm::BasicBlock::Create(m.getContext(), "entry", &f);
}

// `cross_over(code, args, sp)` calls `code(args)` on the stack `sp` is the
// pointer of, below what a leaf may keep under it, or on this one for 0. The
// frame pointer finds the way back, for the code and for a debugger.
static llvm::Function *crossOver(llvm::Module &m) {
  if (llvm::Function *f = m.getFunction(kCrossOver))
    return f;
  llvm::LLVMContext &ctx = m.getContext();
  llvm::Type *ptr = llvm::PointerType::get(ctx, 0);
  auto *type =
      llvm::FunctionType::get(llvm::Type::getVoidTy(ctx),
                              {ptr, ptr, llvm::Type::getInt64Ty(ctx)}, false);
  auto *f = llvm::Function::Create(type, llvm::GlobalValue::InternalLinkage,
                                   kCrossOver, m);
  f->addFnAttr(llvm::Attribute::Naked);
  f->addFnAttr(llvm::Attribute::NoInline);
  f->addFnAttr(llvm::Attribute::NoUnwind);
  f->setUWTableKind(llvm::UWTableKind::Async);
  // The return address and the frame pointer.
  f->addFnAttr(kProved, "16");
  llvm::StringRef code =
      m.getTargetTriple().isX86()
          ? "pushq %rbp\n.cfi_def_cfa_offset 16\n.cfi_offset %rbp, -16\n"
            "movq %rsp, %rbp\n.cfi_def_cfa_register %rbp\n"
            "movq %rdi, %rax\nmovq %rsi, %rdi\ntestq %rdx, %rdx\nje 1f\n"
            "leaq -128(%rdx), %rsp\nandq $$-16, %rsp\n1:\ncallq *%rax\n"
            "movq %rbp, %rsp\npopq %rbp\n.cfi_def_cfa %rsp, 8\nretq"
          : "stp x29, x30, [sp, #-16]!\n.cfi_def_cfa_offset 16\n"
            ".cfi_offset w30, -8\n.cfi_offset w29, -16\n"
            "mov x29, sp\n.cfi_def_cfa w29, 16\n"
            "mov x9, x0\nmov x0, x1\ncbz x2, 1f\n"
            "sub x2, x2, #128\nand x2, x2, #0xfffffffffffffff0\nmov sp, x2\n"
            "1:\nblr x9\n"
            "mov sp, x29\n.cfi_def_cfa wsp, 16\n"
            "ldp x29, x30, [sp], #16\n.cfi_def_cfa_offset 0\n"
            ".cfi_restore w30\n.cfi_restore w29\nret";
  llvm::IRBuilder<> b(llvm::BasicBlock::Create(ctx, "entry", f));
  b.CreateCall(llvm::InlineAsm::get(
      llvm::FunctionType::get(b.getVoidTy(), false), code, "",
      /*hasSideEffects=*/true));
  b.CreateUnreachable();
  return f;
}

// `call_on_thread(code, args)` calls `code(args)` on the thread's own stack.
// The word is 0 while it runs, so Pia code that C calls back is on the
// thread's stack like any other.
static llvm::Function *callOnThread(llvm::Module &m) {
  if (llvm::Function *f = m.getFunction(kOnThread))
    return f;
  llvm::LLVMContext &ctx = m.getContext();
  llvm::Type *ptr = llvm::PointerType::get(ctx, 0);
  llvm::Function *cross = crossOver(m);
  auto *f = llvm::Function::Create(
      llvm::FunctionType::get(llvm::Type::getVoidTy(ctx), {ptr, ptr}, false),
      llvm::GlobalValue::ExternalLinkage, kOnThread, m);
  llvm::GlobalVariable *g = threadStack(m);
  llvm::BasicBlock *entry = routine(*f);
  // Its code is the same in every object, but calls one that is not shared.
  f->setComdat(nullptr);
  f->setLinkage(llvm::GlobalValue::InternalLinkage);
  if (!f->hasFnAttribute(kProved)) {
    f->addFnAttr(kLimit, std::to_string(kForeignStack));
    f->addFnAttr(kWhere, "piac");
  }
  auto *away = llvm::BasicBlock::Create(ctx, "away", f);
  auto *go = llvm::BasicBlock::Create(ctx, "go", f);
  auto *back = llvm::BasicBlock::Create(ctx, "back", f);
  auto *done = llvm::BasicBlock::Create(ctx, "done", f);
  llvm::IRBuilder<> b(entry);
  llvm::Type *word = b.getInt64Ty();
  llvm::Value *at = b.CreateLoad(word, b.CreateThreadLocalAddress(g));
  llvm::Value *home = b.CreateICmpEQ(at, b.getInt64(0));
  b.CreateCondBr(home, go, away);
  b.SetInsertPoint(away);
  llvm::Value *sp = b.CreateLoad(word, b.CreateIntToPtr(at, ptr));
  b.CreateStore(b.getInt64(0), b.CreateThreadLocalAddress(g));
  b.CreateBr(go);
  b.SetInsertPoint(go);
  llvm::PHINode *to = b.CreatePHI(word, 2);
  to->addIncoming(b.getInt64(0), entry);
  to->addIncoming(sp, away);
  b.CreateCall(cross, {f->getArg(0), f->getArg(1), to});
  b.CreateCondBr(home, done, back);
  b.SetInsertPoint(back);
  b.CreateStore(at, b.CreateThreadLocalAddress(g));
  b.CreateBr(done);
  b.SetInsertPoint(done);
  b.CreateRetVoid();
  return f;
}

// A C function whose stack nothing states, or a function of another module
// that IRGen found cannot suspend the stack it is called from. Any other
// Pia function is marked as the source's, and has a bound or is an error.
static bool isForeign(const llvm::Function *f) {
  return f && f->isDeclaration() && !f->isIntrinsic() &&
         (f->hasFnAttribute(kApart) || !f->hasFnAttribute(kSource)) &&
         !f->hasFnAttribute(kExtern) && !f->hasFnAttribute(kLimit) &&
         !isSupport(f->getName());
}

// The function `call` names, also where the two disagree on its type: two
// modules may give one C function types of their own, and a linked unit
// declares it once.
static llvm::Function *namedBy(const llvm::CallInst *call) {
  return llvm::dyn_cast<llvm::Function>(call->getCalledOperand());
}

// Has `call` go through `call_on_thread`: its arguments travel in a record in
// the caller's frame, and a routine of its own makes the call as it was
// written, whatever its convention, and puts the result there.
static void crossTo(llvm::CallInst *call) {
  llvm::Module &m = *call->getModule();
  llvm::LLVMContext &ctx = m.getContext();
  llvm::Type *ptr = llvm::PointerType::get(ctx, 0);
  llvm::SmallVector<llvm::Type *> fields;
  for (llvm::Value *a : call->args())
    fields.push_back(a->getType());
  bool returns = !call->getType()->isVoidTy();
  if (returns)
    fields.push_back(call->getType());
  auto *record = llvm::StructType::get(ctx, fields);
  auto *over = llvm::Function::Create(
      llvm::FunctionType::get(llvm::Type::getVoidTy(ctx), {ptr}, false),
      llvm::GlobalValue::InternalLinkage,
      cat(namedBy(call)->getName().str(), ".on_thread"), m);
  over->addFnAttr(llvm::Attribute::NoInline);
  over->setUWTableKind(llvm::UWTableKind::Async);
  {
    llvm::IRBuilder<> b(llvm::BasicBlock::Create(ctx, "entry", over));
    llvm::SmallVector<llvm::Value *> args;
    for (unsigned i = 0; i < call->arg_size(); ++i)
      args.push_back(b.CreateLoad(
          fields[i], b.CreateStructGEP(record, over->getArg(0), i)));
    auto *inner = llvm::cast<llvm::CallInst>(call->clone());
    for (auto [i, a] : llvm::enumerate(args))
      inner->setArgOperand(i, a);
    inner->setTailCallKind(llvm::CallInst::TCK_None);
    inner->setDebugLoc({});
    inner->dropUnknownNonDebugMetadata();
    b.Insert(inner);
    if (returns)
      b.CreateStore(
          inner, b.CreateStructGEP(record, over->getArg(0), call->arg_size()));
    b.CreateRetVoid();
  }
  llvm::BasicBlock &first = call->getFunction()->getEntryBlock();
  auto *held =
      new llvm::AllocaInst(record, m.getDataLayout().getAllocaAddrSpace(),
                           "foreign", first.getFirstInsertionPt());
  llvm::IRBuilder<> b(call);
  for (unsigned i = 0; i < call->arg_size(); ++i)
    b.CreateStore(call->getArgOperand(i), b.CreateStructGEP(record, held, i));
  b.CreateCall(callOnThread(m), {over, held});
  if (returns) {
    llvm::Value *r = b.CreateLoad(
        call->getType(), b.CreateStructGEP(record, held, call->arg_size()));
    r->takeName(call);
    call->replaceAllUsesWith(r);
  }
  call->eraseFromParent();
}

void switchForeignCalls(llvm::Module &m) {
  // The code a bound covers: what the functions with one, and those a word
  // reads the depth of, call.
  llvm::SmallVector<llvm::Function *> next;
  llvm::SmallPtrSet<llvm::Function *, 16> covered;
  auto cover = [&](llvm::Function *f) {
    if (f && !f->isDeclaration() && covered.insert(f).second)
      next.push_back(f);
  };
  for (llvm::Function &f : m)
    if (f.hasFnAttribute(kLimit) || f.hasFnAttribute(kArgs) ||
        f.hasFnAttribute(kProved))
      cover(&f);
  for (const llvm::GlobalVariable &g : m.globals())
    if (const llvm::Function *f = depthOf(g))
      cover(m.getFunction(f->getName()));
  llvm::SmallVector<llvm::CallInst *> foreign;
  while (!next.empty())
    for (llvm::Instruction &i : llvm::instructions(next.pop_back_val()))
      if (auto *call = llvm::dyn_cast<llvm::CallInst>(&i)) {
        llvm::Function *callee = namedBy(call);
        if (isForeign(callee))
          foreign.push_back(call);
        else
          cover(callee);
      }
  for (llvm::CallInst *call : foreign)
    crossTo(call);

  llvm::Type *word = llvm::Type::getInt64Ty(m.getContext());
  // `enter c`: the thread leaves its own stack, at the context `c`, unless it
  // has already. Gives what the word was.
  if (llvm::Function *f = m.getFunction(kEnter); f && f->isDeclaration()) {
    llvm::GlobalVariable *g = threadStack(m);
    llvm::IRBuilder<> b(routine(*f));
    llvm::Value *at = b.CreateThreadLocalAddress(g);
    llvm::Value *was = b.CreateLoad(word, at);
    b.CreateStore(
        b.CreateSelect(b.CreateICmpEQ(was, b.getInt64(0)), f->getArg(0), was),
        at);
    b.CreateRet(was);
  }
  // `leave ()`: the thread is on its own stack again.
  if (llvm::Function *f = m.getFunction(kLeave); f && f->isDeclaration()) {
    llvm::GlobalVariable *g = threadStack(m);
    llvm::IRBuilder<> b(routine(*f));
    b.CreateStore(b.getInt64(0), b.CreateThreadLocalAddress(g));
    b.CreateRetVoid();
  }
  // `run_part code env lo hi`: calls the part of a spread that `code` is the
  // address of (Spreads.h). It is C to the code that calls it, so it runs on
  // the thread's own stack.
  if (llvm::Function *f = m.getFunction(kRunPart); f && f->isDeclaration()) {
    llvm::IRBuilder<> b(routine(*f));
    llvm::Type *ptr = llvm::PointerType::get(m.getContext(), 0);
    b.CreateCall(
        llvm::FunctionType::get(b.getVoidTy(), {ptr, word, word}, false),
        b.CreateIntToPtr(f->getArg(0), ptr),
        {b.CreateIntToPtr(f->getArg(1), ptr), f->getArg(2), f->getArg(3)});
    b.CreateRetVoid();
  }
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

bool emitCheckingSecrets(llvm::Module &m, llvm::TargetMachine &tm,
                         llvm::raw_pwrite_stream &os, bool assembly,
                         std::string &error) {
  llvm::SmallVector<char, 0> object;
  llvm::raw_svector_ostream made(object);
  if (!emit(m, tm, made, assembly, nullptr, error) || !error.empty())
    return false;
  os.write(object.data(), object.size());
  return true;
}

} // namespace pia::codegen
