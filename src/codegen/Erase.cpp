#include "codegen/Erase.h"

#include "support/Cat.h"
#include "llvm/ADT/SetVector.h"
#include "llvm/ADT/SmallSet.h"
#include "llvm/Analysis/TargetTransformInfo.h"
#include "llvm/CodeGen/LivePhysRegs.h"
#include "llvm/CodeGen/MachineFrameInfo.h"
#include "llvm/CodeGen/MachineFunctionPass.h"
#include "llvm/CodeGen/MachineInstrBuilder.h"
#include "llvm/CodeGen/MachineRegisterInfo.h"
#include "llvm/CodeGen/TargetFrameLowering.h"
#include "llvm/CodeGen/TargetInstrInfo.h"
#include "llvm/CodeGen/TargetLowering.h"
#include "llvm/CodeGen/TargetRegisterInfo.h"
#include "llvm/CodeGen/TargetSubtargetInfo.h"
#include "llvm/IR/InlineAsm.h"
#include "llvm/IR/InstIterator.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/Module.h"
#include "llvm/Target/TargetMachine.h"
#include "llvm/Transforms/Utils/LowerMemIntrinsics.h"

namespace pia::codegen {

bool holdsSecrets(const llvm::Module &m) {
  return llvm::any_of(m, [](const llvm::Function &f) {
    return !f.isDeclaration() && f.hasFnAttribute(kHoldsSecret);
  });
}

void keepSecretsApart(llvm::Module &m) {
  for (llvm::Function &f : m) {
    if (!f.hasFnAttribute(kHoldsSecret))
      continue;
    for (llvm::Use &u : f.uses()) {
      auto *call = llvm::dyn_cast<llvm::CallBase>(u.getUser());
      if (call && call->isCallee(&u)) {
        if (!call->getFunction()->hasFnAttribute(kHoldsSecret))
          call->setIsNoInline();
      } else if (!f.isDeclaration()) {
        // The optimiser may find out later who calls it.
        f.removeFnAttr(llvm::Attribute::AlwaysInline);
        f.addFnAttr(llvm::Attribute::NoInline);
      }
    }
  }
}

// Whether `call` goes to a function that clears what it leaves.
static bool clears(const llvm::CallBase &call) {
  const llvm::Function *to = call.getCalledFunction();
  return to && to->hasFnAttribute(kHoldsSecret);
}

// Has no value be in a register that `call` is to keep while it runs: a
// function that keeps one may do so in its own frame, which only those that
// hold secrets clear.
static void keepNothingOver(llvm::CallBase &call, bool x86) {
  if (x86) {
    call.addFnAttr(
        llvm::Attribute::get(call.getContext(), "no_callee_saved_registers"));
    return;
  }
  std::string clobbers;
  for (unsigned r = 19; r <= 28; ++r)
    clobbers += cat(clobbers.empty() ? "" : ",", "~{x", std::to_string(r), "}");
  for (unsigned r = 8; r <= 15; ++r)
    clobbers += cat(",~{v", std::to_string(r), "}");
  auto *type =
      llvm::FunctionType::get(llvm::Type::getVoidTy(call.getContext()), false);
  auto *fence =
      llvm::InlineAsm::get(type, "", clobbers, /*hasSideEffects=*/true);
  llvm::CallInst::Create(type, fence, "", call.getIterator());
  if (llvm::Instruction *next = call.getNextNode())
    llvm::CallInst::Create(type, fence, "", next->getIterator());
}

void clearRegisters(llvm::Module &m, llvm::TargetMachine &tm) {
  for (llvm::Function &f : m) {
    if (f.isDeclaration() || !f.hasFnAttribute(kHoldsSecret))
      continue;
    f.addFnAttr("zero-call-used-regs", "used");
    // The frame is cleared before the function returns, and what a tail call
    // passes on would have to outlive it.
    f.addFnAttr("disable-tail-calls", "true");
    // The C library's copies leave what they copied in vector registers that
    // this code may not even know of.
    llvm::TargetTransformInfo tti = tm.getTargetTransformInfo(f);
    llvm::SmallVector<llvm::MemIntrinsic *> moves;
    llvm::SmallVector<llvm::CallBase *> calls;
    for (llvm::Instruction &i : llvm::instructions(f)) {
      if (auto *call = llvm::dyn_cast<llvm::CallBase>(&i);
          call && !llvm::isa<llvm::IntrinsicInst>(call) &&
          !call->isInlineAsm() && !call->doesNotReturn() && !clears(*call))
        calls.push_back(call);
      if (auto *move = llvm::dyn_cast<llvm::MemIntrinsic>(&i);
          move && move->getIntrinsicID() != llvm::Intrinsic::memcpy_inline)
        moves.push_back(move);
    }
    for (llvm::CallBase *call : calls)
      keepNothingOver(*call, tm.getTargetTriple().isX86());
    for (llvm::MemIntrinsic *move : moves) {
      // The code generator does a short one in place.
      auto *n = llvm::dyn_cast<llvm::ConstantInt>(move->getLength());
      if (n && n->getValue().ule(64))
        continue;
      if (auto *copy = llvm::dyn_cast<llvm::MemCpyInst>(move))
        llvm::expandMemCpyAsLoop(copy, tti);
      else if (auto *fill = llvm::dyn_cast<llvm::MemSetInst>(move))
        llvm::expandMemSetAsLoop(fill, tti);
      else if (!llvm::expandMemMoveAsLoop(llvm::cast<llvm::MemMoveInst>(move),
                                          tti))
        continue;
      move->eraseFromParent();
    }
  }
}

namespace {

// Bytes of the frame, from a register the frame is addressed by.
struct Range {
  llvm::Register base;
  int64_t from = 0, to = 0;
};

class Erase : public llvm::MachineFunctionPass {
public:
  // LLVM finds a pass by the address of its ID.
  static char ID; // NOLINT(readability-identifier-naming)
  explicit Erase(std::string &error)
      : llvm::MachineFunctionPass(ID), error_(error) {}

  llvm::StringRef getPassName() const override { return "Pia erasure"; }

  bool runOnMachineFunction(llvm::MachineFunction &mf) override {
    if (!mf.getFunction().hasFnAttribute(kHoldsSecret) ||
        mf.getFunction().hasFnAttribute(llvm::Attribute::Naked))
      return false;
    mf_ = &mf;
    tri_ = mf.getSubtarget().getRegisterInfo();
    tii_ = mf.getSubtarget().getInstrInfo();
    x86_ = mf.getTarget().getTargetTriple().isX86();
    const llvm::MachineFrameInfo &mfi = mf.getFrameInfo();
    if (!ranges()) {
      fail("a local of a size only the CPU tells");
      return false;
    }
    bool changed = false;
    for (llvm::MachineBasicBlock &bb : mf) {
      // The frame ends where the epilogue starts, which is not always in the
      // block that returns. One that returns with no epilogue has a frame
      // only in the red zone, or none on that path.
      auto at = llvm::find_if(bb, [](const llvm::MachineInstr &mi) {
        return mi.getFlag(llvm::MachineInstr::FrameDestroy);
      });
      if (at == bb.end() && bb.isReturnBlock() && mfi.getStackSize() == 0)
        at = bb.getFirstTerminator();
      if (at != bb.end() && (!ranges_.empty() || grown_))
        changed |= clear(bb, at, ranges_, /*running=*/true);
      // The caller's registers were kept below what is the end of the stack
      // by now, and may hold its secrets. arm64's flags are left from the
      // last comparison.
      if (bb.isReturnBlock() && !(x86_ && saved_.empty()))
        changed |= clear(bb, bb.getFirstTerminator(), saved_,
                         /*running=*/false);
    }
    return changed;
  }

private:
  void fail(llvm::StringRef what) {
    if (!error_.empty())
      error_ += "\n";
    error_ +=
        cat("the compiled code of '", mf_->getName().str(),
            "' cannot erase its secrets: it has ", what.str(), " (ADR 0104)");
  }

  llvm::Register stackPointer() const {
    return mf_->getSubtarget()
        .getTargetLowering()
        ->getStackPointerRegisterToSaveRestore();
  }

  // The bytes of the frame that are the function's own, next to each other
  // where they can be: every local and spill, and the arguments it passed on
  // the stack, but not the caller's registers. False if they are not of a
  // fixed size.
  bool ranges() {
    const llvm::MachineFrameInfo &mfi = mf_->getFrameInfo();
    const llvm::TargetFrameLowering &tfl =
        *mf_->getSubtarget().getFrameLowering();
    llvm::SmallSet<int, 16> saved;
    for (const llvm::CalleeSavedInfo &c : mfi.getCalleeSavedInfo())
      if (!c.isSpilledToReg())
        saved.insert(c.getFrameIdx());
    std::vector<Range> all, kept;
    for (int i = mfi.getObjectIndexBegin(); i < mfi.getObjectIndexEnd(); ++i) {
      if (mfi.isDeadObjectIndex(i) || mfi.getObjectSize(i) == 0)
        continue;
      const bool keep = i < 0 || saved.contains(i);
      Range r;
      llvm::StackOffset at = tfl.getFrameIndexReference(*mf_, i, r.base);
      if (!keep && (at.getScalable() != 0 ||
                    mfi.getStackID(i) != llvm::TargetStackID::Default))
        return false;
      r.from = at.getFixed();
      r.to = r.from + mfi.getObjectSize(i);
      (keep ? kept : all).push_back(r);
    }
    const llvm::Register sp = stackPointer();
    // Below them all is what the function made room for while it ran, as -O0
    // does for a local of an inner block.
    grown_.reset();
    if (mfi.hasVarSizedObjects()) {
      for (const Range &r : all.empty() ? kept : all) {
        if (grown_ && grown_->base != r.base)
          return false;
        if (!grown_ || r.from < grown_->from)
          grown_ = r;
      }
      if (!grown_)
        return false;
    }
    saved_.clear();
    llvm::SmallVector<int> slots(saved.begin(), saved.end());
    llvm::sort(slots, [&](int a, int b) {
      return mfi.getObjectOffset(a) < mfi.getObjectOffset(b);
    });
    for (int i : slots) {
      if (mfi.getStackID(i) != llvm::TargetStackID::Default)
        return false;
      const int64_t from = mfi.getObjectOffset(i) - tfl.getOffsetOfLocalArea();
      const int64_t to = from + mfi.getObjectSize(i);
      if (!saved_.empty() && saved_.back().to == from)
        saved_.back().to = to;
      else
        saved_.push_back({sp, from, to});
    }
    if (tfl.hasReservedCallFrame(*mf_) && mfi.isMaxCallFrameSizeComputed() &&
        mfi.getMaxCallFrameSize() > 0 && mfi.getStackSize() > 0)
      all.push_back({sp, 0, int64_t(mfi.getMaxCallFrameSize())});
    llvm::sort(all, [](const Range &a, const Range &b) {
      return std::pair(a.base.id(), a.from) < std::pair(b.base.id(), b.from);
    });
    ranges_.clear();
    for (const Range &r : all) {
      if (!ranges_.empty() && ranges_.back().base == r.base &&
          r.from <= ranges_.back().to + 16) {
        Range joined = ranges_.back();
        joined.to = std::max(joined.to, r.to);
        if (llvm::none_of(kept, [&](const Range &k) {
              return k.base != r.base ||
                     (k.from < joined.to && joined.from < k.to);
            })) {
          ranges_.back() = joined;
          continue;
        }
      }
      ranges_.push_back(r);
    }
    return true;
  }

  // Writes zeros over `ranges`, before `at`, and if the function is still
  // `running`, over what its frame grew by.
  bool clear(llvm::MachineBasicBlock &bb, llvm::MachineBasicBlock::iterator at,
             llvm::ArrayRef<Range> ranges, bool running) {
    llvm::LivePhysRegs live(*tri_);
    live.addLiveOuts(bb);
    for (auto i = bb.end(); i != at;)
      live.stepBackward(*--i);
    // By the names the assembler has for them.
    llvm::SmallVector<llvm::Register> taken;
    auto take = [&](std::initializer_list<llvm::StringRef> names) {
      for (llvm::StringRef n : names)
        for (unsigned r = 1; r < tri_->getNumRegs(); ++r)
          if (n.equals_insensitive(tri_->getName(r)) &&
              live.available(mf_->getRegInfo(), llvm::MCRegister(r))) {
            live.addReg(llvm::MCRegister(r));
            taken.push_back(r);
            return n.lower();
          }
      return std::string();
    };
    std::string text;
    if (x86_) {
      const std::string v = take({"xmm15", "xmm14", "xmm13", "xmm12", "xmm11",
                                  "xmm10", "xmm9", "xmm8"});
      const std::string p = take({"r11", "r10", "r9", "r8", "rsi", "rdi"});
      const std::string end = take({"r11", "r10", "r9", "r8", "rsi", "rdi"});
      const bool flags = !take({"eflags"}).empty();
      if (v.empty() || p.empty() || end.empty() || !flags) {
        fail("no register free at its end");
        return false;
      }
      if (running && grown_)
        text = cat(
            "\tmovq %rsp, %", p, "\n\tleaq ", std::to_string(grown_->from),
            "(%", llvm::StringRef(tri_->getName(grown_->base)).lower(), "), %",
            end, "\n8:\n\tcmpq %", end, ", %", p, "\n\tjae 9f\n\tmovq $$0, (%",
            p, ")\n\taddq $$8, %", p, "\n\tjmp 8b\n9:\n");
      text += x86(ranges, v, p, end);
    } else {
      const std::string v =
          take({"q31", "q30", "q29", "q28", "q27", "q26", "q25", "q24"});
      const std::string p = take({"x17", "x16", "x15", "x14", "x13", "x12"});
      const std::string end = take({"x17", "x16", "x15", "x14", "x13", "x12"});
      const bool flags = !take({"nzcv"}).empty();
      if (v.empty() || p.empty() || end.empty() || !flags) {
        fail("no register free at its end");
        return false;
      }
      if (running && grown_)
        text = cat("\tmov ", p, ", sp\n",
                   add(end, name(grown_->base), grown_->from), "8:\n\tcmp ", p,
                   ", ", end, "\n\tb.hs 9f\n\tstr xzr, [", p,
                   "], #8\n\tb 8b\n9:\n");
      text += cat(arm(ranges, v, p, end), "\tcmp xzr, xzr\n");
    }
    llvm::SmallSetVector<llvm::Register, 2> bases;
    if (running && grown_) {
      bases.insert(stackPointer());
      bases.insert(grown_->base);
    }
    for (const Range &r : ranges)
      bases.insert(r.base);
    put(bb, at, text, taken, bases.getArrayRef());
    return true;
  }

  // `move n, at` for each piece of the `n` bytes from `at`, the largest that
  // fits first.
  template <typename Fn>
  static void pieces(int64_t at, int64_t n, llvm::ArrayRef<int64_t> sizes,
                     Fn move) {
    for (int64_t size : sizes)
      for (; n >= size; n -= size, at += size)
        move(size, at);
  }

  std::string x86(llvm::ArrayRef<Range> ranges, llvm::StringRef v,
                  llvm::StringRef p, llvm::StringRef end) {
    const std::string wide = cat("%ymm", v.drop_front(3).str());
    std::string out =
        cat("\tvpxor %", v.str(), ", %", v.str(), ", %", v.str(), "\n");
    unsigned label = 1;
    for (Range r : ranges) {
      const std::string base =
          cat("(%", llvm::StringRef(tri_->getName(r.base)).lower(), ")");
      if (r.to - r.from > kUnrolled) {
        const int64_t n = (r.to - r.from) / 32 * 32;
        const std::string l = std::to_string(label++);
        out += cat("\tleaq ", std::to_string(r.from), base, ", %", p.str(),
                   "\n\tleaq ", std::to_string(r.from + n), base, ", %",
                   end.str(), "\n", l, ":\n\tvmovups ", wide, ", (%", p.str(),
                   ")\n\taddq $$32, %", p.str(), "\n\tcmpq %", end.str(), ", %",
                   p.str(), "\n\tjb ", l, "b\n");
        r.from += n;
      }
      pieces(r.from, r.to - r.from, {32, 16, 8, 4, 2, 1},
             [&](int64_t size, int64_t at) {
               out += "\t";
               out += size == 32   ? cat("vmovups ", wide, ", ")
                      : size == 16 ? cat("vmovups %", v.str(), ", ")
                      : size == 8  ? "movq $$0, "
                      : size == 4  ? "movl $$0, "
                      : size == 2  ? "movw $$0, "
                                   : "movb $$0, ";
               out += cat(std::to_string(at), base, "\n");
             });
    }
    return out;
  }

  // `add to, from, n`, whose immediates have 12 bits, shifted or not.
  static std::string add(const std::string &to, std::string from, int64_t n) {
    const char *op = n < 0 ? "sub " : "add ";
    const uint64_t by = n < 0 ? -n : n;
    std::string out;
    if (by >> 12) {
      out += cat("\t", op, to, ", ", from, ", #", std::to_string(by >> 12),
                 ", lsl #12\n");
      from = to;
    }
    if ((by & 4095) || !(by >> 12))
      out +=
          cat("\t", op, to, ", ", from, ", #", std::to_string(by & 4095), "\n");
    return out;
  }

  // What arm64's assembler calls `r`.
  std::string name(llvm::Register r) const {
    std::string n = llvm::StringRef(tri_->getName(r)).lower();
    return n == "fp" ? "x29" : n == "lr" ? "x30" : n;
  }

  std::string arm(llvm::ArrayRef<Range> ranges, llvm::StringRef v,
                  llvm::StringRef p, llvm::StringRef end) {
    std::string out;
    bool zeroed = false;
    unsigned label = 1;
    for (Range r : ranges) {
      out += add(p.str(), name(r.base), r.from);
      int64_t left = r.to - r.from;
      if (left > kUnrolled) {
        if (!zeroed)
          out += cat("\tmovi v", v.drop_front().str(), ".2d, #0\n");
        zeroed = true;
        const std::string l = std::to_string(label++);
        out += cat(add(end.str(), p.str(), left / 32 * 32), l, ":\n\tstp ",
                   v.str(), ", ", v.str(), ", [", p.str(), "], #32\n\tcmp ",
                   p.str(), ", ", end.str(), "\n\tb.lo ", l, "b\n");
        left %= 32;
      }
      pieces(0, left, {16, 8, 4, 2, 1}, [&](int64_t size, int64_t at) {
        out += cat("\t",
                   size == 16  ? "stp xzr, xzr"
                   : size == 8 ? "str xzr"
                   : size == 4 ? "str wzr"
                   : size == 2 ? "strh wzr"
                               : "strb wzr",
                   ", [", p.str(), ", #", std::to_string(at), "]\n");
      });
    }
    return out;
  }

  void put(llvm::MachineBasicBlock &bb, llvm::MachineBasicBlock::iterator at,
           const std::string &text, llvm::ArrayRef<llvm::Register> taken,
           llvm::ArrayRef<llvm::Register> bases) {
    using Flag = llvm::InlineAsm::Flag;
    using Kind = llvm::InlineAsm::Kind;
    const std::string all =
        cat(kEraseAsm.str(), "\n", llvm::StringRef(text).rtrim().str());
    auto mi = llvm::BuildMI(bb, at, llvm::DebugLoc(),
                            tii_->get(llvm::TargetOpcode::INLINEASM))
                  .addExternalSymbol(mf_->createExternalSymbolName(all))
                  .addImm(llvm::InlineAsm::Extra_HasSideEffects |
                          llvm::InlineAsm::Extra_MayStore);
    for (llvm::Register r : bases)
      mi.addImm(Flag(Kind::RegUse, 1)).addReg(r);
    for (llvm::Register r : taken)
      mi.addImm(Flag(Kind::Clobber, 1))
          .addReg(r, llvm::RegState::Define | llvm::RegState::EarlyClobber |
                         llvm::RegState::Dead);
  }

  // How many bytes are cleared with no loop.
  static constexpr int64_t kUnrolled = 256;

  std::string &error_;
  llvm::MachineFunction *mf_ = nullptr;
  const llvm::TargetRegisterInfo *tri_ = nullptr;
  const llvm::TargetInstrInfo *tii_ = nullptr;
  bool x86_ = false;
  // Of the function's own, by where they are while it runs, and of the
  // caller's registers, from the stack pointer when it returns.
  std::vector<Range> ranges_, saved_;
  // Where the frame started, if it grew while the function ran.
  std::optional<Range> grown_;
};

char Erase::ID = 0;

} // namespace

llvm::FunctionPass *createErasePass(std::string &error) {
  return new Erase(error);
}

} // namespace pia::codegen
