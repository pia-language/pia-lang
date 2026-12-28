#include "codegen/ThreadSlots.h"

#include <string>

#include "support/Cat.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/SetVector.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/AsmParser/Parser.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/InlineAsm.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/MDBuilder.h"
#include "llvm/Linker/Linker.h"
#include "llvm/Support/ErrorHandling.h"
#include "llvm/Support/SourceMgr.h"
#include "llvm/Transforms/Utils/BasicBlockUtils.h"
#include "llvm/Transforms/Utils/ModuleUtils.h"

namespace pia::codegen {

static constexpr llvm::StringLiteral kFind = kThreadSlotRoutines[0];

// The slots that are taken, a bit each. Slot 0 is no thread's, so that a
// thread's word is 0 until it has one. Taking a slot acquires what giving it
// back released: the next thread to have it sees the states as the last one
// left them.
static constexpr llvm::StringLiteral kShared = R"(
@__pia_thread_slots = linkonce_odr global [16 x i64] [i64 1, i64 0, i64 0, i64 0, i64 0, i64 0, i64 0, i64 0, i64 0, i64 0, i64 0, i64 0, i64 0, i64 0, i64 0, i64 0]$OWN, align 128
@__pia_thread_key = linkonce_odr global i64 0$OWN, align 8
@__pia_no_slot = private unnamed_addr constant [57 x i8] c"pia: more than 1023 threads use the program's own state\0A\00"

declare i32 @pthread_key_create(ptr, ptr)
declare i32 @pthread_key_delete($KEY)
declare i32 @pthread_setspecific($KEY, ptr)
declare i64 @write(i32, ptr, i64)
declare i64 @llvm.cttz.i64(i64, i1)
declare void @llvm.trap()

define linkonce_odr i64 @__pia_claim_thread_slot() #0$COMDAT {
entry:
  br label %word
word:
  %i = phi i64 [ 0, %entry ], [ %i, %take ], [ %next, %full ]
  %at = getelementptr inbounds [16 x i64], ptr @__pia_thread_slots, i64 0, i64 %i
  %w = load atomic i64, ptr %at monotonic, align 8
  %none = icmp eq i64 %w, -1
  br i1 %none, label %full, label %take
take:
  %open = xor i64 %w, -1
  %k = call i64 @llvm.cttz.i64(i64 %open, i1 true)
  %bit = shl nuw i64 1, %k
  %all = or i64 %w, %bit
  %was = cmpxchg ptr %at, i64 %w, i64 %all acquire monotonic, align 8
  %mine = extractvalue { i64, i1 } %was, 1
  br i1 %mine, label %done, label %word
full:
  %next = add nuw nsw i64 %i, 1
  %end = icmp eq i64 %next, 16
  br i1 %end, label %out, label %word
done:
  %base = shl nuw nsw i64 %i, 6
  %slot = or disjoint i64 %base, %k
  ret i64 %slot
out:
  ret i64 0
}

define linkonce_odr void @__pia_free_thread_slot(i64 %slot) #0$COMDAT {
  %i = lshr i64 %slot, 6
  %k = and i64 %slot, 63
  %bit = shl nuw i64 1, %k
  %keep = xor i64 %bit, -1
  %at = getelementptr inbounds [16 x i64], ptr @__pia_thread_slots, i64 0, i64 %i
  %was = atomicrmw and ptr %at, i64 %keep release, align 8
  ret void
}

; A key whose destructor gives a thread's slot back, made once.
define linkonce_odr $KEY @__pia_thread_slot_key() #0$COMDAT {
entry:
  %made = alloca i64, align 8
  %had = load atomic i64, ptr @__pia_thread_key acquire, align 8
  %some = icmp ne i64 %had, 0
  br i1 %some, label %done, label %make
make:
  store i64 0, ptr %made, align 8
  %r = call i32 @pthread_key_create(ptr %made, ptr @__pia_end_thread_slot)
  %bad = icmp ne i32 %r, 0
  br i1 %bad, label %fail, label %keep
fail:
  call void @llvm.trap()
  unreachable
keep:
  %new = load $KEY, ptr %made, align 8
  %wide = zext i32 $LOW to i64
  %one = add i64 %wide, 1
  %x = cmpxchg ptr @__pia_thread_key, i64 0, i64 %one acq_rel acquire, align 8
  %won = extractvalue { i64, i1 } %x, 1
  br i1 %won, label %done, label %lost
lost:
  %d = call i32 @pthread_key_delete($KEY %new)
  %other = extractvalue { i64, i1 } %x, 0
  br label %done
done:
  %held = phi i64 [ %had, %entry ], [ %one, %keep ], [ %other, %lost ]
  %key64 = sub i64 %held, 1
  $NARROW
  ret $KEY %key
}

define linkonce_odr i64 @__pia_find_thread_slot() #0$COMDAT {
  $FAST
new:
  %slot = call i64 @__pia_claim_thread_slot()
  %none = icmp eq i64 %slot, 0
  br i1 %none, label %fail, label %have
fail:
  %said = call i64 @write(i32 2, ptr @__pia_no_slot, i64 56)
  call void @llvm.trap()
  unreachable
have:
  %k = call $KEY @__pia_thread_slot_key()
  %p = inttoptr i64 %slot to ptr
  %s = call i32 @pthread_setspecific($KEY %k, ptr %p)
  call void @__pia_set_thread_slot(i64 %slot)
  ret i64 %slot
old:
  ret i64 %was
}

attributes #0 = { noinline nounwind uwtable }
)";

// Where a thread's slot is: a word of its own, which code for ELF reads with
// two loads.
static constexpr llvm::StringLiteral kElf = R"(
@__pia_thread_slot = linkonce_odr thread_local(initialexec) global i64 0$OWN, align 8
declare ptr @llvm.threadlocal.address.p0(ptr)

define linkonce_odr void @__pia_set_thread_slot(i64 %slot) #0$COMDAT {
  %at = call ptr @llvm.threadlocal.address.p0(ptr @__pia_thread_slot)
  store i64 %slot, ptr %at, align 8
  ret void
}

define linkonce_odr void @__pia_give_thread_slot() #0$COMDAT {
  %at = call ptr @llvm.threadlocal.address.p0(ptr @__pia_thread_slot)
  %slot = load i64, ptr %at, align 8
  store i64 0, ptr %at, align 8
  call void @__pia_free_thread_slot(i64 %slot)
  ret void
}

; As a thread ends that claimed its slot itself.
define linkonce_odr void @__pia_end_thread_slot(ptr %slot) #0$COMDAT {
  call void @__pia_give_thread_slot()
  ret void
}
)";

// Apple's code reads a thread's word through a call whichever way it is kept.
// This is the key's value, which code that `pia repl` loads can have too.
static constexpr llvm::StringLiteral kDarwin = R"(
declare ptr @pthread_getspecific(i64)

define linkonce_odr void @__pia_set_thread_slot(i64 %slot) #0 {
  %k = call i64 @__pia_thread_slot_key()
  %p = inttoptr i64 %slot to ptr
  %s = call i32 @pthread_setspecific(i64 %k, ptr %p)
  ret void
}

define linkonce_odr void @__pia_give_thread_slot() #0 {
  %k = call i64 @__pia_thread_slot_key()
  %p = call ptr @pthread_getspecific(i64 %k)
  %slot = ptrtoint ptr %p to i64
  %s = call i32 @pthread_setspecific(i64 %k, ptr null)
  call void @__pia_free_thread_slot(i64 %slot)
  ret void
}

; As a thread ends that claimed its slot itself: its word is 0 already.
define linkonce_odr void @__pia_end_thread_slot(ptr %p) #0 {
  %slot = ptrtoint ptr %p to i64
  call void @__pia_free_thread_slot(i64 %slot)
  ret void
}
)";

static constexpr llvm::StringLiteral kFastElf =
    R"(%at = call ptr @llvm.threadlocal.address.p0(ptr @__pia_thread_slot)
  %was = load i64, ptr %at, align 8
  %has = icmp ne i64 %was, 0
  br i1 %has, label %old, label %new)";

static constexpr llvm::StringLiteral kFastDarwin =
    R"(%key = call i64 @__pia_thread_slot_key()
  %word = call ptr @pthread_getspecific(i64 %key)
  %was = ptrtoint ptr %word to i64
  %has = icmp ne i64 %was, 0
  br i1 %has, label %old, label %new)";

static void replaceAll(std::string &text, llvm::StringRef from,
                       llvm::StringRef to) {
  for (size_t at = 0; (at = text.find(from, at)) != std::string::npos;
       at += to.size())
    text.replace(at, from.size(), to);
}

// The thread's word, read where it says: LLVM may otherwise keep the address
// of one thread's word for code that goes on in another. Its own offset is
// the same in every thread.
static llvm::Value *readWord(llvm::IRBuilder<> &b) {
  auto *type = llvm::FunctionType::get(b.getInt64Ty(), false);
  return b.CreateCall(llvm::InlineAsm::get(
      type, "movq __pia_thread_slot@GOTTPOFF(%rip), $0\n\tmovq %fs:($0), $0",
      "=r",
      /*hasSideEffects=*/true));
}

// The calls of `my`, once each that has the answer of the one before it is
// gone: code is in one thread until it calls something.
static llvm::SmallVector<llvm::CallInst *> callsLeft(llvm::Function &my) {
  llvm::SmallSetVector<llvm::BasicBlock *, 16> blocks;
  for (llvm::User *u : my.users())
    blocks.insert(llvm::cast<llvm::CallInst>(u)->getParent());
  llvm::SmallVector<llvm::CallInst *> calls;
  for (llvm::BasicBlock *block : blocks) {
    llvm::CallInst *known = nullptr;
    for (llvm::Instruction &i : llvm::make_early_inc_range(*block)) {
      auto *call = llvm::dyn_cast<llvm::CallBase>(&i);
      if (!call || llvm::isa<llvm::IntrinsicInst>(call))
        continue;
      if (call->getCalledFunction() != &my) {
        known = nullptr;
      } else if (known) {
        call->replaceAllUsesWith(known);
        call->eraseFromParent();
      } else {
        known = llvm::cast<llvm::CallInst>(call);
        calls.push_back(known);
      }
    }
  }
  return calls;
}

// Gives the calls of `kMyThreadSlot` that are left, now of the routine.
static llvm::SmallVector<llvm::CallInst *> nameRoutine(llvm::Module &m) {
  llvm::Function *my = m.getFunction(kMyThreadSlot);
  if (!my)
    return {};
  llvm::SmallVector<llvm::CallInst *> calls = callsLeft(*my);
  my->setMemoryEffects(llvm::MemoryEffects::unknown());
  my->setName(kFind);
  return calls;
}

void callThreadSlots(llvm::Module &m) { (void)nameRoutine(m); }

void defineThreadSlots(llvm::Module &m) {
  llvm::SmallVector<llvm::CallInst *> calls = nameRoutine(m);
  if (llvm::none_of(kThreadSlotRoutines, [&](llvm::StringRef name) {
        llvm::Function *f = m.getFunction(name);
        return f && f->isDeclaration();
      }))
    return;
  bool darwin = m.getTargetTriple().isOSDarwin();
  std::string text = kShared.str() + (darwin ? kDarwin : kElf).str();
  replaceAll(text, "$FAST", darwin ? kFastDarwin : kFastElf);
  replaceAll(text, "$COMDAT", darwin ? "" : " comdat");
  replaceAll(text, "$OWN", darwin ? "" : ", comdat");
  // pthread_key_t.
  replaceAll(text, "zext i32 $LOW to i64",
             darwin ? "add i64 %new, 0" : "zext i32 %new to i64");
  replaceAll(text, "$NARROW",
             darwin ? "%key = add i64 %key64, 0"
                    : "%key = trunc i64 %key64 to i32");
  replaceAll(text, "$KEY", darwin ? "i64" : "i32");
  if (!darwin)
    for (llvm::StringRef name :
         {"__pia_thread_slots", "__pia_thread_key", "__pia_thread_slot",
          "__pia_claim_thread_slot", "__pia_free_thread_slot",
          "__pia_thread_slot_key", "__pia_find_thread_slot",
          "__pia_set_thread_slot", "__pia_give_thread_slot",
          "__pia_end_thread_slot"})
      text = cat("$", name, " = comdat any\n", text);
  // The linker takes the routines that the module calls, and what they call.
  llvm::SMDiagnostic bad;
  std::unique_ptr<llvm::Module> routines =
      llvm::parseAssemblyString(text, bad, m.getContext());
  if (!routines)
    llvm::report_fatal_error(llvm::Twine("thread slots: ") + bad.getMessage());
  routines->setTargetTriple(m.getTargetTriple());
  routines->setDataLayout(m.getDataLayout());
  if (llvm::Linker::linkModules(m, std::move(routines)))
    llvm::report_fatal_error("thread slots: cannot link their routines");

  // Elsewhere a call is the way, whichever way the word is kept.
  if (calls.empty() || !m.getTargetTriple().isX86())
    return;
  // readWord names it.
  llvm::appendToCompilerUsed(m, {m.getNamedGlobal("__pia_thread_slot")});
  for (llvm::CallInst *call : calls) {
    // The entry block is cut in two here. A local's stack is part of the
    // frame only where the first part makes it.
    llvm::BasicBlock *whole = call->getParent();
    if (whole->isEntryBlock())
      for (llvm::Instruction &i : llvm::make_early_inc_range(
               llvm::make_range(call->getIterator(), whole->end())))
        if (auto *local = llvm::dyn_cast<llvm::AllocaInst>(&i);
            local && llvm::isa<llvm::ConstantInt>(local->getArraySize()))
          local->moveBefore(call->getIterator());
    llvm::IRBuilder<> b(call);
    llvm::Value *was = readWord(b);
    llvm::Instruction *slow = llvm::SplitBlockAndInsertIfThen(
        b.CreateICmpEQ(was, b.getInt64(0)), call->getIterator(),
        /*Unreachable=*/false,
        llvm::MDBuilder(m.getContext()).createBranchWeights(1, 1 << 20));
    llvm::BasicBlock *next = call->getParent();
    b.SetInsertPoint(next->begin());
    llvm::PHINode *slot = b.CreatePHI(b.getInt64Ty(), 2);
    slot->addIncoming(was, llvm::cast<llvm::Instruction>(was)->getParent());
    call->replaceAllUsesWith(slot);
    call->moveBefore(slow->getIterator());
    slot->addIncoming(call, slow->getParent());
  }
}

} // namespace pia::codegen
