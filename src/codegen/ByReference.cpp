#include "codegen/ByReference.h"
#include "codegen/SlimSlices.h"

#include <functional>
#include <map>
#include <optional>
#include <set>
#include <vector>

#include "mlir/Dialect/Arith/IR/Arith.h"
#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/Dialect/LLVMIR/LLVMDialect.h"
#include "mlir/Dialect/MemRef/IR/MemRef.h"
#include "mlir/Dialect/SCF/IR/SCF.h"
#include "mlir/Dialect/Utils/StaticValueUtils.h"
#include "mlir/IR/Builders.h"
#include "mlir/IR/BuiltinTypes.h"
#include "mlir/IR/SymbolTable.h"
#include "mlir/Interfaces/SideEffectInterfaces.h"
#include "support/Cat.h"
#include "llvm/ADT/BitVector.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/SetVector.h"
#include "llvm/ADT/StringMap.h"
#include "llvm/Config/llvm-config.h"

namespace pia::codegen {

using mlir::Type;
using mlir::Value;

namespace {

template <typename Op, typename... Args>
Op make(mlir::OpBuilder &b, mlir::Location loc, Args &&...args) {
#if LLVM_VERSION_MAJOR >= 21
  return Op::create(b, loc, std::forward<Args>(args)...);
#else
  return b.create<Op>(loc, std::forward<Args>(args)...);
#endif
}

// Below this many bytes of threaded values, passing them in registers is
// as cheap as a pointer: x86_64 and arm64 pass six and eight words.
constexpr int64_t kMinBytes = 64;

// A by-reference entry's symbol is its export's link symbol and this.
constexpr llvm::StringLiteral kRefSuffix = "$ref";

// Whether `f` declares another module's Pia export: its link symbol
// (ADR 0039), whose calling convention is Pia's, not C's.
bool isImportedPia(mlir::func::FuncOp f) {
  return f.isExternal() && f.getSymName().starts_with("__pia$") &&
         !f.getSymName().ends_with(kRefSuffix);
}

// Every value takes whole words, so that a callee's block can start at any
// word of its caller's and a value is always where the same layout puts it.
constexpr int64_t kWord = 8;

// The bytes a value of type `t` takes in a block, rounded up to words, or
// nothing for a type this pass leaves alone. Pointers and `index` count
// as a word, which is at least what any target makes them.
std::optional<int64_t> bytesOf(Type t) {
  auto words = [](int64_t bytes) {
    return (bytes + kWord - 1) / kWord * kWord;
  };
  if (auto i = mlir::dyn_cast<mlir::IntegerType>(t))
    return words((i.getWidth() + 7) / 8);
  if (auto f = mlir::dyn_cast<mlir::FloatType>(t))
    return words((f.getWidth() + 7) / 8);
  if (mlir::isa<mlir::IndexType>(t))
    return kWord;
  if (auto p = mlir::dyn_cast<mlir::LLVM::LLVMPointerType>(t))
    return p.getAddressSpace() == 0 ? std::optional<int64_t>(kWord)
                                    : std::nullopt;
  // A slice is stored as two words, its first element's address and its
  // length, as it crosses every Pia boundary (#1160).
  if (isSlice(t))
    return 2 * kWord;
  if (auto m = mlir::dyn_cast<mlir::MemRefType>(t)) {
    if (m.getMemorySpace() ||
        !(m.getLayout().isIdentity() ||
          mlir::isa<mlir::StridedLayoutAttr>(m.getLayout())))
      return std::nullopt;
    return kWord * (3 + 2 * m.getRank());
  }
  return std::nullopt;
}

// The LLVM type a value of type `t` is stored as: a buffer's descriptor,
// as MLIR's memref lowering makes it, and `index` as i64.
Type storedAs(Type t) {
  mlir::MLIRContext *ctx = t.getContext();
  if (isSlice(t))
    return mlir::LLVM::LLVMStructType::getLiteral(
        ctx, {mlir::LLVM::LLVMPointerType::get(ctx),
              mlir::IntegerType::get(ctx, 64)});
  if (auto m = mlir::dyn_cast<mlir::MemRefType>(t)) {
    auto ptr = mlir::LLVM::LLVMPointerType::get(ctx);
    auto i64 = mlir::IntegerType::get(ctx, 64);
    llvm::SmallVector<Type> fields{ptr, ptr, i64};
    if (m.getRank() > 0) {
      auto dims = mlir::LLVM::LLVMArrayType::get(i64, m.getRank());
      fields.push_back(dims);
      fields.push_back(dims);
    }
    return mlir::LLVM::LLVMStructType::getLiteral(ctx, fields);
  }
  if (mlir::isa<mlir::IndexType>(t))
    return mlir::IntegerType::get(ctx, 64);
  return t;
}

// The descriptor MLIR's memref lowering makes of `t`.
Type descriptorOf(mlir::MemRefType m) {
  mlir::MLIRContext *ctx = m.getContext();
  auto ptr = mlir::LLVM::LLVMPointerType::get(ctx);
  auto i64 = mlir::IntegerType::get(ctx, 64);
  auto dims = mlir::LLVM::LLVMArrayType::get(i64, 1);
  return mlir::LLVM::LLVMStructType::getLiteral(ctx,
                                                {ptr, ptr, i64, dims, dims});
}

// The LLVM type of a slice's elements, for address arithmetic.
Type elementOf(mlir::MemRefType m) {
  Type e = m.getElementType();
  if (mlir::isa<mlir::IndexType>(e))
    return mlir::IntegerType::get(m.getContext(), 64);
  return e;
}

// A generic type's static (ADR 0120) that holds a record is one global per
// field, `<instance>$<leaf>`, and a slice field two, `$<leaf>$a` and
// `$<leaf>$l`. Its functions move the whole record out, hand it to a
// function such as `Heap.take`, and store it back, which copied every
// field in and out of a block in the frame on each call (#1376). Laid out
// as one block, with each field where a by-reference callee's block puts
// it, a call can work on the static in place.
constexpr llvm::StringLiteral kStaticPrefix = "__pia_static_";

// Where a field global of a record static goes: its instance, its leaf,
// and its part's order within the leaf.
struct StaticPart {
  std::string base;
  int64_t leaf = 0;
  int64_t order = 0;
};

std::optional<StaticPart> staticPart(llvm::StringRef name) {
  if (!name.starts_with(kStaticPrefix))
    return std::nullopt;
  auto split = [](llvm::StringRef s) {
    size_t at = s.rfind('$');
    return at == llvm::StringRef::npos
               ? std::pair<llvm::StringRef, llvm::StringRef>{}
               : std::pair{s.take_front(at), s.drop_front(at + 1)};
  };
  auto [rest, last] = split(name);
  StaticPart p;
  if (last == "l") {
    p.order = 1 << 20;
  } else if (last.consume_front("a")) {
    if (!last.empty() && last.getAsInteger(10, p.order))
      return std::nullopt;
  } else {
    rest = name;
  }
  auto [base, leaf] = split(rest);
  if (base.size() <= kStaticPrefix.size() || leaf.empty() ||
      leaf.getAsInteger(10, p.leaf))
    return std::nullopt;
  p.base = base.str();
  return p;
}

// Makes each record static one global named by its instance, a byte
// buffer holding a word per field (two per slice, its address then its
// length), and each use of a field a view of its word. Every object that
// uses an instance lays it out the same way, from the same fields.
llvm::StringMap<mlir::MemRefType> packStatics(mlir::ModuleOp module) {
  struct Field {
    int64_t leaf, order;
    mlir::memref::GlobalOp g;
  };
  std::map<std::string, std::vector<Field>> groups;
  for (auto g : module.getOps<mlir::memref::GlobalOp>())
    if (auto p = staticPart(g.getSymName()))
      groups[p->base].push_back({p->leaf, p->order, g});
  llvm::StringMap<mlir::MemRefType> packs;
  if (groups.empty())
    return packs;
  llvm::StringMap<llvm::SmallVector<mlir::memref::GetGlobalOp>> gets;
  llvm::StringSet<> elsewhere;
  if (auto uses = mlir::SymbolTable::getSymbolUses(&module.getBodyRegion()))
    for (const mlir::SymbolTable::SymbolUse &use : *uses) {
      llvm::StringRef name = use.getSymbolRef().getRootReference();
      if (auto get = mlir::dyn_cast<mlir::memref::GetGlobalOp>(use.getUser()))
        gets[name].push_back(get);
      else
        elsewhere.insert(name);
    }
  mlir::MLIRContext *ctx = module.getContext();
  auto i8 = mlir::IntegerType::get(ctx, 8);
  for (auto &[base, fields] : groups) {
    llvm::sort(fields, [](const Field &a, const Field &b) {
      return std::pair(a.leaf, a.order) < std::pair(b.leaf, b.order);
    });
    // Every leaf from the first, each a word of at most 64 bits.
    bool fits = !module.lookupSymbol(base) && fields.front().leaf == 0;
    std::optional<llvm::StringRef> visibility =
        fields.front().g.getSymVisibility();
    for (size_t i = 0; fits && i < fields.size(); ++i) {
      Field &f = fields[i];
      if (i > 0 && f.leaf != fields[i - 1].leaf &&
          f.leaf != fields[i - 1].leaf + 1)
        fits = false;
      mlir::MemRefType t = f.g.getType();
      Type e = t.getElementType();
      auto it = mlir::dyn_cast<mlir::IntegerType>(e);
      fits = fits && t.hasStaticShape() && t.getNumElements() == 1 &&
             t.getLayout().isIdentity() && !t.getMemorySpace() &&
             (mlir::isa<mlir::IndexType>(e) || (it && it.getWidth() <= 64)) &&
             !f.g.getConstant() && !elsewhere.contains(f.g.getSymName()) &&
             f.g.getSymVisibility() == visibility;
      if (auto init = f.g.getInitialValue())
        fits = fits && mlir::isa<mlir::DenseIntElementsAttr>(*init);
    }
    if (!fits)
      continue;
    int64_t bytes = int64_t(fields.size()) * kWord;
    llvm::SmallVector<int8_t> init(bytes, 0);
    for (auto [i, f] : llvm::enumerate(fields)) {
      auto value = f.g.getInitialValue();
      if (!value)
        continue;
      llvm::APInt v = *mlir::cast<mlir::DenseIntElementsAttr>(*value)
                           .value_begin<llvm::APInt>();
      uint64_t word =
          v.getBitWidth() >= 64 ? v.getZExtValue() : v.zext(64).getZExtValue();
      unsigned width =
          mlir::isa<mlir::IndexType>(f.g.getType().getElementType())
              ? 64
              : v.getBitWidth();
      // Little-endian, as every target is: the field's bytes from its
      // word's first.
      for (unsigned b = 0; b * 8 < width; ++b)
        init[i * kWord + b] = int8_t((word >> (8 * b)) & 0xff);
    }
    auto type = mlir::MemRefType::get({bytes}, i8);
    mlir::OpBuilder b(fields.front().g);
    make<mlir::memref::GlobalOp>(
        b, fields.front().g.getLoc(), base,
        visibility ? b.getStringAttr(*visibility) : mlir::StringAttr(), type,
        mlir::DenseIntElementsAttr::get(
            mlir::RankedTensorType::get({bytes}, i8), llvm::ArrayRef(init)),
        /*constant=*/false, b.getI64IntegerAttr(16));
    for (auto [i, f] : llvm::enumerate(fields)) {
      for (mlir::memref::GetGlobalOp get : gets[f.g.getSymName()]) {
        mlir::OpBuilder at(get);
        auto whole =
            make<mlir::memref::GetGlobalOp>(at, get.getLoc(), type, base);
        Value shift = make<mlir::arith::ConstantIndexOp>(at, get.getLoc(),
                                                         int64_t(i) * kWord);
        auto view = make<mlir::memref::ViewOp>(
            at, get.getLoc(), get.getType(), whole, shift, mlir::ValueRange{});
        get.replaceAllUsesWith(view.getResult());
        get.erase();
      }
      f.g.erase();
    }
    packs[base] = type;
  }
  return packs;
}

// The static block and the byte of it that `buffer` is a view of, if it
// is one.
std::optional<std::pair<llvm::StringRef, int64_t>>
slotOf(Value buffer, const llvm::StringMap<mlir::MemRefType> &packs) {
  auto view = buffer.getDefiningOp<mlir::memref::ViewOp>();
  if (!view || !view.getSizes().empty())
    return std::nullopt;
  auto get = view.getSource().getDefiningOp<mlir::memref::GetGlobalOp>();
  if (!get || !packs.count(get.getName()))
    return std::nullopt;
  auto shift = mlir::getConstantIntValue(view.getByteShift());
  if (!shift)
    return std::nullopt;
  return std::pair{get.getName(), *shift};
}

// A private function that is only ever called, with a view of the same
// word of a static in the same place in every call, uses that view
// itself, so that the static is visible where it is used: a function's
// static is reached through its callers' arguments (ADR 0120). Decided
// optimistically, as constants are propagated, so that a recursive
// function that hands its own argument on still sees the view.
void resolveStaticArgs(mlir::ModuleOp module,
                       const llvm::StringMap<mlir::MemRefType> &packs,
                       const llvm::StringSet<> &fixed,
                       const llvm::StringSet<> &forced) {
  if (packs.empty())
    return;
  llvm::StringMap<llvm::SmallVector<mlir::func::CallOp>> calls;
  llvm::StringSet<> elsewhere;
  if (auto uses = mlir::SymbolTable::getSymbolUses(&module.getBodyRegion()))
    for (const mlir::SymbolTable::SymbolUse &use : *uses) {
      llvm::StringRef name = use.getSymbolRef().getRootReference();
      if (auto call = mlir::dyn_cast<mlir::func::CallOp>(use.getUser()))
        calls[name].push_back(call);
      else
        elsewhere.insert(name);
    }
  // A private function nothing calls, or that only such functions call, is
  // dropped later: what it passes says nothing, as a type's `drop` that no
  // value here needs (#1862).
  llvm::DenseSet<mlir::Operation *> live;
  llvm::SmallVector<mlir::func::FuncOp> work;
  for (auto f : module.getOps<mlir::func::FuncOp>())
    if (!f.isExternal() &&
        (!f.isPrivate() || elsewhere.contains(f.getSymName()) ||
         fixed.contains(f.getSymName()) || forced.contains(f.getSymName())))
      if (live.insert(f.getOperation()).second)
        work.push_back(f);
  while (!work.empty())
    work.pop_back_val().walk([&](mlir::func::CallOp call) {
      auto f = module.lookupSymbol<mlir::func::FuncOp>(call.getCalleeAttr());
      if (f && !f.isExternal() && live.insert(f.getOperation()).second)
        work.push_back(f);
    });
  for (auto &entry : calls)
    llvm::erase_if(entry.second, [&](mlir::func::CallOp call) {
      return !live.contains(call->getParentOfType<mlir::func::FuncOp>());
    });
  // Each candidate argument's word, or nothing once two calls disagree.
  using Slot = std::optional<std::pair<llvm::StringRef, int64_t>>;
  llvm::DenseMap<Value, Slot> slots;
  llvm::SmallVector<mlir::func::FuncOp> funcs;
  for (auto f : module.getOps<mlir::func::FuncOp>()) {
    if (f.isExternal() || !f.isPrivate() ||
        elsewhere.contains(f.getSymName()) ||
        !live.contains(f.getOperation()) || !calls.count(f.getSymName()) ||
        calls[f.getSymName()].empty())
      continue;
    funcs.push_back(f);
    for (mlir::BlockArgument arg : f.getBody().front().getArguments())
      if (!arg.use_empty() && mlir::isa<mlir::MemRefType>(arg.getType()))
        slots[arg] = std::nullopt;
  }
  llvm::DenseSet<Value> seen, lost;
  for (bool changed = true; changed;) {
    changed = false;
    for (mlir::func::FuncOp f : funcs)
      for (mlir::BlockArgument arg : f.getBody().front().getArguments()) {
        if (!slots.count(arg) || lost.contains(arg))
          continue;
        Slot slot = slots[arg];
        bool known = seen.contains(arg), same = true;
        for (mlir::func::CallOp call : calls[f.getSymName()]) {
          Value v = call.getOperand(arg.getArgNumber());
          Slot s = slotOf(v, packs);
          if (!s && slots.count(v)) {
            if (lost.contains(v)) {
              same = false;
              break;
            }
            if (!seen.contains(v))
              continue; // not known yet: assumed to agree
            s = slots[v];
          }
          if (!s || (known && *s != *slot)) {
            same = false;
            break;
          }
          slot = s;
          known = true;
        }
        if (!same) {
          lost.insert(arg);
          changed = true;
        } else if (known && !seen.contains(arg)) {
          seen.insert(arg);
          slots[arg] = slot;
          changed = true;
        }
      }
  }
  for (mlir::func::FuncOp f : funcs) {
    mlir::Block &entry = f.getBody().front();
    for (mlir::BlockArgument arg : entry.getArguments()) {
      if (!seen.contains(arg) || lost.contains(arg))
        continue;
      auto [pack, off] = *slots[arg];
      mlir::OpBuilder b = mlir::OpBuilder::atBlockBegin(&entry);
      auto whole = make<mlir::memref::GetGlobalOp>(b, arg.getLoc(),
                                                   packs.lookup(pack), pack);
      Value shift = make<mlir::arith::ConstantIndexOp>(b, arg.getLoc(), off);
      auto view = make<mlir::memref::ViewOp>(b, arg.getLoc(), arg.getType(),
                                             whole, shift, mlir::ValueRange{});
      arg.replaceAllUsesWith(view.getResult());
    }
  }
}

// Whether a call of `f`, which another module exports, may read or write the
// static `pack`. Its interface names the families of generic types' statics
// it changes or reads (#1840), so one it does not name is left alone. An
// instance's global is its family's name with `$` between the parts of the
// module's, then its arguments, so a family whose name another's begins
// with counts too.
bool importTouches(mlir::func::FuncOp f, llvm::StringRef pack) {
  if (f->hasAttr("pia.reenters"))
    return true;
  std::string instance = pack.drop_front(kStaticPrefix.size()).str();
  std::replace(instance.begin(), instance.end(), '$', '.');
  for (llvm::StringRef mark : {"pia.changes", "pia.reads"})
    if (auto families = f->getAttrOfType<mlir::ArrayAttr>(mark))
      for (auto family : families.getAsRange<mlir::StringAttr>())
        if (llvm::StringRef(instance).starts_with(family.getValue()))
          return true;
  return false;
}

// What one of this pass's own operations does to a block: a store of
// `value` into the slot at `off`, a load of `value` from it, or a call
// that may write any of the `size` bytes from `off`.
struct Access {
  enum Kind { Store, Load, Call } kind;
  Value root;
  int64_t off;
  int64_t size;
  Value value;
};

// A function whose threaded values go by reference: its old threaded
// arguments, how many results it keeps, and where each value goes.
struct Callee {
  mlir::func::FuncOp f;
  llvm::SmallVector<unsigned> threaded;
  llvm::SmallVector<Type> types;
  unsigned kept = 0;
  llvm::SmallVector<int64_t> offsets;
  llvm::BitVector erased; // the values only the verifier reads
  int64_t size = 0;
};

// The value each slot of each block is known to hold: (block, offset) to
// (value, bytes).
using Contents =
    std::map<std::pair<void *, int64_t>, std::pair<Value, int64_t>>;

void forget(Contents &s, Value root, int64_t off, int64_t size) {
  void *r = root.getAsOpaquePointer();
  for (auto it = s.lower_bound({r, INT64_MIN});
       it != s.end() && it->first.first == r;) {
    int64_t at = it->first.second, n = it->second.second;
    if (at < off + size && off < at + n)
      it = s.erase(it);
    else
      ++it;
  }
}

class Rewriter {
public:
  Rewriter(mlir::ModuleOp module,
           const llvm::StringMap<mlir::MemRefType> &packs)
      : module_(module), packs_(packs) {}

  void run(const ThreadedArgs &threaded, const llvm::StringSet<> &fixed,
           llvm::DenseMap<mlir::Operation *, llvm::SmallVector<int>> &moved) {
    llvm::SmallVector<mlir::func::FuncOp> funcs(
        module_.getOps<mlir::func::FuncOp>());
    std::vector<Callee> found;
    for (mlir::func::FuncOp f : funcs)
      if (auto c = candidate(f, threaded, fixed))
        found.push_back(std::move(*c));
    dropWrappers(found, threaded);
    for (Callee &c : found) {
      byName_[c.f.getSymName()] = callees_.size();
      callees_.push_back(std::move(c));
    }
    if (callees_.empty())
      return;
    for (Callee &c : callees_)
      moved[c.f.getOperation()] = rewriteCallee(c);
    // Module order, so that the output does not depend on addresses.
    llvm::SmallVector<mlir::func::FuncOp> callers;
    for (mlir::func::FuncOp f : funcs) {
      bool calls = home_.count(f.getOperation()) > 0;
      f.walk(
          [&](mlir::func::CallOp call) { calls |= calleeOf(call) != nullptr; });
      if (calls)
        callers.push_back(f);
    }
    for (mlir::func::FuncOp f : callers) {
      rewriteCalls(f);
      if (scratch_.count(f.getOperation()))
        settleScratch(f);
      if (!f.getBody().hasOneBlock())
        continue;
      storeBeforeLoops(f);
      Contents s;
      analyse(f.getBody().front(), s, /*mark=*/true);
    }
    reload();
    for (mlir::Operation *op : redundant_)
      op->erase();
    // What fed the dropped stores, and loads nothing uses, last first,
    // until none is left: a reload can feed a helper made before it.
    for (bool erased = true; erased;) {
      erased = false;
      for (auto it = helpers_.rbegin(); it != helpers_.rend(); ++it)
        if (alive_.contains(*it) && (*it)->use_empty()) {
          alive_.erase(*it);
          (*it)->erase();
          erased = true;
        }
    }
  }

  // Functions that go by reference whatever they wrap: the exporting
  // module's by-reference entries (#1153).
  void force(llvm::StringRef name) { forced_.insert(name); }

private:
  llvm::StringSet<> forced_;
  mlir::ModuleOp module_;
  const llvm::StringMap<mlir::MemRefType> &packs_;
  // The words of each static that something reads, other than through a
  // by-reference call: a callee may leave any other word as it likes.
  std::set<std::pair<std::string, int64_t>> readSlots_;
  bool readSlotsFound_ = false;
  // Each function's address of each static block it works on in place,
  // and every such address.
  std::map<std::pair<mlir::Operation *, std::string>, Value> staticRoots_;
  llvm::DenseSet<Value> inPlace_;
  // Whether a function, or one it calls, may read or write a static, by the
  // static.
  std::map<std::string, llvm::DenseMap<mlir::Operation *, bool>> touches_;
  std::vector<Callee> callees_;
  llvm::StringMap<size_t> byName_;
  llvm::DenseMap<mlir::Operation *, Access> access_;
  llvm::DenseMap<Value, std::pair<Value, int64_t>> origin_;
  llvm::DenseMap<mlir::Operation *, std::pair<Value, int64_t>> home_;
  struct Scratch {
    Value root;
    mlir::LLVM::ConstantOp bytes;
    int64_t size = 0;
    llvm::DenseMap<mlir::Operation *, int64_t> at;
  };
  llvm::DenseMap<mlir::Operation *, Scratch> scratch_;
  llvm::SetVector<mlir::Operation *> redundant_;
  llvm::SmallVector<mlir::Operation *> helpers_;
  llvm::DenseSet<mlir::Operation *> alive_;
  // The stores of each value, so that when a call's result is replaced by
  // what is loaded after it, its stores name the load (#1313).
  llvm::DenseMap<Value, llvm::SmallVector<mlir::Operation *>> storesOf_;
  // A loop's value that a slot holds where the loop starts its body or
  // hands it on: read from the slot there instead of carried (#1153).
  struct Reload {
    Value value;
    mlir::Block *start;     // load at the start of this block, or
    mlir::Operation *after; // just after this operation
    Value root;
    int64_t off;
  };
  llvm::SmallVector<Reload> reloads_;

  // A loop carries each value from one iteration to the next, and LLVM
  // keeps every one of them in a register or a spill slot, reloading the
  // whole record after each call. Where a slot already holds the value
  // on entry to the body and when the loop ends, read it from there: the
  // carried copy, and the loads after each call that fed it, go dead.
  void reload() {
    for (Reload &r : reloads_) {
      if (r.value.use_empty())
        continue;
      mlir::OpBuilder b(r.value.getContext());
      if (r.start)
        b.setInsertionPointToStart(r.start);
      else
        b.setInsertionPointAfter(r.after);
      Value v = load(b, r.value.getLoc(), r.root, r.off, r.value.getType());
      r.value.replaceUsesWithIf(v, [&](mlir::OpOperand &use) {
        return use.getOwner() != v.getDefiningOp();
      });
    }
  }

  void reloadFrom(const Contents &s, mlir::ValueRange values,
                  mlir::Block *start, mlir::Operation *after) {
    for (auto &[key, held] : s)
      for (Value v : values)
        if (held.first == v) {
          reloads_.push_back({v, start, after,
                              Value::getFromOpaquePointer(key.first),
                              key.second});
          break;
        }
  }

  Callee *calleeOf(mlir::func::CallOp call) {
    auto it = byName_.find(call.getCallee());
    return it == byName_.end() ? nullptr : &callees_[it->second];
  }

  void helper(mlir::Operation *op) {
    helpers_.push_back(op);
    alive_.insert(op);
  }

  static bool mayWrite(mlir::Operation &op) {
    if (op.getNumRegions() > 0)
      return true;
    auto effects = mlir::dyn_cast<mlir::MemoryEffectOpInterface>(op);
    return !effects || effects.hasEffect<mlir::MemoryEffects::Write>() ||
           effects.hasEffect<mlir::MemoryEffects::Free>();
  }

  void forgetStatics(Contents &s) {
    for (auto it = s.begin(); it != s.end();)
      if (inPlace_.contains(Value::getFromOpaquePointer(it->first.first)))
        it = s.erase(it);
      else
        ++it;
  }

  // The address of the static block `pack` in `f`, made at its entry.
  Value staticRoot(mlir::func::FuncOp f, llvm::StringRef pack) {
    auto [it, fresh] =
        staticRoots_.try_emplace({f.getOperation(), pack.str()}, Value());
    if (!fresh)
      return it->second;
    mlir::OpBuilder b = mlir::OpBuilder::atBlockBegin(&f.getBody().front());
    mlir::MemRefType type = packs_.lookup(pack);
    auto whole = make<mlir::memref::GetGlobalOp>(b, f.getLoc(), type, pack);
    auto cast = make<mlir::UnrealizedConversionCastOp>(
        b, f.getLoc(), mlir::TypeRange{descriptorOf(type)},
        mlir::ValueRange{whole});
    Value p = make<mlir::LLVM::ExtractValueOp>(b, f.getLoc(), cast.getResult(0),
                                               llvm::ArrayRef<int64_t>{1});
    it->second = p;
    inPlace_.insert(p);
    return p;
  }

  // Each word of a static that is read, or whose view goes anywhere but a
  // load or a store, in the whole module.
  void findReadSlots() {
    if (readSlotsFound_)
      return;
    readSlotsFound_ = true;
    module_.walk([&](mlir::memref::ViewOp view) {
      auto slot = slotOf(view.getResult(), packs_);
      if (!slot)
        return;
      for (mlir::OpOperand &use : view.getResult().getUses()) {
        mlir::Operation *user = use.getOwner();
        auto st = mlir::dyn_cast<mlir::memref::StoreOp>(user);
        if (st && st.getValueToStore() != view.getResult())
          continue;
        // An argument the callee no longer uses, since it has a view of
        // its own (resolveStaticArgs).
        if (auto call = mlir::dyn_cast<mlir::func::CallOp>(user))
          if (auto callee = module_.lookupSymbol<mlir::func::FuncOp>(
                  call.getCalleeAttr());
              callee && !callee.isExternal() &&
              callee.getArgument(use.getOperandNumber()).use_empty())
            continue;
        readSlots_.insert({slot->first.str(), slot->second});
      }
    });
  }

  // Whether `f`, or anything it calls, may read or write the static `pack`:
  // one it names, or another module's function whose interface says so.
  bool touchesStatics(mlir::func::FuncOp f, llvm::StringRef pack) {
    auto &memo = touches_[pack.str()];
    if (auto it = memo.find(f.getOperation()); it != memo.end())
      return it->second;
    // Everything `f` reaches, recursion included, and whether any of it
    // touches a static itself.
    llvm::SmallVector<mlir::func::FuncOp> work{f};
    llvm::DenseSet<mlir::Operation *> seen{f.getOperation()};
    bool touches = false;
    while (!work.empty() && !touches) {
      mlir::func::FuncOp g = work.pop_back_val();
      if (g.isExternal()) {
        touches = importTouches(g, pack);
        continue;
      }
      g.walk([&](mlir::Operation *op) {
        if (touches)
          return;
        if (auto get = mlir::dyn_cast<mlir::memref::GetGlobalOp>(op)) {
          touches = get.getName().starts_with(kStaticPrefix);
          return;
        }
        if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op)) {
          // A callee already rewritten has its by-reference entry's name.
          Callee *known = calleeOf(call);
          auto callee = known ? known->f
                              : module_.lookupSymbol<mlir::func::FuncOp>(
                                    call.getCalleeAttr());
          if (!callee)
            touches = true;
          else if (seen.insert(callee.getOperation()).second)
            work.push_back(callee);
          return;
        }
        if (mlir::isa<mlir::CallOpInterface>(op))
          touches = true;
      });
    }
    memo[f.getOperation()] = touches;
    return touches;
  }

  // The slice whose first element's address `v` is, as a static's function
  // stores it: the slice's aligned pointer plus its offset in bytes.
  static Value addressedBy(Value v) {
    auto add = v.getDefiningOp<mlir::arith::AddIOp>();
    if (!add)
      return {};
    for (int i = 0; i < 2; ++i) {
      auto ptr =
          add.getOperand(i)
              .getDefiningOp<mlir::memref::ExtractAlignedPointerAsIndexOp>();
      if (!ptr)
        continue;
      Value r = ptr.getSource();
      Type e = mlir::cast<mlir::MemRefType>(r.getType()).getElementType();
      int64_t size = mlir::isa<mlir::IndexType>(e)
                         ? kWord
                         : (e.getIntOrFloatBitWidth() + 7) / 8;
      Value off = add.getOperand(1 - i);
      if (auto mul = off.getDefiningOp<mlir::arith::MulIOp>()) {
        for (int j = 0; j < 2; ++j)
          if (mlir::getConstantIntValue(mul.getOperand(j)) == size) {
            off = mul.getOperand(1 - j);
            size = 1;
            break;
          }
      }
      if (size != 1)
        return {};
      auto meta = off.getDefiningOp<mlir::memref::ExtractStridedMetadataOp>();
      return meta && meta.getSource() == r && off == meta.getOffset() ? r
                                                                      : Value();
    }
    return {};
  }

  // The slice whose length `v` is.
  static Value measuredBy(Value v) {
    auto dim = v.getDefiningOp<mlir::memref::DimOp>();
    return dim && dim.getConstantIndex() == 0 ? dim.getSource() : Value();
  }

  using Homes =
      std::map<mlir::Operation *, std::pair<llvm::StringRef, int64_t>>;

  // Follows the values a call hands back to the words of a static they
  // are stored to, on every path after it, for `staticHome`.
  struct HomeSearch {
    // What is known on one path: which of the values are home, what else
    // each value is known by, a branch's result among them, and which
    // word each half of a slice went to.
    struct Path {
      llvm::BitVector home;
      llvm::DenseMap<Value, unsigned> names;
      llvm::SmallVector<std::optional<int64_t>> address, length;
      bool done() const { return home.all(); }
    };

    Rewriter &r;
    Callee &c;
    const Homes &inPlace;
    std::optional<llvm::StringRef> pack;
    int64_t base = 0;

    // Whether value `k` at byte `at` of `p` agrees on where the callee's
    // block would start with every value placed so far.
    bool agree(llvm::StringRef p, int64_t at, unsigned k) {
      int64_t b = at - c.offsets[k];
      if (pack && (*pack != p || base != b))
        return false;
      pack = p;
      base = b;
      return true;
    }

    static std::optional<unsigned> named(const Path &s, Value v) {
      if (!v)
        return std::nullopt;
      auto it = s.names.find(v);
      return it == s.names.end() ? std::nullopt
                                 : std::optional<unsigned>(it->second);
    }

    bool store(mlir::memref::StoreOp st, Path &s) {
      auto slot = slotOf(st.getMemRef(), r.packs_);
      if (!slot)
        return false;
      Value v = st.getValueToStore();
      if (auto k = named(s, v)) {
        if (s.home.test(*k))
          return true;
        if (!agree(slot->first, slot->second, *k))
          return false;
        s.home.set(*k);
        return true;
      }
      auto a = named(s, addressedBy(v)), l = named(s, measuredBy(v));
      if (!a && !l)
        return true;
      unsigned k = a ? *a : *l;
      if (s.home.test(k))
        return true;
      (a ? s.address : s.length)[k] = slot->second;
      if (!s.address[k] || !s.length[k])
        return true;
      if (*s.length[k] != *s.address[k] + kWord ||
          !agree(slot->first, *s.address[k], k))
        return false;
      s.home.set(k);
      return true;
    }

    bool handOn(mlir::func::CallOp next,
                const std::pair<llvm::StringRef, int64_t> &at, Path &s) {
      const Callee &d = *r.calleeOf(next);
      for (auto [j, a] : llvm::enumerate(d.threaded))
        if (auto k = named(s, next.getOperand(a)); k && !s.home.test(*k)) {
          if (!agree(at.first, at.second + d.offsets[j], *k))
            return false;
          s.home.set(*k);
        }
      return true;
    }

    // Names each result of `branch` by the value that its arms yield: both,
    // which end as `a` and `b`, or without `b` the one arm this path took.
    void nameResults(mlir::scf::IfOp branch, const Path &a, const Path *b,
                     mlir::scf::YieldOp ay, mlir::scf::YieldOp by, Path &out) {
      for (unsigned i = 0; i < branch.getNumResults(); ++i) {
        auto k = named(a, ay.getOperand(i));
        if (!b) {
          if (k)
            out.names[branch.getResult(i)] = *k;
          continue;
        }
        // On a path where the value is home already, whatever is stored
        // over it is the program's.
        auto l = named(*b, by.getOperand(i));
        if (!k)
          k = l && a.home.test(*l) ? l : std::nullopt;
        if (k && (l == k || b->home.test(*k)))
          out.names[branch.getResult(i)] = *k;
      }
    }

    // Follows one block from `op` until every value is home or the block
    // ends. False if something may read or write memory first.
    bool follow(mlir::Operation *op, Path &s) {
      for (; op && !s.done(); op = op->getNextNode()) {
        if (op->hasTrait<mlir::OpTrait::IsTerminator>())
          return true;
        if (auto st = mlir::dyn_cast<mlir::memref::StoreOp>(op)) {
          if (!store(st, s))
            return false;
          continue;
        }
        auto next = mlir::dyn_cast<mlir::func::CallOp>(op);
        if (auto it = next ? inPlace.find(op) : inPlace.end();
            it != inPlace.end()) {
          if (!handOn(next, it->second, s))
            return false;
          continue;
        }
        if (auto branch = mlir::dyn_cast<mlir::scf::IfOp>(op)) {
          Path a = s, b = s;
          if (!follow(&branch.thenBlock()->front(), a) ||
              (branch.elseBlock() && !follow(&branch.elseBlock()->front(), b)))
            return false;
          s.home = a.home;
          s.home &= b.home;
          for (unsigned k = 0; k < c.threaded.size(); ++k) {
            s.address[k] =
                a.address[k] == b.address[k] ? a.address[k] : std::nullopt;
            s.length[k] =
                a.length[k] == b.length[k] ? a.length[k] : std::nullopt;
          }
          if (branch.getNumResults() > 0)
            nameResults(branch, a, &b, branch.thenYield(), branch.elseYield(),
                        s);
          continue;
        }
        if (mlir::isa<mlir::memref::AllocaOp>(op))
          continue;
        if (op->getNumRegions() > 0 || !mlir::isMemoryEffectFree(op))
          return false;
      }
      return true;
    }
  };

  // Where in a static `call` may work on its threaded values in place:
  // the static block and the offset of the callee's block in it. It may
  // when after it, on every path and before anything else reads or writes
  // memory, every value it hands back is stored to the word of the static
  // it would have in the block, or handed in that place to a later call
  // that works in place there, or is not used and its word is read
  // nowhere. Then whatever the call writes in the block is what the
  // program would have stored there, and the callee itself does not reach
  // the static.
  std::optional<std::pair<llvm::StringRef, int64_t>>
  staticHome(mlir::func::CallOp call, const Homes &inPlace) {
    if (packs_.empty())
      return std::nullopt;
    Callee &c = *calleeOf(call);
    // A static the callee is lent: a view of one, or a parameter of this
    // function that may be one.
    for (Value v : call.getOperands()) {
      auto t = mlir::dyn_cast<mlir::MemRefType>(v.getType());
      if (slotOf(v, packs_) ||
          (t && t.hasStaticShape() && mlir::isa<mlir::BlockArgument>(v)))
        return std::nullopt;
    }
    unsigned n = c.threaded.size();
    HomeSearch search{*this, c, inPlace, std::nullopt, 0};
    HomeSearch::Path s;
    s.home.resize(n);
    s.address.resize(n);
    s.length.resize(n);
    llvm::SmallVector<unsigned> unused;
    for (unsigned k = 0; k < n; ++k) {
      Value v = call.getResult(c.kept + k);
      s.names[v] = k;
      // A spec-only value holds nothing, whichever word it is given.
      if (c.erased.test(k)) {
        s.home.set(k);
        continue;
      }
      if (v.use_empty()) {
        s.home.set(k);
        unused.push_back(k);
      }
    }
    mlir::Block *block = call->getBlock();
    if (!search.follow(call->getNextNode(), s))
      return std::nullopt;
    // Past the end of a branch's arm the path goes on after the branch.
    while (!s.done()) {
      auto branch = mlir::dyn_cast<mlir::scf::IfOp>(block->getParentOp());
      if (!branch)
        return std::nullopt;
      if (branch.getNumResults() > 0)
        search.nameResults(
            branch, s, nullptr,
            mlir::cast<mlir::scf::YieldOp>(block->getTerminator()), {}, s);
      block = branch->getBlock();
      if (!search.follow(branch->getNextNode(), s))
        return std::nullopt;
    }
    if (!search.pack)
      return std::nullopt;
    llvm::StringRef pack = *search.pack;
    int64_t base = search.base;
    findReadSlots();
    for (unsigned k : unused)
      for (int64_t w = 0; w < *bytesOf(c.types[k]); w += kWord)
        if (readSlots_.count({pack.str(), base + c.offsets[k] + w}))
          return std::nullopt;
    if (base < 0 || base + c.size > packs_.lookup(pack).getNumElements() ||
        touchesStatics(c.f, pack))
      return std::nullopt;
    return std::pair{pack, base};
  }

  // Whether every use of `f` is a direct call, from a function's body or
  // the branches and loops of `scf` in it: a call in a parallel loop would
  // share its caller's block between iterations.
  bool onlyCalled(mlir::func::FuncOp f) {
    auto uses = mlir::SymbolTable::getSymbolUses(f, module_);
    if (!uses)
      return false;
    for (const mlir::SymbolTable::SymbolUse &use : *uses) {
      auto call = mlir::dyn_cast<mlir::func::CallOp>(use.getUser());
      if (!call)
        return false;
      for (mlir::Operation *p = call->getParentOp(); p; p = p->getParentOp()) {
        if (mlir::isa<mlir::func::FuncOp>(p))
          break;
        if (!mlir::isa<mlir::scf::IfOp, mlir::scf::ForOp, mlir::scf::WhileOp>(
                p))
          return false;
      }
      if (!call->getParentOfType<mlir::func::FuncOp>())
        return false;
    }
    return true;
  }

  std::optional<Callee> candidate(mlir::func::FuncOp f,
                                  const ThreadedArgs &threaded,
                                  const llvm::StringSet<> &fixed) {
    // Another module's Pia export is called by its by-reference entry
    // when it has one (`isImportedPia`); a local function only when it is
    // private.
    if (fixed.contains(f.getSymName()))
      return std::nullopt;
    if (f.isExternal() ? !isImportedPia(f) : !f.isPrivate())
      return std::nullopt;
    auto it = threaded.find(f.getOperation());
    if (it == threaded.end() || it->second.args.empty())
      return std::nullopt;
    Callee c;
    c.f = f;
    c.threaded = it->second.args;
    c.erased = it->second.erased;
    mlir::FunctionType ft = f.getFunctionType();
    unsigned n = c.threaded.size();
    if (ft.getNumResults() < n)
      return std::nullopt;
    c.kept = ft.getNumResults() - n;
    for (unsigned k = 0; k < n; ++k) {
      unsigned a = c.threaded[k];
      if (a >= ft.getNumInputs() || ft.getInput(a) != ft.getResult(c.kept + k))
        return std::nullopt;
      std::optional<int64_t> bytes = bytesOf(ft.getInput(a));
      if (!bytes)
        return std::nullopt;
      c.types.push_back(ft.getInput(a));
      c.offsets.push_back(c.size);
      c.size += *bytes;
    }
    if (c.size <= kMinBytes)
      return std::nullopt;
    // An import used other than by direct calls, as a function value,
    // keeps its by-value entry; its by-reference one is only an option.
    if (!onlyCalled(f))
      return std::nullopt;
    return c;
  }

  // The value `v` was before a loop it is carried by: a `for` loop's
  // initial value, and a `while` loop's, which reaches its body and its
  // results as what its condition hands on. Nothing for any other value.
  static std::optional<Value> throughLoop(Value v) {
    if (auto arg = mlir::dyn_cast<mlir::BlockArgument>(v)) {
      mlir::Operation *parent = arg.getOwner()->getParentOp();
      unsigned n = arg.getArgNumber();
      if (auto loop = mlir::dyn_cast_or_null<mlir::scf::ForOp>(parent))
        return n == 0 ? std::nullopt
                      : std::optional<Value>(loop.getInitArgs()[n - 1]);
      if (auto loop = mlir::dyn_cast_or_null<mlir::scf::WhileOp>(parent))
        return arg.getOwner() == loop.getBeforeBody()
                   ? loop.getInits()[n]
                   : loop.getConditionOp().getArgs()[n];
      return std::nullopt;
    }
    auto r = mlir::cast<mlir::OpResult>(v);
    if (auto loop = mlir::dyn_cast<mlir::scf::ForOp>(r.getOwner()))
      return loop.getInitArgs()[r.getResultNumber()];
    if (auto loop = mlir::dyn_cast<mlir::scf::WhileOp>(r.getOwner()))
      return loop.getConditionOp().getArgs()[r.getResultNumber()];
    return std::nullopt;
  }

  // The threaded argument of `f` that `v` is, following a loop's values
  // to where they started and a branch's to its first arm.
  std::optional<unsigned> argOf(mlir::func::FuncOp f, Value v) {
    for (int depth = 0; depth < 16; ++depth) {
      if (auto arg = mlir::dyn_cast<mlir::BlockArgument>(v)) {
        if (arg.getOwner() == &f.getBody().front())
          return arg.getArgNumber();
      }
      if (auto prior = throughLoop(v)) {
        v = *prior;
        continue;
      }
      auto r = mlir::dyn_cast<mlir::OpResult>(v);
      if (!r)
        return std::nullopt;
      if (auto branch = mlir::dyn_cast<mlir::scf::IfOp>(r.getOwner())) {
        v = branch.thenYield().getOperand(r.getResultNumber());
        continue;
      }
      return std::nullopt;
    }
    return std::nullopt;
  }

  // A function that hands most of its threaded values to one call of a
  // function that takes them by value and hands them back, such as an
  // allocator's wrapper around another module's export, would only load
  // them all to pass them on and store them all back: it stays by value,
  // and so, in turn, may a function that wraps it. A call that only reads
  // them, such as a `borrowed` accessor, hands nothing back, and once it
  // is inlined reads only what it needs (#1119).
  void dropWrappers(std::vector<Callee> &found, const ThreadedArgs &threaded) {
    llvm::StringSet<> byRef;
    for (Callee &c : found)
      byRef.insert(c.f.getSymName());
    for (bool changed = true; changed;) {
      changed = false;
      for (Callee &c : found) {
        if (!byRef.contains(c.f.getSymName()) || c.f.isExternal() ||
            forced_.contains(c.f.getSymName()))
          continue;
        llvm::DenseSet<unsigned> mine(c.threaded.begin(), c.threaded.end());
        bool wraps = false;
        c.f.walk([&](mlir::func::CallOp call) {
          if (wraps || byRef.contains(call.getCallee()))
            return;
          // Which operands the callee hands back: those it threads, if
          // this module defines it, or any, for another module's.
          auto callee =
              module_.lookupSymbol<mlir::func::FuncOp>(call.getCalleeAttr());
          const llvm::SmallVector<unsigned> *back = nullptr;
          if (callee && !callee.isExternal()) {
            auto it = threaded.find(callee.getOperation());
            if (it == threaded.end())
              return;
            back = &it->second.args;
          }
          int64_t bytes = 0;
          llvm::DenseSet<unsigned> seen;
          for (auto [i, v] : llvm::enumerate(call.getOperands()))
            if (auto a = argOf(c.f, v);
                a && mine.contains(*a) &&
                (!back || llvm::is_contained(*back, i)) &&
                seen.insert(*a).second)
              bytes += *bytesOf(v.getType());
          wraps = 2 * bytes >= c.size;
        });
        if (wraps) {
          byRef.erase(c.f.getSymName());
          changed = true;
        }
      }
    }
    llvm::erase_if(
        found, [&](Callee &c) { return !byRef.contains(c.f.getSymName()); });
  }

  // Whether value k of `c` is one that only the verifier reads, such as an
  // allocator's books: a bit that means nothing, so it is neither stored
  // into a block nor loaded from one. Its word stays, since every module
  // lays a block out from the types alone.
  static bool holdsNothing(const Callee &c, unsigned k) {
    return c.erased.test(k) && c.types[k].isInteger(1);
  }

  // Value k of `c`, from the block at `root` that starts at `base`.
  Value loadValue(mlir::OpBuilder &b, mlir::Location loc, const Callee &c,
                  unsigned k, Value root, int64_t base) {
    if (!holdsNothing(c, k))
      return load(b, loc, root, base + c.offsets[k], c.types[k]);
    auto any =
        make<mlir::arith::ConstantOp>(b, loc, b.getIntegerAttr(c.types[k], 0));
    helper(any);
    return any;
  }

  void storeValue(mlir::OpBuilder &b, mlir::Location loc, const Callee &c,
                  unsigned k, Value root, int64_t base, Value v) {
    if (!holdsNothing(c, k))
      store(b, loc, root, base + c.offsets[k], v);
  }

  Value at(mlir::OpBuilder &b, mlir::Location loc, Value root, int64_t off) {
    if (off == 0)
      return root;
    auto ptr = mlir::LLVM::LLVMPointerType::get(b.getContext());
    auto gep = make<mlir::LLVM::GEPOp>(
        b, loc, ptr, b.getI8Type(), root,
        llvm::ArrayRef<mlir::LLVM::GEPArg>{static_cast<int32_t>(off)});
    helper(gep);
    return gep;
  }

  void store(mlir::OpBuilder &b, mlir::Location loc, Value root, int64_t off,
             Value v) {
    Type t = v.getType();
    Value m = v;
    if (isSlice(t)) {
      auto mt = mlir::cast<mlir::MemRefType>(t);
      auto cast = make<mlir::UnrealizedConversionCastOp>(
          b, loc, mlir::TypeRange{descriptorOf(mt)}, mlir::ValueRange{v});
      helper(cast);
      Value d = cast.getResult(0);
      auto ptr = mlir::LLVM::LLVMPointerType::get(b.getContext());
      auto aligned = make<mlir::LLVM::ExtractValueOp>(
          b, loc, d, llvm::ArrayRef<int64_t>{1});
      auto offset = make<mlir::LLVM::ExtractValueOp>(
          b, loc, d, llvm::ArrayRef<int64_t>{2});
      auto size = make<mlir::LLVM::ExtractValueOp>(
          b, loc, d, llvm::ArrayRef<int64_t>{3, 0});
      auto p = make<mlir::LLVM::GEPOp>(b, loc, ptr, elementOf(mt), aligned,
                                       mlir::ValueRange{offset},
                                       mlir::LLVM::GEPNoWrapFlags::inbounds |
                                           mlir::LLVM::GEPNoWrapFlags::nuw);
      // A static keeps a slice's address as an integer, which is what
      // its functions store there: storing the same type lets LLVM see a
      // store of the value just loaded from the same word.
      Value first = p;
      Type stored = storedAs(t);
      if (inPlace_.contains(root)) {
        auto i64 = b.getI64Type();
        auto asInt = make<mlir::LLVM::PtrToIntOp>(b, loc, i64, p);
        helper(asInt);
        first = asInt;
        stored =
            mlir::LLVM::LLVMStructType::getLiteral(b.getContext(), {i64, i64});
      }
      Value s = make<mlir::LLVM::UndefOp>(b, loc, stored);
      helper(s.getDefiningOp());
      auto s1 = make<mlir::LLVM::InsertValueOp>(b, loc, s, first,
                                                llvm::ArrayRef<int64_t>{0});
      auto s2 = make<mlir::LLVM::InsertValueOp>(b, loc, s1, size,
                                                llvm::ArrayRef<int64_t>{1});
      for (mlir::Operation *op :
           {aligned.getOperation(), offset.getOperation(), size.getOperation(),
            p.getOperation(), s1.getOperation(), s2.getOperation()})
        helper(op);
      m = s2;
    } else if (mlir::isa<mlir::MemRefType>(t)) {
      auto cast = make<mlir::UnrealizedConversionCastOp>(
          b, loc, mlir::TypeRange{storedAs(t)}, mlir::ValueRange{v});
      helper(cast);
      m = cast.getResult(0);
    } else if (mlir::isa<mlir::IndexType>(t)) {
      auto cast = make<mlir::arith::IndexCastOp>(b, loc, storedAs(t), v);
      helper(cast);
      m = cast;
    }
    auto s = make<mlir::LLVM::StoreOp>(b, loc, m, at(b, loc, root, off),
                                       static_cast<unsigned>(kWord));
    access_[s] = {Access::Store, root, off, *bytesOf(t), v};
    storesOf_[v].push_back(s);
  }

  // `from` is replaced by `to` everywhere. A callee's stores at its
  // returns are made before its own calls are rewritten, so a value it
  // hands back straight from a call is still that call's result: they now
  // store `to`, which the analysis must see to drop a store of what the
  // slot already holds, and the call's result is about to be erased.
  void replace(Value from, Value to) {
    if (auto it = storesOf_.find(from); it != storesOf_.end()) {
      llvm::SmallVector<mlir::Operation *> ops = std::move(it->second);
      storesOf_.erase(it);
      for (mlir::Operation *op : ops)
        access_[op].value = to;
      llvm::append_range(storesOf_[to], ops);
    }
    from.replaceAllUsesWith(to);
  }

  Value load(mlir::OpBuilder &b, mlir::Location loc, Value root, int64_t off,
             Type t) {
    bool asInts = isSlice(t) && inPlace_.contains(root);
    Type stored = storedAs(t);
    if (asInts)
      stored = mlir::LLVM::LLVMStructType::getLiteral(
          b.getContext(), {b.getI64Type(), b.getI64Type()});
    auto l = make<mlir::LLVM::LoadOp>(b, loc, stored, at(b, loc, root, off),
                                      static_cast<unsigned>(kWord));
    helper(l);
    Value v = l;
    if (isSlice(t)) {
      auto mt = mlir::cast<mlir::MemRefType>(t);
      auto i64 = b.getI64Type();
      Value p = make<mlir::LLVM::ExtractValueOp>(b, loc, v,
                                                 llvm::ArrayRef<int64_t>{0});
      helper(p.getDefiningOp());
      if (asInts) {
        p = make<mlir::LLVM::IntToPtrOp>(
            b, loc, mlir::LLVM::LLVMPointerType::get(b.getContext()), p);
        helper(p.getDefiningOp());
      }
      auto n = make<mlir::LLVM::ExtractValueOp>(b, loc, v,
                                                llvm::ArrayRef<int64_t>{1});
      auto zero =
          make<mlir::LLVM::ConstantOp>(b, loc, i64, b.getI64IntegerAttr(0));
      auto one =
          make<mlir::LLVM::ConstantOp>(b, loc, i64, b.getI64IntegerAttr(1));
      Value d = make<mlir::LLVM::UndefOp>(b, loc, descriptorOf(mt));
      helper(d.getDefiningOp());
      for (mlir::Operation *op :
           {n.getOperation(), zero.getOperation(), one.getOperation()})
        helper(op);
      std::pair<Value, llvm::SmallVector<int64_t>> parts[] = {
          {p, {0}}, {p, {1}}, {zero, {2}}, {n, {3, 0}}, {one, {4, 0}}};
      for (auto &[part, pos] : parts) {
        auto ins = make<mlir::LLVM::InsertValueOp>(b, loc, d, part, pos);
        helper(ins);
        d = ins;
      }
      auto cast = make<mlir::UnrealizedConversionCastOp>(
          b, loc, mlir::TypeRange{t}, mlir::ValueRange{d});
      helper(cast);
      v = cast.getResult(0);
    } else if (mlir::isa<mlir::MemRefType>(t)) {
      auto cast = make<mlir::UnrealizedConversionCastOp>(
          b, loc, mlir::TypeRange{t}, mlir::ValueRange{v});
      helper(cast);
      v = cast.getResult(0);
    } else if (mlir::isa<mlir::IndexType>(t)) {
      auto cast = make<mlir::arith::IndexCastOp>(b, loc, t, v);
      helper(cast);
      v = cast;
    }
    access_[l] = {Access::Load, root, off, *bytesOf(t), v};
    origin_[v] = {root, off};
    return v;
  }

  // The callee takes a pointer last, loads its threaded values from it on
  // entry, and stores their final values through it at each return.
  llvm::SmallVector<int> rewriteCallee(Callee &c) {
    mlir::func::FuncOp f = c.f;
    mlir::MLIRContext *ctx = f.getContext();
    mlir::OpBuilder b(ctx);
    unsigned oldArgs = f.getNumArguments();
    auto ptr = mlir::LLVM::LLVMPointerType::get(ctx);
    auto i64 = b.getI64Type();
    mlir::NamedAttrList attrs;
    attrs.append(mlir::LLVM::LLVMDialect::getNoAliasAttrName(),
                 b.getUnitAttr());
    attrs.append(mlir::LLVM::LLVMDialect::getNonNullAttrName(),
                 b.getUnitAttr());
    attrs.append(mlir::LLVM::LLVMDialect::getAlignAttrName(),
                 b.getIntegerAttr(i64, kWord));
    attrs.append(mlir::LLVM::LLVMDialect::getDereferenceableAttrName(),
                 b.getIntegerAttr(i64, c.size));
    (void)f.insertArgument(oldArgs, ptr, attrs.getDictionary(ctx), f.getLoc());
    if (f.isExternal()) {
      // Another module's export: its by-reference entry, which that
      // module made the same way from the same signature.
      llvm::BitVector results(f.getNumResults());
      results.set(c.kept, f.getNumResults());
      (void)f.eraseResults(results);
      llvm::BitVector args(f.getNumArguments());
      for (unsigned a : c.threaded)
        args.set(a);
      (void)f.eraseArguments(args);
      f.setSymName((f.getSymName() + kRefSuffix).str());
      llvm::SmallVector<int> moved(oldArgs, -1);
      for (unsigned i = 0, n = 0; i < oldArgs; ++i)
        if (!args.test(i))
          moved[i] = int(n++);
      return moved;
    }
    mlir::Block &entry = f.getBody().front();
    Value p = entry.getArgument(oldArgs);
    home_[f.getOperation()] = {p, c.size};
    b.setInsertionPointToStart(&entry);
    auto rangeName = mlir::LLVM::LLVMDialect::getRangeAttrName();
    for (auto [k, a] : llvm::enumerate(c.threaded)) {
      Value arg = entry.getArgument(a);
      Value v = loadValue(b, arg.getLoc(), c, k, p, 0);
      // A range resolveFacts proved for the argument holds for the load.
      if (auto range =
              f.getArgAttrOfType<mlir::LLVM::ConstantRangeAttr>(a, rangeName))
        if (auto l = v.getDefiningOp<mlir::LLVM::LoadOp>();
            l && l.getType().isInteger(range.getLower().getBitWidth()))
          l.setRangeAttr(range);
      arg.replaceAllUsesWith(v);
    }
    f.walk([&](mlir::func::ReturnOp ret) {
      b.setInsertionPoint(ret);
      for (unsigned k = 0; k < c.threaded.size(); ++k)
        storeValue(b, ret.getLoc(), c, k, p, 0, ret.getOperand(c.kept + k));
      ret->eraseOperands(c.kept, c.threaded.size());
    });
    llvm::BitVector results(f.getNumResults());
    results.set(c.kept, f.getNumResults());
    (void)f.eraseResults(results);
    llvm::BitVector args(f.getNumArguments());
    for (unsigned a : c.threaded)
      args.set(a);
    (void)f.eraseArguments(args);
    llvm::SmallVector<int> moved(oldArgs, -1);
    for (unsigned i = 0, n = 0; i < oldArgs; ++i)
      if (!args.test(i))
        moved[i] = int(n++);
    return moved;
  }

  // Where `v` was loaded from, following a loop's values to where they
  // started and a branch's to its first arm.
  std::optional<std::pair<Value, int64_t>> whereIs(Value v) {
    for (int depth = 0; depth < 16; ++depth) {
      if (auto it = origin_.find(v); it != origin_.end())
        return it->second;
      if (auto prior = throughLoop(v)) {
        v = *prior;
        continue;
      }
      auto r = mlir::dyn_cast<mlir::OpResult>(v);
      if (!r)
        return std::nullopt;
      if (auto branch = mlir::dyn_cast<mlir::scf::IfOp>(r.getOwner())) {
        v = branch.thenYield().getOperand(r.getResultNumber());
        continue;
      }
      return std::nullopt;
    }
    return std::nullopt;
  }

  Scratch &scratchOf(mlir::func::FuncOp f) {
    auto [it, fresh] = scratch_.try_emplace(f.getOperation());
    if (fresh) {
      mlir::OpBuilder b(f.getContext());
      b.setInsertionPointToStart(&f.getBody().front());
      auto ptr = mlir::LLVM::LLVMPointerType::get(f.getContext());
      it->second.bytes = make<mlir::LLVM::ConstantOp>(
          b, f.getLoc(), b.getI64Type(), b.getI64IntegerAttr(kWord));
      it->second.root = make<mlir::LLVM::AllocaOp>(
          b, f.getLoc(), ptr, b.getI8Type(), it->second.bytes.getResult(), 16u);
    }
    return it->second;
  }

  void settleScratch(mlir::func::FuncOp f) {
    Scratch &s = scratch_[f.getOperation()];
    s.bytes.setValueAttr(mlir::IntegerAttr::get(
        s.bytes.getType(), std::max<int64_t>(s.size, kWord)));
  }

  // Each call stores its threaded arguments into a block of the caller's,
  // calls with its address, and loads the values handed back. The block is
  // where most arguments already are: the caller's own, if it was passed
  // one, or one it keeps in its frame for each callee.
  void rewriteCalls(mlir::func::FuncOp f) {
    llvm::SmallVector<mlir::func::CallOp> calls;
    f.walk<mlir::WalkOrder::PreOrder>([&](mlir::func::CallOp call) {
      if (calleeOf(call))
        calls.push_back(call);
    });
    auto home = home_.find(f.getOperation());
    // Which calls may work on a static in place, decided before any is
    // rewritten, last first, since a call that hands its values to the
    // next one is decided by it.
    Homes inPlace;
    for (mlir::func::CallOp call : llvm::reverse(calls))
      if (auto at = staticHome(call, inPlace))
        inPlace[call] = *at;
    for (mlir::func::CallOp call : calls) {
      Callee &c = *calleeOf(call);
      // Each argument votes for the base that puts it where it already is:
      // in the caller's own block (0) or in its frame's (1).
      std::map<std::pair<int, int64_t>, int> votes;
      for (auto [k, a] : llvm::enumerate(c.threaded)) {
        auto w = whereIs(call.getOperand(a));
        if (!w)
          continue;
        int64_t base = w->second - c.offsets[k];
        if (base < 0)
          continue;
        bool homeRoot = home != home_.end() && w->first == home->second.first;
        if (homeRoot && base + c.size > home->second.second)
          continue;
        ++votes[{homeRoot ? 0 : 1, base}];
      }
      Value root;
      int64_t base = 0;
      int best = 0;
      for (auto &[key, count] : votes)
        if (count > best) {
          best = count;
          root = key.first == 0 ? home->second.first : scratchOf(f).root;
          base = key.second;
        }
      if (auto it = inPlace.find(call); it != inPlace.end()) {
        root = staticRoot(f, it->second.first);
        base = it->second.second;
      }
      if (!root) {
        Scratch &s = scratchOf(f);
        auto [it, fresh] = s.at.try_emplace(c.f.getOperation(), s.size);
        root = s.root;
        base = it->second;
      }
      if (auto s = scratch_.find(f.getOperation());
          s != scratch_.end() && root == s->second.root)
        s->second.size = std::max(s->second.size, base + c.size);

      mlir::OpBuilder b(call);
      mlir::Location loc = call.getLoc();
      for (auto [k, a] : llvm::enumerate(c.threaded))
        storeValue(b, loc, c, k, root, base, call.getOperand(a));
      llvm::SmallVector<Value> operands;
      llvm::DenseSet<unsigned> inMemory(c.threaded.begin(), c.threaded.end());
      for (unsigned i = 0; i < call.getNumOperands(); ++i)
        if (!inMemory.contains(i))
          operands.push_back(call.getOperand(i));
      operands.push_back(at(b, loc, root, base));
      auto next = make<mlir::func::CallOp>(b, loc, c.f.getSymName(),
                                           c.f.getResultTypes(), operands);
      next->setDiscardableAttrs(call->getDiscardableAttrDictionary());
      access_[next] = {Access::Call, root, base, c.size, Value()};
      b.setInsertionPointAfter(next);
      for (unsigned i = 0; i < c.kept; ++i)
        replace(call.getResult(i), next.getResult(i));
      for (unsigned k = 0; k < c.threaded.size(); ++k) {
        Value v = loadValue(b, loc, c, k, root, base);
        replace(call.getResult(c.kept + k), v);
      }
      call.erase();
    }
  }

  const Access *accessOf(mlir::Operation *op) {
    auto it = access_.find(op);
    return it == access_.end() ? nullptr : &it->second;
  }

  // A loop that hands a value from one call to the next keeps it in one
  // slot: storing its first value there before the loop makes every store
  // in the loop one of a value the slot already holds.
  void storeBeforeLoops(mlir::func::FuncOp f) {
    llvm::SmallVector<mlir::scf::ForOp> loops;
    f.walk([&](mlir::scf::ForOp loop) { loops.push_back(loop); });
    for (mlir::scf::ForOp loop : loops) {
      auto yield = loop.getBody()->getTerminator();
      for (unsigned i = 0; i < loop.getNumRegionIterArgs(); ++i) {
        Value carried = loop.getRegionIterArgs()[i];
        const Access *into = nullptr;
        loop.getBody()->walk([&](mlir::Operation *op) {
          const Access *a = accessOf(op);
          if (!into && a && a->kind == Access::Store && a->value == carried)
            into = a;
        });
        // A static is written only where the program writes it.
        if (!into || inPlace_.contains(into->root))
          continue;
        auto loadedThere = [&](Value v) {
          auto l = v.getDefiningOp();
          const Access *a = l ? accessOf(l) : nullptr;
          if (!a) {
            auto o = origin_.find(v);
            return o != origin_.end() && o->second.first == into->root &&
                   o->second.second == into->off;
          }
          return a->kind == Access::Load && a->root == into->root &&
                 a->off == into->off;
        };
        // A branch hands on the slot's value if each arm does, however
        // deeply the branches nest.
        std::function<bool(Value, int)> handsOn = [&](Value v, int depth) {
          if (v == carried || loadedThere(v))
            return true;
          if (depth > 8)
            return false;
          // An inner loop's value: its first, and each it hands on.
          if (auto arg = mlir::dyn_cast<mlir::BlockArgument>(v))
            if (auto inner = mlir::dyn_cast<mlir::scf::ForOp>(
                    arg.getOwner()->getParentOp());
                inner && inner != loop && arg.getArgNumber() > 0)
              return handsOn(inner.getInitArgs()[arg.getArgNumber() - 1],
                             depth + 1);
          if (auto inner = v.getDefiningOp<mlir::scf::ForOp>()) {
            unsigned r = mlir::cast<mlir::OpResult>(v).getResultNumber();
            return handsOn(inner.getInitArgs()[r], depth + 1) &&
                   handsOn(inner.getBody()->getTerminator()->getOperand(r),
                           depth + 1);
          }
          auto branch = v.getDefiningOp<mlir::scf::IfOp>();
          if (!branch || !branch.elseBlock())
            return false;
          unsigned r = mlir::cast<mlir::OpResult>(v).getResultNumber();
          return handsOn(branch.thenYield().getOperand(r), depth + 1) &&
                 handsOn(branch.elseYield().getOperand(r), depth + 1);
        };
        Value next = yield->getOperand(i);
        if (next == carried || !handsOn(next, 0))
          continue;
        mlir::OpBuilder b(loop);
        Value root = into->root;
        int64_t off = into->off;
        store(b, loop.getLoc(), root, off, loop.getInitArgs()[i]);
      }
    }
  }

  // Walks `block` in order, tracking what each slot holds, and with `mark`
  // marks redundant each store of a value its slot already holds.
  void analyse(mlir::Block &block, Contents &s, bool mark) {
    for (mlir::Operation &op : block)
      visit(op, s, mark);
  }

  bool touches(mlir::Operation &op) {
    bool found = false;
    op.walk([&](mlir::Operation *inner) {
      if (access_.count(inner))
        found = true;
    });
    return found;
  }

  void visit(mlir::Operation &op, Contents &s, bool mark) {
    // Anything else that may write memory may write a static.
    if (!inPlace_.empty() && !accessOf(&op) &&
        !mlir::isa<mlir::scf::IfOp, mlir::scf::ForOp, mlir::scf::WhileOp>(op) &&
        mayWrite(op))
      forgetStatics(s);
    if (const Access *a = accessOf(&op)) {
      std::pair<void *, int64_t> key{a->root.getAsOpaquePointer(), a->off};
      switch (a->kind) {
      case Access::Store: {
        auto it = s.find(key);
        if (it != s.end() && it->second.first == a->value &&
            it->second.second == a->size) {
          if (mark)
            redundant_.insert(&op);
          return;
        }
        forget(s, a->root, a->off, a->size);
        s[key] = {a->value, a->size};
        return;
      }
      case Access::Load:
        s[key] = {a->value, a->size};
        return;
      case Access::Call:
        forget(s, a->root, a->off, a->size);
        return;
      }
    }
    if (auto branch = mlir::dyn_cast<mlir::scf::IfOp>(op)) {
      Contents t = s;
      analyse(*branch.thenBlock(), t, mark);
      Contents e = s;
      if (branch.elseBlock())
        analyse(*branch.elseBlock(), e, mark);
      Contents out;
      for (auto &[key, held] : t) {
        auto it = e.find(key);
        if (it == e.end() || it->second.second != held.second)
          continue;
        if (it->second.first == held.first) {
          out[key] = held;
          continue;
        }
        if (!branch.elseBlock())
          continue;
        for (unsigned r = 0; r < branch.getNumResults(); ++r)
          if (branch.thenYield().getOperand(r) == held.first &&
              branch.elseYield().getOperand(r) == it->second.first) {
            out[key] = {branch.getResult(r), held.second};
            break;
          }
      }
      s = std::move(out);
      return;
    }
    if (auto loop = mlir::dyn_cast<mlir::scf::ForOp>(op)) {
      // What the slots hold on entry to the body, assumed and checked
      // against what they hold at its end until nothing changes.
      Contents assumed;
      for (auto &[key, held] : s) {
        Value v = held.first;
        for (unsigned i = 0; i < loop.getNumRegionIterArgs(); ++i)
          if (loop.getInitArgs()[i] == v) {
            v = loop.getRegionIterArgs()[i];
            break;
          }
        assumed[key] = {v, held.second};
      }
      auto yield = loop.getBody()->getTerminator();
      bool settled = false;
      for (int round = 0; round < 8 && !settled; ++round) {
        Contents end = assumed;
        analyse(*loop.getBody(), end, /*mark=*/false);
        Contents next;
        for (auto &[key, held] : assumed) {
          auto it = end.find(key);
          if (it == end.end() || it->second.second != held.second)
            continue;
          Value expected = held.first;
          if (auto arg = mlir::dyn_cast<mlir::BlockArgument>(expected);
              arg && arg.getOwner() == loop.getBody() && arg.getArgNumber() > 0)
            expected = yield->getOperand(arg.getArgNumber() - 1);
          if (it->second.first == expected)
            next[key] = held;
        }
        settled = next.size() == assumed.size();
        assumed = std::move(next);
      }
      if (!settled)
        assumed.clear();
      Contents body = assumed;
      analyse(*loop.getBody(), body, mark);
      if (mark)
        reloadFrom(assumed, loop.getRegionIterArgs(), loop.getBody(), nullptr);
      s.clear();
      for (auto &[key, held] : assumed) {
        Value v = held.first;
        if (auto arg = mlir::dyn_cast<mlir::BlockArgument>(v);
            arg && arg.getOwner() == loop.getBody() && arg.getArgNumber() > 0)
          v = loop.getResult(arg.getArgNumber() - 1);
        s[key] = {v, held.second};
      }
      if (mark)
        reloadFrom(s, loop.getResults(), nullptr, loop);
      return;
    }
    if (auto loop = mlir::dyn_cast<mlir::scf::WhileOp>(op);
        loop && loop.getBefore().hasOneBlock() &&
        loop.getAfter().hasOneBlock()) {
      visitWhile(loop, s, mark);
      return;
    }
    if (op.getNumRegions() == 0 || !touches(op))
      return;
    // Any other region: each block on its own.
    for (mlir::Region &region : op.getRegions())
      for (mlir::Block &inner : region) {
        Contents fresh;
        analyse(inner, fresh, mark);
      }
    s.clear();
  }

  // `s` with each value that is one of `from` renamed to the matching
  // value of `to`. With `inside`, a slot holding a value defined inside
  // that operation and not renamed is forgotten: it is out of scope
  // after it.
  static Contents rename(const Contents &s, mlir::ValueRange from,
                         mlir::ValueRange to, mlir::Operation *inside) {
    Contents out;
    for (auto &[key, held] : s) {
      Value v = held.first;
      bool renamed = false;
      for (unsigned i = 0; i < from.size(); ++i)
        if (from[i] == v) {
          v = to[i];
          renamed = true;
          break;
        }
      if (inside && !renamed &&
          inside->isAncestor(v.getParentRegion()->getParentOp()))
        continue;
      out[key] = {v, held.second};
    }
    return out;
  }

  // A `while` loop, as a `for` loop above: what the slots hold on entry
  // to its condition is assumed, carried through the condition and the
  // body, and checked against what the body hands back until nothing
  // changes. On exit they hold what the condition handed on.
  void visitWhile(mlir::scf::WhileOp loop, Contents &s, bool mark) {
    mlir::Block &before = *loop.getBeforeBody();
    mlir::Block &after = *loop.getAfterBody();
    mlir::scf::ConditionOp cond = loop.getConditionOp();
    mlir::scf::YieldOp yield = loop.getYieldOp();
    Contents assumed =
        rename(s, loop.getInits(), before.getArguments(), nullptr);
    bool settled = false;
    for (int round = 0; round < 8 && !settled; ++round) {
      Contents mid = assumed;
      analyse(before, mid, /*mark=*/false);
      Contents end = rename(mid, cond.getArgs(), after.getArguments(), nullptr);
      analyse(after, end, /*mark=*/false);
      Contents next;
      for (auto &[key, held] : assumed) {
        auto it = end.find(key);
        if (it == end.end() || it->second.second != held.second)
          continue;
        Value expected = held.first;
        if (auto arg = mlir::dyn_cast<mlir::BlockArgument>(expected);
            arg && arg.getOwner() == &before)
          expected = yield.getOperand(arg.getArgNumber());
        if (it->second.first == expected)
          next[key] = held;
      }
      settled = next.size() == assumed.size();
      assumed = std::move(next);
    }
    if (!settled)
      assumed.clear();
    Contents mid = assumed;
    analyse(before, mid, mark);
    Contents body = rename(mid, cond.getArgs(), after.getArguments(), nullptr);
    if (mark) {
      reloadFrom(assumed, before.getArguments(), &before, nullptr);
      reloadFrom(body, after.getArguments(), &after, nullptr);
    }
    analyse(after, body, mark);
    s = rename(mid, cond.getArgs(), loop.getResults(), loop);
    if (mark)
      reloadFrom(s, loop.getResults(), nullptr, loop);
  }
};

// The record static that `op`, an empty block of assembly that is told a
// buffer's address and says it changes memory (ShareLowering), shares a
// word of, if any.
std::optional<llvm::StringRef>
sharedBy(mlir::Operation *op, const llvm::StringMap<mlir::MemRefType> &packs) {
  auto share = mlir::dyn_cast<mlir::LLVM::InlineAsmOp>(op);
  if (!share || !share.getAsmString().empty() ||
      share.getConstraints() != "r,~{memory}" || share->getNumOperands() != 1)
    return std::nullopt;
  Value at = share->getOperand(0);
  if (auto cast = at.getDefiningOp<mlir::arith::IndexCastOp>())
    at = cast.getIn();
  auto pointer = [](Value v) {
    return v.getDefiningOp<mlir::memref::ExtractAlignedPointerAsIndexOp>();
  };
  auto ptr = pointer(at);
  if (auto add = at.getDefiningOp<mlir::arith::AddIOp>())
    ptr = pointer(add.getLhs()) ? pointer(add.getLhs()) : pointer(add.getRhs());
  if (!ptr)
    return std::nullopt;
  auto slot = slotOf(ptr.getSource(), packs);
  return slot ? std::optional(slot->first) : std::nullopt;
}

// Keeps one share of a record static of those next to each other, one for
// each field. LLVM lets code that knows one address in a global reach all of
// it, so the first covers the rest, and each of the rest costs an address
// worked out and usually spilled: a default heap has about sixty (#1862).
void mergeShares(mlir::ModuleOp module,
                 const llvm::StringMap<mlir::MemRefType> &packs) {
  if (packs.empty())
    return;
  llvm::SmallVector<mlir::Operation *> extra;
  module.walk([&](mlir::Block *block) {
    llvm::StringSet<> shared;
    for (mlir::Operation &op : *block) {
      if (auto pack = sharedBy(&op, packs)) {
        if (!shared.insert(*pack).second)
          extra.push_back(&op);
      } else if (!mlir::isMemoryEffectFree(&op)) {
        shared.clear();
      }
    }
  });
  for (mlir::Operation *op : extra)
    op->erase();
}

} // namespace

ThreadedArgs collectThreaded(mlir::ModuleOp module) {
  ThreadedArgs out;
  for (auto f : module.getOps<mlir::func::FuncOp>()) {
    Threaded at;
    for (unsigned i = 0; i < f.getNumArguments(); ++i)
      if (f.getArgAttr(i, "pia.threaded")) {
        at.args.push_back(i);
        at.erased.push_back(bool(f.getArgAttr(i, "pia.erased")));
      }
    if (!at.args.empty())
      out[f.getOperation()] = std::move(at);
  }
  return out;
}

llvm::DenseMap<mlir::Operation *, llvm::SmallVector<int>>
passByReference(mlir::ModuleOp module, const ThreadedArgs &threaded,
                const llvm::StringSet<> &fixed,
                const llvm::StringSet<> &forced) {
  llvm::DenseMap<mlir::Operation *, llvm::SmallVector<int>> moved;
  // Every object lays out each record static the same way, so this runs
  // at every optimisation level.
  llvm::StringMap<mlir::MemRefType> packs = packStatics(module);
  resolveStaticArgs(module, packs, fixed, forced);
  Rewriter r(module, packs);
  for (const auto &name : forced)
    r.force(name.getKey());
  r.run(threaded, fixed, moved);
  mergeShares(module, packs);
  return moved;
}

bool hasByReferenceEntry(mlir::FunctionType ft,
                         llvm::ArrayRef<unsigned> threaded) {
  unsigned n = threaded.size();
  if (n == 0 || ft.getNumResults() < n)
    return false;
  unsigned kept = ft.getNumResults() - n;
  int64_t size = 0;
  for (unsigned k = 0; k < n; ++k) {
    unsigned a = threaded[k];
    if (a >= ft.getNumInputs() || ft.getInput(a) != ft.getResult(kept + k))
      return false;
    std::optional<int64_t> bytes = bytesOf(ft.getInput(a));
    if (!bytes)
      return false;
    size += *bytes;
  }
  return size > kMinBytes;
}

llvm::StringRef byReferenceSuffix() { return kRefSuffix; }

} // namespace pia::codegen
