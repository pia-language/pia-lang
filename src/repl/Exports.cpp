#include "repl/Exports.h"

#include <vector>

#include "mlir/IR/Builders.h"
#include "llvm/ExecutionEngine/Orc/Core.h"
#include "llvm/ExecutionEngine/Orc/Mangling.h"
#include "llvm/Support/SHA256.h"
#include "llvm/Support/raw_ostream.h"

namespace pia::repl {

Export::Version *Export::enter() {
  for (;;) {
    uint64_t at = newest_.fetch_add(1, std::memory_order_acquire);
    Version *v = versions_[at >> kCountBits].get();
    if (!v->shared)
      return v;
    v->shared->lock.lock();
    // A cell may have replaced it while this call waited. The place cannot
    // hold another version, since this call is counted in it.
    if (newest_.load(std::memory_order_acquire) >> kCountBits ==
        at >> kCountBits) {
      ++v->shared->calls;
      return v;
    }
    v->shared->lock.unlock();
    v->left.fetch_add(1, std::memory_order_release);
  }
}

void Export::leave(Version *v) {
  if (v->shared) {
    --v->shared->calls;
    v->shared->lock.unlock();
  }
  v->left.fetch_add(1, std::memory_order_release);
}

bool Export::canPublish() {
  reap();
  for (const auto &v : versions_)
    if (!v)
      return true;
  return false;
}

void Export::publish(std::unique_ptr<Version> v) {
  unsigned to = 0;
  while (versions_[to])
    ++to;
  versions_[to] = std::move(v);
  uint64_t was =
      newest_.exchange(uint64_t(to) << kCountBits, std::memory_order_acq_rel);
  Version *old = versions_[was >> kCountBits].get();
  if (old && old != versions_[to].get())
    old->entered = was & kCount;
}

void Export::reap() {
  uint64_t newest = newest_.load(std::memory_order_relaxed) >> kCountBits;
  for (uint64_t i = 0; i < versions_.size(); ++i)
    if (versions_[i] && i != newest &&
        versions_[i]->left.load(std::memory_order_acquire) ==
            versions_[i]->entered)
      versions_[i].reset();
}

bool Export::inUse() const {
  uint64_t now = newest_.load(std::memory_order_acquire);
  for (uint64_t i = 0; i < versions_.size(); ++i)
    if (versions_[i] &&
        versions_[i]->left.load(std::memory_order_acquire) !=
            (i == now >> kCountBits ? now & kCount : versions_[i]->entered))
      return true;
  return false;
}

bool Export::usesShared() const {
  const auto &v =
      versions_[newest_.load(std::memory_order_relaxed) >> kCountBits];
  return v && v->shared;
}

namespace {

constexpr const char *kEnter = "__pia_export_enter";
constexpr const char *kLeave = "__pia_export_leave";
constexpr const char *kSelf = "__pia_export_self";

extern "C" void *piaExportEnter(Export *e, void **code) {
  Export::Version *v = e->enter();
  *code = v->code;
  return v;
}

extern "C" void piaExportLeave(void *v) {
  Export::leave(static_cast<Export::Version *>(v));
}

template <typename OpTy, typename... Args>
OpTy build(mlir::OpBuilder &b, mlir::Location l, Args &&...args) {
#if LLVM_VERSION_MAJOR >= 21
  return OpTy::create(b, l, std::forward<Args>(args)...);
#else
  return b.create<OpTy>(l, std::forward<Args>(args)...);
#endif
}

} // namespace

const char *const kStub = "__pia_export_stub";

void forwardAttributes(mlir::LLVM::LLVMFuncOp from, mlir::LLVM::LLVMFuncOp to,
                       mlir::LLVM::CallOp call) {
  mlir::Builder b(from.getContext());
  if (mlir::ArrayAttr args = from.getArgAttrsAttr()) {
    to.setArgAttrsAttr(b.getArrayAttr(
        args.getValue().drop_front(args.size() - to.getNumArguments())));
    call.setArgAttrsAttr(args);
  }
  if (mlir::ArrayAttr results = from.getResAttrsAttr()) {
    to.setResAttrsAttr(results);
    call.setResAttrsAttr(results);
  }
}

mlir::OwningOpRef<mlir::ModuleOp> buildStub(mlir::LLVM::LLVMFuncOp entry) {
  mlir::MLIRContext *ctx = entry.getContext();
  mlir::Location l = mlir::UnknownLoc::get(ctx);
  mlir::OpBuilder b(ctx);
  auto ptr = mlir::LLVM::LLVMPointerType::get(ctx);
  auto voidTy = mlir::LLVM::LLVMVoidType::get(ctx);
  auto fnTy = [](mlir::Type result, llvm::ArrayRef<mlir::Type> params) {
    return mlir::LLVM::LLVMFunctionType::get(result, params);
  };
  auto parent = entry->getParentOfType<mlir::ModuleOp>();
  mlir::OwningOpRef<mlir::ModuleOp> m(mlir::ModuleOp::create(l));
  (*m)->setAttrs(parent->getAttrDictionary());
  b.setInsertionPointToStart(m->getBody());
  auto enter =
      build<mlir::LLVM::LLVMFuncOp>(b, l, kEnter, fnTy(ptr, {ptr, ptr}));
  auto leave = build<mlir::LLVM::LLVMFuncOp>(b, l, kLeave, fnTy(voidTy, {ptr}));
  build<mlir::LLVM::GlobalOp>(b, l, b.getI8Type(), /*isConstant=*/false,
                              mlir::LLVM::Linkage::External, kSelf,
                              mlir::Attribute());
  auto stub =
      build<mlir::LLVM::LLVMFuncOp>(b, l, kStub, entry.getFunctionType());
  mlir::Block *body = stub.addEntryBlock(b);
  b.setInsertionPointToStart(body);
  mlir::Value one = build<mlir::LLVM::ConstantOp>(b, l, b.getI32Type(),
                                                  b.getI32IntegerAttr(1));
  mlir::Value at = build<mlir::LLVM::AllocaOp>(b, l, ptr, ptr, one, 8);
  mlir::Value self = build<mlir::LLVM::AddressOfOp>(b, l, ptr, kSelf);
  mlir::Value v =
      build<mlir::LLVM::CallOp>(b, l, enter, mlir::ValueRange{self, at})
          .getResult();
  llvm::SmallVector<mlir::Value> operands{
      build<mlir::LLVM::LoadOp>(b, l, ptr, at, 8)};
  operands.append(body->args_begin(), body->args_end());
  auto call =
      build<mlir::LLVM::CallOp>(b, l, entry.getFunctionType(), operands);
  forwardAttributes(entry, stub, call);
  build<mlir::LLVM::CallOp>(b, l, leave, mlir::ValueRange{v});
  build<mlir::LLVM::ReturnOp>(b, l, call.getResults());
  return m;
}

void registerStub(mlir::ExecutionEngine &engine, Export *e) {
  engine.registerSymbols([&](llvm::orc::MangleAndInterner interner) {
    llvm::orc::SymbolMap map;
    auto add = [&](const char *name, void *p) {
      map[interner(name)] = {llvm::orc::ExecutorAddr::fromPtr(p),
                             llvm::JITSymbolFlags::Exported};
    };
    add(kEnter, reinterpret_cast<void *>(&piaExportEnter));
    add(kLeave, reinterpret_cast<void *>(&piaExportLeave));
    add(kSelf, e);
    return map;
  });
}

std::string cSignature(mlir::LLVM::LLVMFuncOp f) {
  std::string out;
  llvm::raw_string_ostream os(out);
  os << f.getFunctionType();
  if (mlir::Attribute a = f.getArgAttrsAttr())
    os << a;
  if (mlir::Attribute a = f.getResAttrsAttr())
    os << a;
  return out;
}

llvm::DenseSet<mlir::Operation *>
reachedFrom(mlir::ModuleOp m, const mlir::SymbolTable &symbols,
            const std::set<std::string> &roots) {
  llvm::SmallVector<mlir::Operation *> work;
  llvm::DenseSet<mlir::Operation *> kept;
  auto keep = [&](mlir::Operation *op) {
    if (op && kept.insert(op).second)
      work.push_back(op);
  };
  for (mlir::Operation &op : *m.getBody())
    if (!mlir::isa<mlir::LLVM::LLVMFuncOp, mlir::LLVM::GlobalOp>(op))
      keep(&op);
  for (const std::string &n : roots)
    keep(symbols.lookup(n));
  while (!work.empty()) {
    mlir::Operation *op = work.pop_back_val();
    op->walk([&](mlir::Operation *inner) {
      inner->getAttrDictionary().walk([&](mlir::SymbolRefAttr ref) {
        keep(symbols.lookup(ref.getRootReference()));
      });
    });
  }
  return kept;
}

mlir::OwningOpRef<mlir::ModuleOp> reachable(mlir::ModuleOp m,
                                            const mlir::SymbolTable &symbols,
                                            const std::string &root) {
  llvm::DenseSet<mlir::Operation *> kept = reachedFrom(m, symbols, {root});
  mlir::OwningOpRef<mlir::ModuleOp> out(mlir::ModuleOp::create(m.getLoc()));
  (*out)->setAttrs(m->getAttrDictionary());
  mlir::OpBuilder b(m.getContext());
  b.setInsertionPointToStart(out->getBody());
  for (mlir::Operation &op : *m.getBody())
    if (kept.contains(&op))
      b.clone(op);
  return out;
}

std::string digest(mlir::Operation *op) {
  std::string text;
  llvm::raw_string_ostream os(text);
  // Without the local scope, each print numbers the whole module first.
  op->print(os, mlir::OpPrintingFlags().useLocalScope());
  auto hash = llvm::SHA256::hash(llvm::arrayRefFromStringRef(text));
  return std::string(hash.begin(), hash.end());
}

} // namespace pia::repl
