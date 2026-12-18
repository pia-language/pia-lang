// Spreads placed on the GPU (Place.h).

#include "gpu/Place.h"

#include <array>

#include "gpu/Msl.h"
#include "gpu/Spirv.h"

#include "mlir/Dialect/Arith/IR/Arith.h"
#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/Dialect/GPU/IR/GPUDialect.h"
#include "mlir/Dialect/LLVMIR/LLVMDialect.h"
#include "mlir/Dialect/MemRef/IR/MemRef.h"
#include "mlir/Dialect/SCF/IR/SCF.h"
#include "mlir/Dialect/SPIRV/IR/SPIRVAttributes.h"
#include "mlir/Dialect/SPIRV/IR/SPIRVDialect.h"
#include "mlir/Dialect/SPIRV/IR/SPIRVOps.h"
#include "mlir/Dialect/SPIRV/IR/TargetAndABI.h"
#include "mlir/IR/BuiltinAttributes.h"
#include "mlir/IR/IRMapping.h"
#include "mlir/IR/OwningOpRef.h"
#include "mlir/Interfaces/SideEffectInterfaces.h"
#include "mlir/Transforms/RegionUtils.h"
#include "support/Cat.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/SetVector.h"
#include "llvm/Config/llvm-config.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/MemoryBuffer.h"
#include "llvm/Support/Path.h"
#include "llvm/Support/Program.h"
#include "llvm/Support/raw_ostream.h"

namespace pia::gpu {

namespace {

using mlir::Location;
using mlir::OpBuilder;
using mlir::Operation;
using mlir::Type;
using mlir::Value;
namespace arith = mlir::arith;
namespace memref = mlir::memref;
namespace scf = mlir::scf;

// `OpTy::create(builder, ...)` replaced `builder.create<OpTy>(...)` in
// LLVM 21; the second still works but is deprecated.
template <typename OpTy, typename... Args>
OpTy make(OpBuilder &b, Location loc, Args &&...args) {
#if LLVM_VERSION_MAJOR >= 21
  return OpTy::create(b, loc, std::forward<Args>(args)...);
#else
  return b.create<OpTy>(loc, std::forward<Args>(args)...);
#endif
}

// How an argument is passed, as the shim's PIA_GPU_ARG_* say.
constexpr int64_t kArgRead = 0, kArgWritten = 1, kArgScalar = 2;

// PIA_GPU_UNAVAILABLE of the shim, which IRGen's `__pia_gpu_result` reads
// as Gpu_unavailable.
constexpr int64_t kStatusUnavailable = 1;

const char *const kRule =
    " (a spread placed on the GPU runs integer arithmetic, f32 +, -, * and "
    "comparisons, loads and stores of buffers of them, and if, for and "
    "while: ADR 0068, sections 1 and 7)";

// Where `piac --emit=msl` collects each kernel's MSL; null otherwise.
std::string *mslSink = nullptr;

// Whether the target runs kernels through Metal. Where it does not, a
// placed spread is checked and lowered as far as MSL, and then is the
// error Gpu_unavailable.
bool targetHasMetal = true;
bool kernelDebugInfo = false;

// Takes the `@fp` licence (ADR 0012) off `op`, if it has one.
void unlicense(Operation *op) {
  if (auto fm = op->getAttrOfType<arith::FastMathFlagsAttr>("fastmath");
      fm && fm.getValue() != arith::FastMathFlags::none)
    op->setAttr("fastmath", arith::FastMathFlagsAttr::get(
                                op->getContext(), arith::FastMathFlags::none));
}

// Takes out the fences codegen put after each licensed product that
// escapes into a store, an `if` or anything but arithmetic (#887), which
// SPIR-V has no op for, and marks the product `pia.escapes` instead, so
// that `forbidContraction` keeps every add of its kernel from fusing.
void takeFences(scf::ForOp f) {
  llvm::SmallVector<mlir::LLVM::ArithmeticFenceOp> fences;
  f.getBody()->walk(
      [&](mlir::LLVM::ArithmeticFenceOp fence) { fences.push_back(fence); });
  for (mlir::LLVM::ArithmeticFenceOp fence : fences) {
    Value in = fence.getIn();
    if (Operation *def = in.getDefiningOp())
      def->setAttr("pia.escapes", mlir::UnitAttr::get(def->getContext()));
    fence.getResult().replaceAllUsesWith(in);
    fence.erase();
  }
}

// Inlines every call in the spread's body: the GPU has no call stack. A
// callee must have a body of one block; recursion is cut off by depth.
// The verifier bounds a licensed operation from its operands as values,
// so a call's result and a parameter are floats already rounded (#627):
// an operation that reads one is made strict, so that `forbidContraction`
// keeps the Metal compiler from fusing it with a product from the other
// side of the call.
mlir::LogicalResult inlineCalls(scf::ForOp f, mlir::ModuleOp module) {
  for (int depth = 0; depth < 32; ++depth) {
    llvm::SmallVector<mlir::func::CallOp> calls;
    f.getBody()->walk([&](mlir::func::CallOp c) { calls.push_back(c); });
    if (calls.empty()) {
      takeFences(f);
      return mlir::success();
    }
    for (mlir::func::CallOp call : calls) {
      auto callee = module.lookupSymbol<mlir::func::FuncOp>(call.getCallee());
      if (!callee || callee.isExternal())
        return call.emitError("a spread placed on the GPU cannot call '")
               << call.getCallee()
               << "': it has no Pia body to run there, such as a foreign "
                  "function";
      if (!callee.getBody().hasOneBlock())
        return call.emitError("a spread placed on the GPU cannot call '")
               << call.getCallee() << "' yet: its body is not one block";
      mlir::Block &body = callee.getBody().front();
      OpBuilder b(call);
      mlir::IRMapping map;
      for (auto [arg, v] : llvm::zip(body.getArguments(), call.getOperands()))
        map.map(arg, v);
      for (Operation &op : body.without_terminator()) {
        Operation *copy = b.clone(op, map);
        // Nested regions read parameters too, so the walk covers them.
        op.walk([&](Operation *inner) {
          for (Value v : inner->getOperands())
            if (auto arg = mlir::dyn_cast<mlir::BlockArgument>(v);
                arg && arg.getOwner() == &body) {
              unlicense(inner == &op ? copy : map.lookup(inner));
              break;
            }
        });
      }
      for (Value r : call.getResults())
        for (Operation *user : r.getUsers())
          unlicense(user);
      auto ret = mlir::cast<mlir::func::ReturnOp>(body.getTerminator());
      for (auto [r, v] : llvm::zip(call.getResults(), ret.getOperands()))
        r.replaceAllUsesWith(map.lookupOrDefault(v));
      call.erase();
    }
  }
  return f.emitError("a spread placed on the GPU calls functions too deeply, "
                     "or recursively, to inline: the GPU has no call stack");
}

// Takes the memref casts out of the body, so that each buffer is used
// directly by loads, stores and dims, and computes the length of each
// buffer from outside before the loop.
mlir::LogicalResult simplifyBuffers(scf::ForOp f) {
  llvm::SmallVector<memref::CastOp> casts;
  f.getBody()->walk([&](memref::CastOp c) { casts.push_back(c); });
  for (memref::CastOp c : casts) {
    for (Operation *user : c->getUsers())
      if (!mlir::isa<memref::LoadOp, memref::StoreOp, memref::DimOp,
                     memref::CastOp>(user))
        return user->emitError("a buffer cannot be used this way") << kRule;
    c.getResult().replaceAllUsesWith(c.getSource());
    c.erase();
  }
  llvm::SmallVector<memref::DimOp> dims;
  f.getBody()->walk([&](memref::DimOp d) { dims.push_back(d); });
  for (memref::DimOp d : dims) {
    if (f->isAncestor(d.getSource().getParentRegion()->getParentOp()))
      return d.emitError("a buffer made in the body cannot be used") << kRule;
    std::optional<int64_t> index = d.getConstantIndex();
    if (!index)
      return d.emitError("a buffer must be one-dimensional") << kRule;
    OpBuilder b(f);
    Value len = make<memref::DimOp>(b, d.getLoc(), d.getSource(), *index);
    d.getResult().replaceAllUsesWith(len);
    d.erase();
  }
  return mlir::success();
}

bool deviceInt(Type t) {
  auto i = mlir::dyn_cast<mlir::IntegerType>(t);
  return i && (i.getWidth() == 1 || i.getWidth() == 8 || i.getWidth() == 16 ||
               i.getWidth() == 32 || i.getWidth() == 64);
}

// The one float the device has. Metal has no f64, and f16 is not in the
// device's float model yet (ADR 0068, section 7).
bool deviceFloat(Type t) { return mlir::isa<mlir::Float32Type>(t); }

bool deviceScalar(Type t) { return deviceInt(t) || deviceFloat(t); }

// A buffer the device can hold: one dimension of 8- to 64-bit integers or
// of f32.
bool deviceBuffer(Type t) {
  auto m = mlir::dyn_cast<mlir::MemRefType>(t);
  if (!m || m.getRank() != 1)
    return false;
  Type e = m.getElementType();
  return deviceFloat(e) || (deviceInt(e) && e.getIntOrFloatBitWidth() >= 8);
}

// The float operations the Apple GPU's model gives a meaning to (ADR 0068,
// section 7): the ones Metal rounds correctly with fast math off, and the
// ones that do not round at all. Division, remainder and conversions are
// left out until the litmus battery has measured them, so a kernel that
// uses one cannot be placed.
bool modelledFloatOp(Operation *op) {
  return mlir::isa<arith::AddFOp, arith::SubFOp, arith::MulFOp, arith::NegFOp,
                   arith::CmpFOp, arith::ConstantOp, arith::SelectOp>(op);
}

bool touchesFloat(Operation *op) {
  auto isFloat = [](Type t) { return mlir::isa<mlir::FloatType>(t); };
  return llvm::any_of(op->getOperandTypes(), isFloat) ||
         llvm::any_of(op->getResultTypes(), isFloat);
}

// Drops each `llvm.assume` a contract left in `body` (#682): it is only a
// hint to LLVM's optimiser on the CPU, so the device's code, and a placed
// loop's encoding on the host, go without it.
// What computed only an assume's condition goes too, since a length it
// read would otherwise bind its buffer to the kernel.
void dropAssumes(mlir::Block *body) {
  // So do alias scope declarations (#807), which say nothing to the GPU.
  llvm::SmallVector<mlir::LLVM::NoAliasScopeDeclOp> decls;
  body->walk([&](mlir::LLVM::NoAliasScopeDeclOp d) { decls.push_back(d); });
  for (mlir::LLVM::NoAliasScopeDeclOp d : decls)
    d.erase();
  llvm::SmallVector<mlir::LLVM::AssumeOp> assumes;
  body->walk([&](mlir::LLVM::AssumeOp a) { assumes.push_back(a); });
  if (assumes.empty())
    return;
  for (mlir::LLVM::AssumeOp a : assumes)
    a.erase();
  for (bool erased = true; erased;) {
    erased = false;
    llvm::SmallVector<Operation *> dead;
    body->walk([&](Operation *op) {
      if (op->getNumResults() > 0 && mlir::isOpTriviallyDead(op))
        dead.push_back(op);
    });
    for (Operation *op : dead)
      op->erase();
    erased = !dead.empty();
  }
}

// The device rules (ADR 0068, section 1), on the inlined body.
mlir::LogicalResult checkBody(scf::ForOp f) {
  dropAssumes(f.getBody());
  mlir::LogicalResult result = mlir::success();
  f.getBody()->walk([&](Operation *op) {
    if (mlir::failed(result))
      return;
    llvm::StringRef dialect =
        op->getDialect() ? op->getDialect()->getNamespace() : llvm::StringRef();
    bool ok = dialect == "arith" ||
              mlir::isa<scf::IfOp, scf::ForOp, scf::WhileOp, scf::YieldOp,
                        scf::ConditionOp, memref::LoadOp, memref::StoreOp>(op);
    if (!ok) {
      result = op->emitError("'")
               << op->getName() << "' cannot run on the GPU" << kRule;
      return;
    }
    if (dialect == "arith" && touchesFloat(op) && !modelledFloatOp(op)) {
      result = op->emitError("'")
               << op->getName()
               << "' is not in the GPU's float model, which has f32 +, -, * "
                  "and comparisons (ADR 0068, section 7)";
      return;
    }
    auto checkType = [&](Type t) {
      if (deviceScalar(t) || mlir::isa<mlir::IndexType>(t))
        return true;
      if (mlir::isa<mlir::MemRefType>(t) &&
          mlir::isa<memref::LoadOp, memref::StoreOp>(op)) {
        if (deviceBuffer(t))
          return true;
        result = op->emitError("a buffer of ")
                 << mlir::cast<mlir::MemRefType>(t).getElementType()
                 << " cannot be used on the GPU" << kRule;
        return false;
      }
      result = op->emitError("a value of type ")
               << t << " cannot be used on the GPU" << kRule;
      return false;
    };
    for (Type t : op->getOperandTypes())
      if (!checkType(t))
        return;
    for (Type t : op->getResultTypes())
      if (!checkType(t))
        return;
  });
  return result;
}

// How a value from outside the loop reaches the kernel: a buffer, or a
// scalar in a one-element buffer of `held` (a bool as a byte, an index as
// an i64).
struct Capture {
  Value host;
  bool buffer = false;
  bool written = false;
  Type held;
};

Type heldType(Type t) {
  OpBuilder b(t.getContext());
  if (mlir::isa<mlir::IndexType>(t))
    return b.getI64Type();
  if (t.isInteger(1))
    return b.getI8Type();
  return t;
}

// SPIRV-Cross writes a `#line` for every SPIR-V op, most of which make
// no MSL statement, and one before a statement that spans several MSL
// lines, which the Metal compiler would count up from: so each line of
// MSL gets the last `#line` before it, again, and the kernel's signature
// gets the first in its body, the spread's own. With `absolute`, a
// relative path is made absolute, since Metal compiles the kernel in a
// temporary directory and Xcode must find the `.pia` file.
std::string tidyLines(llvm::StringRef msl, bool absolute) {
  auto directive = [&](llvm::StringRef line) {
    auto [number, quoted] = line.drop_front(6).split(' ');
    llvm::SmallString<256> path(quoted.trim('"'));
    if (absolute && !path.empty() && llvm::sys::path::is_relative(path))
      (void)llvm::sys::fs::make_absolute(path);
    return ("#line " + number + " \"" + path + "\"\n").str();
  };
  std::string out;
  llvm::StringRef current, kernelLine;
  while (!msl.empty()) {
    auto [line, rest] = msl.split('\n');
    msl = rest;
    if (line.starts_with("#line ")) {
      current = line;
      continue;
    }
    // The signature and its brace: the first `#line` inside the body.
    if (line.starts_with("kernel ")) {
      llvm::StringRef last;
      bool inBody = false;
      for (llvm::StringRef ahead = rest; !ahead.empty();) {
        auto [l, more] = ahead.split('\n');
        ahead = more;
        if (l == "{") {
          inBody = true;
        } else if (inBody) {
          if (!l.starts_with("#line "))
            break;
          last = l;
        }
      }
      kernelLine = last;
    }
    llvm::StringRef at = kernelLine.empty() ? current : kernelLine;
    if (!at.empty() && !line.trim().empty())
      out += directive(at);
    if (line == "{")
      kernelLine = {};
    out += line;
    out += '\n';
  }
  return out;
}

// The SPIR-V environment Metal supports through SPIRV-Cross: 8-, 16- and
// 64-bit integers in storage buffers.
mlir::spirv::TargetEnvAttr targetEnv(mlir::MLIRContext *ctx) {
  using mlir::spirv::Capability;
  using mlir::spirv::Extension;
  auto vce = mlir::spirv::VerCapExtAttr::get(
      mlir::spirv::Version::V_1_3,
      {Capability::Shader, Capability::Int8, Capability::Int16,
       Capability::Int64, Capability::StorageBuffer8BitAccess,
       Capability::StorageBuffer16BitAccess},
      {Extension::SPV_KHR_storage_buffer_storage_class,
       Extension::SPV_KHR_8bit_storage, Extension::SPV_KHR_16bit_storage},
      ctx);
  return mlir::spirv::TargetEnvAttr::get(
      vce, mlir::spirv::getDefaultResourceLimits(ctx));
}

// A private constant byte array in the module, and its address as an i64.
Value constantBytes(OpBuilder &b, mlir::ModuleOp module, Location loc,
                    llvm::StringRef name, llvm::ArrayRef<char> bytes) {
  auto i8 = b.getI8Type();
  auto type = mlir::MemRefType::get({static_cast<int64_t>(bytes.size())}, i8);
  auto tensor =
      mlir::RankedTensorType::get({static_cast<int64_t>(bytes.size())}, i8);
  OpBuilder mb = OpBuilder::atBlockBegin(module.getBody());
  make<memref::GlobalOp>(
      mb, loc, name, mb.getStringAttr("private"), type,
      mlir::DenseElementsAttr::getFromRawBuffer(tensor, bytes),
      /*constant=*/true, /*alignment=*/mb.getI64IntegerAttr(16));
  Value g = make<memref::GetGlobalOp>(b, loc, type, name);
  Value p = make<memref::ExtractAlignedPointerAsIndexOp>(b, loc, g);
  return make<arith::IndexCastOp>(b, loc, b.getI64Type(), p);
}

class Placer {
public:
  explicit Placer(mlir::ModuleOp module) : module_(module) {}

  mlir::LogicalResult place(scf::ForOp f) {
    if (mlir::failed(inlineCalls(f, module_)) ||
        mlir::failed(simplifyBuffers(f)) || mlir::failed(checkBody(f)))
      return mlir::failure();
    std::optional<int64_t> step = mlir::getConstantIntValue(f.getStep());
    if (!step || *step != 1)
      return f.emitError("a spread placed on the GPU steps by one");

    std::vector<Capture> captures;
    if (mlir::failed(capturesOf(f, captures)))
      return mlir::failure();
    std::string name = cat("pia_kernel_", count_++);
    std::vector<uint8_t> metallib;
    if (mlir::failed(compileKernel(f, captures, name, metallib)))
      return mlir::failure();
    if (!targetHasMetal)
      return unavailable(f);
    return callShim(f, captures, name, metallib);
  }

private:
  // What the body uses from outside: buffers and scalars.
  static mlir::LogicalResult capturesOf(scf::ForOp f,
                                        std::vector<Capture> &captures) {
    llvm::SetVector<Value> used;
    mlir::getUsedValuesDefinedAbove(f.getRegion(), used);
    for (Value v : used) {
      Capture c;
      c.host = v;
      if (mlir::isa<mlir::MemRefType>(v.getType())) {
        if (!deviceBuffer(v.getType()))
          return f.emitError("a buffer of ")
                 << mlir::cast<mlir::MemRefType>(v.getType()).getElementType()
                 << " cannot be used on the GPU" << kRule;
        c.buffer = true;
        for (Operation *user : v.getUsers())
          if (auto s = mlir::dyn_cast<memref::StoreOp>(user))
            if (s.getMemRef() == v && f->isAncestor(s))
              c.written = true;
      } else {
        if (!deviceScalar(v.getType()) &&
            !mlir::isa<mlir::IndexType>(v.getType()))
          return f.emitError("a value of type ")
                 << v.getType() << " cannot be used on the GPU" << kRule;
        c.held = heldType(v.getType());
      }
      captures.push_back(c);
    }
    return mlir::success();
  }

  // Keeps the Metal compiler from fusing a multiply into an add or a
  // subtract, which would round once where the proof rounded twice (ADR
  // 0068, section 7). Each f32 + and - the program did not license for
  // contraction (ADR 0012) becomes its SPIR-V op here, decorated
  // NoContraction: the upstream conversion drops fast-math flags, so
  // afterwards a licensed op could not be told from a strict one.
  // SPIRV-Cross writes a decorated op as a call of a function the Metal
  // compiler may not optimise, so a product reaches it already rounded.
  // The multiply itself is left alone: SPIRV-Cross would write a decorated
  // one as `fma(l, r, 0)`, which turns a product of -0 into +0.
  //
  // A kernel with a licensed product that escapes into a store or an `if`
  // (`takeFences`) keeps all of its adds from fusing, since the Metal
  // compiler may forward the product to an add the proof took as reading
  // a rounded float (#887).
  static void forbidContraction(mlir::gpu::GPUFuncOp kernel) {
    llvm::SmallVector<Operation *> strict;
    bool escapes = false;
    kernel.walk([&](arith::MulFOp mul) {
      escapes = escapes || mul->hasAttr("pia.escapes");
    });
    auto licensed = [&](arith::FastMathFlags flags) {
      return !escapes &&
             arith::bitEnumContainsAll(flags, arith::FastMathFlags::contract);
    };
    kernel.walk([&](Operation *op) {
      bool fuses = true;
      if (auto add = mlir::dyn_cast<arith::AddFOp>(op))
        fuses = licensed(add.getFastmath());
      else if (auto sub = mlir::dyn_cast<arith::SubFOp>(op))
        fuses = licensed(sub.getFastmath());
      if (!fuses)
        strict.push_back(op);
    });
    for (Operation *op : strict) {
      OpBuilder b(op);
      Location loc = op->getLoc();
      Value l = op->getOperand(0), r = op->getOperand(1);
      Operation *spv =
          mlir::isa<arith::AddFOp>(op)
              ? make<mlir::spirv::FAddOp>(b, loc, l, r).getOperation()
              : make<mlir::spirv::FSubOp>(b, loc, l, r).getOperation();
      spv->setAttr("no_contraction", b.getUnitAttr());
      op->getResult(0).replaceAllUsesWith(spv->getResult(0));
      op->erase();
    }
  }

  // The body as a gpu.func `name`, through SPIR-V and MSL to a .metallib.
  // Its arguments are the buffers and scalars in `captures`, then the
  // loop's bounds; thread g runs iteration lo + g, if it is below hi.
  mlir::LogicalResult compileKernel(scf::ForOp f,
                                    const std::vector<Capture> &captures,
                                    const std::string &name,
                                    std::vector<uint8_t> &metallib) {
    mlir::MLIRContext *ctx = module_.getContext();
    Location loc = f.getLoc();
    mlir::OwningOpRef<mlir::ModuleOp> tmp = mlir::ModuleOp::create(loc);
    (*tmp)->setAttr(mlir::gpu::GPUDialect::getContainerModuleAttrName(),
                    mlir::UnitAttr::get(ctx));
    OpBuilder b = OpBuilder::atBlockBegin(tmp->getBody());
    auto gm = make<mlir::gpu::GPUModuleOp>(b, loc, "pia_kernels");
    gm->setAttr(mlir::spirv::getTargetEnvAttrName(), targetEnv(ctx));

    auto i64 = b.getI64Type();
    llvm::SmallVector<Type> args;
    for (const Capture &c : captures) {
      if (c.buffer) {
        auto m = mlir::cast<mlir::MemRefType>(c.host.getType());
        args.push_back(mlir::MemRefType::get({mlir::ShapedType::kDynamic},
                                             m.getElementType()));
      } else {
        args.push_back(mlir::MemRefType::get({1}, c.held));
      }
    }
    args.push_back(mlir::MemRefType::get({1}, i64)); // lo
    args.push_back(mlir::MemRefType::get({1}, i64)); // hi

    b.setInsertionPointToStart(gm.getBody());
    auto kernel =
        make<mlir::gpu::GPUFuncOp>(b, loc, name, b.getFunctionType(args, {}));
    kernel->setAttr(mlir::gpu::GPUDialect::getKernelFuncAttrName(),
                    b.getUnitAttr());
    kernel->setAttr(mlir::spirv::getEntryPointABIAttrName(),
                    mlir::spirv::getEntryPointABIAttr(ctx, {64, 1, 1}));
    mlir::Block &entry = kernel.getBody().front();
    OpBuilder kb = OpBuilder::atBlockEnd(&entry);
    Value zero = make<arith::ConstantIndexOp>(kb, loc, 0);
    auto scalar = [&](unsigned arg, Type want) -> Value {
      Value v = make<memref::LoadOp>(kb, loc, entry.getArgument(arg),
                                     mlir::ValueRange{zero});
      if (mlir::isa<mlir::IndexType>(want))
        return make<arith::IndexCastOp>(kb, loc, want, v);
      if (want.isInteger(1))
        return make<arith::TruncIOp>(kb, loc, want, v);
      return v;
    };
    mlir::IRMapping map;
    for (unsigned i = 0; i < captures.size(); ++i)
      map.map(captures[i].host, captures[i].buffer
                                    ? Value(entry.getArgument(i))
                                    : scalar(i, captures[i].host.getType()));
    Value lo = scalar(captures.size(), kb.getIndexType());
    Value hi = scalar(captures.size() + 1, kb.getIndexType());
    Value g = make<mlir::gpu::GlobalIdOp>(kb, loc, mlir::gpu::Dimension::x);
    Value iv = make<arith::AddIOp>(kb, loc, g, lo);
    Value in = make<arith::CmpIOp>(kb, loc, arith::CmpIPredicate::ult, iv, hi);
    auto guard = make<scf::IfOp>(kb, loc, in, /*withElseRegion=*/false);
    map.map(f.getInductionVar(), iv);
    OpBuilder ib = guard.getThenBodyBuilder();
    for (Operation &op : f.getBody()->without_terminator())
      ib.clone(op, map);
    make<mlir::gpu::ReturnOp>(kb, loc);
    forbidContraction(kernel);

    if (mlir::failed(lowerToSpirv(*tmp)))
      return f.emitError("the spread could not be lowered to SPIR-V for the "
                         "GPU");
    llvm::SmallVector<uint32_t> binary;
    if (mlir::failed(serializeSpirv(*tmp, binary, kernelDebugInfo)))
      return mlir::failure();
    std::string msl, error;
    if (!spirvToMsl(std::vector<uint32_t>(binary.begin(), binary.end()), msl,
                    error, kernelDebugInfo))
      return f.emitError("SPIRV-Cross could not translate the kernel to "
                         "Metal: ")
             << error;
    if (kernelDebugInfo)
      msl = tidyLines(msl, /*absolute=*/!mslSink);
    // `piac --emit=msl` stops here, so the kernel can be read, and tested
    // on a host without Metal. The byte stands in for the library.
    if (mslSink) {
      *mslSink += cat("// kernel ", name, "\n", msl);
      metallib.assign(1, 0);
      return mlir::success();
    }
    if (!targetHasMetal)
      return mlir::success();
    if (!compileMetal(msl, metallib, error, kernelDebugInfo))
      return f.emitError("the kernel did not compile for Metal: ") << error;
    return mlir::success();
  }

  // The arguments of one kernel run, on the host stack: a triple of i64
  // for each buffer and scalar in `captures`, then the bounds. Each triple
  // is the host address, the size in bytes, and how it is passed: read,
  // written, or (in a sequence) a scalar, PIA_GPU_ARG_* of the shim.
  struct Table {
    Value args;    // the address of the triples, as an i64
    size_t count;  // how many triples
    Value threads; // hi - lo, or 0
  };
  Table argTable(OpBuilder &b, Location loc,
                 const std::vector<Capture> &captures, Value lb, Value ub,
                 bool sequence) {
    auto i64 = b.getI64Type();
    auto index = [&](int64_t v) -> Value {
      return make<arith::ConstantIndexOp>(b, loc, v);
    };
    auto word = [&](int64_t v) -> Value {
      return make<arith::ConstantIntOp>(b, loc, i64, v);
    };
    auto toI64 = [&](Value v) -> Value {
      return make<arith::IndexCastOp>(b, loc, i64, v);
    };
    size_t n = captures.size() + 2;
    auto argsType = mlir::MemRefType::get({static_cast<int64_t>(3 * n)}, i64);
    Value argv = make<memref::AllocaOp>(b, loc, argsType);
    unsigned slot = 0;
    auto put = [&](Value addr, Value bytes, int64_t how) {
      for (Value v : {addr, bytes, word(how)})
        make<memref::StoreOp>(b, loc, v, argv, mlir::ValueRange{index(slot++)});
    };
    auto scalar = [&](Value v, Type held) {
      if (mlir::isa<mlir::IndexType>(v.getType()))
        v = make<arith::IndexCastOp>(b, loc, held, v);
      else if (v.getType() != held)
        v = make<arith::ExtUIOp>(b, loc, held, v);
      auto type = mlir::MemRefType::get({1}, held);
      Value cell = make<memref::AllocaOp>(b, loc, type);
      make<memref::StoreOp>(b, loc, v, cell, mlir::ValueRange{index(0)});
      Value p = make<memref::ExtractAlignedPointerAsIndexOp>(b, loc, cell);
      put(toI64(p), word(held.getIntOrFloatBitWidth() / 8),
          sequence ? kArgScalar : kArgRead);
    };
    for (const Capture &c : captures) {
      if (!c.buffer) {
        scalar(c.host, c.held);
        continue;
      }
      auto m = mlir::cast<mlir::MemRefType>(c.host.getType());
      int64_t width = m.getElementType().getIntOrFloatBitWidth() / 8;
      auto meta = make<memref::ExtractStridedMetadataOp>(b, loc, c.host);
      Value base = make<memref::ExtractAlignedPointerAsIndexOp>(b, loc, c.host);
      Value off = make<arith::MulIOp>(b, loc, meta.getOffset(), index(width));
      Value addr = make<arith::AddIOp>(b, loc, base, off);
      Value bytes =
          make<arith::MulIOp>(b, loc, meta.getSizes()[0], index(width));
      put(toI64(addr), toI64(bytes), c.written ? kArgWritten : kArgRead);
    }
    scalar(lb, i64);
    scalar(ub, i64);
    Value count = make<arith::SubIOp>(b, loc, ub, lb);
    Value threads = toI64(make<arith::MaxSIOp>(b, loc, count, index(0)));
    Value argp =
        toI64(make<memref::ExtractAlignedPointerAsIndexOp>(b, loc, argv));
    return {argp, n, threads};
  }

  // The kernel's .metallib and name, as constants of the module: their
  // addresses and sizes as i64.
  std::array<Value, 4> kernelConstants(OpBuilder &b, Location loc, unsigned id,
                                       const std::string &name,
                                       const std::vector<uint8_t> &metallib) {
    auto i64 = b.getI64Type();
    std::string sym = cat("__pia_gpu_", id);
    Value lib = constantBytes(
        b, module_, loc, cat(sym, "_lib"),
        llvm::ArrayRef<char>(reinterpret_cast<const char *>(metallib.data()),
                             metallib.size()));
    Value kname = constantBytes(b, module_, loc, cat(sym, "_name"),
                                llvm::ArrayRef<char>(name.data(), name.size()));
    kernels_.push_back({sym, static_cast<int64_t>(metallib.size()),
                        static_cast<int64_t>(name.size())});
    return {lib, make<arith::ConstantIntOp>(b, loc, i64, metallib.size()),
            kname, make<arith::ConstantIntOp>(b, loc, i64, name.size())};
  }

  // A private declaration of the shim's `symbol`, once.
  void declare(Location loc, llvm::StringRef symbol, mlir::FunctionType type) {
    if (module_.lookupSymbol(symbol))
      return;
    OpBuilder mb = OpBuilder::atBlockEnd(module_.getBody());
    auto decl = make<mlir::func::FuncOp>(mb, loc, symbol, type);
    decl.setPrivate();
  }

  // The status IRGen left after `f`, which the run's status replaces.
  static Operation *statusAfter(Operation *f) {
    for (Operation *op = f->getNextNode(); op; op = op->getNextNode())
      if (auto call = mlir::dyn_cast<mlir::func::CallOp>(op))
        if (call.getCallee() == kStatusSymbol)
          return call;
    return nullptr;
  }

  // On a target with no GPU backend, a placed loop runs nothing and is the
  // error Gpu_unavailable (ADR 0068, section 5): an explicit placement
  // never runs on the CPU instead, so the caller decides what to do. The
  // loop has been checked and lowered to MSL by now, so a program that
  // builds for such a target also builds for one with Metal.
  static mlir::LogicalResult unavailable(scf::ForOp f) {
    Operation *status = statusAfter(f);
    if (!status)
      return f.emitError("internal error: no status after the placed loop");
    OpBuilder b(f);
    Value code = make<arith::ConstantIntOp>(b, f.getLoc(), b.getI32Type(),
                                            kStatusUnavailable);
    status->getResult(0).replaceAllUsesWith(code);
    status->erase();
    f.erase();
    return mlir::success();
  }

  // Replaces the loop with `pia_gpu_run(lib, name, args, threads)`, and the
  // status after it with the run's status.
  mlir::LogicalResult callShim(scf::ForOp f,
                               const std::vector<Capture> &captures,
                               const std::string &name,
                               const std::vector<uint8_t> &metallib) {
    Operation *status = statusAfter(f);
    if (!status)
      return f.emitError("internal error: no status after the placed spread");

    Location loc = f.getLoc();
    OpBuilder b(f);
    auto i64 = b.getI64Type();
    auto i32 = b.getI32Type();
    auto scope = make<memref::AllocaScopeOp>(b, loc, mlir::TypeRange{i32});
    b.setInsertionPointToStart(&scope.getBodyRegion().emplaceBlock());
    Table t =
        argTable(b, loc, captures, f.getLowerBound(), f.getUpperBound(), false);
    auto k = kernelConstants(b, loc, count_ - 1, name, metallib);
    auto runType =
        b.getFunctionType({i64, i64, i64, i64, i64, i64, i64}, {i32});
    declare(loc, "pia_gpu_run", runType);
    Value words = make<arith::ConstantIntOp>(b, loc, i64, t.count);
    auto run = make<mlir::func::CallOp>(
        b, loc, "pia_gpu_run", mlir::TypeRange{i32},
        mlir::ValueRange{k[0], k[1], k[2], k[3], t.args, words, t.threads});
    make<memref::AllocaScopeReturnOp>(b, loc, run.getResults());

    status->getResult(0).replaceAllUsesWith(scope.getResult(0));
    status->erase();
    f.erase();
    return mlir::success();
  }

public:
  // A `for` placed on the GPU (ADR 0068, section 9): its calls are
  // inlined, each spread in it becomes a kernel and a dispatch of one
  // command buffer, and the rest of the body runs on the host as it
  // encodes them. That host code may only compute scalars from buffers no
  // kernel writes, so that nothing has to come back from the GPU before
  // the command buffer is committed.
  mlir::LogicalResult placeSequence(scf::ForOp seq) {
    if (mlir::failed(inlineCalls(seq, module_)) ||
        mlir::failed(simplifyBuffers(seq)))
      return mlir::failure();
    llvm::SmallVector<scf::ForOp> spreads;
    seq.getBody()->walk<mlir::WalkOrder::PreOrder>([&](scf::ForOp f) {
      if (!f->hasAttr("pia.spread"))
        return mlir::WalkResult::advance();
      spreads.push_back(f);
      return mlir::WalkResult::skip();
    });
    if (spreads.empty())
      return seq.emitError("a for loop placed on the GPU has no spread to "
                           "run there (ADR 0068, section 9)");
    llvm::DenseSet<Value> written;
    for (scf::ForOp f : spreads)
      f.getBody()->walk(
          [&](memref::StoreOp s) { written.insert(s.getMemRef()); });
    if (mlir::failed(checkHost(seq, spreads, written)))
      return mlir::failure();
    if (!targetHasMetal) {
      for (scf::ForOp f : spreads) {
        std::vector<Capture> captures;
        std::vector<uint8_t> metallib;
        if (mlir::failed(checkBody(f)) || mlir::failed(capturesOf(f, captures)))
          return mlir::failure();
        std::string name = cat("pia_kernel_", count_++);
        if (mlir::failed(compileKernel(f, captures, name, metallib)))
          return mlir::failure();
      }
      return unavailable(seq);
    }

    Location loc = seq.getLoc();
    Operation *status = statusAfter(seq);
    if (!status)
      return seq.emitError("internal error: no status after the placed for");
    OpBuilder b(seq);
    auto i64 = b.getI64Type();
    auto i32 = b.getI32Type();
    declare(loc, "pia_gpu_seq_begin", b.getFunctionType({}, {i64}));
    declare(loc, "pia_gpu_seq_dispatch",
            b.getFunctionType({i64, i64, i64, i64, i64, i64, i64, i64}, {}));
    declare(loc, "pia_gpu_seq_end", b.getFunctionType({i64}, {i32}));
    Value handle =
        make<mlir::func::CallOp>(b, loc, "pia_gpu_seq_begin",
                                 mlir::TypeRange{i64}, mlir::ValueRange{})
            .getResult(0);

    for (scf::ForOp f : spreads) {
      if (mlir::failed(checkBody(f)))
        return mlir::failure();
      std::optional<int64_t> step = mlir::getConstantIntValue(f.getStep());
      if (!step || *step != 1)
        return f.emitError("a spread placed on the GPU steps by one");
      std::vector<Capture> captures;
      if (mlir::failed(capturesOf(f, captures)))
        return mlir::failure();
      unsigned id = count_++;
      std::string name = cat("pia_kernel_", id);
      std::vector<uint8_t> metallib;
      if (mlir::failed(compileKernel(f, captures, name, metallib)))
        return mlir::failure();
      Location fl = f.getLoc();
      OpBuilder fb(f);
      auto scope = make<memref::AllocaScopeOp>(fb, fl, mlir::TypeRange{});
      fb.setInsertionPointToStart(&scope.getBodyRegion().emplaceBlock());
      Table t = argTable(fb, fl, captures, f.getLowerBound(), f.getUpperBound(),
                         true);
      auto k = kernelConstants(fb, fl, id, name, metallib);
      Value words = make<arith::ConstantIntOp>(fb, fl, i64, t.count);
      make<mlir::func::CallOp>(fb, fl, "pia_gpu_seq_dispatch",
                               mlir::TypeRange{},
                               mlir::ValueRange{handle, k[0], k[1], k[2], k[3],
                                                t.args, words, t.threads});
      make<memref::AllocaScopeReturnOp>(fb, fl, mlir::ValueRange{});
      f.erase();
    }

    b.setInsertionPointAfter(seq);
    auto end = make<mlir::func::CallOp>(b, loc, "pia_gpu_seq_end",
                                        mlir::TypeRange{i32},
                                        mlir::ValueRange{handle});
    status->getResult(0).replaceAllUsesWith(end.getResult(0));
    status->erase();
    seq->removeAttr("pia.place");
    seq->removeAttr("pia.sequence");
    return mlir::success();
  }

private:
  // The host part of a placed sequence: everything but its spreads. It
  // runs before the GPU does, so it may not write a buffer, or read one a
  // kernel of the sequence writes.
  static mlir::LogicalResult checkHost(scf::ForOp seq,
                                       llvm::ArrayRef<scf::ForOp> spreads,
                                       const llvm::DenseSet<Value> &written) {
    const char *rule = " (the host runs a for loop placed on the GPU while "
                       "it encodes the spreads' dispatches, before any runs: "
                       "ADR 0068, section 9)";
    dropAssumes(seq.getBody());
    mlir::LogicalResult result = mlir::success();
    seq.getBody()->walk<mlir::WalkOrder::PreOrder>([&](Operation *op) {
      if (llvm::is_contained(spreads, op))
        return mlir::WalkResult::skip();
      llvm::StringRef dialect = op->getDialect()
                                    ? op->getDialect()->getNamespace()
                                    : llvm::StringRef();
      if (auto load = mlir::dyn_cast<memref::LoadOp>(op)) {
        if (written.contains(load.getMemRef())) {
          result = op->emitError("the host cannot read a buffer that a "
                                 "spread of the sequence writes")
                   << rule;
          return mlir::WalkResult::interrupt();
        }
        return mlir::WalkResult::advance();
      }
      if (mlir::isa<memref::StoreOp>(op)) {
        result = op->emitError("only the spreads of a for loop placed on the "
                               "GPU can write a buffer")
                 << rule;
        return mlir::WalkResult::interrupt();
      }
      bool ok = dialect == "arith" || dialect == "index" ||
                mlir::isa<scf::IfOp, scf::ForOp, scf::WhileOp, scf::YieldOp,
                          scf::ConditionOp, memref::DimOp>(op);
      if (!ok) {
        result = op->emitError("'")
                 << op->getName() << "' cannot run in a for loop placed on "
                 << "the GPU" << rule;
        return mlir::WalkResult::interrupt();
      }
      return mlir::WalkResult::advance();
    });
    return result;
  }

public:
  // `__pia_gpu_warm`, which calls the shim's `pia_gpu_warm` for each kernel
  // placed so far. Codegen runs it when the program loads, so the pipelines
  // are built while the program starts rather than on each kernel's first
  // run (ADR 0068, section 9).
  void addWarm(Location loc) {
    if (kernels_.empty())
      return;
    OpBuilder mb = OpBuilder::atBlockEnd(module_.getBody());
    auto i64 = mb.getI64Type();
    declare(loc, "pia_gpu_warm", mb.getFunctionType({i64, i64, i64, i64}, {}));
    auto warm = make<mlir::func::FuncOp>(mb, loc, kWarmSymbol,
                                         mb.getFunctionType({}, {}));
    warm.setPrivate();
    OpBuilder b = OpBuilder::atBlockBegin(warm.addEntryBlock());
    auto address = [&](llvm::StringRef global, int64_t bytes) -> Value {
      auto type = mlir::MemRefType::get({bytes}, b.getI8Type());
      Value g = make<memref::GetGlobalOp>(b, loc, type, global);
      Value p = make<memref::ExtractAlignedPointerAsIndexOp>(b, loc, g);
      return make<arith::IndexCastOp>(b, loc, i64, p);
    };
    auto word = [&](int64_t v) -> Value {
      return make<arith::ConstantIntOp>(b, loc, i64, v);
    };
    for (const Kernel &k : kernels_)
      make<mlir::func::CallOp>(
          b, loc, "pia_gpu_warm", mlir::TypeRange{},
          mlir::ValueRange{
              address(cat(k.sym, "_lib"), k.libBytes), word(k.libBytes),
              address(cat(k.sym, "_name"), k.nameBytes), word(k.nameBytes)});
    make<mlir::func::ReturnOp>(b, loc);
  }

private:
  // A kernel's constants: `sym`_lib and `sym`_name, and their sizes.
  struct Kernel {
    std::string sym;
    int64_t libBytes, nameBytes;
  };

  mlir::ModuleOp module_;
  unsigned count_ = 0;
  std::vector<Kernel> kernels_;
};

// Runs `xcrun` with `args`, its errors in `error`.
bool xcrun(llvm::ArrayRef<llvm::StringRef> args, const llvm::Twine &errFile,
           std::string &error) {
  llvm::ErrorOr<std::string> path = llvm::sys::findProgramByName("xcrun");
  std::string program = path ? *path : "/usr/bin/xcrun";
  if (!llvm::sys::fs::can_execute(program)) {
    error = "xcrun was not found: a spread placed on the GPU needs Xcode and "
            "its Metal toolchain (xcodebuild -downloadComponent "
            "MetalToolchain)";
    return false;
  }
  llvm::SmallVector<llvm::StringRef> argv{program};
  argv.append(args.begin(), args.end());
  std::string errPath = errFile.str();
  std::optional<llvm::StringRef> redirects[] = {std::nullopt, std::nullopt,
                                                llvm::StringRef(errPath)};
  std::string message;
  int rc = llvm::sys::ExecuteAndWait(program, argv, std::nullopt, redirects, 0,
                                     0, &message);
  if (rc == 0)
    return true;
  error = message;
  if (auto buf = llvm::MemoryBuffer::getFile(errPath))
    error += (*buf)->getBuffer().str();
  if (error.empty())
    error = "xcrun failed";
  return false;
}

} // namespace

std::vector<mlir::Location> placedFloatLoops(mlir::ModuleOp module) {
  std::vector<mlir::Location> loops;
  module.walk([&](scf::ForOp loop) {
    if (!loop->hasAttr("pia.place"))
      return;
    // The loop's body and every function it reaches.
    llvm::SmallVector<Operation *> work = {loop.getOperation()};
    llvm::DenseSet<Operation *> seen;
    bool floats = false;
    while (!work.empty() && !floats) {
      work.pop_back_val()->walk([&](Operation *op) {
        floats |= touchesFloat(op);
        auto call = mlir::dyn_cast<mlir::func::CallOp>(op);
        if (!call)
          return;
        auto callee = module.lookupSymbol<mlir::func::FuncOp>(call.getCallee());
        if (callee && seen.insert(callee.getOperation()).second)
          work.push_back(callee.getOperation());
      });
    }
    if (floats)
      loops.push_back(loop.getLoc());
  });
  return loops;
}

void collectMsl(std::string *sink) { mslSink = sink; }

void setTargetHasMetal(bool has) { targetHasMetal = has; }

void setKernelDebugInfo(bool on) { kernelDebugInfo = on; }

bool compileMetal(const std::string &msl, std::vector<uint8_t> &metallib,
                  std::string &error, bool debugInfo) {
  llvm::SmallString<128> dir;
  if (llvm::sys::fs::createUniqueDirectory("pia-gpu", dir)) {
    error = "cannot make a temporary directory";
    return false;
  }
  auto file = [&](const char *leaf) {
    llvm::SmallString<128> p(dir);
    llvm::sys::path::append(p, leaf);
    return std::string(p);
  };
  std::string metal = file("kernel.metal"), air = file("kernel.air"),
              lib = file("kernel.metallib"), err = file("stderr.txt");
  bool ok = false;
  {
    std::error_code ec;
    llvm::raw_fd_ostream out(metal, ec);
    if (ec) {
      error = cat("cannot write ", metal, ": ", ec.message());
    } else {
      out << msl;
      out.close();
      // A line table and the kernel's source in the library, which
      // Xcode's shader debugger reads; `#line`s name the `.pia` file.
      llvm::SmallVector<llvm::StringRef> args{"-sdk", "macosx", "metal",
                                              "-fno-fast-math"};
      if (debugInfo)
        args.append({"-gline-tables-only", "-frecord-sources"});
      args.append({"-c", metal, "-o", air});
      ok = xcrun(args, err, error) &&
           xcrun({"-sdk", "macosx", "metallib", air, "-o", lib}, err, error);
    }
  }
  if (ok) {
    auto buf = llvm::MemoryBuffer::getFile(lib, /*IsText=*/false);
    if (!buf) {
      error = cat("cannot read ", lib);
      ok = false;
    } else {
      llvm::StringRef bytes = (*buf)->getBuffer();
      metallib.assign(bytes.begin(), bytes.end());
    }
  }
  llvm::sys::fs::remove_directories(dir);
  return ok;
}

mlir::LogicalResult lowerPlacedSpreads(mlir::ModuleOp module) {
  llvm::SmallVector<scf::ForOp> placed;
  module.walk([&](scf::ForOp f) {
    auto p = f->getAttrOfType<mlir::StringAttr>("pia.place");
    if (p && p.getValue() == "gpu")
      placed.push_back(f);
  });
  if (placed.empty())
    return mlir::success();
  mlir::MLIRContext *ctx = module.getContext();
  ctx->loadDialect<mlir::gpu::GPUDialect, mlir::spirv::SPIRVDialect>();
  Placer placer(module);
  // Sequences first: their spreads are found, and placed, after their
  // calls are inlined.
  llvm::SmallVector<scf::ForOp> spreads;
  for (scf::ForOp f : placed) {
    if (!f->hasAttr("pia.sequence")) {
      spreads.push_back(f);
      continue;
    }
    if (mlir::failed(placer.placeSequence(f)))
      return mlir::failure();
  }
  for (scf::ForOp f : spreads)
    if (mlir::failed(placer.place(f)))
      return mlir::failure();
  placer.addWarm(module.getLoc());
  if (auto decl = module.lookupSymbol<mlir::func::FuncOp>(kStatusSymbol))
    if (decl.symbolKnownUseEmpty(module))
      decl.erase();
  return mlir::success();
}

} // namespace pia::gpu
