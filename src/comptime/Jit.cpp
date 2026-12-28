#include "comptime/Jit.h"

#include <array>
#include <deque>
#include <mutex>
#include <string>
#include <vector>

#include "codegen/Codegen.h"
#include "codegen/SecretCheck.h"
#include "codegen/StackCheck.h"
#include "codegen/ThreadSlots.h"
#include "comptime/SpreadRuntime.h"
#include "support/Cat.h"
#include "version/Version.h"
#include "llvm/Config/llvm-config.h"
#include "llvm/ExecutionEngine/Orc/CompileUtils.h"
#include "llvm/ExecutionEngine/Orc/ExecutionUtils.h"
#include "llvm/ExecutionEngine/Orc/JITTargetMachineBuilder.h"
#include "llvm/ExecutionEngine/Orc/ObjectLinkingLayer.h"
#include "llvm/ExecutionEngine/Orc/RTDyldObjectLinkingLayer.h"
#include "llvm/ExecutionEngine/SectionMemoryManager.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/LLVMContext.h"
#include "llvm/IR/Module.h"
#include "llvm/Support/Error.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/MemoryBuffer.h"
#include "llvm/Support/Path.h"
#include "llvm/Support/Process.h"
#include "llvm/Support/SHA256.h"
#include "llvm/Support/SmallVectorMemoryBuffer.h"
#include "llvm/Support/TargetSelect.h"
#include "llvm/Support/raw_ostream.h"
#include "llvm/TargetParser/Host.h"
#include "llvm/Transforms/Utils/Cloning.h"
#include "llvm/Transforms/Utils/ModuleUtils.h"

namespace pia::comptime {

void initHostTarget() {
  static std::once_flag once;
  std::call_once(once, [] {
    llvm::InitializeNativeTarget();
    llvm::InitializeNativeTargetAsmPrinter();
  });
}

// Makes the marks of secrets in `m` ready for the engine, and checks the code
// that it will make of them (ADR 0104, section 3). The engine compiles on its
// own, later, so what is checked is the object that a copy gives.
static bool secretsHold(llvm::Module &m, std::string &error) {
  auto builder = llvm::orc::JITTargetMachineBuilder::detectHost();
  if (!builder) {
    error = llvm::toString(builder.takeError());
    return false;
  }
  auto tm = builder->createTargetMachine();
  if (!tm) {
    error = llvm::toString(tm.takeError());
    return false;
  }
  m.setDataLayout((*tm)->createDataLayout());
  m.setTargetTriple((*tm)->getTargetTriple());
  codegen::settleSecretMarks(m, **tm, /*optimise=*/true);
  std::unique_ptr<llvm::Module> copy = llvm::CloneModule(m);
  llvm::SmallVector<char, 0> object;
  llvm::raw_svector_ostream os(object);
  return codegen::emitCheckingSecrets(*copy, **tm, os, /*assembly=*/false,
                                      error);
}

std::unique_ptr<mlir::ExecutionEngine>
hostEngine(mlir::ModuleOp module, std::vector<syntax::EmbeddedBlob> embeds,
           std::string &error) {
  initHostTarget();
  codegen::Options cg;
  cg.triple = llvm::sys::getProcessTriple();
  cg.cpu = llvm::sys::getHostCPUName().str();
  cg.features = codegen::hostFeatures();
  cg.embeds = std::move(embeds);
  std::string translateError;
  // The options hold function_refs, which only point at their callables,
  // so the lambdas are named locals that outlive ExecutionEngine::create.
  // Lambdas assigned straight into the options die at the end of each
  // assignment, before create calls them.
  auto buildModule = [&](mlir::Operation *op, llvm::LLVMContext &ctx) {
    std::unique_ptr<llvm::Module> m = codegen::translate(
        mlir::cast<mlir::ModuleOp>(op), ctx, cg, translateError);
    if (m && codegen::readsStackDepths(*m)) {
      translateError = "'stack f' is known once the code is laid out in an "
                       "object, which this engine does not make: build it "
                       "with piac";
      m.reset();
    }
    if (m)
      codegen::callThreadSlots(*m);
    if (m && codegen::hasSecretMarks(*m) && !secretsHold(*m, translateError))
      m.reset();
    return m;
  };
  // translate has optimised the module already.
  auto keepModule = [](llvm::Module *) { return llvm::Error::success(); };
  mlir::ExecutionEngineOptions eo;
  eo.llvmModuleBuilder = buildModule;
  eo.transformer = keepModule;
  eo.enableGDBNotificationListener = false;
  eo.enablePerfNotificationListener = false;
  llvm::Expected<std::unique_ptr<mlir::ExecutionEngine>> created =
      mlir::ExecutionEngine::create(module, eo);
  if (!created) {
    std::string why = llvm::toString(created.takeError());
    error = cat("JIT: ", (translateError.empty() ? why : translateError));
    return nullptr;
  }
  (*created)->registerSymbols(spreadRuntime);
  return std::move(*created);
}

namespace {

// What decides the object code: the module, its embeds, the compiler that
// translates it and the host it is for. A `dev` piac is not stamped with
// its commit, so its own file's size and time stand in for one.
std::string codeKey(mlir::ModuleOp module,
                    const std::vector<syntax::EmbeddedBlob> &embeds) {
  llvm::SHA256 h;
  h.update("pia-compiled-cache v1\n");
  h.update(version::prover());
  if (version::prover() == "dev") {
    std::string exe = llvm::sys::fs::getMainExecutable(
        nullptr, reinterpret_cast<void *>(&initHostTarget));
    llvm::sys::fs::file_status st;
    if (!llvm::sys::fs::status(exe, st))
      h.update(cat(" ", exe, " ", st.getSize(), " ",
                   st.getLastModificationTime().time_since_epoch().count()));
  }
  h.update("\nllvm " LLVM_VERSION_STRING "\n");
  h.update(cat(llvm::sys::getProcessTriple(), "\n"));
  h.update(cat(llvm::sys::getHostCPUName().str(), "\n"));
  h.update(cat(codegen::hostFeatures(), "\n"));
  std::string text;
  llvm::raw_string_ostream os(text);
  module.print(os);
  h.update(text);
  for (const syntax::EmbeddedBlob &b : embeds) {
    h.update(cat("\nembed ", b.name, " ", b.symbol, " ", b.section, " ",
                 b.align, " ", b.bytes.size(), "\n"));
    h.update(llvm::ArrayRef<uint8_t>(b.bytes));
  }
  std::array<uint8_t, 32> digest = h.final();
  return llvm::toHex(digest, /*LowerCase=*/true);
}

} // namespace

namespace {

// The memory of what the engine links, with the words that each thread has
// its own of (ThreadSlots.cpp, StackCheck.cpp). Every object that uses such
// a word has a section for it, named after it, and all of them get the one
// this process has.
class Memory : public llvm::SectionMemoryManager {
public:
  using SectionMemoryManager::SectionMemoryManager;

#if defined(__linux__) && defined(__x86_64__)
  TLSSection allocateTLSSection(uintptr_t size, unsigned alignment, unsigned,
                                llvm::StringRef name) override {
    static constexpr unsigned kWords = 16;
    static thread_local uint64_t words[kWords]
        __attribute__((tls_model("initial-exec")));
    static std::mutex lock;
    static std::vector<std::string> named;
    std::lock_guard<std::mutex> hold(lock);
    auto it = llvm::find(named, name);
    if (it == named.end() && named.size() < kWords)
      it = named.insert(it, name.str());
    if (it == named.end() || size > sizeof(uint64_t) ||
        alignment > alignof(uint64_t))
      llvm::report_fatal_error(llvm::Twine("JIT: no room for ") + name);
    TLSSection out;
    // Where the initial value goes, which is 0 as `words` is.
    images_.push_back(0);
    out.InitializationImage = reinterpret_cast<uint8_t *>(&images_.back());
    out.Offset = reinterpret_cast<intptr_t>(&words[it - named.begin()]) -
                 reinterpret_cast<intptr_t>(__builtin_thread_pointer());
    return out;
  }

private:
  std::deque<uint64_t> images_;
#endif
};

} // namespace

llvm::Expected<std::unique_ptr<llvm::orc::LLJIT>> objectLinker() {
  initHostTarget();
  llvm::Triple host(llvm::sys::getProcessTriple());
  bool aarch64 = host.isAArch64();
  // RuntimeDyld makes no stubs for arm64 Mach-O: a compiled module's call of
  // a C function over 128 MB away, as the system's are, would go elsewhere.
  bool stubs = aarch64 && host.isOSBinFormatMachO();
  auto jit =
      llvm::orc::LLJITBuilder()
          .setObjectLinkingLayerCreator(
              [=](llvm::orc::ExecutionSession &session,
                  llvm::jitlink::JITLinkMemoryManager &memory)
                  -> llvm::Expected<std::unique_ptr<llvm::orc::ObjectLayer>> {
                if (stubs)
                  return std::make_unique<llvm::orc::ObjectLinkingLayer>(
                      session, memory);
                // AArch64 needs GOT and text close together.
                return std::make_unique<llvm::orc::RTDyldObjectLinkingLayer>(
                    session, [aarch64](const llvm::MemoryBuffer &) {
                      return std::make_unique<Memory>(nullptr, aarch64);
                    });
              })
          .create();
  if (!jit)
    return jit.takeError();
  auto process = llvm::orc::DynamicLibrarySearchGenerator::GetForCurrentProcess(
      (*jit)->getDataLayout().getGlobalPrefix());
  if (!process)
    return process.takeError();
  llvm::orc::JITDylib &main = (*jit)->getMainJITDylib();
  main.addGenerator(std::move(*process));
  if (llvm::Error e = main.define(llvm::orc::absoluteSymbols(spreadRuntime(
          {(*jit)->getExecutionSession(), (*jit)->getDataLayout()}))))
    return std::move(e);
  return std::move(*jit);
}

namespace {

// An engine over an object compiled before.
llvm::Expected<std::unique_ptr<llvm::orc::LLJIT>>
loadObject(std::unique_ptr<llvm::MemoryBuffer> object) {
  auto jit = objectLinker();
  if (!jit)
    return jit.takeError();
  if (llvm::Error e = (*jit)->addObjectFile(std::move(object)))
    return std::move(e);
  return std::move(*jit);
}

// For each function, MLIR's packed entry point `_mlir_f(void **)`: the
// arguments' addresses, then the result's, as ExecutionEngine makes them
// (mlir/lib/ExecutionEngine/ExecutionEngine.cpp, packFunctionArguments).
void packFunctionArguments(llvm::Module &module) {
  llvm::LLVMContext &ctx = module.getContext();
  llvm::IRBuilder<> builder(module);
  std::vector<llvm::Function *> funcs;
  for (llvm::Function &func : module.functions())
    if (!func.isDeclaration() && !func.hasLocalLinkage())
      funcs.push_back(&func);
  for (llvm::Function *func : funcs) {
    auto *type =
        llvm::FunctionType::get(builder.getVoidTy(), builder.getPtrTy(), false);
    auto *packed = llvm::cast<llvm::Function>(
        module.getOrInsertFunction(cat("_mlir_", func->getName().str()), type)
            .getCallee());
    builder.SetInsertPoint(llvm::BasicBlock::Create(ctx, "", packed));
    llvm::Value *list = packed->arg_begin();
    std::vector<llvm::Value *> args;
    auto slot = [&](uint64_t i) {
      llvm::Value *at =
          builder.CreateGEP(builder.getPtrTy(), list, builder.getInt64(i));
      return builder.CreateLoad(builder.getPtrTy(), at);
    };
    for (llvm::Argument &arg : func->args())
      args.push_back(builder.CreateLoad(arg.getType(), slot(arg.getArgNo())));
    llvm::Value *result = builder.CreateCall(func, args);
    if (!result->getType()->isVoidTy())
      builder.CreateStore(result, slot(func->arg_size()));
    builder.CreateRetVoid();
  }
}

// `module` compiled to an object for the host, as hostEngine would.
llvm::Expected<std::unique_ptr<llvm::MemoryBuffer>>
compileObject(mlir::ModuleOp module, std::vector<syntax::EmbeddedBlob> embeds) {
  initHostTarget();
  codegen::Options cg;
  cg.triple = llvm::sys::getProcessTriple();
  cg.cpu = llvm::sys::getHostCPUName().str();
  cg.features = codegen::hostFeatures();
  cg.embeds = std::move(embeds);
  llvm::LLVMContext ctx;
  std::string translateError;
  std::unique_ptr<llvm::Module> m =
      codegen::translate(module, ctx, cg, translateError);
  if (!m)
    return llvm::createStringError(llvm::inconvertibleErrorCode(),
                                   translateError.empty()
                                       ? "cannot translate to LLVM IR"
                                       : translateError);
  auto builder = llvm::orc::JITTargetMachineBuilder::detectHost();
  if (!builder)
    return builder.takeError();
  // A stack bound counts what each call goes to, and the JIT's large code
  // model would make every call one through a register.
  bool stacks = codegen::hasStackBounds(*m);
  bool secrets = codegen::hasSecretMarks(*m);
  if (stacks)
    builder->setCodeModel(llvm::CodeModel::Small)
        .setRelocationModel(llvm::Reloc::PIC_);
  auto tm = builder->createTargetMachine();
  if (!tm)
    return tm.takeError();
  m->setDataLayout((*tm)->createDataLayout());
  m->setTargetTriple((*tm)->getTargetTriple());
  packFunctionArguments(*m);
  codegen::defineThreadSlots(*m);
  if (secrets)
    codegen::settleSecretMarks(*m, **tm, /*optimise=*/true);
  if (stacks || secrets) {
    if (stacks)
      codegen::bindSupportEagerly(*m);
    llvm::SmallVector<char, 0> object;
    llvm::raw_svector_ostream os(object);
    std::string error;
    if (!(stacks ? codegen::emitCheckingStacks
                 : codegen::emitCheckingSecrets)(*m, **tm, os,
                                                 /*assembly=*/false, error))
      return llvm::createStringError(llvm::inconvertibleErrorCode(), error);
    return std::make_unique<llvm::SmallVectorMemoryBuffer>(
        std::move(object), /*RequiresNullTerminator=*/false);
  }
  llvm::orc::SimpleCompiler compile(**tm);
  return compile(*m);
}

} // namespace

llvm::Expected<std::unique_ptr<llvm::MemoryBuffer>> threadSlotObject() {
  initHostTarget();
  auto builder = llvm::orc::JITTargetMachineBuilder::detectHost();
  if (!builder)
    return builder.takeError();
  auto tm = builder->createTargetMachine();
  if (!tm)
    return tm.takeError();
  llvm::LLVMContext ctx;
  llvm::Module m("thread slots", ctx);
  m.setDataLayout((*tm)->createDataLayout());
  m.setTargetTriple((*tm)->getTargetTriple());
  // What a module uses is what it is given.
  llvm::SmallVector<llvm::GlobalValue *> used;
  for (llvm::StringRef name : codegen::kThreadSlotRoutines)
    used.push_back(llvm::Function::Create(
        llvm::FunctionType::get(llvm::Type::getInt64Ty(ctx), false),
        llvm::GlobalValue::ExternalLinkage, name, m));
  llvm::appendToCompilerUsed(m, used);
  codegen::defineThreadSlots(m);
  llvm::orc::SimpleCompiler compile(**tm);
  return compile(m);
}

HostCode::~HostCode() = default;

llvm::Expected<void (*)(void **)> HostCode::lookupPacked(llvm::StringRef name) {
  // MLIR's name for a function's packed entry point.
  auto sym = jit_->lookup(("_mlir_" + name).str());
  if (!sym)
    return sym.takeError();
  return sym->toPtr<void (*)(void **)>();
}

std::unique_ptr<HostCode>
cachedHostCode(mlir::ModuleOp module, std::vector<syntax::EmbeddedBlob> embeds,
               const std::string &cacheDir, std::string &error, bool &hit) {
  hit = false;
  auto code = std::make_unique<HostCode>();
  auto load = [&](std::unique_ptr<llvm::MemoryBuffer> object) -> bool {
    llvm::Expected<std::unique_ptr<llvm::orc::LLJIT>> jit =
        loadObject(std::move(object));
    if (!jit) {
      error = cat("JIT: ", llvm::toString(jit.takeError()));
      return false;
    }
    code->jit_ = std::move(*jit);
    return true;
  };
  llvm::SmallString<256> path;
  if (!cacheDir.empty()) {
    std::string key = codeKey(module, embeds);
    path = cacheDir;
    llvm::sys::path::append(path, "compiled", key.substr(0, 2), cat(key, ".o"));
    // A missing entry is a miss; one that does not load is compiled again
    // and replaced.
    if (auto object = llvm::MemoryBuffer::getFile(path))
      if (load(std::move(*object))) {
        hit = true;
        return code;
      }
  }
  llvm::Expected<std::unique_ptr<llvm::MemoryBuffer>> object =
      compileObject(module, std::move(embeds));
  if (!object) {
    error = cat("JIT: ", llvm::toString(object.takeError()));
    return nullptr;
  }
  if (!path.empty()) {
    // Written whole, then renamed, so a reader never sees half an object.
    // Failing to store it only costs the next run a compile.
    llvm::SmallString<256> dir = path;
    llvm::sys::path::remove_filename(dir);
    llvm::SmallString<256> tmp = path;
    tmp += cat(".tmp", llvm::sys::Process::getProcessId());
    std::error_code ec = llvm::sys::fs::create_directories(dir);
    if (!ec) {
      llvm::raw_fd_ostream os(tmp, ec);
      if (!ec)
        os << (*object)->getBuffer();
    }
    if (ec || llvm::sys::fs::rename(tmp, path))
      llvm::sys::fs::remove(tmp);
  }
  if (!load(std::move(*object)))
    return nullptr;
  return code;
}

} // namespace pia::comptime
