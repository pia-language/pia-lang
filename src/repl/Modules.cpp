#include "repl/Modules.h"

#include <algorithm>
#include <cstdint>
#include <utility>

#include "codegen/Codegen.h"
#include "comptime/Jit.h"
#include "support/Cat.h"
#include "syntax/Init.h"
#include "llvm/Support/Error.h"
#include "llvm/Support/MemoryBuffer.h"
#include "llvm/TargetParser/Host.h"
#include "llvm/TargetParser/Triple.h"

namespace pia::repl {

namespace {

// The link symbol of a function a module exports for the launch to call.
std::string launchSymbol(const std::string &module, const char *name) {
  return codegen::linkSymbol(module, name);
}

} // namespace

Modules::~Modules() {
  for (auto m = inOrder_.rbegin(); m != inOrder_.rend(); ++m)
    if (void *drop = find(launchSymbol(*m, syntax::kModuleDropName)))
      reinterpret_cast<void (*)()>(drop)();
}

std::string Modules::read(const std::vector<std::string> &paths) {
  for (const std::string &path : paths) {
    if (read_.count(path))
      continue;
    cert::Read r = cert::readObject(path);
    if (!r.cert)
      return cat("cannot use the module '", path, "': ",
                 (r.error.empty() ? "it has no Pia certificate, so it is not "
                                    "an object that piac compiled"
                                  : r.error));
    read_.insert(path);
    objects_.push_back(
        std::make_unique<Object>(Object{path, std::move(*r.cert), false}));
  }
  return "";
}

std::string
Modules::load(const std::vector<std::string> &paths,
              const std::vector<syntax::InterfaceArtifact> &imported,
              std::vector<std::string> &notes) {
  if (std::string why = read(paths); !why.empty())
    return why;
  auto provider = [&](const std::string &iface) -> Object * {
    for (auto &o : objects_)
      for (const cert::Interface &i : o->cert.provides)
        if (i.name == iface)
          return o.get();
    return nullptr;
  };

  // The objects the imports need, each after the first that needs it.
  std::vector<Object *> need;
  auto want = [&](Object *o) {
    if (o && std::find(need.begin(), need.end(), o) == need.end())
      need.push_back(o);
  };
  for (auto &o : objects_)
    if (o->linked)
      want(o.get());
  for (const syntax::InterfaceArtifact &a : imported) {
    std::string name = cat(a.module, ".", a.name);
    Object *o = provider(name);
    if (!o)
      return cat("no compiled module provides '", name,
                 "'; compile it with 'piac --emit=obj' and pass the object "
                 "with --module, or only prove, with --no-run");
    std::string hash = cert::interfaceHash(a.identity());
    for (const cert::Interface &i : o->cert.provides)
      if (i.name == name && i.hash != hash)
        return cat("'", o->path, "' provides another '", name,
                   "' than the interface artifact the session read: compile "
                   "the module and its interface from the same source");
    // The marks that piac worked out are not in the hash (ADR 0141).
    for (const auto &read : a.derived())
      for (const cert::Derived &d : o->cert.derived)
        if (d.function == read.function && d.param == read.param && d.kept &&
            !read.kept)
          return cat("a call of '", d.function, "' in '", o->path,
                     "' may keep '", d.name,
                     "', and the interface artifact the session read says that "
                     "it does not: compile the module and its interface from "
                     "the same source");
    want(o);
  }
  // By index, since `need` grows, which would invalidate the iterators of a
  // range-based loop. checkLink reports what nothing provides.
  // NOLINTNEXTLINE(modernize-loop-convert)
  for (size_t i = 0; i < need.size(); ++i) {
    std::vector<cert::Interface> wanted = need[i]->cert.requires_;
    for (const cert::Interface &r : wanted)
      want(provider(r.name));
  }

  std::vector<std::pair<std::string, cert::Certificate>> all;
  llvm::Triple host(llvm::sys::getProcessTriple());
  for (Object *o : need) {
    llvm::Triple t(o->cert.target);
    if (t.getArch() != host.getArch() || t.isOSDarwin() != host.isOSDarwin())
      return cat("'", o->path, "' was compiled for ", o->cert.target,
                 ", and this session runs on ", host.str());
    all.emplace_back(o->path, o->cert);
  }
  std::vector<std::string> problems = cert::checkLink(all);
  if (!problems.empty())
    return problems.front();

  for (Object *o : need) {
    if (o->linked)
      continue;
    if (std::string why = link(*o); !why.empty())
      return why;
    if (size_t n = o->cert.unproved.size())
      notes.push_back(cat("'", o->cert.module, "' has ", n,
                          (n == 1 ? " obligation" : " obligations"),
                          " accepted by --allow-unproved"));
  }
  return initialise();
}

std::string Modules::start() {
  if (jit_)
    return "";
  auto jit = comptime::objectLinker();
  if (!jit)
    return cat("JIT: ", llvm::toString(jit.takeError()));
  jit_ = std::move(*jit);
  // The objects and the session's own code number the threads alike.
  auto slots = comptime::threadSlotObject();
  if (!slots)
    return cat("JIT: ", llvm::toString(slots.takeError()));
  if (llvm::Error e = jit_->addObjectFile(std::move(*slots)))
    return cat("JIT: ", llvm::toString(std::move(e)));
  return "";
}

std::string Modules::share(const std::string &symbol, void *at) {
  if (std::string why = start(); !why.empty())
    return why;
  llvm::orc::SymbolMap map;
  map[jit_->mangleAndIntern(symbol)] = {llvm::orc::ExecutorAddr::fromPtr(at),
                                        llvm::JITSymbolFlags::Exported};
  if (llvm::Error e =
          jit_->getMainJITDylib().define(llvm::orc::absoluteSymbols(map)))
    return cat("JIT: ", llvm::toString(std::move(e)));
  return "";
}

void Modules::unshare(const std::string &symbol) {
  if (jit_)
    llvm::consumeError(
        jit_->getMainJITDylib().remove({jit_->mangleAndIntern(symbol)}));
}

std::string Modules::link(Object &object) {
  if (std::string why = start(); !why.empty())
    return why;
  auto bytes = llvm::MemoryBuffer::getFile(object.path);
  if (!bytes)
    return cat("cannot read '", object.path, "': ", bytes.getError().message());
  if (llvm::Error e = jit_->addObjectFile(std::move(*bytes)))
    return cat("cannot link '", object.path,
               "': ", llvm::toString(std::move(e)));
  object.linked = true;
  return "";
}

// Runs the inits that have not run, each after those it needs, ties by
// name, as a program's launch does (ADR 0033).
std::string Modules::initialise() {
  std::map<std::string, const cert::InitDeps *> waiting;
  for (auto &o : objects_)
    if (o->linked && o->cert.init && !ready_.count(o->cert.module))
      waiting[o->cert.module] = &*o->cert.init;
  while (!waiting.empty()) {
    auto next = std::find_if(waiting.begin(), waiting.end(), [&](auto &w) {
      return std::none_of(
          w.second->after.begin(), w.second->after.end(),
          [&](const std::string &m) { return waiting.count(m) > 0; });
    });
    if (next == waiting.end())
      return cat("the init of module '", waiting.begin()->first,
                 "' waits for itself");
    const std::string module = next->first;
    waiting.erase(next);
    std::string &why = failed_[module];
    if (why.empty()) {
      void *init = find(launchSymbol(module, syntax::kModuleInitName));
      if (!init)
        why = cat("the init of module '", module, "' is not in its object");
      else if (reinterpret_cast<int32_t (*)()>(init)() != 0)
        why = cat("module '", module, "' failed to initialise");
    }
    if (!why.empty())
      return why;
    ready_.insert(module);
    inOrder_.push_back(module);
  }
  return "";
}

void *Modules::routine(const std::string &symbol) {
  return start().empty() ? find(symbol) : nullptr;
}

void *Modules::find(const std::string &symbol) {
  if (!jit_)
    return nullptr;
  auto at = jit_->lookup(symbol);
  if (!at) {
    llvm::consumeError(at.takeError());
    return nullptr;
  }
  return at->toPtr<void *>();
}

} // namespace pia::repl
