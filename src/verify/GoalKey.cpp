#include "verify/GoalKey.h"

#include <set>

#include "dialect/ContractDialect.h"
#include "dialect/PiaDialect.h"
#include "mlir/IR/AttrTypeSubElements.h"
#include "support/Cat.h"
#include "verify/Triggers.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/Object/BuildID.h"
#include "llvm/Object/MachO.h"
#include "llvm/Object/ObjectFile.h"
#include "llvm/Support/Casting.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/MemoryBuffer.h"
#include "llvm/Support/Path.h"
#include "llvm/Support/SHA256.h"
#include "llvm/Support/raw_ostream.h"

namespace pia::verify {

namespace {

// The first line of an entry, and part of every key.
constexpr llvm::StringLiteral kFormat = "pia-goal-key v1";

std::string sha(llvm::StringRef text) {
  llvm::SHA256 h;
  h.update(text);
  return llvm::toHex(h.final(), /*LowerCase=*/true);
}

// The op with every attribute and with its types in full: under its
// module's aliases a record is only its name.
void printFull(mlir::Operation *op, llvm::raw_ostream &os) {
  op->print(os, mlir::OpPrintingFlags().printGenericOpForm().useLocalScope());
}

// What the encoder reads of the locations in `fn`: a parameter's name,
// which ops share a location (a slice store and its element's), and where
// an `assume` is, which names it as a premise.
void printPlaces(mlir::func::FuncOp fn, llvm::raw_ostream &os) {
  llvm::DenseMap<mlir::Location, unsigned> seen;
  auto id = [&](mlir::Location loc) {
    return seen.try_emplace(loc, seen.size()).first->second;
  };
  fn.walk<mlir::WalkOrder::PreOrder>([&](mlir::Operation *op) {
    os << id(op->getLoc()) << " ";
    if (mlir::isa<contract::AssumeOp>(op))
      os << op->getLoc() << " ";
    for (mlir::Region &region : op->getRegions())
      for (mlir::Block &block : region)
        for (mlir::BlockArgument a : block.getArguments())
          if (auto n = mlir::dyn_cast<mlir::NameLoc>(a.getLoc()))
            os << n.getName() << " ";
  });
}

} // namespace

GoalKeys::GoalKeys(
    mlir::ModuleOp module, llvm::StringRef options, bool floatReals,
    llvm::function_ref<bool(mlir::func::FuncOp)> onDevice,
    llvm::function_ref<void(size_t, llvm::function_ref<void(size_t)>)>
        onThreads) {
  std::string text;
  llvm::raw_string_ostream os(text);
  os << kFormat << "\n" << programId() << "\n" << options << "\n";
  // The module's attributes and its ops that are not functions: datatypes,
  // of which the encoder reads every one, and globals.
  os << floatReals << "\n" << module->getAttrDictionary() << "\n";
  for (mlir::Operation &op : *module.getBody()) {
    auto fn = mlir::dyn_cast<mlir::func::FuncOp>(op);
    if (!fn) {
      printFull(&op, os);
      os << "\n";
      continue;
    }
    index_.try_emplace(fn.getSymNameAttr(), nodes_.size());
    nodes_.emplace_back().fn = fn;
  }
  shared_ = sha(text);
  onThreads(nodes_.size(), [&](size_t i) { read(i); });
  for (unsigned i = 0; i < nodes_.size(); ++i) {
    nodes_[i].digest += onDevice(nodes_[i].fn) ? "d" : "";
    if (nodes_[i].axiom)
      axioms_.push_back(i);
  }
}

// Digests function `i` and finds the functions it names: those it calls,
// and any a string or a symbol in its attributes or types spells whole.
void GoalKeys::read(unsigned i) {
  Node &node = nodes_[i];
  mlir::func::FuncOp fn = node.fn;
  std::string text;
  llvm::raw_string_ostream os(text);
  printFull(fn, os);
  os << "\n";
  printPlaces(fn, os);
  node.digest = sha(text);
  node.theory = theoryOf(fn);
  node.axiom = fn->hasAttr(PiaDialect::getAxiomAttrName());
  node.inModel = fn->hasAttr("pia.model") || fn->hasAttr("pia.target");
  std::set<unsigned> names;
  auto name = [&](mlir::StringAttr s) {
    if (auto it = index_.find(s); it != index_.end())
      names.insert(it->second);
  };
  mlir::AttrTypeWalker walker;
  walker.addWalk([&](mlir::StringAttr s) {
    // A string attribute may have a type; a function's name has none.
    name(mlir::StringAttr::get(s.getContext(), s.getValue()));
  });
  walker.addWalk([&](mlir::SymbolRefAttr s) { name(s.getRootReference()); });
  fn->walk([&](mlir::Operation *op) {
    walker.walk(op->getAttrDictionary());
    for (mlir::Type t : op->getResultTypes())
      walker.walk(t);
  });
  // `Pia.Math.Cost.sadd`, which a cost counter's add is read as, is looked
  // up by its name (Encoder::costSum).
  name(mlir::StringAttr::get(fn.getContext(), "Pia.Math.Cost.sadd"));
  names.erase(i);
  node.names.assign(names.begin(), names.end());
}

const llvm::BitVector &GoalKeys::reach(unsigned i) {
  if (nodes_[i].reach)
    return *nodes_[i].reach;
  llvm::BitVector seen(nodes_.size());
  std::vector<unsigned> work{i};
  seen.set(i);
  while (!work.empty()) {
    unsigned at = work.back();
    work.pop_back();
    if (at != i && nodes_[at].reach) {
      seen |= *nodes_[at].reach;
      continue;
    }
    for (unsigned n : nodes_[at].names)
      if (!seen.test(n)) {
        seen.set(n);
        work.push_back(n);
      }
  }
  return nodes_[i].reach.emplace(std::move(seen));
}

std::string GoalKeys::function(mlir::func::FuncOp fn,
                               mlir::func::FuncOp witness) {
  llvm::BitVector all(nodes_.size());
  bool whole = false;
  for (mlir::func::FuncOp f : {fn, witness}) {
    if (!f)
      continue;
    auto it = index_.find(f.getSymNameAttr());
    if (it == index_.end()) {
      whole = true;
      continue;
    }
    all |= reach(it->second);
    // In a model or for a target, the encoder makes a model's function's
    // name from its theory's.
    whole |= nodes_[it->second].inModel;
  }
  if (whole)
    all.set();
  // The axioms a query may be given (Encoder::addAxioms), to a fixed point:
  // those of a theory the functions so far name or belong to, those that
  // share a function with them, and those about no function at all.
  for (bool changed = !whole; changed;) {
    changed = false;
    std::set<llvm::StringRef> theories;
    for (unsigned i : all.set_bits()) {
      theories.insert(nodes_[i].theory);
      theories.insert(nodes_[i].fn.getSymName().split('.').first);
    }
    for (unsigned a : axioms_) {
      if (all.test(a))
        continue;
      const llvm::BitVector &r = reach(a);
      if (!theories.count(nodes_[a].theory) && !all.anyCommon(r) &&
          r.count() > 1)
        continue;
      all |= r;
      changed = true;
    }
  }
  std::string text = shared_;
  // In the module's order, which orders a query's axioms.
  for (unsigned i : all.set_bits())
    text.append("\n").append(nodes_[i].digest);
  return sha(text);
}

std::string goalKey(const std::string &function, size_t index, unsigned width,
                    llvm::StringRef kind, llvm::StringRef claim) {
  return sha(cat(function, "\n", index, "\n", width, "\n", kind, "\n", claim));
}

namespace {

std::string entryPath(const std::string &cacheDir, const std::string &key) {
  llvm::SmallString<256> path(cacheDir);
  llvm::sys::path::append(path, "goals", programId(), key.substr(0, 2));
  llvm::sys::path::append(path, key);
  return std::string(path);
}

} // namespace

// An entry is a line per field, a list's with its name repeated, and ends
// with `end`, so that a file cut short reads as none.
std::optional<GoalProof> readGoalProof(const std::string &cacheDir,
                                       const std::string &key) {
  auto buf = llvm::MemoryBuffer::getFile(entryPath(cacheDir, key));
  if (!buf)
    return std::nullopt;
  llvm::SmallVector<llvm::StringRef> lines;
  (*buf)->getBuffer().split(lines, '\n', -1, /*KeepEmpty=*/false);
  if (lines.size() < 2 || lines.front() != kFormat || lines.back() != "end")
    return std::nullopt;
  GoalProof p;
  auto counts = [](llvm::StringRef v, unsigned long long &cost,
                   unsigned long long &clauses) {
    auto [a, b] = v.split(' ');
    return !a.getAsInteger(10, cost) && !b.getAsInteger(10, clauses);
  };
  for (llvm::StringRef line : llvm::ArrayRef(lines).drop_front().drop_back()) {
    auto [name, value] = line.split(' ');
    if (name == "proved")
      p.method = value.str();
    else if (name == "cost" && counts(value, p.cost, p.clauses))
      continue;
    else if (name == "total" && counts(value, p.totalCost, p.totalClauses))
      continue;
    else if (name == "fallback")
      p.fallback = true;
    else if (name == "axiom")
      p.axioms.push_back(value.str());
    else if (name == "premise")
      p.premises.push_back(value.str());
    else if (name == "used")
      p.axiomsUsed.push_back(value.str());
    else if (name == "query")
      p.query = value.str();
    else
      return std::nullopt;
  }
  if (p.method.empty())
    return std::nullopt;
  return p;
}

void writeGoalProof(const std::string &cacheDir, const std::string &key,
                    const GoalProof &p) {
  std::string path = entryPath(cacheDir, key);
  if (llvm::sys::fs::create_directories(llvm::sys::path::parent_path(path)))
    return;
  // Written to a unique file and renamed into place, as the proof cache's
  // other entries are (cacheStore).
  llvm::SmallString<256> tmp;
  int fd;
  if (llvm::sys::fs::createUniqueFile(path + ".%%%%%%%%.tmp", fd, tmp))
    return;
  {
    llvm::raw_fd_ostream os(fd, /*shouldClose=*/true);
    os << kFormat << "\nproved " << p.method << "\ncost " << p.cost << " "
       << p.clauses << "\ntotal " << p.totalCost << " " << p.totalClauses
       << "\n";
    if (p.fallback)
      os << "fallback\n";
    for (const std::string &a : p.axioms)
      os << "axiom " << a << "\n";
    for (const std::string &a : p.premises)
      os << "premise " << a << "\n";
    for (const std::string &a : p.axiomsUsed)
      os << "used " << a << "\n";
    if (!p.query.empty())
      os << "query " << p.query << "\n";
    os << "end\n";
  }
  if (llvm::sys::fs::rename(tmp, path))
    llvm::sys::fs::remove(tmp);
}

const std::string &programId() {
  static const std::string id = [] {
    static int marker;
    std::string self = llvm::sys::fs::getMainExecutable(nullptr, &marker);
    auto buf = llvm::MemoryBuffer::getFile(self, /*IsText=*/false,
                                           /*RequiresNullTerminator=*/false);
    if (!buf)
      return std::string();
    auto object = llvm::object::ObjectFile::createObjectFile(**buf);
    if (object) {
      llvm::ArrayRef<uint8_t> build = llvm::object::getBuildID(object->get());
      if (auto *m =
              llvm::dyn_cast<llvm::object::MachOObjectFile>(object->get()))
        build = m->getUuid();
      if (!build.empty())
        return llvm::toHex(build, /*LowerCase=*/true);
    } else {
      llvm::consumeError(object.takeError());
    }
    // Linked without an id: hash the file itself, which takes a second.
    return sha((*buf)->getBuffer());
  }();
  return id;
}

} // namespace pia::verify
