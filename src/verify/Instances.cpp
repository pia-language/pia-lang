#include "verify/Instances.h"

#include <algorithm>
#include <map>
#include <string>

#include "dialect/ContractDialect.h"
#include "dialect/PiaDialect.h"
#include "mlir/Dialect/Arith/IR/Arith.h"
#include "mlir/IR/IRMapping.h"
#include "mlir/IR/SymbolTable.h"
#include "sema/Sema.h"
#include "support/Cat.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/StringExtras.h"

namespace pia::verify {
namespace {
using mlir::Operation;
using mlir::StringAttr;
using mlir::Type;
using mlir::Value;

// What IRGen notes of a size (Gen::saySize, Gen::markSizeFacts).
constexpr llvm::StringLiteral kSays = "pia.size_says";
constexpr llvm::StringLiteral kFact = "pia.size_fact";
constexpr llvm::StringLiteral kEachSays = "pia.each_says";
constexpr llvm::StringLiteral kWrites = "pia.writes";
// How the name of the type ends that a proof has for a function it takes.
constexpr llvm::StringLiteral kFunction = "#type";
constexpr llvm::StringLiteral kSizeOf = "pia.size_of<";

std::vector<Operation *> opsOf(mlir::func::FuncOp f) {
  std::vector<Operation *> ops;
  f.getBody().walk<mlir::WalkOrder::PreOrder>(
      [&](Operation *op) { ops.push_back(op); });
  return ops;
}

// The name of the size that `op` calls for, or "".
llvm::StringRef sizeOf(Operation *op) {
  auto call = mlir::dyn_cast<mlir::func::CallOp>(op);
  return call && call.getCallee().starts_with(kSizeOf) ? call.getCallee()
                                                       : llvm::StringRef();
}

// The proof that `f` is an instance of or a copy of.
mlir::func::FuncOp proofOf(mlir::func::FuncOp f,
                           const mlir::SymbolTable &symbols) {
  for (llvm::StringRef name :
       {"pia.proved_by", "pia.instance_of", "pia.stand_in_of"})
    if (auto of = f->getAttrOfType<StringAttr>(name))
      return symbols.lookup<mlir::func::FuncOp>(
          cat("definition of ", of.str()));
  return {};
}

// The names of the types that `f` is made at.
std::vector<std::string> typesOf(mlir::func::FuncOp f) {
  std::vector<std::string> names;
  if (auto args = f->getAttrOfType<mlir::ArrayAttr>("pia.type_args"))
    for (mlir::Attribute a : args)
      names.push_back(mlir::cast<StringAttr>(a).getValue().str());
  return names;
}

// The type `name` of a proof at the types `at` of an instance: `pair<t>` at u8
// for t is `pair<u8>`.
std::string typeAt(llvm::StringRef name,
                   const std::map<std::string, std::string> &at) {
  auto inWord = [](char c) {
    return llvm::isAlnum(c) || c == '_' || c == '\'' || c == '.';
  };
  std::string out;
  while (!name.empty()) {
    llvm::StringRef word = name.take_while(inWord);
    if (word.empty())
      word = name.take_front();
    auto put = at.find(word.str());
    out += put == at.end() ? word.str() : put->second;
    name = name.drop_front(word.size());
  }
  return out;
}

// The functions that the instance `name` is made for: `f` and
// `lambda@a.pia:3:4` of `both[f, lambda@a.pia:3:4]<u8>`.
llvm::SmallVector<llvm::StringRef> functionsOf(llvm::StringRef name) {
  llvm::SmallVector<llvm::StringRef> functions;
  llvm::StringRef in = name.split('[').second;
  if (name.split('[').first.contains('<'))
    return functions;
  in = in.take_front(in.find(']'));
  if (!in.empty())
    in.split(functions, ", ");
  return functions;
}

// The proof of a generic that takes a function has a value for it, of a type of
// its own, `f#type`. An instance has the closure there, or nothing where a
// function captures nothing. Gives `copy` a value for each of the latter, puts
// it in `given`, and the names of the types of all of them in `put`. False
// where the two do not take the same otherwise.
bool takeFunctions(mlir::func::FuncOp copy, mlir::func::FuncOp proof,
                   llvm::StringRef name, llvm::DenseSet<Value> &given,
                   std::vector<std::string> &put) {
  llvm::SmallVector<llvm::StringRef> functions = functionsOf(name);
  size_t next = 0;
  for (auto [i, type] : llvm::enumerate(proof.getArgumentTypes())) {
    auto of = mlir::dyn_cast<RecordType>(type);
    if (!of || !of.getName().ends_with(kFunction))
      continue;
    if (next == functions.size() || i > copy.getNumArguments())
      return false;
    // One that another proof takes is of the type that it has there.
    llvm::StringRef function = functions[next++];
    function.consume_front("type#standin#");
    put.push_back(function.str());
    if (i < copy.getNumArguments())
      if (auto has = mlir::dyn_cast<RecordType>(copy.getArgumentTypes()[i]);
          has && has.getName() == function)
        continue;
    auto none = RecordType::get(
        copy.getContext(), StringAttr::get(copy.getContext(), function),
        llvm::ArrayRef<StringAttr>{}, llvm::ArrayRef<Type>{});
    if (mlir::failed(copy.insertArgument(
            i, none, mlir::DictionaryAttr::get(copy.getContext()),
            copy.getLoc())))
      return false;
    given.insert(copy.getArgument(i));
  }
  return next == functions.size() &&
         copy.getNumArguments() == proof.getNumArguments();
}

// Whether `op` only forgets what a buffer holds, or reads the field that holds
// the buffer for that alone.
bool onlyForgets(Operation *op) {
  if (mlir::isa<contract::HavocOthersOp>(op))
    return true;
  return mlir::isa<FieldOp>(op) && llvm::all_of(op->getUsers(), onlyForgets);
}

// Notes which operands `call` may write what they hold of, as writesOf in
// Verifier.cpp gives them.
void sayWrites(mlir::func::CallOp call, uint32_t writes) {
  call->setAttr(kWrites,
                mlir::IntegerAttr::get(
                    mlir::IntegerType::get(call.getContext(), 32), writes));
}

// Passes the function `v` to `call` as its k-th operand, which writes nothing.
void passOn(mlir::func::CallOp call, size_t k, Value v) {
  if (auto writes = call->getAttrOfType<mlir::IntegerAttr>(kWrites);
      writes && k < 31) {
    const uint32_t all = writes.getValue().getZExtValue();
    const uint32_t before = all & ((uint32_t(1) << k) - 1);
    sayWrites(call, before | (all & ~before) << 1 | (all & uint32_t(1) << 31));
  }
  call->insertOperands(k, v);
}

// Whether `op` compares two numbers where a proof's `asked` compares two values
// of a type that it knows nothing of, `pia.eq<t>`.
bool comparesFor(Operation *op, Operation *asked) {
  auto call = mlir::dyn_cast<mlir::func::CallOp>(asked);
  return call && call.getCallee().starts_with("pia.eq<") &&
         mlir::isa<CmpOp, mlir::arith::CmpIOp>(op);
}

// Asks for each size in `copy` where `proof` does, and gives what it is told of
// that size, whose types are `at` by their names in the proof. Passes on the
// functions `given` it where `proof` does. False where the two are not the same
// operations otherwise. Sets `changed` where it forgets more than the instance.
bool askSizes(mlir::func::FuncOp copy, mlir::func::FuncOp proof,
              const std::map<std::string, std::string> &at,
              const llvm::DenseSet<Value> &given, bool &changed) {
  std::vector<Operation *> mine = opsOf(copy), theirs = opsOf(proof);
  std::vector<Operation *> gone;
  // The next of `copy`'s operations, beside the proof's j-th.
  size_t i = 0;
  // What `copy` has for each value of `proof`.
  mlir::IRMapping has;
  auto alike = [&](mlir::Region &a, mlir::Region &b) {
    for (auto [x, y] : llvm::zip(a, b))
      for (auto [v, w] : llvm::zip(x.getArguments(), y.getArguments()))
        has.map(v, w);
  };
  alike(proof.getBody(), copy.getBody());
  auto drop = [&](Operation *op) {
    gone.push_back(op);
    return true;
  };
  for (size_t j = 0; j < theirs.size(); ++j) {
    Operation *asked = theirs[j];
    // A constant is made before or after others as its place in a call takes
    // an overload or not, so one of the instance waits for the proof's.
    if (i < mine.size() && mlir::isa<ConstantOp>(mine[i]) &&
        !mlir::isa<ConstantOp>(asked) && sizeOf(asked).empty()) {
      size_t k = i;
      while (k < mine.size() && mlir::isa<ConstantOp>(mine[k]))
        ++k;
      if (k < mine.size() && mine[k]->getName() == asked->getName() &&
          mine[k]->getBlock() == mine[i]->getBlock() &&
          llvm::none_of(mine[k]->getOperands(), [&](mlir::Value v) {
            return llvm::is_contained(llvm::ArrayRef(mine).slice(i, k - i),
                                      v.getDefiningOp());
          })) {
        mine[k]->moveBefore(mine[i]);
        std::rotate(mine.begin() + i, mine.begin() + k, mine.begin() + k + 1);
      }
    }
    // What a proof forgets for a type that it knows nothing of, and an instance
    // need not: that an element was taken out of its slot, though this type may
    // be copied, and what bytes are once a cast may fill them. Neither is code.
    if ((asked->hasAttr("pia.moved_out") || onlyForgets(asked)) &&
        i < mine.size() && mine[i]->getName() != asked->getName() &&
        llvm::all_of(asked->getOperands(),
                     [&](mlir::Value v) { return has.contains(v); })) {
      mlir::Operation *put = mlir::OpBuilder(mine[i]).clone(*asked, has);
      for (auto [v, w] : llvm::zip(asked->getResults(), put->getResults()))
        has.map(v, w);
      continue;
    }
    // An instance's type may hold buffers of which its proof knows nothing.
    while (i < mine.size() && mine[i]->getName() != asked->getName() &&
           onlyForgets(mine[i]))
      changed = drop(mine[i++]);
    if (sizeOf(asked).empty() || asked->hasAttr(kFact)) {
      if (i == mine.size() || (mine[i]->getName() != asked->getName() &&
                               !comparesFor(mine[i], asked)))
        return false;
      if (mlir::isa<mlir::func::CallOp>(asked))
        for (auto [k, v] : llvm::enumerate(asked->getOperands()))
          if (Value w = has.lookupOrNull(v);
              w && given.contains(w) && k <= mine[i]->getNumOperands())
            passOn(mlir::cast<mlir::func::CallOp>(mine[i]), k, w);
      // A buffer that another wrote: an instance may know which one, by which
      // more of it stands, where the proof forgets it all.
      if (auto all = mlir::dyn_cast<contract::HavocOthersOp>(asked);
          all && all->hasAttr("pia.lent") && !all.getOwner())
        if (auto some = mlir::cast<contract::HavocOthersOp>(mine[i]);
            some->hasAttr("pia.lent") && some.getOwner()) {
          some.getOwnerMutable().clear();
          changed = true;
        }
      for (auto [v, w] : llvm::zip(asked->getResults(), mine[i]->getResults()))
        has.map(v, w);
      for (auto [a, b] : llvm::zip(asked->getRegions(), mine[i]->getRegions()))
        alike(a, b);
      ++i;
      continue;
    }
    // A number may be made after others that the proof makes later.
    for (size_t k = i; k < mine.size() && mlir::isa<ConstantOp>(mine[k]); ++k)
      if (mine[k]->hasAttr(kSays)) {
        mine[k]->moveBefore(mine[i]);
        std::rotate(mine.begin() + i, mine.begin() + k, mine.begin() + k + 1);
        break;
      }
    if (i == mine.size())
      return false;
    Operation *size = mine[i++];
    std::string of = sizeOf(size).str();
    if (auto says = size->getAttrOfType<StringAttr>(kSays))
      of = cat(kSizeOf.str(), says.str(), ">");
    if (of.empty() || size->getNumResults() != 1)
      return false;
    mlir::OpBuilder b(size);
    mlir::IRMapping to;
    Operation *call = b.clone(*asked, to);
    call->setAttr("callee", mlir::FlatSymbolRefAttr::get(b.getContext(), of));
    to.map(asked->getResult(0), call->getResult(0));
    for (; i < mine.size() && mine[i]->hasAttr(kFact); ++i)
      drop(mine[i]);
    for (; j + 1 < theirs.size() && theirs[j + 1]->hasAttr(kFact); ++j) {
      Operation *fact = b.clone(*theirs[j + 1], to);
      llvm::StringRef field = sizeOf(fact);
      if (field.empty())
        continue;
      fact->setAttr(
          "callee",
          mlir::FlatSymbolRefAttr::get(
              b.getContext(),
              cat(kSizeOf.str(),
                  typeAt(field.drop_front(kSizeOf.size()).drop_back(), at),
                  ">")));
    }
    has.map(asked->getResult(0), call->getResult(0));
    size->getResult(0).replaceAllUsesWith(call->getResult(0));
    drop(size);
  }
  if (i != mine.size())
    return false;
  for (Operation *op : llvm::reverse(gone)) {
    op->dropAllUses();
    op->erase();
  }
  copy.walk([](Operation *op) {
    if (auto says = op->getAttrOfType<StringAttr>(kEachSays))
      op->setAttr("pia.each",
                  StringAttr::get(op->getContext(),
                                  cat(kSizeOf.str(), says.str(), ">")));
  });
  return true;
}
} // namespace

std::vector<mlir::func::FuncOp>
wholeInstances(mlir::ModuleOp module,
               llvm::function_ref<uint32_t(mlir::func::CallOp)> writesOf) {
  mlir::SymbolTable symbols(module);
  std::vector<mlir::func::FuncOp> copies;
  for (auto f : llvm::to_vector(module.getOps<mlir::func::FuncOp>())) {
    mlir::func::FuncOp proof = proofOf(f, symbols);
    if (!proof || proof == f || f.isExternal() || proof.isExternal())
      continue;
    std::vector<std::string> put = typesOf(f);
    std::vector<std::string> names = typesOf(proof);
    // What a function it takes is of is not among an instance's.
    llvm::erase_if(
        names, [](llvm::StringRef name) { return name.ends_with(kFunction); });
    if (put.size() != names.size())
      continue;
    std::map<std::string, std::string> at;
    for (auto [name, type] : llvm::zip(names, put))
      at.emplace(name, type);
    mlir::func::FuncOp copy = f.clone();
    llvm::DenseSet<Value> given;
    if (!takeFunctions(copy, proof, f.getSymName(), given, put)) {
      copy.erase();
      continue;
    }
    bool records = !given.empty();
    mlir::AttrTypeReplacer whole;
    whole.addReplacement([&](RecordType t) -> std::optional<Type> {
      if (t.getFieldTypes().empty() ||
          !llvm::is_contained(put, sema::typeName(t)))
        return std::nullopt;
      records = true;
      return RecordType::get(t.getContext(), t.getName(),
                             llvm::ArrayRef<StringAttr>{},
                             llvm::ArrayRef<Type>{});
    });
    whole.recursivelyReplaceElementsIn(copy, /*replaceAttrs=*/true,
                                       /*replaceLocs=*/false,
                                       /*replaceTypes=*/true);
    bool sizes = false;
    proof.walk([&](mlir::func::CallOp c) { sizes |= !sizeOf(c).empty(); });
    // Where nothing that a call takes is split, which would number it anew.
    copy.walk([&](mlir::func::CallOp c) {
      if (llvm::none_of(c.getOperandTypes(), [](Type t) {
            auto record = mlir::dyn_cast<RecordType>(t);
            return record && !record.getFieldTypes().empty();
          }))
        sayWrites(c, writesOf(c));
    });
    bool changed = records || sizes;
    if (!askSizes(copy, proof, at, given, changed) || !changed) {
      copy.erase();
      continue;
    }
    copy.setSymName(cat(kWhole.str(), f.getSymName()));
    copy->setAttr("pia.generic_proof", proof.getSymNameAttr());
    module.push_back(copy);
    copies.push_back(copy);
    // The sizes that no other proof asks for.
    copy.walk([&](mlir::func::CallOp c) {
      if (sizeOf(c).empty() || symbols.lookup(c.getCallee()))
        return;
      mlir::func::FuncOp size;
      proof.walk([&](mlir::func::CallOp of) {
        if (!sizeOf(of).empty())
          size = symbols.lookup<mlir::func::FuncOp>(of.getCallee());
      });
      if (!size)
        return;
      mlir::func::FuncOp one = size.clone();
      one.setSymName(c.getCallee());
      symbols.insert(one);
      copies.push_back(one);
    });
  }
  return copies;
}

} // namespace pia::verify
