#include "repl/Session.h"

#include <algorithm>
#include <atomic>
#include <cctype>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <map>
#include <mutex>
#include <optional>
#include <set>
#include <sstream>
#include <thread>

#include "codegen/Codegen.h"
#include "codegen/Lowerings.h"
#include "codegen/ThreadSlots.h"
#include "comptime/Comptime.h"
#include "comptime/Jit.h"
#include "dialect/PiaDialect.h"
#include "irgen/IRGen.h"
#include "irgen/Target.h"
#include "mlir/Bytecode/BytecodeReader.h"
#include "mlir/Bytecode/BytecodeWriter.h"
#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/Dialect/LLVMIR/LLVMDialect.h"
#include "mlir/ExecutionEngine/ExecutionEngine.h"
#include "mlir/IR/BuiltinTypes.h"
#include "mlir/IR/Diagnostics.h"
#include "mlir/IR/IRMapping.h"
#include "mlir/IR/MLIRContext.h"
#include "mlir/IR/PatternMatch.h"
#include "mlir/Interfaces/SideEffectInterfaces.h"
#include "mlir/Transforms/RegionUtils.h"
#include "repl/Exports.h"
#include "repl/Guide.h"
#include "repl/Modules.h"
#include "sema/Sema.h"
#include "sema/State.h"
#include "support/Cat.h"
#include "syntax/Compilation.h"
#include "syntax/Interfaces.h"
#include "syntax/Lexer.h"
#include "syntax/Parser.h"
#include "verify/Verifier.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ExecutionEngine/Orc/Core.h"
#include "llvm/ExecutionEngine/Orc/Mangling.h"
#include "llvm/IR/LLVMContext.h"
#include "llvm/IR/Module.h"
#include "llvm/Support/Error.h"
#include "llvm/Support/TargetSelect.h"
#include "llvm/Support/raw_ostream.h"
#include "llvm/TargetParser/Host.h"

namespace pia::repl {

using sema::isStateItem;
using sema::kInitPrefix;
using sema::rewriteState;
using sema::StateDecl;
using sema::StateUse;
using syntax::Node;
using syntax::NodeKind;
using syntax::NodePtr;

namespace {

constexpr const char *kFile = "<repl>";
constexpr const char *kEvalPrefix = "__pia_eval_";
// The hidden function that proves a new body against an old contract.
constexpr const char *kRefinesPrefix = "__pia_refines_";
// The function with the contract a host exported a definition with, which
// calls the definition. A number follows.
constexpr const char *kExportPrefix = "__pia_export_";
// Codegen's name for a function's internal version (codegen.md, "C ABI"),
// and the REPL's slot that holds a definition's current code.
constexpr const char *kInternalPrefix = "__pia_";
constexpr const char *kSlotPrefix = "__pia_slot_";
// The gate that counts the calls of a definition in progress, and the
// helpers every call goes through, so a swap can find a moment when none of
// a set of definitions is running (ADR 0031, "Live redefinition").
constexpr const char *kGatePrefix = "__pia_gate_";
constexpr const char *kWait = "__pia_repl_wait";

// A definition's gate. `active` counts its calls in progress on every
// thread. While `blocked` is set, a call waits unless it comes from a
// definition that is blocked too, so the blocked set drains.
struct Gate {
  std::atomic<int64_t> active{0};
  std::atomic<int32_t> blocked{0};
};
static_assert(sizeof(std::atomic<int64_t>) == 8 && alignof(Gate) == 8,
              "the gated call in callThroughSlots assumes this layout");

// The slow path of a gated call, taken only while `g` is blocked: the call
// has counted itself in `g` and found it blocked. `from` is the caller's
// gate, or null for a task's own expression.
extern "C" void piaReplWait(Gate *g, Gate *from) {
  for (;;) {
    // The gates of a set are blocked one after another, so the caller's may
    // follow while this waits. Then the call must go on, or the caller would
    // never drain (#1809).
    auto mayGo = [&] {
      return !g->blocked.load(std::memory_order_seq_cst) ||
             (from && from->blocked.load(std::memory_order_seq_cst));
    };
    if (mayGo())
      return;
    g->active.fetch_sub(1, std::memory_order_seq_cst);
    while (!mayGo())
      std::this_thread::yield();
    g->active.fetch_add(1, std::memory_order_seq_cst);
  }
}

// A definition as code that takes its address calls it.
constexpr const char *kViaPrefix = "__pia_via_";

// A state's storage, as the JIT sees it, and the entry point that calls an
// expression with the states it takes (ADR 0031, "State").
constexpr const char *kStatePrefix = "__pia_state_";
constexpr const char *kThunkPrefix = "__pia_thunk_";
// Codegen's prefix for the storage of a static's instance.
constexpr const char *kStaticPrefix = "__pia_static_";

// Names the session makes up, which the environment never shows.
bool internalName(const std::string &n) {
  return n.rfind(kEvalPrefix, 0) == 0 || n.rfind(kRefinesPrefix, 0) == 0 ||
         n.rfind(kInitPrefix, 0) == 0 || n.rfind(kExportPrefix, 0) == 0;
}

std::string shadowing(const std::string &n, unsigned cell) {
  return cat("'", n, "' is already defined in cell [", cell,
             "]; Pia does not allow shadowing (ADR 0022), so name it ", n,
             "' or replace it with :redef");
}

// Whether two function items take the same number and kinds of
// parameters. Their types are compared after lowering.
bool sameParams(const Node &a, const Node &b) {
  const Node &pa = *a.kids[0], &pb = *b.kids[0];
  // The states each takes come after its parameters.
  if (pa.kids.size() != pb.kids.size() ||
      sema::statesTaken(a) != sema::statesTaken(b))
    return false;
  for (size_t i = 0; i < pa.kids.size(); ++i)
    if (pa.kids[i]->kind != pb.kids[i]->kind)
      return false;
  return true;
}

// Renames the plain names in `n` by `map`, so an old contract can be read
// with the new definition's parameter names (a quote renames parameters).
void renameNames(Node &n, const std::map<std::string, std::string> &map) {
  if (n.kind == NodeKind::Name && n.flags.empty()) {
    auto it = map.find(n.text);
    if (it != map.end())
      n.text = it->second;
  }
  for (NodePtr &k : n.kids)
    renameNames(*k, map);
}

// The old definition's contract, with the new one's parameter names.
NodePtr contractFor(const Node &oldItem, const Node &newItem) {
  NodePtr c = syntax::clone(*oldItem.kids[2]);
  std::map<std::string, std::string> map;
  const Node &po = *oldItem.kids[0], &pn = *newItem.kids[0];
  for (size_t i = 0; i < po.kids.size() && i < pn.kids.size(); ++i)
    if (po.kids[i]->text != pn.kids[i]->text)
      map[po.kids[i]->text] = pn.kids[i]->text;
  if (!map.empty())
    renameNames(*c, map);
  return c;
}

template <typename OpTy, typename... Args>
OpTy build(mlir::OpBuilder &b, mlir::Location l, Args &&...args) {
#if LLVM_VERSION_MAJOR >= 21
  return OpTy::create(b, l, std::forward<Args>(args)...);
#else
  return b.create<OpTy>(l, std::forward<Args>(args)...);
#endif
}

// Erases the functions and globals of a lowered module that none of `roots`
// can reach, so a cell compiles what it runs and not the whole environment
// (#334). Calls must still be direct: callThroughSlots hides them.
void keepReachable(mlir::ModuleOp m, const std::set<std::string> &roots) {
  llvm::DenseSet<mlir::Operation *> kept =
      reachedFrom(m, mlir::SymbolTable(m), roots);
  for (mlir::Operation &op : llvm::make_early_inc_range(*m.getBody()))
    if (!kept.contains(&op))
      op.erase();
}

// If all that follows `call` in its function is to return, perhaps after
// rebuilding a value from its results, the operations on that path, ending
// in the return. The path may leave the call's block, so each comes with
// what its block's arguments stand for in `map`.
std::vector<mlir::Operation *> pathToReturn(mlir::LLVM::CallOp call,
                                            mlir::IRMapping &map) {
  std::vector<mlir::Operation *> path;
  mlir::Operation *op = call->getNextNode();
  for (unsigned jumps = 0; op;) {
    if (mlir::isa<mlir::LLVM::ReturnOp>(op)) {
      path.push_back(op);
      return path;
    }
    if (auto br = mlir::dyn_cast<mlir::LLVM::BrOp>(op)) {
      if (++jumps > 16)
        return {}; // a loop that does nothing
      mlir::Block *to = br.getDest();
      llvm::SmallVector<mlir::Value> values;
      for (mlir::Value v : br.getDestOperands())
        values.push_back(map.lookupOrDefault(v));
      for (auto [arg, v] : llvm::zip(to->getArguments(), values))
        map.map(arg, v);
      op = &to->front();
      continue;
    }
    if (op->hasTrait<mlir::OpTrait::IsTerminator>() || op->getNumRegions() ||
        mlir::isa<mlir::LLVM::CallOp>(op) || !mlir::isMemoryEffectFree(op))
      return {};
    path.push_back(op);
    op = op->getNextNode();
  }
  return {};
}

// Makes every call of a definition in `defs` go through its slot: an
// external pointer the session owns and swaps when the definition changes
// (ADR 0031, "Live redefinition"). With `gated`, for code a task may run,
// a gate counts the calls that may be running older code. The caller counts
// the call in before it loads the slot, and the definition counts itself
// out where it returns. A definition whose last act is a call counts itself
// out just before it instead, once that call is counted in: nothing is left
// to do after the call, so a recursion that is a loop stays one (#1784).
// The definitions' internal versions become visible, so the session can find
// their code.
mlir::LogicalResult callThroughSlots(mlir::ModuleOp m,
                                     const std::set<std::string> &defs,
                                     bool gated) {
  mlir::MLIRContext *ctx = m.getContext();
  mlir::OpBuilder b(ctx);
  auto ptr = mlir::LLVM::LLVMPointerType::get(ctx);
  auto voidTy = mlir::LLVM::LLVMVoidType::get(ctx);
  auto i64 = mlir::IntegerType::get(ctx, 64),
       i32 = mlir::IntegerType::get(ctx, 32);
  auto i8 = mlir::IntegerType::get(ctx, 8);
  auto waitTy = mlir::LLVM::LLVMFunctionType::get(voidTy, {ptr, ptr});
  // The definition a symbol is the code of, or nothing.
  auto defOf = [&](llvm::StringRef symbol) -> std::string {
    if (!symbol.consume_front(kInternalPrefix) || !defs.count(symbol.str()))
      return "";
    return symbol.str();
  };
  auto global = [&](const std::string &name) {
    if (m.lookupSymbol(name))
      return;
    mlir::OpBuilder::InsertionGuard guard(b);
    b.setInsertionPointToStart(m.getBody());
    build<mlir::LLVM::GlobalOp>(b, m.getLoc(), ptr, /*isConstant=*/false,
                                mlir::LLVM::Linkage::External, name,
                                mlir::Attribute());
  };
  auto count = [&](mlir::Location l, const std::string &def,
                   mlir::LLVM::AtomicBinOp op) -> mlir::Value {
    global(kGatePrefix + def);
    mlir::Value g =
        build<mlir::LLVM::AddressOfOp>(b, l, ptr, kGatePrefix + def);
    mlir::Value one =
        build<mlir::LLVM::ConstantOp>(b, l, i64, b.getI64IntegerAttr(1));
    build<mlir::LLVM::AtomicRMWOp>(b, l, op, g, one,
                                   mlir::LLVM::AtomicOrdering::seq_cst);
    return g;
  };
  mlir::LLVM::LLVMFuncOp wait;
  if (gated) {
    b.setInsertionPointToStart(m.getBody());
    wait = build<mlir::LLVM::LLVMFuncOp>(b, m.getLoc(), kWait, waitTy);
    // A definition whose address is taken is called without its gate, and
    // it counts itself out. So what is handed out is a function that calls
    // it as any other code does.
    llvm::SmallVector<mlir::LLVM::AddressOfOp> taken;
    m.walk([&](mlir::LLVM::AddressOfOp a) {
      if (!defOf(a.getGlobalName()).empty() &&
          m.lookupSymbol<mlir::LLVM::LLVMFuncOp>(a.getGlobalName()))
        taken.push_back(a);
    });
    for (mlir::LLVM::AddressOfOp a : taken) {
      std::string via = kViaPrefix + defOf(a.getGlobalName());
      if (!m.lookupSymbol(via)) {
        auto f = m.lookupSymbol<mlir::LLVM::LLVMFuncOp>(a.getGlobalName());
        b.setInsertionPointAfter(f);
        auto v = build<mlir::LLVM::LLVMFuncOp>(b, f.getLoc(), via,
                                               f.getFunctionType(),
                                               mlir::LLVM::Linkage::Internal);
        b.setInsertionPointToStart(v.addEntryBlock(b));
        auto call =
            build<mlir::LLVM::CallOp>(b, f.getLoc(), f, v.getArguments());
        build<mlir::LLVM::ReturnOp>(b, f.getLoc(), call.getResults());
      }
      a.setGlobalName(via);
    }
  }
  std::vector<mlir::LLVM::CallOp> calls;
  m.walk([&](mlir::LLVM::CallOp c) {
    std::optional<llvm::StringRef> callee = c.getCallee();
    if (callee && !defOf(*callee).empty())
      calls.push_back(c);
  });
  llvm::DenseSet<mlir::Operation *> countedOut; // returns after a last call
  for (mlir::LLVM::CallOp c : calls) {
    std::string def = defOf(*c.getCallee());
    std::string slot = kSlotPrefix + def;
    global(slot);
    mlir::Location l = c.getLoc();
    auto caller = c->getParentOfType<mlir::LLVM::LLVMFuncOp>();
    std::string self = defOf(caller.getName());
    if (gated) {
      // active += 1; if (blocked) wait (g, the caller's gate).
      b.setInsertionPoint(c);
      mlir::Value g = count(l, def, mlir::LLVM::AtomicBinOp::add);
      mlir::Value from;
      if (self.empty()) {
        from = build<mlir::LLVM::ZeroOp>(b, l, ptr);
      } else {
        global(kGatePrefix + self);
        from = build<mlir::LLVM::AddressOfOp>(b, l, ptr, kGatePrefix + self);
      }
      auto bp = build<mlir::LLVM::GEPOp>(b, l, ptr, i8, g,
                                         llvm::ArrayRef<mlir::LLVM::GEPArg>{8});
      auto blocked = build<mlir::LLVM::LoadOp>(b, l, i32, bp, /*alignment=*/4);
      blocked.setOrdering(mlir::LLVM::AtomicOrdering::seq_cst);
      auto zero =
          build<mlir::LLVM::ConstantOp>(b, l, i32, b.getI32IntegerAttr(0));
      auto isBlocked = build<mlir::LLVM::ICmpOp>(
          b, l, mlir::LLVM::ICmpPredicate::ne, blocked, zero);
      mlir::Block *before = c->getBlock();
      mlir::Block *cont = before->splitBlock(c);
      mlir::Block *slow = b.createBlock(cont);
      b.setInsertionPointToEnd(slow);
      build<mlir::LLVM::CallOp>(b, l, wait, mlir::ValueRange{g, from});
      build<mlir::LLVM::BrOp>(b, l, mlir::ValueRange{}, cont);
      b.setInsertionPointToEnd(before);
      build<mlir::LLVM::CondBrOp>(b, l, isBlocked, slow, cont);
    }
    b.setInsertionPoint(c);
    auto addr = build<mlir::LLVM::AddressOfOp>(b, l, ptr, slot);
    auto fp = build<mlir::LLVM::LoadOp>(b, l, ptr, addr, /*alignment=*/8);
    fp.setOrdering(mlir::LLVM::AtomicOrdering::acquire);
    llvm::SmallVector<mlir::Value> operands{fp};
    operands.append(c.getArgOperands().begin(), c.getArgOperands().end());
    auto call =
        build<mlir::LLVM::CallOp>(b, l, c.getCalleeFunctionType(), operands);
    c.replaceAllUsesWith(call.getResults());
    c.erase();
    if (self.empty())
      continue;
    mlir::IRMapping map;
    std::vector<mlir::Operation *> path = pathToReturn(call, map);
    if (path.empty())
      continue;
    if (gated) {
      b.setInsertionPoint(call);
      count(l, self, mlir::LLVM::AtomicBinOp::sub);
    }
    if (path.back()->getBlock() == call->getBlock()) {
      countedOut.insert(path.back());
      continue;
    }
    // Other paths may meet this one at the return, so it gets its own. That
    // also shows LLVM the last call for what it is.
    mlir::Operation *end = call->getBlock()->getTerminator();
    b.setInsertionPoint(end);
    mlir::Operation *last = nullptr;
    for (mlir::Operation *op : path)
      last = op->getBlock() == call->getBlock() ? op : b.clone(*op, map);
    countedOut.insert(last);
    end->erase();
  }
  if (gated) {
    mlir::IRRewriter rewriter(ctx);
    for (const std::string &def : defs) {
      auto f = m.lookupSymbol<mlir::LLVM::LLVMFuncOp>(kInternalPrefix + def);
      if (!f || f.isExternal())
        continue;
      (void)mlir::eraseUnreachableBlocks(rewriter, f->getRegions());
      f.walk([&](mlir::LLVM::ReturnOp ret) {
        if (countedOut.contains(ret))
          return;
        b.setInsertionPoint(ret);
        count(ret.getLoc(), def, mlir::LLVM::AtomicBinOp::sub);
      });
    }
  }
  for (const std::string &def : defs)
    if (auto f = m.lookupSymbol<mlir::LLVM::LLVMFuncOp>(kInternalPrefix + def))
      f.setLinkage(mlir::LLVM::Linkage::External);
  return mlir::success();
}

std::string trim(std::string_view s) {
  size_t b = 0, e = s.size();
  while (b < e && std::isspace(static_cast<unsigned char>(s[b])))
    ++b;
  while (e > b && std::isspace(static_cast<unsigned char>(s[e - 1])))
    --e;
  return std::string(s.substr(b, e - b));
}

std::string trimRight(std::string_view s) {
  size_t e = s.size();
  while (e > 0 && std::isspace(static_cast<unsigned char>(s[e - 1])))
    --e;
  return std::string(s.substr(0, e));
}

unsigned countLines(std::string_view s) {
  unsigned n = 0;
  for (char c : s)
    n += c == '\n';
  return n;
}

// "'a'", "'a' and 'b'", "'a', 'b' and 'c'".
std::string joinNames(const std::vector<std::string> &names, const char *last) {
  std::string out;
  for (size_t i = 0; i < names.size(); ++i) {
    if (i)
      out += i + 1 == names.size() ? cat(std::string(" "), last, " ") : ", ";
    out += cat("'", names[i], "'");
  }
  return out;
}

std::string plural(size_t n, const char *word) {
  return cat(n, " ", word, (n == 1 ? "" : "s"));
}

// "[3]:2:5", the way locations inside cells are written.
std::string formatWhere(const Where &w) {
  if (w.cell == 0)
    return "";
  std::string out = cat("[", w.cell, "]");
  if (w.line)
    out += cat(":", w.line);
  if (w.column)
    out += cat(":", w.column);
  return out;
}

// The C name of a function's entry point (docs/codegen.md, "C ABI").
std::string cName(const std::string &name) {
  std::string out;
  for (char c : name)
    out += c == '\''  ? std::string("_prime")
           : c == '.' ? std::string("_") // a static, `node.count`
                      : std::string(1, c);
  return out;
}

// One definition in the environment: the text of a top-level item, kept as
// the user wrote it so the environment can be parsed again with each cell.
struct Entry {
  unsigned cell = 0;
  unsigned line = 1;  // the item's first line within its cell
  std::string source; // the item, without trailing whitespace
  std::string kind;   // "let", "type", "meta", "operator", "expansion",
                      // "import", "static"
  std::string head;   // the name it was written with, if any
  std::vector<std::string> names; // what it defines, after expansion
};

// Whether `t` is a generator's frame (irgen/Generators.h), whose second
// field is the value it stands at.
bool isFrame(mlir::Type t) {
  auto r = mlir::dyn_cast_or_null<RecordType>(t);
  // A generic one's is named with its types, `up'gen<u32>`.
  return r && r.getName().split('<').first.ends_with("'gen") &&
         r.getFieldTypes().size() > 1;
}

// A type as the user writes it: a generator's frame is a `gen t`.
std::string shownType(mlir::Type t) {
  if (!t)
    return "unit";
  if (isFrame(t))
    return cat("gen ", shownType(mlir::cast<RecordType>(t).getFieldTypes()[1]));
  return sema::typeName(t);
}

// Where a stretch of the combined source came from.
struct Segment {
  uint32_t offset = 0, end = 0; // byte range in the combined source
  unsigned vline = 1;           // its first line there
  unsigned cell = 0, line = 1;  // and in its cell
  int entry = -1;               // index into the env, or -1 for the cell
};

// A function's type as Pia writes it: `(a : u8) -> (b : u8) -> u8`, or the
// result type alone for a constant.
// The states a function takes are left out: they are not its arguments.
std::string functionType(mlir::func::FuncOp fn,
                         const std::set<std::string> &states = {},
                         bool unit = false) {
  mlir::FunctionType t = fn.getFunctionType();
  std::string out = unit ? "() -> " : "";
  for (unsigned i = 0; i < t.getNumInputs(); ++i) {
    std::string name;
    // A theory's abstract function has no body, so no arguments to name.
    if (!fn.isExternal())
      if (auto nl = mlir::dyn_cast<mlir::NameLoc>(fn.getArgument(i).getLoc()))
        name = nl.getName().str();
    name = name.substr(0, name.find('#')); // a quote's renamed parameter
    if (states.count(name))
      continue;
    std::string mods;
    if (auto a = fn.getArgAttrOfType<mlir::StringAttr>(
            i, PiaDialect::getModifiersAttrName()))
      mods = cat(a.getValue().str(), " ");
    out += cat("(", (name.empty() ? std::string("_") : name), " : ", mods,
               shownType(t.getInput(i)), ") -> ");
  }
  out += t.getNumResults() ? shownType(t.getResult(0)) : "unit";
  return out;
}

// A function's type without its parameter names, for comparing two
// versions of a definition. Types are written in full, so a record whose
// fields changed gives a different shape.
std::string functionShape(mlir::func::FuncOp fn) {
  std::string out;
  llvm::raw_string_ostream os(out);
  fn.getFunctionType().print(os);
  return os.str();
}

// The C layout of a record result: each field at its natural offset.
struct Layout {
  size_t size = 0, align = 1;
};

std::optional<Layout> layoutOf(mlir::Type t) {
  if (t.isInteger(1))
    return Layout{1, 1};
  if (t.isF32())
    return Layout{4, 4};
  if (t.isF64())
    return Layout{8, 8};
  if (auto it = mlir::dyn_cast<IntType>(t)) {
    size_t bytes = it.getStorageWidth() / 8;
    return Layout{bytes, bytes};
  }
  if (auto r = mlir::dyn_cast<RecordType>(t)) {
    Layout l;
    for (mlir::Type f : r.getFieldTypes()) {
      std::optional<Layout> fl = layoutOf(f);
      if (!fl)
        return std::nullopt;
      l.size = (l.size + fl->align - 1) / fl->align * fl->align + fl->size;
      l.align = std::max(l.align, fl->align);
    }
    l.size = (l.size + l.align - 1) / l.align * l.align;
    return l;
  }
  return std::nullopt;
}

std::string formatInt(IntType it, const unsigned char *p) {
  unsigned bytes = it.getStorageWidth() / 8;
  bool isSigned = it.getLo().isNegative();
  uint64_t u = 0;
  std::memcpy(&u, p, bytes); // little endian, like every target Pia has
  if (!isSigned)
    return std::to_string(u);
  unsigned bits = bytes * 8;
  int64_t s = bits == 64
                  ? static_cast<int64_t>(u)
                  : static_cast<int64_t>(u << (64 - bits)) >> (64 - bits);
  return std::to_string(s);
}

// Formats the value of type `t` stored at `p` in C layout.
// A float's value, as the shortest literal that reads back as it.
std::string formatFloat(mlir::Type t, const unsigned char *p) {
  unsigned bits = t.isF32() ? 32 : 64;
  uint64_t u = 0;
  std::memcpy(&u, p, bits / 8); // little endian, like every target Pia has
  return sema::floatText(llvm::APFloat(t.isF32() ? llvm::APFloat::IEEEsingle()
                                                 : llvm::APFloat::IEEEdouble(),
                                       llvm::APInt(bits, u)));
}

std::string formatValue(mlir::Type t, const unsigned char *p) {
  if (t.isInteger(1))
    return *p ? "true" : "false";
  if (t.isF32() || t.isF64())
    return formatFloat(t, p);
  if (auto it = mlir::dyn_cast<IntType>(t))
    return formatInt(it, p);
  auto r = mlir::cast<RecordType>(t);
  // A generator shows the value it stands at, not its frame.
  if (isFrame(t)) {
    mlir::Type item = r.getFieldTypes()[1];
    uint32_t state = 0;
    std::memcpy(&state, p, sizeof state);
    std::optional<Layout> l = layoutOf(item);
    if (state == 0 || !l)
      return state == 0 ? "<generator, at its end>" : "<generator>";
    size_t at = (sizeof state + l->align - 1) / l->align * l->align;
    return cat("<generator, at ", formatValue(item, p + at), ">");
  }
  // A distinct type (ADR 0064) is one field named `raw#<type>`: it shows
  // as the conversion that makes it, `length 5`.
  if (r.getFieldTypes().size() == 1) {
    llvm::StringRef f = r.getFieldNames()[0].getValue();
    if (f.consume_front("raw#")) {
      mlir::Type u = r.getFieldTypes()[0];
      std::string inner = formatValue(u, p);
      bool wrap =
          inner[0] == '-' || (mlir::isa<RecordType>(u) && inner[0] != '{');
      return cat(f.str(), " ", (wrap ? cat("(", inner, ")") : inner));
    }
  }
  std::string out = "{ ";
  size_t offset = 0;
  for (size_t i = 0; i < r.getFieldTypes().size(); ++i) {
    mlir::Type f = r.getFieldTypes()[i];
    Layout fl = *layoutOf(f);
    offset = (offset + fl.align - 1) / fl.align * fl.align;
    if (i)
      out += "; ";
    out += cat(r.getFieldNames()[i].getValue().str(), " = ",
               formatValue(f, p + offset));
    offset += fl.size;
  }
  return cat(out, " }");
}

// Calls a JIT-compiled entry point that takes nothing and returns an integer,
// a float or a bool, and stores the result at `out` in C layout.
void callInto(void *fp, mlir::Type t, unsigned char *out) {
  auto store = [&](auto v) { std::memcpy(out, &v, sizeof v); };
  if (t.isInteger(1)) {
    store(reinterpret_cast<bool (*)()>(fp)());
    return;
  }
  if (t.isF32() || t.isF64()) {
    t.isF32() ? store(reinterpret_cast<float (*)()>(fp)())
              : store(reinterpret_cast<double (*)()>(fp)());
    return;
  }
  auto it = mlir::cast<IntType>(t);
  bool s = it.getLo().isNegative();
  switch (it.getStorageWidth()) {
  case 8:
    s ? store(reinterpret_cast<int8_t (*)()>(fp)())
      : store(reinterpret_cast<uint8_t (*)()>(fp)());
    break;
  case 16:
    s ? store(reinterpret_cast<int16_t (*)()>(fp)())
      : store(reinterpret_cast<uint16_t (*)()>(fp)());
    break;
  case 32:
    s ? store(reinterpret_cast<int32_t (*)()>(fp)())
      : store(reinterpret_cast<uint32_t (*)()>(fp)());
    break;
  default:
    s ? store(reinterpret_cast<int64_t (*)()>(fp)())
      : store(reinterpret_cast<uint64_t (*)()>(fp)());
    break;
  }
}

// The one scalar a record flattens to, or null if it has more than one.
mlir::Type onlyLeaf(mlir::Type t) {
  auto r = mlir::dyn_cast<RecordType>(t);
  if (!r)
    return t;
  if (r.getFieldTypes().size() != 1)
    return nullptr;
  return onlyLeaf(r.getFieldTypes()[0]);
}

// Calls a JIT-compiled C entry point that takes no arguments and returns a
// value of type `t` (null for unit), and formats the result.
std::string callAndFormat(void *fp, mlir::Type t) {
  if (!t) {
    reinterpret_cast<void (*)()>(fp)();
    return "()";
  }
  if (t.isInteger(1))
    return reinterpret_cast<bool (*)()>(fp)() ? "true" : "false";
  if (t.isF32() || t.isF64()) {
    unsigned char buf[8] = {0};
    auto store = [&](auto v) { std::memcpy(buf, &v, sizeof v); };
    t.isF32() ? store(reinterpret_cast<float (*)()>(fp)())
              : store(reinterpret_cast<double (*)()>(fp)());
    return formatFloat(t, buf);
  }
  if (auto it = mlir::dyn_cast<IntType>(t)) {
    unsigned char buf[8] = {0};
    bool s = it.getLo().isNegative();
    auto store = [&](auto v) { std::memcpy(buf, &v, sizeof v); };
    switch (it.getStorageWidth()) {
    case 8:
      s ? store(reinterpret_cast<int8_t (*)()>(fp)())
        : store(reinterpret_cast<uint8_t (*)()>(fp)());
      break;
    case 16:
      s ? store(reinterpret_cast<int16_t (*)()>(fp)())
        : store(reinterpret_cast<uint16_t (*)()>(fp)());
      break;
    case 32:
      s ? store(reinterpret_cast<int32_t (*)()>(fp)())
        : store(reinterpret_cast<uint32_t (*)()>(fp)());
      break;
    default:
      s ? store(reinterpret_cast<int64_t (*)()>(fp)())
        : store(reinterpret_cast<uint64_t (*)()>(fp)());
      break;
    }
    return formatInt(it, buf);
  }
  // Codegen flattens a record into its scalar fields (docs/codegen.md, "C
  // ABI"). One scalar, as in a one-field record such as a distinct type,
  // comes back as itself, at offset 0 of the record's C layout.
  if (mlir::Type leaf = onlyLeaf(t)) {
    unsigned char buf[8] = {0};
    callInto(fp, leaf, buf);
    return formatValue(t, buf);
  }
  // More come back through a pointer to a C struct of the fields.
  Layout l = *layoutOf(t);
  std::vector<uint64_t> storage(l.size / 8 + 1, 0);
  reinterpret_cast<void (*)(void *)>(fp)(storage.data());
  return formatValue(t,
                     reinterpret_cast<const unsigned char *>(storage.data()));
}

bool showable(mlir::Type t) { return !t || layoutOf(t).has_value(); }

// Adds `__pia_thunk_<e>` for each expression `e` that takes states: it calls
// `e`'s entry point with the states' storage, which the session registers as
// `__pia_state_<name>`, so the thunk has the signature of an expression
// that takes nothing.
mlir::LogicalResult
addThunks(mlir::ModuleOp m,
          const std::map<std::string, std::vector<std::string>> &evals) {
  mlir::MLIRContext *ctx = m.getContext();
  mlir::OpBuilder b(ctx);
  auto ptr = mlir::LLVM::LLVMPointerType::get(ctx);
  for (const auto &[eval, states] : evals) {
    auto entry = m.lookupSymbol<mlir::LLVM::LLVMFuncOp>(cName(eval));
    if (!entry)
      continue;
    mlir::LLVM::LLVMFunctionType ty = entry.getFunctionType();
    if (ty.getNumParams() < states.size())
      return mlir::failure();
    // IRGen puts the states after the parameters it was written with.
    const size_t written = ty.getNumParams() - states.size();
    for (size_t i = written; i < ty.getNumParams(); ++i)
      if (!mlir::isa<mlir::LLVM::LLVMPointerType>(ty.getParamType(i)))
        return mlir::failure();
    for (const std::string &st : states)
      if (!m.lookupSymbol(kStatePrefix + st)) {
        b.setInsertionPointToStart(m.getBody());
        build<mlir::LLVM::GlobalOp>(b, m.getLoc(), b.getI64Type(),
                                    /*isConstant=*/false,
                                    mlir::LLVM::Linkage::External,
                                    kStatePrefix + st, mlir::Attribute());
      }
    llvm::SmallVector<mlir::Type> rest(ty.getParams().begin(),
                                       ty.getParams().begin() + written);
    auto thunkTy = mlir::LLVM::LLVMFunctionType::get(ty.getReturnType(), rest);
    b.setInsertionPointToEnd(m.getBody());
    auto thunk = build<mlir::LLVM::LLVMFuncOp>(b, m.getLoc(),
                                               kThunkPrefix + eval, thunkTy);
    mlir::Block *blk = thunk.addEntryBlock(b);
    b.setInsertionPointToStart(blk);
    llvm::SmallVector<mlir::Value> args(blk->getArguments());
    for (const std::string &st : states)
      args.push_back(build<mlir::LLVM::AddressOfOp>(b, m.getLoc(), ptr,
                                                    kStatePrefix + st));
    auto call = build<mlir::LLVM::CallOp>(b, m.getLoc(), entry, args);
    forwardAttributes(entry, thunk, call);
    if (mlir::isa<mlir::LLVM::LLVMVoidType>(ty.getReturnType()))
      build<mlir::LLVM::ReturnOp>(b, m.getLoc(), mlir::ValueRange{});
    else
      build<mlir::LLVM::ReturnOp>(b, m.getLoc(), call.getResults());
  }
  return mlir::success();
}

// The names of the top-level functions that `n` refers to.
void collectRefs(const Node &n, std::set<std::string> &out) {
  if (n.kind == NodeKind::Name)
    out.insert(n.text);
  for (const NodePtr &k : n.kids)
    collectRefs(*k, out);
}

// The types and concepts `n` names, as `square` and `Shape` in a
// `box Shape` that holds a square.
void collectTypeRefs(const Node &n, std::set<std::string> &out) {
  if (n.kind == NodeKind::TypeName || n.kind == NodeKind::TypeInst)
    out.insert(n.text);
  for (const NodePtr &k : n.kids)
    collectTypeRefs(*k, out);
}

// Every name written in `n`, in whatever role: a call, a field, a type, a
// concept's requirement, and each part of a qualified name.
void collectWords(const Node &n, std::set<std::string> &out) {
  auto add = [&](llvm::StringRef text) {
    if (text.empty())
      return;
    out.insert(text.str());
    size_t from = 0;
    auto part = [](char c) {
      return std::isalnum(static_cast<unsigned char>(c)) || c == '_' ||
             c == '\'';
    };
    for (size_t i = 0; i <= text.size(); ++i)
      if (i == text.size() || !part(text[i])) {
        if (i > from)
          out.insert(text.slice(from, i).str());
        from = i + 1;
      }
  };
  add(n.text);
  add(n.flags);
  for (const NodePtr &k : n.kids)
    collectWords(*k, out);
}

// Takes the definitions `may` allows that nothing else in the program names
// out of it, and returns each with its place, for putBack. What a module
// wrote, as `imported` says, names a definition of the session's only by a
// requirement of a concept.
std::vector<std::pair<size_t, NodePtr>>
setAside(Node &tree, const std::function<bool(const Node &)> &may,
         const std::function<bool(const Node &)> &imported) {
  std::vector<bool> keep(tree.kids.size());
  std::multimap<std::string, size_t> named;
  std::vector<size_t> work;
  for (size_t i = 0; i < tree.kids.size(); ++i)
    if (may(*tree.kids[i]))
      named.emplace(tree.kids[i]->text, i);
    else
      work.push_back(i);
  while (!work.empty()) {
    size_t i = work.back();
    work.pop_back();
    if (keep[i])
      continue;
    keep[i] = true;
    const Node &item = *tree.kids[i];
    if (named.empty() || (imported(item) && !syntax::isConceptItem(item)))
      continue;
    std::set<std::string> words;
    collectWords(item, words);
    for (const std::string &w : words) {
      auto [from, to] = named.equal_range(w);
      for (auto it = from; it != to; ++it)
        work.push_back(it->second);
      named.erase(from, to);
    }
  }
  std::vector<std::pair<size_t, NodePtr>> aside;
  std::vector<NodePtr> kept;
  for (size_t i = 0; i < tree.kids.size(); ++i)
    if (keep[i])
      kept.push_back(std::move(tree.kids[i]));
    else
      aside.emplace_back(i, std::move(tree.kids[i]));
  tree.kids = std::move(kept);
  return aside;
}

void putBack(Node &tree, std::vector<std::pair<size_t, NodePtr>> aside) {
  for (auto &[i, item] : aside)
    tree.kids.insert(tree.kids.begin() + i, std::move(item));
}

const char *helpText =
    "Enter Pia code to define things or evaluate expressions, or a command:\n"
    "  :type <expr>      show an expression's type (or a definition's)\n"
    "  :proof [<name>]   show the obligations of a definition, or a summary\n"
    "  :env              list the environment's definitions\n"
    "  :source <name>    show a definition's source\n"
    "  :redef <code>     replace definitions of the same names\n"
    "  :forget <name>    remove a definition nothing else uses\n"
    "  :allow [<spec>]   accept unproved obligations in a function or at\n"
    "                    [cell]:line[:col], like piac --allow-unproved\n"
    "  :limit [<n>]      show or set the solver's resource limit per goal\n"
    "  :spawn <expr>     run an expression as a background task\n"
    "  :tasks            list the tasks and their values\n"
    "  :wait <n>         wait for task n to finish\n"
    "  :load <file>      run a file as one cell\n"
    "  :reset            empty the environment\n"
    "  :help [<topic>]   this list, or a guide to the language\n"
    "  :quit             leave\n"
    "A definition joins the environment only if everything still verifies.\n"
    "`let x : mutable T invariant p = v` is a state: it keeps its value, "
    "every\n"
    "definition keeps p, and `:redef` of it can migrate `old x`.\n"
    "While a task runs, a definition it can reach is swapped into it live: at\n"
    "once if the new body is proved against the old contract, or else "
    "together\n"
    "with its callers, at a moment when no task is running any of them.\n";

double msSince(std::chrono::steady_clock::time_point begin) {
  return std::chrono::duration<double, std::milli>(
             std::chrono::steady_clock::now() - begin)
      .count();
}

// How many of the cell's goals ProofStats::costliest keeps.
constexpr size_t kCostliest = 3;

// Adds one goal to a cell's stats. `e` is its event, with the REPL's name
// and status; `mine` says whether it belongs to the cell's own definitions.
void countGoal(ProofStats &s, const verify::Outcome &o, const Event &e,
               bool mine) {
  ++s.goals;
  s.proved += e.status == "proved";
  s.failed += e.status == "failed";
  s.unproved += e.status == "unproved";
  s.allowed += e.status == "allowed";
  s.kept += o.cached;
  bool smt = o.ms > 0 && !o.cached;
  s.smt += smt;
  if (!o.cached)
    s.cost += o.cost;
  if (mine) {
    ++s.cellGoals;
    s.cellSmt += smt;
    s.cellIntervals += o.method == "intervals";
  }
  if (!smt)
    return;
  GoalCost g;
  g.function = e.name;
  // Hidden names say nothing to the reader: an expression's goals belong to
  // no definition, and a refinement check's to the definition it replaces.
  if (g.function.rfind(kEvalPrefix, 0) == 0)
    g.function.clear();
  else if (g.function.rfind(kRefinesPrefix, 0) == 0)
    g.function = g.function.substr(std::strlen(kRefinesPrefix));
  g.claim = e.text;
  g.status = e.status;
  g.where = e.where;
  g.ms = o.ms;
  g.cost = o.cost;
  g.mine = mine;
  s.costliest.push_back(std::move(g));
}

// Keeps the slowest few of the cell's own goals and of the environment's,
// each slowest first, ties by resource count. They are kept apart because
// a slow re-proof of an old definition is a different problem from a slow
// goal just written.
void keepCostliest(ProofStats &s) {
  auto slowest = [&](bool mine) {
    std::vector<GoalCost> v;
    for (GoalCost &g : s.costliest)
      if (g.mine == mine)
        v.push_back(std::move(g));
    std::stable_sort(v.begin(), v.end(),
                     [](const GoalCost &a, const GoalCost &b) {
                       if (a.ms != b.ms)
                         return a.ms > b.ms;
                       return a.cost > b.cost;
                     });
    if (v.size() > kCostliest)
      v.resize(kCostliest);
    return v;
  };
  std::vector<GoalCost> own = slowest(true);
  std::vector<GoalCost> env = slowest(false);
  own.insert(own.end(), env.begin(), env.end());
  s.costliest = std::move(own);
}

} // namespace

// Whether a session ended while a task of it ran.
static std::atomic<bool> tasksLeft{false};

struct Session::Impl {
  Options options;
  mlir::MLIRContext ctx;
  std::vector<Entry> env;
  unsigned cells = 0;
  // The obligations of each function, from the last cell that committed.
  std::map<std::string, std::vector<Event>> proofs;
  std::map<std::string, std::string> types;  // name -> type, as shown
  std::map<std::string, std::string> shapes; // name -> type, unnamed
  // What each definition refers to, for the reach of running tasks.
  std::map<std::string, std::set<std::string>> refs;
  // The types and concepts each definition names, as `box Shape` does.
  std::map<std::string, std::set<std::string>> typeRefs;

  // Live code (ADR 0031): each definition is called through its slot, which
  // points at its newest code. Engines stay alive while a task runs code in
  // them.
  std::map<std::string, std::unique_ptr<std::atomic<void *>>> slots;
  std::map<std::string, std::unique_ptr<Gate>> gates;
  struct Installed {
    std::shared_ptr<mlir::ExecutionEngine> engine;
    // Once a newer engine took the slots over: the tasks that ran then,
    // which may still be in a call of this one's code.
    std::optional<std::set<unsigned>> inside;
  };
  std::vector<Installed> engines;
  struct Task;
  std::vector<std::unique_ptr<Task>> tasks;
  unsigned taskCount = 0;
  std::string pendingSpawn;               // the expression :spawn runs
  std::set<std::string> pendingSpawnRefs; // and what it refers to

  // Every goal the session has proved (#334), so a cell solves only goals
  // it has not proved before, whatever cell they were proved in.
  verify::ProofMemory proved;

  // The functions whose every goal is proved, from the last cell that
  // changed or removed a definition on. A cell that only adds some leaves
  // each of these proofs as good as it was, so it neither lists nor encodes
  // their goals again (#1783). Each is kept as the verifier left it, with
  // what its proofs say to codegen, beside a digest of what it was given.
  struct Known {
    std::string digest;
    mlir::OwningOpRef<mlir::func::FuncOp> fn;
    // The same as bytecode, for a fork, whose context is another. A fork has
    // only this until a cell uses the function.
    std::shared_ptr<const std::string> bytes;
    std::vector<std::pair<verify::Outcome, Where>> goals;
  };
  std::map<std::string, Known> known;
  // The digests of the other functions of those cells: what the known proofs
  // may rest on and that has no proof of its own here, or not a whole one.
  std::map<std::string, std::string> restsOn;
  // The definitions whose slots point at code that is as good as those
  // proofs, each with the engine that holds it: a cell that runs one calls
  // that code. Only code no task may run, which does not count its calls.
  std::map<std::string, std::shared_ptr<mlir::ExecutionEngine>> codeOf;

  // State (ADR 0031, "State"): each state's storage, which compiled code
  // reaches as `__pia_state_<name>`, and the states each definition takes.
  struct StateSlot {
    std::unique_ptr<uint64_t> cell = std::make_unique<uint64_t>(0);
    mlir::Type type;
  };
  std::map<std::string, StateSlot> stateSlots;
  std::map<std::string, std::vector<std::string>> stateUses;
  // The expressions of the cell being compiled that take states.
  std::map<std::string, std::vector<std::string>> pendingThunks;
  std::vector<syntax::EmbeddedBlob> resolvedEmbeds;
  std::set<std::string> pendingSpawnStates;
  std::vector<std::unique_ptr<uint64_t>> retiredStates;

  // The storage of each static's instance (ADR 0120, section 2), by its
  // symbol: the global in the engine whose cell used it first, which every
  // later cell shares.
  struct StaticSlot {
    void *at = nullptr;
    std::shared_ptr<mlir::ExecutionEngine> engine;
  };
  std::map<std::string, StaticSlot> staticSlots;
  std::vector<std::shared_ptr<mlir::ExecutionEngine>> retiredStatics;
  // Whether the expression :spawn runs uses imported modules or statics.
  bool pendingSpawnShared = false;

  // What the host may call, and the one being exported (ADR 0139).
  SharedUse sharedUse;
  std::vector<std::unique_ptr<Export>> exports;
  std::unique_ptr<Export> exporting;
  unsigned exportCount = 0;

  std::vector<Export *> allExports() const {
    std::vector<Export *> out;
    out.reserve(exports.size());
    for (const auto &e : exports)
      out.push_back(e.get());
    if (exporting)
      out.push_back(exporting.get());
    return out;
  }

  // The interfaces the session's imports read, kept so that a later cell
  // sees the ones its environment was proved against, and the compiled
  // modules behind them. Both last until :reset.
  syntax::InterfaceFiles interfaces;
  std::unique_ptr<Modules> modules = std::make_unique<Modules>();

  // The cell in progress. The mutex is for cancel, which another thread
  // calls.
  std::mutex budgetLock;
  std::unique_ptr<verify::Budget> budget;

  explicit Impl(Options o) : options(std::move(o)) {
    if (options.hostThread)
      ctx.disableMultithreading();
    irgen::loadDialects(ctx);
    codegen::loadDialects(ctx);
    static bool targets = [] {
      llvm::InitializeNativeTarget();
      llvm::InitializeNativeTargetAsmPrinter();
      return true;
    }();
    (void)targets;
  }

  // No task is running (~Session).
  ~Impl() {
    for (auto &t : tasks)
      if (t->thread.joinable())
        t->thread.join();
  }

  // ---- one attempt at the environment plus a cell ----------------------

  enum class Mode { Define, Redefine, Type, Check, Spawn };

  struct Attempt {
    std::string source;
    std::vector<Segment> segments;
    uint32_t cellOffset = 0;
    std::vector<Event> errors;
    NodePtr tree;
  };

  // The first cell before this one that names `print`, or 0. While the
  // session defines none, that is Pia.Io.Console's (syntax::importPrint).
  int usesLibraryPrint(const Attempt &a) const {
    int cell = 0;
    syntax::preorder(*a.tree, [&](const Node &n) {
      if (!cell && n.kind == NodeKind::Name && n.text == "print" &&
          n.loc.offset < a.cellOffset)
        if (const Segment *s = segmentAt(a, n.loc.offset))
          cell = static_cast<int>(s->cell);
      return true;
    });
    return cell;
  }

  Where where(const Attempt &a, unsigned vline, unsigned column) const {
    for (const Segment &s : a.segments)
      if (vline >= s.vline &&
          vline < s.vline + countLines(std::string_view(a.source).substr(
                                s.offset, s.end - s.offset)))
        return Where{s.cell, s.line + (vline - s.vline), column};
    return Where{};
  }

  Where whereOf(const Attempt &a, const std::string &loc) const {
    // "<repl>:line:col"
    size_t c = loc.rfind(':');
    if (c == std::string::npos || c == 0)
      return Where{};
    size_t l = loc.rfind(':', c - 1);
    if (l == std::string::npos)
      return Where{};
    unsigned line = std::strtoul(loc.c_str() + l + 1, nullptr, 10);
    unsigned col = std::strtoul(loc.c_str() + c + 1, nullptr, 10);
    return where(a, line, col);
  }

  const Segment *segmentAt(const Attempt &a, uint32_t offset) const {
    for (const Segment &s : a.segments)
      if (offset >= s.offset && offset < s.end)
        return &s;
    return nullptr;
  }

  void error(std::vector<Event> &out, std::string text, Where w = {}) {
    Event e;
    e.kind = Event::Kind::Error;
    e.text = std::move(text);
    e.where = w;
    out.push_back(std::move(e));
  }

  // Whether the cell has to end before its next step, with what it says. The
  // steps in between are not interrupted, but for solving.
  bool mustStop(CellResult &r) {
    verify::Budget::Stop why = budget->check();
    if (why == verify::Budget::Stop::No)
      return false;
    using Stop = verify::Budget::Stop;
    const Limits &l = options.limits;
    std::string text =
        why == Stop::Cancelled ? "cancelled"
        : why == Stop::Work    ? cat("over the limit on proof work, ", l.work)
        : why == Stop::Memory
            ? cat("over the limit on solver memory, ", l.memoryBytes, " bytes")
            : cat("over the limit on time, ", l.deadlineMs, " ms");
    r.events.clear();
    error(r.events, cat(text, "; nothing was committed"), Where{r.cell, 0, 0});
    r.ok = false;
    r.status =
        why == Stop::Cancelled ? CellStatus::Cancelled : CellStatus::OverLimit;
    return true;
  }

  void takeDiagnostics(Attempt &a, const syntax::Diagnostics &d) {
    for (const syntax::Diagnostic &x : d.errors())
      error(a.errors, x.message, where(a, x.loc.line, x.loc.column));
  }

  // Joins `entries` and `cell` into one program and parses it. A cell's
  // top-level expressions may be any expression, such as `1 + 2` after a
  // definition in the same cell, not only a metaprogram's invocation.
  Attempt parse(const std::vector<Entry> &entries, std::string_view cell,
                unsigned cellNo) {
    Attempt a;
    for (size_t i = 0; i < entries.size(); ++i) {
      Segment s;
      s.offset = a.source.size();
      s.vline = countLines(a.source) + 1;
      s.cell = entries[i].cell;
      s.line = entries[i].line;
      s.entry = static_cast<int>(i);
      a.source += entries[i].source;
      a.source += "\n";
      s.end = a.source.size();
      a.segments.push_back(s);
    }
    Segment s;
    s.offset = a.cellOffset = a.source.size();
    s.vline = countLines(a.source) + 1;
    s.cell = cellNo;
    a.source += cell;
    a.source += "\n";
    s.end = a.source.size();
    a.segments.push_back(s);

    syntax::Diagnostics d;
    a.tree = syntax::parseCells(a.source, d);
    takeDiagnostics(a, d);
    return a;
  }

  // ---- cells -------------------------------------------------------------

  struct Item {
    Entry entry;
    NodeKind kind;
    uint32_t offset;
  };

  // A cell's code. `forgotten` names what :forget is taking out.
  CellResult code(std::string_view text, Mode mode, unsigned cellNo,
                  std::vector<std::string> forgotten = {}) {
    CellResult r;
    r.cell = cellNo;
    std::vector<Entry> base = env;
    std::set<int> doomed; // entries a redefinition replaces

    Attempt a = parse(base, text, cellNo);
    if (!a.errors.empty())
      return fail(r, std::move(a.errors));

    std::vector<Item> items;
    for (size_t i = 0; i < a.tree->kids.size(); ++i) {
      const Node &k = *a.tree->kids[i];
      if (k.loc.offset < a.cellOffset)
        continue;
      uint32_t end = i + 1 < a.tree->kids.size()
                         ? a.tree->kids[i + 1]->loc.offset
                         : static_cast<uint32_t>(a.source.size());
      Item it;
      it.kind = k.kind;
      it.offset = k.loc.offset;
      it.entry.cell = cellNo;
      it.entry.line = where(a, k.loc.line, k.loc.column).line;
      it.entry.source = trimRight(
          std::string_view(a.source).substr(k.loc.offset, end - k.loc.offset));
      if (k.kind == NodeKind::LetItem) {
        it.entry.head = k.text;
        it.entry.kind = exporting                                   ? "export"
                        : k.flags.find("meta") != std::string::npos ? "meta"
                        : sema::isTypeItem(k)                       ? "type"
                        : isStateItem(k)                            ? "state"
                        : k.text.find('.') != std::string::npos     ? "static"
                                                                    : "let";
      } else if (k.kind == NodeKind::MetaOperator) {
        it.entry.head = cat("(", k.text, ")");
        it.entry.kind = "operator";
      } else if (k.kind == NodeKind::Import) {
        it.entry.head = k.text;
        it.entry.kind = "import";
      } else if (k.kind == NodeKind::ExprItem) {
        it.entry.kind = "expansion"; // until we know it is an expression
      } else {
        it.entry.kind = "item";
      }
      items.push_back(std::move(it));
    }
    // Each cell is an object of its own, so a session's cells of one would be
    // others in the next.
    for (const NodePtr &k : a.tree->kids)
      if (k->loc.offset >= a.cellOffset && syntax::cellsItem(*k) &&
          k->kids[0]->kids.empty()) {
        error(r.events,
              cat("'", k->text,
                  "' is state made of atomic cells, which a session's own "
                  "state cannot be: declare it in a module and import that, "
                  "or as a static of a generic type"),
              where(a, k->loc.line, k->loc.column));
        r.ok = false;
        return r;
      }
    // A session's own state is kept, reset and carried over as one value.
    for (const NodePtr &k : a.tree->kids)
      if (k->loc.offset >= a.cellOffset && isStateItem(*k) &&
          (sema::stateMark(*k, "per_thread") ||
           sema::stateMark(*k, "locked"))) {
        error(r.events,
              cat("'", k->text, "' is ",
                  sema::stateMark(*k, "locked") ? "@locked" : "@per_thread",
                  ", which a session's own state cannot be: "
                  "declare it in a module and import that, or as a static of "
                  "a generic type"),
              where(a, k->loc.line, k->loc.column));
        r.ok = false;
        return r;
      }
    if (items.empty() && mode != Mode::Check && mode != Mode::Type)
      return r; // only comments
    if (mode == Mode::Spawn &&
        (items.size() != 1 || items[0].kind != NodeKind::ExprItem)) {
      error(r.events, ":spawn needs one expression");
      r.ok = false;
      return r;
    }

    // The meaning of an exported contract is the host's to rely on.
    auto keepsExports = [&](const std::vector<std::string> &changed) {
      for (const Export *e : allExports())
        for (const std::string &n : changed)
          if (e->fixed.count(n)) {
            error(r.events,
                  cat("the host relies on '", n, "' in what it exported '",
                      e->name, "' with; release that first"),
                  Where{cellNo, 0, 0});
            r.ok = false;
          }
      return r.ok;
    };

    // What the cell's own definitions replace.
    for (const Item &it : items) {
      if (it.entry.head.empty())
        continue;
      int owner = ownerOf(base, it.entry.head, doomed);
      if (owner < 0) {
        if (it.entry.head == "print")
          if (int used = usesLibraryPrint(a); used > 0) {
            error(r.events,
                  cat("'print' is the library's in cell [", used,
                      "], so it cannot mean something else now; use another "
                      "name"),
                  Where{cellNo, it.entry.line, 1});
            r.ok = false;
          }
        if (mode == Mode::Redefine) {
          error(r.events, cat("there is no '", it.entry.head, "' to redefine"),
                Where{cellNo, it.entry.line, 1});
          r.ok = false;
        }
        continue;
      }
      if (it.kind == NodeKind::Import) {
        error(r.events,
              cat("'", it.entry.head, "' is already imported in cell [",
                  base[owner].cell, "]",
                  (mode == Mode::Redefine
                       ? "; to import it another way, :forget it first"
                       : "")),
              Where{cellNo, it.entry.line, 1});
        r.ok = false;
      } else if (mode != Mode::Redefine) {
        error(r.events, shadowing(it.entry.head, base[owner].cell),
              Where{cellNo, it.entry.line, 1});
        r.ok = false;
      } else if (base[owner].kind == "expansion") {
        error(r.events,
              cat("'", it.entry.head,
                  "' was generated by a metaprogram in cell [",
                  base[owner].cell, "]; redefine that instead"),
              Where{cellNo, it.entry.line, 1});
        r.ok = false;
      } else {
        doomed.insert(owner);
      }
    }
    if (!r.ok)
      return r;

    // Imports become the items their interfaces list, each placed at its
    // import (ADR 0039).
    std::vector<syntax::InterfaceArtifact> imported;
    std::set<std::string> ownStatics;
    for (const NodePtr &k : a.tree->kids)
      if (k->kind == NodeKind::LetItem && k->flags.empty() &&
          k->text.find('.') != std::string::npos)
        ownStatics.insert(k->text);
    std::set<std::string> written, brought;
    for (const NodePtr &k : a.tree->kids)
      written.insert(k->text);
    {
      syntax::Diagnostics id;
      syntax::resolveImports(*a.tree, options.interfacePaths, id, &imported, {},
                             &interfaces);
      for (const NodePtr &k : a.tree->kids)
        if (k->kind == NodeKind::LetItem && !written.count(k->text))
          brought.insert(k->text);
      takeDiagnostics(a, id);
      if (!a.errors.empty())
        return fail(r, std::move(a.errors));
    }

    // Run the metaprograms, with the definitions being replaced still in
    // place, so the old and new versions can be compared.
    syntax::Diagnostics d;
    meta::Options mo = options.meta;
    mo.live = true;
    mo.embeds = options.embeds;
    // A cell is compiled for the host, so that is the target a metaprogram
    // reads (ADR 0087).
    mo.target = [](const std::string &name) {
      return irgen::targetModelValue("", name);
    };
    // A metaprogram may call a proved function of the session, run
    // compiled in an engine of its own (ADR 0097).
    if (options.run && options.evaluate) {
      comptime::Options ct;
      ct.file = "[cell]";
      ct.source = a.source;
      ct.verify.timeoutMs = options.timeoutMs;
      ct.verify.rlimit = options.rlimit;
      ct.verify.proofMemory = &proved;
      ct.verify.jobs = options.threads;
      ct.verify.onCallingThread = options.hostThread;
      ct.verify.budget = budget.get();
      ct.meta = mo;
      mo.comptime = comptime::makeHost(std::move(ct));
    }
    if (mustStop(r))
      return r;
    meta::expand(*a.tree, d, mo);
    if (mustStop(r))
      return r;
    syntax::preorder(*a.tree, [&](const Node &) {
      ++r.stats.nodes;
      return true;
    });
    if (options.limits.nodes && r.stats.nodes > options.limits.nodes) {
      error(r.events,
            cat("over the limit on program size: ", r.stats.nodes,
                " syntax nodes, and the limit is ", options.limits.nodes,
                "; nothing was committed"),
            Where{cellNo, 0, 0});
      r.ok = false;
      r.status = CellStatus::OverLimit;
      return r;
    }
    takeDiagnostics(a, d);
    if (!a.errors.empty())
      return fail(r, std::move(a.errors));

    // `redefine` (Pia.Live) marks generated definitions as replacements.
    for (const NodePtr &k : a.tree->kids) {
      if (k->kind != NodeKind::LetItem)
        continue;
      size_t at = k->flags.find("redef");
      if (at == std::string::npos)
        continue;
      k->flags.erase(at, 5);
      while (!k->flags.empty() && k->flags.back() == ' ')
        k->flags.pop_back();
      while (!k->flags.empty() && k->flags.front() == ' ')
        k->flags.erase(0, 1);
      for (const NodePtr &o : a.tree->kids) {
        if (o.get() == k.get() || o->kind != NodeKind::LetItem ||
            o->text != k->text)
          continue;
        const Segment *s = segmentAt(a, o->loc.offset);
        if (!s || s->entry < 0 || doomed.count(s->entry))
          continue;
        if (base[s->entry].kind != "let" && base[s->entry].kind != "type" &&
            base[s->entry].kind != "meta") {
          error(r.events,
                cat("'", k->text, "' was generated by a metaprogram in cell [",
                    base[s->entry].cell, "], so 'redefine' cannot replace it"),
                where(a, k->loc.line, k->loc.column));
          r.ok = false;
          continue;
        }
        doomed.insert(s->entry);
      }
    }
    if (!r.ok)
      return r;

    // Take the replaced definitions out, keeping a copy of each.
    std::vector<std::string> replaced;
    std::map<std::string, NodePtr> oldItems;
    for (int i : doomed)
      for (const std::string &n : base[i].names)
        replaced.push_back(n);
    for (auto it = a.tree->kids.begin(); it != a.tree->kids.end();) {
      const Segment *s = segmentAt(a, (*it)->loc.offset);
      if (s && s->entry >= 0 && doomed.count(s->entry) &&
          (*it)->kind != NodeKind::ExprItem) {
        if ((*it)->kind == NodeKind::LetItem)
          oldItems[(*it)->text] = std::move(*it);
        it = a.tree->kids.erase(it);
      } else {
        ++it;
      }
    }

    if (!keepsExports(replaced))
      return r;

    std::map<int, std::vector<std::string>> envNames; // entry -> names
    std::vector<std::string> cellNames;
    std::set<uint32_t> exprOffsets;
    std::vector<std::pair<std::string, mlir::Type>> evals;
    unsigned evalCount = 0;
    for (Item &it : items)
      if (!it.entry.head.empty())
        it.entry.names = {it.entry.head};
    // The cell item a generated definition came from: the last one that
    // starts at or before its location (the expansion site).
    auto cellItemAt = [&](uint32_t offset) -> Item * {
      Item *best = nullptr;
      for (Item &it : items)
        if (it.offset <= offset)
          best = &it;
      return best;
    };
    auto fromImport = [&](const Node &k) {
      // `print` brings its module in with no import to point at.
      if (brought.count(k.text))
        return true;
      const Segment *s = segmentAt(a, k.loc.offset);
      if (s && s->entry >= 0)
        return base[s->entry].kind == "import";
      Item *it = cellItemAt(k.loc.offset);
      return it && it->kind == NodeKind::Import;
    };
    std::map<std::string, const Node *> newItems;
    for (NodePtr &k : a.tree->kids) {
      const Segment *s = segmentAt(a, k->loc.offset);
      if (k->kind == NodeKind::ExprItem && s && s->entry < 0) {
        // An expression to evaluate: wrap it in a constant.
        exprOffsets.insert(k->loc.offset);
        NodePtr let =
            syntax::makeNode(NodeKind::LetItem, k->loc,
                             cat(kEvalPrefix, cellNo, "_", ++evalCount));
        let->add(syntax::makeNode(NodeKind::Params, k->loc));
        let->add(syntax::makeNode(NodeKind::None, k->loc));
        let->add(syntax::makeNode(NodeKind::Contracts, k->loc));
        let->add(std::move(k->kids[0]));
        evals.emplace_back(let->text, mlir::Type());
        k = std::move(let);
        continue;
      }
      if (k->kind != NodeKind::LetItem || !s)
        continue;
      // What an import brought in is the module's, not the environment's.
      if (fromImport(*k))
        continue;
      if (s->entry >= 0) {
        envNames[s->entry].push_back(k->text);
        if (oldItems.count(k->text))
          newItems[k->text] = k.get();
        continue;
      }
      cellNames.push_back(k->text);
      newItems[k->text] = k.get();
      if (Item *it = cellItemAt(k->loc.offset))
        if (std::find(it->entry.names.begin(), it->entry.names.end(),
                      k->text) == it->entry.names.end())
          it->entry.names.push_back(k->text);
    }
    for (Item &it : items)
      if (it.kind == NodeKind::ExprItem && exprOffsets.count(it.offset))
        it.entry.kind = "expression";
    if (!options.evaluate && mode != Mode::Type && !evals.empty()) {
      error(r.events, "this session defines, and does not run expressions",
            Where{cellNo, 0, 0});
      r.ok = false;
      return r;
    }
    // What each older definition defines now: a metaprogram it calls may
    // generate different names than it did.
    for (size_t i = 0; i < base.size(); ++i) {
      if (doomed.count(static_cast<int>(i)))
        continue;
      std::vector<std::string> names;
      if (!base[i].head.empty())
        names.push_back(base[i].head);
      for (const std::string &n : envNames[static_cast<int>(i)])
        if (std::find(names.begin(), names.end(), n) == names.end())
          names.push_back(n);
      base[i].names = std::move(names);
    }
    for (const Item &it : items)
      for (const std::string &n : it.entry.names) {
        if (n == it.entry.head)
          continue; // checked above
        int owner = ownerOf(base, n, doomed);
        if (owner < 0)
          continue;
        if (oldItems.count(n))
          continue; // a `redefine`
        error(r.events, shadowing(n, base[owner].cell),
              Where{cellNo, it.entry.line, 1});
        r.ok = false;
      }
    if (!r.ok)
      return r;

    // Statics (ADR 0120, section 2): one of a plain type is a state from
    // here on. Each instance of a generic one, such as the default heap of a
    // type, is threaded by IRGen, and its storage is the session's.
    std::vector<std::pair<syntax::SourceLoc, std::string>> stateErrors;
    sema::ModuleState moduleState;
    moduleState.cells = sema::takeCells(*a.tree, ownStatics, stateErrors);
    moduleState.families =
        sema::rewriteStatics(*a.tree, ownStatics, stateErrors);
    for (const auto &[name, f] : moduleState.families)
      newItems.erase(name); // replaced by its initial value's function

    // State: every definition that uses one takes it as a buffer.
    std::vector<Node *> oldList;
    for (auto &[n, item] : oldItems)
      oldList.push_back(item.get());
    const std::set<std::string> reentering = syntax::mayReenter(*a.tree);
    StateUse &su = moduleState.use;
    su = rewriteState(
        *a.tree, oldList,
        [&](const Node &k) {
          const Segment *seg = segmentAt(a, k.loc.offset);
          return !seg || seg->entry < 0;
        },
        stateErrors);
    for (auto &[loc, msg] : stateErrors)
      error(a.errors, msg, where(a, loc.line, loc.column));
    if (!a.errors.empty())
      return fail(r, std::move(a.errors));
    sema::indexStates(moduleState);
    sema::addThreadedStates(*a.tree, reentering, moduleState);
    // A definition or expression that drops a value whose drop uses state
    // takes that state too, which only IRGen's first run can tell.
    auto findFootprints = [&](irgen::Options first) {
      irgen::Options::StaticFootprints found;
      mlir::ScopedDiagnosticHandler quiet(
          &ctx, [](mlir::Diagnostic &) { return mlir::success(); });
      first.collect = &found;
      first.resolvedEmbeds = nullptr;
      syntax::Diagnostics ignored;
      irgen::generate(*a.tree, kFile, ctx, ignored, first);
      found.close();
      return found;
    };
    auto isState = [&](const std::string &family) {
      auto f = moduleState.families.find(family);
      return f != moduleState.families.end() && f->second.isState;
    };
    irgen::Options irOpts;
    irOpts.embeds = options.embeds;
    // A box over a concept copies its requirements' contracts from the
    // source (ADR 0046), the combined one the tree was parsed from.
    irOpts.source = a.source;
    irOpts.resolvedEmbeds = &resolvedEmbeds;
    irOpts.checkImportsOnUse = true;
    irOpts.moduleState = &moduleState;
    if (llvm::any_of(moduleState.families,
                     [](const auto &f) { return f.second.isState; }))
      for (const auto &[symbol, reached] : findFootprints(irOpts).footprint) {
        std::vector<std::string> states;
        for (const auto &[key, instance] : reached)
          if (isState(instance.family))
            states.push_back(key);
        if (states.empty())
          continue;
        std::vector<std::string> &uses =
            su.uses[symbol.substr(0, symbol.find_first_of("(<"))];
        for (const std::string &st : states)
          if (std::find(uses.begin(), uses.end(), st) == uses.end())
            uses.push_back(st);
      }
    std::set<std::string> stateNames;
    for (const StateDecl &d : su.states) {
      stateNames.insert(d.name);
      newItems.erase(d.name); // replaced by its initial value's function
    }
    std::set<std::string> cellStates; // the states this cell defines
    for (const std::string &n : cellNames)
      if (stateNames.count(n))
        cellStates.insert(n);
    // A state a running task uses is the task's alone: nothing else may
    // read, write, replace or remove it while the task runs.
    {
      std::set<std::string> touched(cellStates.begin(), cellStates.end());
      for (auto &[name, t] : evals) {
        auto u = su.uses.find(name);
        if (u != su.uses.end())
          touched.insert(u->second.begin(), u->second.end());
      }
      for (const std::string &n : forgotten)
        touched.insert(n);
      for (const std::string &n : replaced)
        touched.insert(n);
      for (const std::string &st : touched) {
        std::string owners = tasksUsingState(st);
        if (owners.empty())
          continue;
        error(r.events,
              cat("the state '", st, "' belongs to a running task (", owners,
                  ") until it finishes; wait for it with :wait"),
              Where{cellNo, 0, 0});
        r.ok = false;
      }
      if (!r.ok)
        return r;
    }
    pendingThunks.clear();
    for (auto &[name, t] : evals) {
      auto u = su.uses.find(name);
      if (u != su.uses.end())
        pendingThunks[name] = u->second;
    }
    // The states whose new value comes from the old one.
    std::set<std::string> migrating;
    for (const StateDecl &d : su.states)
      if (d.migrates) {
        migrating.insert(d.name);
        pendingThunks[kInitPrefix + d.name] = {d.name};
      }

    // An expression, or a state's initial value, is entered from outside,
    // so it binds the instances of statics it reaches. Its thunk gives it
    // the states.
    if (!moduleState.families.empty()) {
      std::set<std::string> entries;
      for (const auto &e : evals)
        entries.insert(e.first);
      for (const std::string &st : cellStates)
        entries.insert(kInitPrefix + st);
      for (const Export *e : allExports())
        entries.insert(e->wrapper);
      for (NodePtr &k : a.tree->kids)
        if (k->kind == NodeKind::LetItem && entries.count(k->text))
          k->flags += k->flags.empty() ? "session_entry" : " session_entry";
    }

    // A module's functions may keep state, and an interface does not say
    // so, nor can two threads use one static. So a running task that uses
    // any has them all to itself, and calls of exports that use any take
    // turns.
    std::set<std::string> sharing; // the exports' functions that do
    {
      std::set<std::string> nowShared;
      std::map<std::string, std::set<std::string>> nowRefs;
      for (const NodePtr &k : a.tree->kids) {
        if (k->kind != NodeKind::LetItem || sema::isTypeItem(*k))
          continue;
        collectRefs(*k, nowRefs[k->text]);
        bool ghost = false;
        for (const char *w : {"spec", "lemma", "meta", "axiom"})
          ghost |= k->flags.find(w) != std::string::npos;
        bool reads = false;
        syntax::preorder(*k, [&](const Node &n) {
          reads |= n.kind == NodeKind::Name && n.flags == sema::kStaticRefFlag;
          return !reads;
        });
        if (!ghost && (reads || fromImport(*k)))
          nowShared.insert(k->text);
      }
      bool uses = std::any_of(items.begin(), items.end(), [](const Item &it) {
        return it.kind == NodeKind::Import;
      });
      auto reachesShared = [&](std::vector<std::string> work) {
        std::set<std::string> seen;
        bool shared = false;
        while (!work.empty()) {
          std::string n = std::move(work.back());
          work.pop_back();
          if (!seen.insert(n).second)
            continue;
          shared |= nowShared.count(n) > 0;
          if (auto it = nowRefs.find(n); it != nowRefs.end())
            work.insert(work.end(), it->second.begin(), it->second.end());
        }
        return shared;
      };
      std::vector<std::string> runs;
      runs.reserve(evals.size() + cellStates.size());
      for (const auto &e : evals)
        runs.push_back(e.first);
      for (const std::string &st : cellStates)
        runs.push_back(kInitPrefix + st);
      uses |= reachesShared(std::move(runs));
      for (const Export *e : allExports())
        if (su.uses.count(e->wrapper) || reachesShared({e->wrapper}))
          sharing.insert(e->wrapper);
      std::string owners;
      for (const auto &t : tasks)
        if (!t->done.load(std::memory_order_acquire) && t->shared)
          owners += (owners.empty() ? "task " : ", ") + std::to_string(t->id);
      if (uses && !owners.empty()) {
        error(r.events,
              cat("imported modules and statics belong to a running task (",
                  owners, ") until it finishes; wait for it with :wait"),
              Where{cellNo, 0, 0});
        r.ok = false;
        return r;
      }
      pendingSpawnShared = uses;
    }

    // While tasks run, a replaced definition they can reach must refine the
    // one they were proved against (ADR 0031): its new body is proved
    // against the old contract, as a hidden function.
    std::set<std::string> live = reachedByTasks();
    std::map<std::string, std::string> users; // name -> "task 1, 2"
    for (const std::string &n : live)
      users[n] = tasksReaching(n);
    std::vector<std::string> mustRefine;
    for (const std::string &n : replaced)
      if (live.count(n))
        mustRefine.push_back(n);
    // A concept lays out the table of every box made for it, and code a
    // task runs indexes those tables, so a concept that a running task's
    // code names does not change until the task ends (ADR 0071, section
    // 6a), even when its new requirements would still prove.
    for (const std::string &n : replaced) {
      auto o = oldItems.find(n);
      if (o == oldItems.end() || !syntax::isConceptItem(*o->second))
        continue;
      std::string using_ = tasksNamingType(n);
      if (using_.empty())
        continue;
      error(r.events,
            cat("'", n, "' is a concept that running code uses (", using_,
                "), and its requirements lay out the tables of its boxes, so "
                "it cannot change while that code runs; wait for the task "
                "with :wait"),
            Where{cellNo, 0, 0});
      r.ok = false;
    }
    for (const std::string &n : forgotten)
      if (live.count(n)) {
        error(r.events, cat("'", n, "' is in use by a running task (",
                            tasksReaching(n), "); wait for it with :wait"));
        r.ok = false;
      }
    if (!r.ok)
      return r;
    // Why a definition a task can reach does not refine its old version.
    // Each such change is swapped together with its callers, at a moment
    // when no task is running any of them.
    std::map<std::string, std::string> refinesWhy;
    for (const std::string &n : mustRefine) {
      auto o = oldItems.find(n);
      auto nw = newItems.find(n);
      if (o == oldItems.end() || nw == newItems.end() ||
          sema::isTypeItem(*o->second) || sema::isTypeItem(*nw->second)) {
        error(r.events,
              cat("'", n, "' is in use by a running task (", users[n],
                  "), and a generated definition cannot change while running "
                  "code uses it; wait for the task with :wait"),
              Where{cellNo, 0, 0});
        r.ok = false;
        continue;
      }
      if (!sameParams(*o->second, *nw->second)) {
        refinesWhy[n] = "its parameters changed";
        continue;
      }
      NodePtr check = syntax::clone(*nw->second);
      check->text = kRefinesPrefix + n;
      check->kids[2] = contractFor(*o->second, *nw->second);
      a.tree->add(std::move(check));
    }
    if (!r.ok)
      return r;

    // A cell of expressions and new functions leaves the environment as it
    // is, and every definition in it proved when it was made. So the ones the
    // cell does not reach are left out: it costs what it uses (#1783). What
    // the language itself looks up, `drop`, always stays.
    bool onlyAdds = replaced.empty() && forgotten.empty();
    bool onlyEvals =
        !evals.empty() && mode != Mode::Spawn && onlyAdds &&
        !anyTaskRunning() &&
        std::all_of(items.begin(), items.end(), [](const Item &it) {
          return it.entry.kind == "expression" && it.entry.names.empty();
        });
    bool onlyFunctions =
        mode == Mode::Define && onlyAdds && !anyTaskRunning() &&
        std::all_of(items.begin(), items.end(), [](const Item &it) {
          return it.entry.kind == "expression" ||
                 ((it.entry.kind == "let" || it.entry.kind == "export") &&
                  it.entry.names.size() == 1 && it.entry.head != "drop" &&
                  it.entry.head == it.entry.names[0]);
        });
    std::vector<std::pair<size_t, NodePtr>> aside;
    if (onlyEvals || onlyFunctions)
      aside = setAside(
          *a.tree,
          [&](const Node &k) {
            if (k.kind != NodeKind::LetItem || !k.flags.empty() ||
                sema::isTypeItem(k) || k.text == "drop" || k.text == "main" ||
                !(std::isalpha(static_cast<unsigned char>(k.text[0])) ||
                  k.text[0] == '_'))
              return false;
            const Segment *s = segmentAt(a, k.loc.offset);
            return s && s->entry >= 0 &&
                   (base[s->entry].kind == "let" ||
                    base[s->entry].kind == "export") &&
                   base[s->entry].head == k.text;
          },
          fromImport);
    // One that says a new name, if only for a parameter, has to be seen
    // beside it.
    if (!onlyEvals &&
        std::any_of(aside.begin(), aside.end(), [&](const auto &k) {
          std::set<std::string> words;
          collectWords(*k.second, words);
          return std::any_of(
              cellNames.begin(), cellNames.end(),
              [&](const std::string &n) { return words.count(n) > 0; });
        })) {
      putBack(*a.tree, std::move(aside));
      aside.clear();
    }

    // Lower the environment and the cell, capturing MLIR's own diagnostics
    // too.
    std::vector<Event> mlirErrors;
    mlir::ScopedDiagnosticHandler handler(&ctx, [&](mlir::Diagnostic &diag) {
      if (diag.getSeverity() == mlir::DiagnosticSeverity::Error)
        error(mlirErrors, diag.str(),
              whereOf(a, verify::formatLoc(diag.getLocation())));
      return mlir::success();
    });
    std::set<std::string> hiddenParams;
    mlir::OwningOpRef<mlir::ModuleOp> module;
    if (mustStop(r))
      return r;
    auto lower = [&] {
      syntax::Diagnostics gd;
      resolvedEmbeds.clear();
      // As piac does: a first run finds the instances each function reaches,
      // and the second gives it their buffers.
      irgen::Options::StaticFootprints footprints;
      hiddenParams = stateNames;
      if (!moduleState.families.empty()) {
        footprints = findFootprints(irOpts);
        irOpts.footprints = &footprints;
        for (const auto &[fn, instances] : footprints.footprint)
          for (const auto &instance : instances)
            hiddenParams.insert(instance.first);
      }
      module = irgen::generate(*a.tree, kFile, ctx, gd, irOpts);
      irOpts.footprints = nullptr;
      takeDiagnostics(a, gd);
      // A lowering's MLIR is checked here, although the JIT runs the body
      // (ADR 0065, step 2).
      if (module && a.errors.empty())
        (void)codegen::checkLowerings(*module);
      for (Event &e : mlirErrors)
        a.errors.push_back(std::move(e));
      mlirErrors.clear();
    };
    lower();
    if (!aside.empty() && (!module || !a.errors.empty())) {
      // Say what is wrong as seen with the whole environment.
      putBack(*a.tree, std::move(aside));
      aside.clear();
      a.errors.clear();
      lower();
    }
    if (!a.errors.empty()) {
      std::vector<std::string> changed = replaced;
      changed.insert(changed.end(), forgotten.begin(), forgotten.end());
      noteDependents(a, r, changed);
      return fail(r, std::move(a.errors));
    }
    if (!module) {
      error(r.events, "internal error: the generated IR does not verify");
      r.ok = false;
      return r;
    }

    if (mustStop(r))
      return r;
    std::map<std::string, mlir::func::FuncOp> fns;
    module->walk([&](mlir::func::FuncOp f) { fns[f.getSymName().str()] = f; });
    std::map<std::string, std::string> newTypes;
    std::map<std::string, mlir::Type> results;
    std::map<std::string, std::string> newShapes;
    std::set<std::string> nullary; // compiling replaces the func ops
    std::set<std::string> elsewhere; // functions whose code is a module's
    for (auto &[name, f] : fns) {
      if (f->hasAttr(PiaDialect::getImportAttrName()))
        elsewhere.insert(name);
      if (f.getFunctionType().getNumInputs() == 0)
        nullary.insert(name);
      newTypes[name] =
          functionType(f, hiddenParams, su.unitFns.count(name) > 0);
      newShapes[name] = functionShape(f);
      mlir::FunctionType t = f.getFunctionType();
      results[name] = t.getNumResults() ? t.getResult(0) : mlir::Type();
    }
    for (auto &[name, t] : evals)
      t = results[name];
    for (const StateDecl &d : su.states) {
      if (!cellStates.count(d.name))
        continue;
      mlir::Type t = results[kInitPrefix + d.name];
      if (!t || !(t.isInteger(1) || mlir::isa<IntType>(t))) {
        error(r.events,
              cat("the state '", d.name,
                  "' must be an integer or a bool, for now"),
              where(a, d.loc.line, d.loc.column));
        r.ok = false;
      }
    }
    if (!r.ok)
      return r;
    // A type that changed changes the shapes of the functions that use it,
    // whether or not they were redefined.
    for (const std::string &n : live)
      if (!refinesWhy.count(n) && shapes.count(n) && newShapes.count(n) &&
          newShapes[n] != shapes[n])
        // The same text with another shape: a type it uses was laid out
        // again, as a record's field that widened.
        refinesWhy[n] =
            types[n] == newTypes[n]
                ? cat("the layout of a type in ", types[n], " changed")
                : cat("its type changed from ", types[n], " to ", newTypes[n]);

    if (mode == Mode::Type) {
      for (auto &[name, t] : evals) {
        Event e;
        e.kind = Event::Kind::Type;
        e.text = trim(text);
        e.type = shownType(t);
        r.events.push_back(std::move(e));
      }
      return r;
    }

    // Verify everything. The environment verified before, so whatever fails
    // now comes from this cell, or from a definition it replaced.
    std::set<std::string> mine(cellNames.begin(), cellNames.end());
    for (auto &[name, t] : evals)
      mine.insert(name);
    verify::Options vo;
    vo.timeoutMs = options.timeoutMs;
    vo.rlimit = options.rlimit;
    vo.proofMemory = &proved;
    // The resource counts are free to keep, and say which goals cost most.
    vo.reportCost = true;
    vo.jobs = options.threads;
    vo.onCallingThread = options.hostThread;
    vo.budget = budget.get();
    std::map<std::string, std::string> digests = digestFunctions(*module);
    std::set<std::string> skip =
        onlyAdds ? useKnown(*module, digests) : std::set<std::string>();
    vo.known = &skip;
    verify::Stats vst;
    auto verifyBegin = std::chrono::steady_clock::now();
    std::vector<verify::Outcome> outcomes =
        verify::verifyModule(*module, vo, &vst);
    // Stopped, the outcomes are not the whole answer.
    if (mustStop(r))
      return r;
    size_t fresh = outcomes.size();
    std::vector<Where> knownAt;
    for (const std::string &n : skip)
      for (const auto &[o, at] : known[n].goals) {
        outcomes.push_back(o);
        knownAt.push_back(at);
      }
    // Which facts rest on trusted items, so the JIT leaves them out as
    // piac does by default (ADR 0098, section 2).
    verify::classifyTrust(*module, outcomes);
    r.stats.verified = true;
    r.stats.verifyMs = msSince(verifyBegin);
    r.stats.solveMs = vst.solveMs;
    r.stats.threads = vst.threads;
    for (Event &e : mlirErrors)
      a.errors.push_back(std::move(e));
    mlirErrors.clear();
    if (!a.errors.empty())
      return fail(r, std::move(a.errors));

    std::map<std::string, std::vector<Event>> proofs;
    size_t bad = 0, unproved = 0;
    bool outOfBudget = false; // a goal the solver's limit stopped
    std::vector<Event> proofEvents;
    for (size_t i = 0; i < outcomes.size(); ++i) {
      const verify::Outcome &o = outcomes[i];
      Event e;
      e.kind = Event::Kind::Proof;
      e.name = o.function;
      e.text = o.claim;
      e.method = o.method;
      e.where = i < fresh ? whereOf(a, o.where) : knownAt[i - fresh];
      for (const verify::ModelValue &v : o.counterexample)
        e.counterexample.emplace_back(v.name, v.value);
      e.folded = o.folded;
      bool refinement = o.function.rfind(kRefinesPrefix, 0) == 0;
      if (o.function.rfind(kInitPrefix, 0) == 0)
        e.name = o.function.substr(std::strlen(kInitPrefix));
      switch (o.status) {
      case verify::Status::Proved:
        e.status = "proved";
        break;
      case verify::Status::Failed:
        e.status = "failed";
        break;
      case verify::Status::Skipped:
        e.status = allowed(e) ? "allowed" : "unproved";
        break;
      }
      countGoal(r.stats, o, e, mine.count(e.name) > 0);
      if (refinement) {
        std::string n = o.function.substr(std::strlen(kRefinesPrefix));
        if ((e.status == "failed" || e.status == "unproved") &&
            !refinesWhy.count(n))
          refinesWhy[n] =
              cat("the new body does not meet the old contract: ", e.text,
                  " (the old contract at ", formatWhere(e.where), ")");
        continue;
      }
      bad += e.status == "failed";
      outOfBudget |=
          e.status == "failed" && options.rlimit && o.cost >= options.rlimit;
      unproved += e.status == "unproved";
      proofs[e.name].push_back(e);
      if (mine.count(e.name) || (e.status != "proved" && e.status != "allowed"))
        proofEvents.push_back(std::move(e));
    }
    keepCostliest(r.stats);
    for (Event &e : proofEvents) {
      if (e.name.rfind(kEvalPrefix, 0) == 0)
        e.name.clear();
      r.events.push_back(std::move(e));
    }
    if (bad || unproved) {
      r.ok = false;
      std::string msg;
      if (bad)
        msg = cat(plural(bad, "obligation"), " failed");
      if (unproved)
        msg += cat(std::string(bad ? ", and " : ""),
                   plural(unproved, "obligation"),
                   " not proved (accept specific ones with :allow)");
      if (!replaced.empty())
        msg += "; the redefinition is not committed";
      else
        msg += "; nothing was committed";
      if (outOfBudget)
        msg += cat(" (a goal used up the solver's limit of ", options.rlimit,
                   "; raise it with :limit <n>)");
      error(r.events, msg, Where{cellNo, 0, 0});
      return r;
    }
    // From here on the cell may run code or change what exports share. A call
    // of one that uses any of it waits, and new code is compiled first where
    // that is all there is to do.
    std::unique_lock<std::recursive_mutex> turn(sharedUse.lock,
                                                std::defer_lock);
    auto takeTurn = [&] {
      if (turn.owns_lock())
        return true;
      turn.lock();
      if (!sharedUse.calls)
        return true;
      error(r.events,
            "an exported function cannot submit a cell to its own "
            "session",
            Where{cellNo, 0, 0});
      r.ok = false;
      return false;
    };
    bool runs = !evals.empty() || !cellStates.empty() ||
                resetStatics(replaced, /*look=*/true) ||
                std::any_of(items.begin(), items.end(), [](const Item &it) {
                  return it.kind == NodeKind::Import;
                });
    if (runs && !allExports().empty() && !takeTurn())
      return r;
    if (options.run && !imported.empty()) {
      std::vector<std::string> notes;
      std::string why = modules->load(options.moduleObjects, imported, notes);
      for (std::string &n : notes) {
        Event e;
        e.kind = Event::Kind::Info;
        e.text = std::move(n);
        r.events.push_back(std::move(e));
      }
      if (!why.empty()) {
        error(r.events, why, Where{cellNo, 0, 0});
        r.ok = false;
        return r;
      }
    }

    // The definitions to swap together: those that do not refine their old
    // versions, and every definition that calls one of them, in its old
    // version or its new one. Their callers outside the set rely only on
    // contracts that did not change.
    std::map<std::string, std::set<std::string>> newRefs;
    for (const NodePtr &k : a.tree->kids)
      if (k->kind == NodeKind::LetItem && !internalName(k->text))
        collectRefs(*k, newRefs[k->text]);
    std::set<std::string> quiet;
    for (const auto &[n, why] : refinesWhy)
      quiet.insert(n);
    for (const std::string &m : live)
      for (const auto &entry : refinesWhy) {
        const std::string &n = entry.first;
        if (m == n)
          continue;
        auto calls =
            [&](const std::map<std::string, std::set<std::string>> &rs) {
              auto it = rs.find(m);
              return it != rs.end() && it->second.count(n);
            };
        if (calls(refs) || calls(newRefs))
          quiet.insert(m);
      }

    std::set<std::string> defs;
    for (const auto &[name, t] : newTypes)
      if (!internalName(name) && !elsewhere.count(name))
        defs.insert(name);
    std::shared_ptr<mlir::ExecutionEngine> engine;
    if (!quiet.empty() && resetStatics(replaced, /*look=*/true)) {
      error(r.events,
            cat("this changes a type that a static, such as its default heap, "
                "is kept for, while running code uses what it replaces; wait "
                "for the task with :wait"),
            Where{cellNo, 0, 0});
      r.ok = false;
      return r;
    }
    if (!quiet.empty()) {
      engine =
          options.run ? compile(*module, defs, r, mlirErrors, true) : nullptr;
      std::vector<std::string> busy;
      if (!engine || !install(engine, defs, quiet, busy, true)) {
        std::vector<std::string> changed, callers;
        std::string why;
        for (const auto &[n, w] : refinesWhy) {
          changed.push_back(n);
          why += (why.empty() ? "" : "; ") +
                 (refinesWhy.size() > 1 ? cat(n, ": ") : std::string()) + w;
        }
        for (const std::string &q : quiet)
          if (!refinesWhy.count(q))
            callers.push_back(q);
        std::set<std::string> ts;
        for (const std::string &q : quiet)
          ts.insert(users[q]);
        std::string tasksList;
        for (const std::string &t : ts)
          tasksList += (tasksList.empty() ? "" : ", ") + t;
        std::string msg = cat(joinNames(changed, "and"),
                              " no longer refines what running code was proved "
                              "against (",
                              why, "), so it can only be swapped");
        if (!callers.empty())
          msg += cat(" together with ", joinNames(callers, "and"), ", which ",
                     (callers.size() > 1 ? "call" : "calls"), " it,");
        msg += " at a moment when no task is running any of them";
        if (!engine)
          msg += ", and the new code cannot be compiled";
        else
          msg +=
              cat(", but ", tasksList, " stayed inside ",
                  (busy.empty() ? std::string("them") : joinNames(busy, "and")),
                  " for ", options.quiesceMs, " ms");
        msg += "; nothing was committed (wait for the task with :wait)";
        error(r.events, msg, Where{cellNo, 0, 0});
        r.ok = false;
        return r;
      }
    }

    // The exports' new code, compiled before anything is committed.
    std::vector<NewVersion> versions;
    if (!onlyEvals && options.run && !allExports().empty()) {
      auto unreached = [&](const std::string &n) {
        return std::any_of(aside.begin(), aside.end(),
                           [&](const auto &k) { return k.second->text == n; });
      };
      auto before = staticSlots;
      bool reset = resetStatics(replaced, /*look=*/true);
      resetStatics(replaced);
      for (const std::string &st : cellStates)
        (void)stateSlots[st]; // its storage, which the code names
      if (!compileExports(*module, su.uses, sharing, reset, unreached, versions,
                          r, mlirErrors) ||
          (!turn.owns_lock() &&
           std::any_of(versions.begin(), versions.end(),
                       [](const NewVersion &f) {
                         return f.version->shared || f.of->usesShared();
                       }) &&
           !takeTurn())) {
        restoreStatics(before);
        r.ok = false;
        return r;
      }
    }

    // Commit the definitions; the expressions are not kept. With nothing
    // but expressions there is nothing to commit.
    if (!onlyAdds)
      forgetProofs();
    keepKnown(*module, digests, outcomes, fresh, a);
    if (!onlyEvals) {
      // What was left out is as it was.
      if (!aside.empty()) {
        putBack(*a.tree, std::move(aside));
        proofs.insert(this->proofs.begin(), this->proofs.end());
        newTypes.insert(types.begin(), types.end());
        newShapes.insert(shapes.begin(), shapes.end());
      }
      for (NewVersion &f : versions) {
        f.of->publish(std::move(f.version));
        f.of->ir = std::move(f.ir);
        f.of->signature = std::move(f.signature);
      }
      resetStatics(replaced);
      resetStatics(forgotten);
      std::vector<Entry> kept;
      for (size_t i = 0; i < base.size(); ++i)
        if (!doomed.count(static_cast<int>(i)))
          kept.push_back(base[i]);
      // A state that keeps its value keeps the proofs of its initial value.
      for (const std::string &st : stateNames)
        if (!cellStates.count(st) && this->proofs.count(st))
          proofs[st] = this->proofs[st];
      commit(kept, items, proofs, newTypes, *a.tree);
      shapes.clear();
      for (auto &[name, sh] : newShapes)
        if (!internalName(name))
          shapes[name] = sh;
      stateUses.clear();
      for (auto &[name, u] : su.uses)
        if (!internalName(name))
          stateUses[name] = u;
    }
    for (auto it = stateSlots.begin(); it != stateSlots.end();)
      if (!stateNames.count(it->first)) {
        // Code may still name the old cell, so it is kept, not freed.
        retiredStates.push_back(std::move(it->second.cell));
        it = stateSlots.erase(it);
      } else {
        ++it;
      }
    std::map<std::string, mlir::Type> oldStateTypes;
    for (const std::string &st : cellStates) {
      auto was = stateSlots.find(st);
      if (was != stateSlots.end() && was->second.type)
        oldStateTypes[st] = was->second.type;
      stateSlots[st].type = results[kInitPrefix + st];
    }
    pendingSpawnStates.clear();
    for (auto &[name, u] : pendingThunks)
      if (name.rfind(kEvalPrefix, 0) == 0)
        pendingSpawnStates.insert(u.begin(), u.end());

    std::string quietList =
        joinNames(std::vector<std::string>(quiet.begin(), quiet.end()), "or");
    auto swapText = [&](const std::string &n) {
      std::string t = cat("swapped into running ", users[n]);
      if (quiet.count(n))
        t += cat(" at a moment when no task was running ", quietList);
      return t;
    };
    auto finish =
        [&](const std::vector<std::pair<std::string, mlir::Type>> &toRun,
            bool spawn) {
          if (!engine) {
            // Code a task may run counts its calls, so a later swap can wait
            // for the task to leave what it changes.
            // Without tasks nothing else can call into this engine: a later
            // cell compiles what it reaches again.
            bool live = spawn || anyTaskRunning();
            std::set<std::string> roots;
            for (const auto &[name, t] : toRun)
              roots.insert(cName(name));
            for (const std::string &st : cellStates)
              roots.insert(cName(kInitPrefix + st));
            engine = compile(*module, defs, r, mlirErrors, live,
                             live ? nullptr : &roots);
            std::vector<std::string> busy;
            if (!engine)
              return;
            install(engine, defs, {}, busy, live);
          }
          // A state this cell defines starts at its initial value.
          for (const std::string &st : cellStates) {
            llvm::Expected<void *> fp = engine->lookup(
                migrating.count(st)
                    ? kThunkPrefix + std::string(kInitPrefix) + st
                    : cName(kInitPrefix + st));
            if (!fp) {
              error(r.events, cat("JIT: ", llvm::toString(fp.takeError())));
              r.ok = false;
              continue;
            }
            StateSlot &slot = stateSlots[st];
            uint64_t v = 0; // a migration reads the old value from the cell
            callInto(*fp, slot.type, reinterpret_cast<unsigned char *>(&v));
            *slot.cell = v;
            for (Event &e : r.events)
              if ((e.kind == Event::Kind::Defined ||
                   e.kind == Event::Kind::Redefined) &&
                  e.name == st)
                e.value = formatValue(
                    slot.type,
                    reinterpret_cast<const unsigned char *>(slot.cell.get()));
          }
          auto runBegin = std::chrono::steady_clock::now();
          execute(engine, toRun, r, spawn);
          r.stats.runMs += msSince(runBegin);
        };
    if (mode == Mode::Check) {
      if (options.run && anyTaskRunning() && (!forgotten.empty() || engine))
        finish({}, false);
      return r;
    }
    std::vector<std::pair<std::string, mlir::Type>> toRun;
    for (const Item &it : items) {
      if (it.entry.kind == "expression")
        continue;
      for (const std::string &n : it.entry.names) {
        if (!types.count(n))
          continue; // a type, metaprogram or operator
        // A name with `#` is one a metaprogram generated, which no source
        // can write, such as a distinct type's conversions `length#of`.
        if (n.find('#') != std::string::npos)
          continue;
        Event e;
        bool redefined =
            std::find(replaced.begin(), replaced.end(), n) != replaced.end();
        e.kind = redefined ? Event::Kind::Redefined : Event::Kind::Defined;
        e.name = n;
        e.type = types[n];
        if (redefined && live.count(n))
          e.text = swapText(n);
        r.events.push_back(std::move(e));
        if (options.evaluate && nullary.count(n) && results[n] &&
            showable(results[n]))
          toRun.emplace_back(n, results[n]);
      }
      if (it.entry.kind == "state") {
        Event e;
        e.kind = std::find(replaced.begin(), replaced.end(), it.entry.head) !=
                         replaced.end()
                     ? Event::Kind::Redefined
                     : Event::Kind::Defined;
        e.name = it.entry.head;
        e.type =
            cat("mutable ", sema::typeName(stateSlots[it.entry.head].type));
        auto was = oldStateTypes.find(it.entry.head);
        if (migrating.count(it.entry.head) && was != oldStateTypes.end())
          e.text = cat("migrated from mutable ", sema::typeName(was->second));
        r.events.push_back(std::move(e));
      }
      if (it.entry.kind == "type" || it.entry.kind == "meta" ||
          it.entry.kind == "operator" || it.entry.kind == "import" ||
          it.entry.kind == "static") {
        Event e;
        e.kind = std::find(replaced.begin(), replaced.end(), it.entry.head) !=
                         replaced.end()
                     ? Event::Kind::Redefined
                     : Event::Kind::Defined;
        e.name = it.entry.head;
        e.type = it.entry.kind;
        if (e.kind == Event::Kind::Redefined && !quiet.empty())
          e.text = cat("swapped into running ", users[*quiet.begin()],
                       " at a moment when no task was running ", quietList);
        r.events.push_back(std::move(e));
      }
    }
    // Definitions a `redefine` replaced in an older cell's expansion.
    for (const std::string &n : replaced) {
      bool shown = false;
      for (const Event &e : r.events)
        if (e.name == n && (e.kind == Event::Kind::Redefined))
          shown = true;
      if (shown || !types.count(n) || n.find('#') != std::string::npos)
        continue;
      Event e;
      e.kind = Event::Kind::Redefined;
      e.name = n;
      e.type = types[n];
      if (live.count(n))
        e.text = swapText(n);
      r.events.push_back(std::move(e));
    }
    for (auto &[name, t] : evals) {
      if (!showable(t)) {
        error(r.events, cat("values of type ", sema::typeName(t),
                            " cannot be shown yet"));
        r.ok = false;
        continue;
      }
      toRun.emplace_back(name, t);
    }
    bool swap = !replaced.empty() && !live.empty();
    if (!options.run ||
        (toRun.empty() && !swap && !engine && cellStates.empty()))
      return r;
    finish(toRun, mode == Mode::Spawn);
    return r;
  }

  // ---- compiling and running ---------------------------------------------

  // Compiles the verified module into a new JIT engine whose calls between
  // `defs` go through their slots and gates. With `roots`, the engine holds
  // only what those symbols reach and an earlier cell did not compile. Null
  // if it cannot be compiled.
  std::shared_ptr<mlir::ExecutionEngine>
  compile(mlir::ModuleOp module, const std::set<std::string> &defs,
          CellResult &r, std::vector<Event> &mlirErrors, bool gated,
          const std::set<std::string> *roots = nullptr) {
    bool lowered = lowerForJit(module, /*redefinable=*/true);
    if (lowered && roots) {
      for (const auto &entry : codeOf)
        if (auto f = module.lookupSymbol<mlir::LLVM::LLVMFuncOp>(
                kInternalPrefix + entry.first);
            f && !f.isExternal()) {
          f.getBody().dropAllReferences();
          f.getBody().getBlocks().clear();
          f.setLinkage(mlir::LLVM::Linkage::External);
        }
      keepReachable(module, *roots);
    }
    if (!lowered || mlir::failed(callThroughSlots(module, defs, gated)) ||
        mlir::failed(addThunks(module, pendingThunks))) {
      for (Event &e : mlirErrors)
        r.events.push_back(std::move(e));
      error(r.events, "this cannot be compiled yet, so it was not run");
      r.ok = false;
      return nullptr;
    }
    return link(module, defs, r);
  }

  // To the LLVM dialect. A `redefinable` module's functions may be defined
  // again by a later cell.
  bool lowerForJit(mlir::ModuleOp module, bool redefinable = false) {
    codegen::resolveFacts(module);
    codegen::eraseContracts(module);
    return mlir::succeeded(codegen::lowerToCore(module)) &&
           mlir::succeeded(codegen::lowerToLLVM(
               module, /*exportsOnly=*/false, /*optLevel=*/3,
               /*vectorBits=*/0, /*maskedBits=*/0, /*debugInfo=*/false,
               redefinable));
  }

  // The engine of a module in the LLVM dialect, with the session's slots,
  // states, statics and imported modules. Null if there is none, which `r`
  // explains.
  std::shared_ptr<mlir::ExecutionEngine> link(mlir::ModuleOp module,
                                              const std::set<std::string> &defs,
                                              CellResult &r) {
    for (const std::string &n : defs)
      if (auto f =
              module.lookupSymbol<mlir::LLVM::LLVMFuncOp>(kInternalPrefix + n))
        r.stats.compiled += !f.isExternal();
    // The instances of statics the cell uses: the session's, a loaded
    // module's, or new ones, which start in this engine.
    std::map<std::string, void *> external;
    std::vector<std::string> newStatics;
    for (auto g : module.getOps<mlir::LLVM::GlobalOp>()) {
      std::string name = g.getName().str();
      if (name.rfind(kStaticPrefix, 0) != 0)
        continue;
      g.setLinkage(mlir::LLVM::Linkage::External);
      void *at = modules->find(name);
      if (auto s = staticSlots.find(name); s != staticSlots.end())
        at = s->second.at;
      if (!at) {
        newStatics.push_back(name);
        continue;
      }
      g.removeValueAttr();
      g.getInitializerRegion().getBlocks().clear();
      external[name] = at;
    }
    // What the cell takes from imported modules: their code, and data they
    // show, such as an embed.
    for (mlir::Operation &op : *module.getBody()) {
      std::string name;
      if (auto f = mlir::dyn_cast<mlir::LLVM::LLVMFuncOp>(op)) {
        if (f.isExternal())
          name = f.getName().str();
      } else if (auto g = mlir::dyn_cast<mlir::LLVM::GlobalOp>(op)) {
        if (!g.getValueOrNull() && g.getInitializerRegion().empty())
          name = g.getName().str();
      }
      if (name.find('$') == std::string::npos || external.count(name))
        continue; // only a module's link symbols have one
      external[name] = modules->find(name);
      if (external[name])
        continue;
      error(r.events, cat("no loaded module defines '", name, "'"));
      r.ok = false;
      return nullptr;
    }
    // The routines of the threads' slots.
    for (llvm::StringRef routine : codegen::kThreadSlotRoutines) {
      auto f = module.lookupSymbol<mlir::LLVM::LLVMFuncOp>(routine);
      bool finds = routine == codegen::kThreadSlotRoutines[0] &&
                   module.lookupSymbol(codegen::kMyThreadSlot);
      if (finds || (f && f.isExternal()))
        external[routine.str()] = modules->routine(routine.str());
    }
    // The engine compile-time calls run in too (ADR 0097).
    std::string jitError;
    std::unique_ptr<mlir::ExecutionEngine> created =
        comptime::hostEngine(module, resolvedEmbeds, jitError);
    if (!created) {
      error(r.events, jitError);
      r.ok = false;
      return nullptr;
    }
    std::shared_ptr<mlir::ExecutionEngine> engine = std::move(created);
    for (const std::string &n : defs) {
      if (!slots.count(n))
        slots[n] = std::make_unique<std::atomic<void *>>(nullptr);
      if (!gates.count(n))
        gates[n] = std::make_unique<Gate>();
    }
    engine->registerSymbols([&](llvm::orc::MangleAndInterner interner) {
      llvm::orc::SymbolMap map;
      auto add = [&](const std::string &name, void *p) {
        map[interner(name)] = {llvm::orc::ExecutorAddr::fromPtr(p),
                               llvm::JITSymbolFlags::Exported};
      };
      for (const auto &[n, slot] : slots)
        add(kSlotPrefix + n, slot.get());
      for (const auto &entry : codeOf)
        if (auto f = module.lookupSymbol<mlir::LLVM::LLVMFuncOp>(
                kInternalPrefix + entry.first);
            f && f.isExternal())
          add(kInternalPrefix + entry.first, slots[entry.first]->load());
      for (const auto &[n, gate] : gates)
        add(kGatePrefix + n, gate.get());
      for (const auto &[n, st] : stateSlots)
        add(kStatePrefix + n, st.cell.get());
      for (const auto &[n, at] : external)
        add(n, at);
      add(kWait, reinterpret_cast<void *>(&piaReplWait));
      return map;
    });
    engine->initialize();
    for (const std::string &n : newStatics) {
      llvm::Expected<void *> at = engine->lookup(n);
      std::string why = at ? modules->share(n, *at)
                           : cat("JIT: ", llvm::toString(at.takeError()));
      if (!why.empty()) {
        error(r.events, why);
        r.ok = false;
        return nullptr;
      }
      staticSlots[n] = {*at, engine};
    }
    return engine;
  }

  // ---- proofs that stand (#1783) ------------------------------------------

  // A function the verifier proves by itself: not an import, an axiom, or a
  // part of a generic's one proof.
  static bool provedAlone(mlir::func::FuncOp f) {
    if (f.isExternal() || internalName(f.getSymName().str()))
      return false;
    for (const char *attr :
         {"pia.extern", "pia.proxy", "pia.spec_from", "pia.witness_of",
          "pia.proved_by", "pia.generic_imported", "pia.generic_proof",
          "pia.stand_in_of", "pia.certified", "pia.cost_name", "pia.lean"})
      if (f->hasAttr(attr))
        return false;
    return !f->hasAttr(PiaDialect::getAxiomAttrName()) &&
           !f->hasAttr(PiaDialect::getImportAttrName());
  }

  static std::map<std::string, std::string>
  digestFunctions(mlir::ModuleOp module) {
    std::map<std::string, std::string> out;
    for (auto f : module.getOps<mlir::func::FuncOp>())
      out[f.getSymName().str()] = digest(f);
    return out;
  }

  bool read(Known &k) {
    mlir::Block block;
    llvm::MemoryBufferRef bytes(*k.bytes, "known");
    // Not verified on its own: what it calls is in the cell's module.
    mlir::ParserConfig config(&ctx, /*verifyAfterParse=*/false);
    if (mlir::failed(mlir::readBytecodeFile(bytes, &block, config)) ||
        block.empty())
      return false;
    mlir::Operation *f = &block.front();
    f->remove();
    k.fn = mlir::cast<mlir::func::FuncOp>(f);
    return true;
  }

  void forgetProofs() {
    known.clear();
    restsOn.clear();
    codeOf.clear();
  }

  // Puts the known functions in the place of the same ones in `module`, and
  // returns their names. None are known once one of them reads otherwise, as
  // when a cell adds a `drop` for a type that they use: then what the others
  // rest on may have changed too.
  std::set<std::string>
  useKnown(mlir::ModuleOp module,
           const std::map<std::string, std::string> &digests) {
    for (const auto &[n, d] : digests) {
      auto k = known.find(n);
      auto o = restsOn.find(n);
      if ((k != known.end() && k->second.digest != d) ||
          (o != restsOn.end() && o->second != d)) {
        forgetProofs();
        break;
      }
    }
    std::set<std::string> out;
    for (auto f :
         llvm::make_early_inc_range(module.getOps<mlir::func::FuncOp>())) {
      auto it = known.find(f.getSymName().str());
      if (it == known.end())
        continue;
      if (!it->second.fn && !read(it->second))
        continue;
      mlir::OpBuilder(f).clone(*it->second.fn->getOperation());
      f.erase();
      out.insert(it->first);
    }
    return out;
  }

  // Keeps the functions of a cell that is committed whose goals, the first
  // `fresh` of `outcomes`, are all proved.
  void keepKnown(mlir::ModuleOp module,
                 const std::map<std::string, std::string> &digests,
                 const std::vector<verify::Outcome> &outcomes, size_t fresh,
                 const Attempt &a) {
    std::map<std::string, std::vector<size_t>> goals;
    std::set<std::string> open;
    for (size_t i = 0; i < fresh; ++i) {
      goals[outcomes[i].function].push_back(i);
      if (outcomes[i].status != verify::Status::Proved)
        open.insert(outcomes[i].function);
    }
    for (auto f : module.getOps<mlir::func::FuncOp>()) {
      std::string n = f.getSymName().str();
      auto d = digests.find(n);
      if (d == digests.end() || known.count(n))
        continue;
      if (open.count(n) || !provedAlone(f)) {
        restsOn[n] = d->second;
        continue;
      }
      restsOn.erase(n);
      Known k;
      k.digest = d->second;
      k.fn = f.clone();
      for (size_t i : goals[n]) {
        verify::Outcome o = outcomes[i];
        k.goals.emplace_back(o, whereOf(a, o.where));
        k.goals.back().first.cached = true;
        k.goals.back().first.ms = 0;
      }
      known.emplace(n, std::move(k));
    }
  }

  // ---- forks (ADR 0139, section 5) ----------------------------------------

  // Makes this new session a copy of `from`, which nothing else is using. Its
  // code is not copied: a cell compiles what it needs, and links the modules
  // it imports.
  void copyFrom(Impl &from) {
    for (const Entry &e : from.env)
      if (e.kind != "export")
        env.push_back(e);
    cells = from.cells;
    proofs = from.proofs;
    types = from.types;
    shapes = from.shapes;
    refs = from.refs;
    typeRefs = from.typeRefs;
    stateUses = from.stateUses;
    interfaces = from.interfaces;
    proved.copyFrom(from.proved);
    restsOn = from.restsOn;
    for (auto &[n, k] : from.known) {
      if (!k.bytes) {
        std::string text;
        llvm::raw_string_ostream os(text);
        if (mlir::failed(mlir::writeBytecodeToFile(k.fn->getOperation(), os)))
          continue;
        k.bytes = std::make_shared<const std::string>(std::move(os.str()));
      }
      known.emplace(n, Known{k.digest, {}, k.bytes, k.goals});
    }
    // A call of an export may be changing a state.
    std::lock_guard<std::recursive_mutex> turn(from.sharedUse.lock);
    for (const auto &[n, slot] : from.stateSlots) {
      if (!slot.type)
        continue; // of a cell that was refused
      *stateSlots[n].cell = *slot.cell;
      if (auto t = mlir::dyn_cast<IntType>(slot.type))
        stateSlots[n].type = IntType::get(&ctx, t.getLo(), t.getHi());
      else
        stateSlots[n].type = mlir::IntegerType::get(&ctx, 1);
    }
  }

  // ---- exports (ADR 0139, section 4) --------------------------------------

  struct NewVersion {
    Export *of;
    std::unique_ptr<Export::Version> version;
    std::string ir, signature;
  };

  // What the types and contract of a declaration rest on: the definitions
  // they name, and the ones those name.
  std::set<std::string> meaningOf(const Node &item) const {
    std::set<std::string> out, named;
    for (size_t i = 0; i < 3; ++i) {
      collectRefs(*item.kids[i], named);
      collectTypeRefs(*item.kids[i], named);
    }
    std::vector<std::string> work(named.begin(), named.end());
    while (!work.empty()) {
      std::string n = std::move(work.back());
      work.pop_back();
      if (!out.insert(n).second)
        continue;
      for (const auto *uses : {&refs, &typeRefs})
        if (auto it = uses->find(n); it != uses->end())
          work.insert(work.end(), it->second.begin(), it->second.end());
    }
    return out;
  }

  // Replaces the name of each wrapper in a message.
  void nameExports(std::string &text) const {
    for (size_t at = text.find(kExportPrefix); at != std::string::npos;
         at = text.find(kExportPrefix, at + 1)) {
      size_t end = at + std::strlen(kExportPrefix);
      while (end < text.size() &&
             std::isdigit(static_cast<unsigned char>(text[end])))
        ++end;
      for (const Export *e : allExports())
        if (text.compare(at, end - at, e->wrapper) == 0) {
          text.replace(at, end - at, cat(e->name, " as exported"));
          break;
        }
    }
  }
  void nameExports(CellResult &r) const {
    for (Event &e : r.events)
      for (std::string *s : {&e.name, &e.text})
        nameExports(*s);
  }

  // Undoes what a cell that is refused after all did to the statics.
  void restoreStatics(const std::map<std::string, StaticSlot> &before) {
    for (const auto &[n, s] : staticSlots)
      if (auto it = before.find(n); it == before.end() || it->second.at != s.at)
        modules->unshare(n);
    for (const auto &[n, s] : before)
      if (auto it = staticSlots.find(n);
          it == staticSlots.end() || it->second.at != s.at)
        (void)modules->share(n, s.at);
    staticSlots = before;
  }

  // Puts `declaration`, a definition up to its `=`, in the environment as a
  // function that calls the definition it names, and compiles it.
  CellResult exportFunction(std::string_view declaration, unsigned cellNo,
                            void *&address) {
    CellResult r;
    r.cell = cellNo;
    auto refuse = [&](std::string why) {
      error(r.events, std::move(why), Where{cellNo, 0, 0});
      r.ok = false;
      return r;
    };
    if (anyTaskRunning())
      return refuse("tasks are still running; wait for them with :wait");
    // A body makes it a definition, which the parser can read.
    Attempt a = parse({}, cat(declaration, "\n= ()"), cellNo);
    if (!a.errors.empty())
      return fail(r, std::move(a.errors));
    if (a.tree->kids.size() != 1 ||
        a.tree->kids[0]->kind != NodeKind::LetItem ||
        !a.tree->kids[0]->flags.empty())
      return refuse("an export is one definition up to its '=', such as "
                    "'let f (x : u8) : u8 ensures result <= x'");
    const Node &item = *a.tree->kids[0];
    std::string call = item.text;
    for (const NodePtr &p : item.kids[0]->kids) {
      if (p->kind == NodeKind::ParamUnit) {
        call += " ()";
        continue;
      }
      if (p->text.empty() || p->text == "_" ||
          !(std::isalpha(static_cast<unsigned char>(p->text[0])) ||
            p->text[0] == '_'))
        return refuse("an exported function's parameters need names");
      call += cat(" ", p->text);
    }
    size_t at = declaration.find(item.text, item.loc.offset + 3);
    if (at == std::string_view::npos)
      return refuse(cat("cannot read '", item.text, "'"));
    exporting = std::make_unique<Export>();
    exporting->name = item.text;
    exporting->fixed = meaningOf(item);
    exporting->wrapper = cat(kExportPrefix, ++exportCount);
    r = code(cat(declaration.substr(0, at), exporting->wrapper,
                 declaration.substr(at + item.text.size()), "\n= ", call),
             Mode::Define, cellNo);
    if (r.ok && !exporting->address)
      r = refuse("this session does not compile, so it exports nothing");
    nameExports(r);
    if (!r.ok) {
      exporting.reset();
      return r;
    }
    address = exporting->address;
    Event e;
    e.kind = Event::Kind::Info;
    e.text = cat("exported ", exporting->name);
    r.events.push_back(std::move(e));
    exports.push_back(std::move(exporting));
    return r;
  }

  // Compiles a new version of each export whose code the cell changes, and of
  // every one that uses anything shared when `reset`, as their statics start
  // again. `states` says which states each function takes, and `sharing`
  // which exports use anything shared. False if one cannot be compiled, or if
  // the host could not call it as before.
  bool
  compileExports(mlir::ModuleOp module,
                 const std::map<std::string, std::vector<std::string>> &states,
                 const std::set<std::string> &sharing, bool reset,
                 const std::function<bool(const std::string &)> &unreached,
                 std::vector<NewVersion> &fresh, CellResult &r,
                 std::vector<Event> &mlirErrors) {
    mlir::OwningOpRef<mlir::ModuleOp> all(module.clone());
    std::map<std::string, std::vector<std::string>> thunks;
    for (const Export *e : allExports())
      if (auto u = states.find(e->wrapper); u != states.end())
        thunks[e->wrapper] = u->second;
    if (!lowerForJit(*all) || mlir::failed(addThunks(*all, thunks))) {
      for (Event &e : mlirErrors)
        r.events.push_back(std::move(e));
      error(r.events, "this cannot be compiled yet, so it cannot be exported");
      return false;
    }
    // A report on every fact in the program, not only this function's.
    (*all)->removeAttr("pia.resolved_facts");
    mlir::SymbolTable symbols(*all);
    for (Export *e : allExports()) {
      std::string root =
          (thunks.count(e->wrapper) ? kThunkPrefix : "") + e->wrapper;
      auto entry = symbols.lookup<mlir::LLVM::LLVMFuncOp>(root);
      if (!entry && e->address && unreached(e->wrapper))
        continue; // the cell adds what it cannot use
      if (!entry) {
        error(r.events, cat("'", e->name, "' has no C entry point"));
        return false;
      }
      std::string signature = cSignature(entry);
      if (!e->signature.empty() && e->signature != signature) {
        error(r.events, cat("this changes how C calls '", e->name,
                            "', which the host has exported; release that "
                            "first"));
        return false;
      }
      bool shared = sharing.count(e->wrapper) > 0;
      mlir::OwningOpRef<mlir::ModuleOp> own = reachable(*all, symbols, root);
      std::string ir = digest(*own);
      if (ir == e->ir && !(shared && reset) && shared == e->usesShared())
        continue;
      if (!e->canPublish()) {
        error(r.events, cat("calls of '", e->name,
                            "' are still running in too many older versions"));
        return false;
      }
      if (!e->address) {
        mlir::OwningOpRef<mlir::ModuleOp> stub = buildStub(entry);
        std::string why;
        e->stub = comptime::hostEngine(*stub, {}, why);
        if (e->stub) {
          registerStub(*e->stub, e);
          e->stub->initialize();
          llvm::Expected<void *> at = e->stub->lookup(kStub);
          if (at)
            e->address = *at;
          else
            why = cat("JIT: ", llvm::toString(at.takeError()));
        }
        if (!e->address) {
          error(r.events, why);
          return false;
        }
      }
      auto v = std::make_unique<Export::Version>();
      v->engine = link(*own, {}, r);
      if (!v->engine)
        return false;
      llvm::Expected<void *> code = v->engine->lookup(root);
      if (!code) {
        error(r.events, cat("JIT: ", llvm::toString(code.takeError())));
        return false;
      }
      v->code = *code;
      v->shared = shared ? &sharedUse : nullptr;
      fresh.push_back({e, std::move(v), std::move(ir), std::move(signature)});
    }
    return true;
  }

  // Points every definition's slot at the engine's code. Calls that start
  // from now on run it; calls already running finish on the code they
  // started in. With a `quiet` set, the slots change only at a moment when
  // no call of any of them is in progress: calls into the set from outside
  // it wait while it drains, for at most `quiesceMs`. On a timeout nothing
  // changes, and `busy` names the definitions that were still running.
  bool install(const std::shared_ptr<mlir::ExecutionEngine> &engine,
               const std::set<std::string> &defs,
               const std::set<std::string> &quiet,
               std::vector<std::string> &busy, bool gated) {
    std::map<std::string, void *> code;
    for (const std::string &n : defs) {
      llvm::Expected<void *> fp = engine->lookup(kInternalPrefix + n);
      if (!fp) {
        llvm::consumeError(fp.takeError());
        continue; // folded away, or not a function
      }
      code[n] = *fp;
    }
    std::vector<Gate *> held;
    for (const std::string &n : quiet)
      if (gates.count(n))
        held.push_back(gates[n].get());
    for (Gate *g : held)
      g->blocked.store(1, std::memory_order_seq_cst);
    auto deadline = std::chrono::steady_clock::now() +
                    std::chrono::milliseconds(options.quiesceMs);
    std::set<std::string> neverIdle(quiet.begin(), quiet.end());
    for (;;) {
      bool idle = true;
      for (const std::string &n : quiet) {
        auto g = gates.find(n);
        if (g == gates.end())
          continue;
        if (g->second->active.load(std::memory_order_seq_cst) != 0)
          idle = false;
        else
          neverIdle.erase(n);
      }
      if (idle)
        break;
      if (std::chrono::steady_clock::now() >= deadline) {
        // The definitions a task never left: the ones keeping the set busy.
        busy.assign(neverIdle.begin(), neverIdle.end());
        for (Gate *g : held)
          g->blocked.store(0, std::memory_order_seq_cst);
        return false;
      }
      std::this_thread::yield();
    }
    if (gated)
      codeOf.clear();
    for (const auto &[n, fp] : code) {
      slots[n]->store(fp, std::memory_order_release);
      if (!gated)
        codeOf.emplace(n, engine);
    }
    for (Gate *g : held)
      g->blocked.store(0, std::memory_order_seq_cst);
    reapEngines();
    engines.push_back({engine, std::nullopt});
    return true;
  }

  // Runs each `(name, type)` in the engine, or starts it as a task.
  void execute(const std::shared_ptr<mlir::ExecutionEngine> &engine,
               const std::vector<std::pair<std::string, mlir::Type>> &toRun,
               CellResult &r, bool spawn) {
    for (const auto &[name, t] : toRun) {
      llvm::Expected<void *> fp = engine->lookup(
          pendingThunks.count(name) ? kThunkPrefix + name : cName(name));
      if (!fp) {
        error(r.events, cat("JIT: ", llvm::toString(fp.takeError())));
        r.ok = false;
        continue;
      }
      if (spawn && name.rfind(kEvalPrefix, 0) == 0) {
        startTask(*fp, t, engine, r);
        continue;
      }
      std::string value = callAndFormat(*fp, t);
      if (name.rfind(kEvalPrefix, 0) == 0) {
        Event e;
        e.kind = Event::Kind::Value;
        e.type = shownType(t);
        e.value = value;
        r.events.push_back(std::move(e));
      } else {
        for (Event &e : r.events)
          if ((e.kind == Event::Kind::Defined ||
               e.kind == Event::Kind::Redefined) &&
              e.name == name)
            e.value = value;
      }
    }
  }

  // ---- tasks ---------------------------------------------------------------

  struct Task {
    unsigned id = 0;
    unsigned cell = 0;
    std::string expr;
    std::string type;
    std::set<std::string> reach;  // definitions its code can call
    std::set<std::string> states; // the states it uses, which are its alone
    bool shared = false;          // it uses imported modules or statics
    std::shared_ptr<mlir::ExecutionEngine> engine;
    std::thread thread;
    std::atomic<bool> done{false};
    std::string value; // set before done
  };

  void startTask(void *fp, mlir::Type t,
                 std::shared_ptr<mlir::ExecutionEngine> engine, CellResult &r) {
    auto task = std::make_unique<Task>();
    task->id = ++taskCount;
    task->cell = r.cell;
    task->expr = pendingSpawn;
    task->type = shownType(t);
    task->reach = reachOf(pendingSpawnRefs);
    task->states = pendingSpawnStates;
    task->shared = pendingSpawnShared;
    for (const std::string &n : task->reach) {
      auto u = stateUses.find(n);
      if (u != stateUses.end())
        task->states.insert(u->second.begin(), u->second.end());
    }
    task->engine = std::move(engine);
    Task *raw = task.get();
    task->thread = std::thread([raw, fp, t] {
      raw->value = callAndFormat(fp, t);
      raw->done.store(true, std::memory_order_release);
    });
    r.events.push_back(taskEvent(*raw));
    tasks.push_back(std::move(task));
  }

  Event taskEvent(const Task &t) const {
    Event e;
    e.kind = Event::Kind::Task;
    e.name = std::to_string(t.id);
    e.text = t.expr;
    e.type = t.type;
    bool done = t.done.load(std::memory_order_acquire);
    e.status = done ? "done" : "running";
    if (done)
      e.value = t.value;
    e.where = Where{t.cell, 0, 0};
    return e;
  }

  bool anyTaskRunning() const {
    for (const auto &t : tasks)
      if (!t->done.load(std::memory_order_acquire))
        return true;
    return false;
  }

  // The definitions that running tasks can reach.
  std::set<std::string> reachedByTasks() const {
    std::set<std::string> out;
    for (const auto &t : tasks)
      if (!t->done.load(std::memory_order_acquire))
        out.insert(t->reach.begin(), t->reach.end());
    return out;
  }

  std::string tasksUsingState(const std::string &st) const {
    std::string out;
    for (const auto &t : tasks)
      if (!t->done.load(std::memory_order_acquire) && t->states.count(st))
        out += (out.empty() ? "task " : ", ") + std::to_string(t->id);
    return out;
  }

  // The running tasks whose code names the type or concept `n`.
  std::string tasksNamingType(const std::string &n) const {
    std::string out;
    for (const auto &t : tasks) {
      if (t->done.load(std::memory_order_acquire))
        continue;
      bool names = false;
      for (const std::string &d : t->reach)
        if (auto it = typeRefs.find(d);
            it != typeRefs.end() && it->second.count(n))
          names = true;
      if (names)
        out += (out.empty() ? "task " : ", ") + std::to_string(t->id);
    }
    return out;
  }

  std::string tasksReaching(const std::string &n) const {
    std::string out;
    for (const auto &t : tasks)
      if (!t->done.load(std::memory_order_acquire) && t->reach.count(n))
        out += (out.empty() ? "task " : ", ") + std::to_string(t->id);
    return out;
  }

  // Everything `roots` can call, through the environment's definitions.
  std::set<std::string> reachOf(const std::set<std::string> &roots) const {
    std::set<std::string> out;
    std::vector<std::string> work(roots.begin(), roots.end());
    while (!work.empty()) {
      std::string n = work.back();
      work.pop_back();
      if (!types.count(n) || !out.insert(n).second)
        continue;
      auto it = refs.find(n);
      if (it != refs.end())
        for (const std::string &m : it->second)
          work.push_back(m);
    }
    return out;
  }

  // Before a new engine is installed, frees the older ones that no running
  // task can be in. A task enters an engine's code through the slots, so a
  // task that ran when the slots moved on may be in a call of it until the
  // task ends, and one that started later never is.
  void reapEngines() {
    std::set<unsigned> running;
    for (auto &t : tasks) {
      if (!t->done.load(std::memory_order_acquire)) {
        running.insert(t->id);
        continue;
      }
      if (t->thread.joinable())
        t->thread.join();
      t->engine.reset();
    }
    for (Installed &e : engines) {
      if (!e.inside) {
        e.inside = running;
        continue;
      }
      for (auto it = e.inside->begin(); it != e.inside->end();)
        it = running.count(*it) ? std::next(it) : e.inside->erase(it);
    }
    llvm::erase_if(engines,
                   [](const Installed &e) { return e.inside->empty(); });
  }

  // Instances of a static at a type that changed start again: their layout
  // or their invariant may be another one now, and no value of the old type
  // is left, since cells keep none. With `look`, only says whether any does.
  bool resetStatics(const std::vector<std::string> &changed,
                    bool look = false) {
    for (auto it = staticSlots.begin(); it != staticSlots.end();) {
      bool names = false;
      for (std::string n : changed) {
        for (char &c : n)
          if (!std::isalnum(static_cast<unsigned char>(c)) && c != '.' &&
              c != '_' && c != '$')
            c = '_';
        auto part = [](char c) {
          return std::isalnum(static_cast<unsigned char>(c)) != 0;
        };
        const std::string &s = it->first;
        for (size_t p = s.find(n); p != std::string::npos; p = s.find(n, p + 1))
          names |= !part(s[p - 1]) &&
                   (p + n.size() == s.size() || !part(s[p + n.size()]));
      }
      if (!names) {
        ++it;
        continue;
      }
      if (look)
        return true;
      modules->unshare(it->first);
      if (anyTaskRunning())
        retiredStatics.push_back(std::move(it->second.engine));
      it = staticSlots.erase(it);
    }
    return false;
  }

  template <typename Items>
  void commit(std::vector<Entry> base, const Items &items,
              std::map<std::string, std::vector<Event>> proofsNow,
              std::map<std::string, std::string> typesNow, const Node &tree) {
    for (const auto &it : items)
      if (it.entry.kind != "expression")
        base.push_back(it.entry);
    env = std::move(base);
    proofs.clear();
    types.clear();
    for (auto &[name, list] : proofsNow)
      if (internalName(name))
        continue;
      else
        proofs[name] = std::move(list);
    for (auto &[name, t] : typesNow)
      if (internalName(name))
        continue;
      else
        types[name] = std::move(t);
    refs.clear();
    typeRefs.clear();
    for (const NodePtr &k : tree.kids) {
      if (k->kind != NodeKind::LetItem)
        continue;
      std::set<std::string> rs;
      collectRefs(*k, rs);
      if (k->text.rfind(kEvalPrefix, 0) == 0) {
        pendingSpawnRefs = rs;
        continue;
      }
      refs[k->text] = std::move(rs);
      collectTypeRefs(*k, typeRefs[k->text]);
    }
    // Running tasks can now reach what the new definitions call.
    for (auto &t : tasks)
      if (!t->done.load(std::memory_order_acquire)) {
        std::set<std::string> more = reachOf(t->reach);
        t->reach.insert(more.begin(), more.end());
      }
  }

  // After a redefinition or :forget broke the build, says which
  // definitions still use the names that changed.
  void noteDependents(const Attempt &a, CellResult &r,
                      const std::vector<std::string> &changed) {
    if (changed.empty())
      return;
    std::set<std::string> users;
    for (const NodePtr &k : a.tree->kids) {
      if (k->kind != NodeKind::LetItem)
        continue;
      std::set<std::string> refs;
      collectRefs(*k, refs);
      for (const std::string &c : changed)
        if (refs.count(c) && k->text != c)
          users.insert(k->text);
    }
    if (users.empty())
      return;
    std::string list;
    for (const std::string &u : users)
      list += cat((list.empty() ? "'" : ", '"), u, "'");
    Event e;
    e.kind = Event::Kind::Info;
    e.text = cat("used by ", list);
    r.events.push_back(std::move(e));
  }

  CellResult fail(CellResult &r, std::vector<Event> errors) {
    for (Event &e : errors)
      r.events.push_back(std::move(e));
    r.ok = false;
    return r;
  }

  int ownerOf(const std::vector<Entry> &entries, const std::string &name,
              const std::set<int> &skip = {}) const {
    for (size_t i = 0; i < entries.size(); ++i) {
      if (skip.count(static_cast<int>(i)))
        continue;
      for (const std::string &n : entries[i].names)
        if (n == name)
          return static_cast<int>(i);
    }
    return -1;
  }

  bool allowed(const Event &e) const {
    std::string w = formatWhere(e.where);
    for (const std::string &spec : options.allowUnproved) {
      if (spec.find(':') == std::string::npos) {
        if (spec == e.name)
          return true;
      } else if (w == spec || w.rfind(cat(spec, ":"), 0) == 0) {
        return true;
      }
    }
    return false;
  }

  // ---- commands ----------------------------------------------------------

  CellResult command(std::string_view text, unsigned cellNo) {
    CellResult r;
    r.cell = cellNo;
    std::string body = trim(text.substr(1));
    std::string word = body.substr(0, body.find_first_of(" \t\n"));
    std::string arg = trim(std::string_view(body).substr(word.size()));
    auto info = [&](std::string s) {
      Event e;
      e.kind = Event::Kind::Info;
      e.text = std::move(s);
      r.events.push_back(std::move(e));
    };
    auto needArg = [&]() {
      if (!arg.empty())
        return true;
      error(r.events, cat(":", word, " needs an argument; see :help"));
      r.ok = false;
      return false;
    };

    if (word == "help" || word == "h" || word == "?") {
      if (arg.empty()) {
        info(cat(std::string(helpText),
                 "Guides to the language, as :help <topic>:\n",
                 guideTopicList()));
        return r;
      }
      const GuideTopic *topic = findGuideTopic(arg);
      if (!topic) {
        error(r.events, cat("no guide topic '", arg, "'; the topics are:\n",
                            guideTopicList()));
        r.ok = false;
        return r;
      }
      info(topic->text);
    } else if (word == "type" || word == "t") {
      if (!needArg())
        return r;
      if (types.count(arg)) {
        Event e;
        e.kind = Event::Kind::Type;
        e.text = arg;
        e.type = types[arg];
        r.events.push_back(std::move(e));
        return r;
      }
      return code(arg, Mode::Type, cellNo);
    } else if (word == "proof" || word == "proofs") {
      if (arg.empty()) {
        for (const auto &[name, list] : proofs) {
          size_t proved = 0, allowedN = 0;
          for (const Event &e : list)
            (e.status == "proved" ? proved : allowedN) += 1;
          info(cat(name, ": ", plural(proved, "obligation"), " proved",
                   (allowedN ? cat(", ", allowedN, " allowed unproved") : "")));
        }
        if (proofs.empty())
          info("no obligations yet");
        return r;
      }
      auto it = proofs.find(arg);
      if (it == proofs.end()) {
        if (types.count(arg) || stateSlots.count(arg))
          info(cat("'", arg, "' has no obligations"));
        else {
          error(r.events, cat("nothing named '", arg, "' is defined"));
          r.ok = false;
        }
        return r;
      }
      for (const Event &e : it->second)
        r.events.push_back(e);
    } else if (word == "env" || word == "list") {
      for (const Entry &e : env) {
        std::string what = e.kind == "expansion" ? "expanded" : e.kind;
        std::string line = cat("[", e.cell, "] ", what);
        for (const std::string &n : e.names)
          line += cat(" ", n, (types.count(n) ? cat(" : ", types[n]) : ""));
        if (e.names.empty())
          line += cat(" ", firstLine(e.source));
        info(line);
      }
      if (env.empty())
        info("the environment is empty");
    } else if (word == "source" || word == "src") {
      if (!needArg())
        return r;
      int i = ownerOf(env, arg);
      if (i < 0) {
        error(r.events, cat("nothing named '", arg, "' is defined"));
        r.ok = false;
      } else {
        info(env[i].source);
      }
    } else if (word == "redef") {
      if (!needArg())
        return r;
      return code(arg, Mode::Redefine, cellNo);
    } else if (word == "forget") {
      if (!needArg())
        return r;
      int i = ownerOf(env, arg);
      if (i < 0) {
        error(r.events, cat("nothing named '", arg, "' is defined"));
        r.ok = false;
        return r;
      }
      if (env[i].names.size() > 1) {
        error(r.events, cat("'", arg,
                            "' was defined together with other names; "
                            "use :redef to change that cell's code"));
        r.ok = false;
        return r;
      }
      std::vector<Entry> saved = env;
      env.erase(env.begin() + i);
      CellResult c = code("", Mode::Check, cellNo, {arg});
      if (!c.ok) {
        env = std::move(saved);
        error(c.events, cat("cannot forget '", arg, "'"));
        return c;
      }
      Event e;
      e.kind = Event::Kind::Removed;
      e.name = arg;
      c.events.push_back(std::move(e));
      return c;
    } else if (word == "allow") {
      if (arg.empty()) {
        for (const std::string &s : options.allowUnproved)
          info(s);
        if (options.allowUnproved.empty())
          info("no unproved obligations are allowed");
        return r;
      }
      options.allowUnproved.push_back(arg);
      info(cat("unproved obligations in ", arg, " are accepted from now on"));
    } else if (word == "limit") {
      unsigned n = 0;
      if (!arg.empty()) {
        if (llvm::StringRef(arg).getAsInteger(10, n)) {
          error(r.events, cat("':limit ", arg,
                              "' needs a whole number up to 4294967295, or 0 "
                              "for no limit"));
          r.ok = false;
          return r;
        }
        options.rlimit = n;
      }
      info(options.rlimit
               ? cat("the solver may spend ", options.rlimit,
                     " of Z3's resource count on each goal")
               : std::string("the solver has no resource limit per goal"));
    } else if (word == "load") {
      if (!needArg())
        return r;
      std::ifstream in(arg, std::ios::binary);
      if (!in) {
        error(r.events, cat("cannot open ", arg));
        r.ok = false;
        return r;
      }
      std::stringstream buf;
      buf << in.rdbuf();
      // A literate file's code is its ```pia blocks (ADR 0029). Blanking the
      // prose keeps locations those of the Markdown.
      if (syntax::isLiterateFileName(arg))
        return code(syntax::literateCode(buf.str()), Mode::Define, cellNo);
      return code(buf.str(), Mode::Define, cellNo);
    } else if (word == "spawn") {
      if (!needArg())
        return r;
      pendingSpawn = arg;
      return code(arg, Mode::Spawn, cellNo);
    } else if (word == "tasks") {
      for (const auto &t : tasks)
        r.events.push_back(taskEvent(*t));
      if (tasks.empty())
        info("no tasks");
    } else if (word == "wait") {
      if (!needArg())
        return r;
      unsigned id = std::strtoul(arg.c_str(), nullptr, 10);
      Task *task = nullptr;
      for (auto &t : tasks)
        if (t->id == id)
          task = t.get();
      if (!task) {
        error(r.events, cat("there is no task ", arg));
        r.ok = false;
        return r;
      }
      if (task->thread.joinable())
        task->thread.join();
      r.events.push_back(taskEvent(*task));
      reapEngines();
    } else if (word == "reset") {
      if (!exports.empty()) {
        error(r.events, "the host still calls what it exported");
        r.ok = false;
        return r;
      }
      if (anyTaskRunning()) {
        error(r.events, "tasks are still running; wait for them with :wait");
        r.ok = false;
        return r;
      }
      env.clear();
      refs.clear();
      typeRefs.clear();
      shapes.clear();
      stateUses.clear();
      for (auto &[n, st] : stateSlots)
        retiredStates.push_back(std::move(st.cell));
      stateSlots.clear();
      staticSlots.clear();
      retiredStatics.clear();
      interfaces.clear();
      modules = std::make_unique<Modules>();
      proofs.clear();
      forgetProofs();
      types.clear();
      info("the environment is empty");
    } else if (word == "quit" || word == "q") {
      info("bye");
    } else {
      error(r.events, cat("unknown command :", word, "; see :help"));
      r.ok = false;
    }
    return r;
  }

  static std::string firstLine(const std::string &s) {
    std::string l = s.substr(0, s.find('\n'));
    return l.size() > 60 ? cat(l.substr(0, 57), "...") : l;
  }
};

Session::Session(Options options)
    : impl_(std::make_unique<Impl>(std::move(options))) {}

Session::~Session() {
  // A task that still runs uses the code, states and counters of every
  // definition it can reach, and the modules' state: the process is ending,
  // and they must last as long as it does.
  if (impl_->anyTaskRunning()) {
    tasksLeft = true;
    (void)impl_.release();
  }
}

bool Session::leftTasks() { return tasksLeft; }

CellResult Session::execute(std::string_view cell) {
  return run([&](unsigned n) {
    std::string t = trim(cell);
    return !t.empty() && t[0] == ':' ? impl_->command(t, n)
                                     : impl_->code(cell, Impl::Mode::Define, n);
  });
}

std::unique_ptr<Session> Session::fork() {
  if (impl_->anyTaskRunning())
    return nullptr;
  auto out = std::make_unique<Session>(impl_->options);
  out->impl_->copyFrom(*impl_);
  return out;
}

void Session::setLimits(const Limits &limits) {
  impl_->options.limits = limits;
}

const Limits &Session::limits() const { return impl_->options.limits; }

CellResult Session::exportFunction(std::string_view declaration,
                                   void *&address) {
  return run([&](unsigned n) {
    return impl_->exportFunction(declaration, n, address);
  });
}

bool Session::release(void *address) {
  auto &exports = impl_->exports;
  for (auto it = exports.begin(); it != exports.end(); ++it) {
    if ((*it)->address != address)
      continue;
    if ((*it)->inUse())
      return false;
    llvm::erase_if(impl_->env,
                   [&](const Entry &e) { return e.head == (*it)->wrapper; });
    exports.erase(it);
    return true;
  }
  return false;
}

bool Session::exported(void *address) const {
  return llvm::any_of(impl_->exports,
                      [&](const auto &e) { return e->address == address; });
}

CellResult Session::run(llvm::function_ref<CellResult(unsigned)> work) {
  auto begin = std::chrono::steady_clock::now();
  // Each cell compiles the whole environment, so it starts with no notes.
  syntax::Compilation compilation;
  syntax::CompilationScope scope(compilation);
  unsigned n = ++impl_->cells;
  {
    const Limits &l = impl_->options.limits;
    std::lock_guard<std::mutex> lock(impl_->budgetLock);
    impl_->budget = std::make_unique<verify::Budget>(
        verify::Budget::Limits{l.work, l.memoryBytes, l.deadlineMs});
  }
  for (auto &e : impl_->exports)
    e->reap();
  CellResult r = work(n);
  impl_->nameExports(r);
  r.stats.cellMs = msSince(begin);
  impl_->proved.endRound();
  if (!r.ok && r.status == CellStatus::Installed)
    r.status = CellStatus::Refused;
  {
    std::lock_guard<std::mutex> lock(impl_->budgetLock);
    r.stats.work = impl_->budget->used();
    impl_->budget.reset();
  }
  return r;
}

void Session::cancel() {
  std::lock_guard<std::mutex> lock(impl_->budgetLock);
  if (impl_->budget)
    impl_->budget->stop(verify::Budget::Stop::Cancelled);
}

void Session::reset() { execute(":reset"); }

std::vector<std::string> Session::names() const {
  std::vector<std::string> out;
  for (const Entry &e : impl_->env)
    for (const std::string &n : e.names)
      out.push_back(n);
  return out;
}

bool Session::isComplete(std::string_view text) {
  std::string t = trim(text);
  if (t.empty() || t[0] == ':')
    return true;
  // A definition's contracts come before its `=`, so a last line that is a
  // contract clause needs the body still to come.
  size_t nl = t.rfind('\n');
  std::string lastLine = trim(t.substr(nl == std::string::npos ? 0 : nl + 1));
  for (const char *clause :
       {"requires", "ensures", "decreases", "invariant", "costs"}) {
    size_t n = std::strlen(clause);
    if (lastLine.compare(0, n, clause) == 0 &&
        (lastLine.size() == n ||
         !std::isalnum(static_cast<unsigned char>(lastLine[n]))))
      return false;
  }
  syntax::Diagnostics d;
  std::vector<syntax::Token> tokens = syntax::tokenize(text, d);
  for (const syntax::Diagnostic &e : d.errors())
    if (e.message.find("never closed") != std::string::npos ||
        e.message.find("unterminated") != std::string::npos)
      return false;
  if (d.hasErrors())
    return true; // let the parser report it
  const syntax::Token *last = nullptr;
  for (const syntax::Token &tok : tokens)
    if (tok.kind != syntax::TokenKind::Eof &&
        tok.kind != syntax::TokenKind::Sep)
      last = &tok;
  if (!last)
    return true;
  using K = syntax::TokenKind;
  // A definition goes on until its `=`, so a header can be followed by
  // contracts on the lines after it.
  if (tokens[0].kind == K::Let) {
    int depth = 0;
    bool eq = false;
    for (const syntax::Token &tok : tokens) {
      switch (tok.kind) {
      case K::LParen:
      case K::LBracket:
      case K::LBrace:
      case K::LBraceAdj:
      case K::DotLBracket:
      case K::QuoteOpen:
      case K::SpliceOpen:
      case K::AttrOpen:
      case K::TargsOpen:
        ++depth;
        break;
      case K::RParen:
      case K::RBracket:
      case K::RBrace:
      case K::TargsClose:
        --depth;
        break;
      case K::Eq:
        if (depth == 0)
          eq = true;
        break;
      default:
        break;
      }
    }
    if (!eq)
      return false;
  }
  switch (last->kind) {
  case K::Eq:
  case K::Op:
  case K::Arrow:
  case K::FatArrow:
  case K::LArrow:
  case K::Bar:
  case K::Comma:
  case K::Colon:
  case K::Semi:
  case K::Let:
  case K::In:
  case K::If:
  case K::Then:
  case K::Else:
  case K::Do:
  case K::Requires:
  case K::Ensures:
  case K::Invariant:
  case K::Decreases:
  case K::Assert:
  case K::Assume:
  case K::Where:
  case K::Of:
  case K::With:
  case K::Match:
  case K::For:
  case K::While:
  case K::Spread:
  case K::Step:
  case K::Forall:
  case K::Exists:
  case K::Type:
  case K::Rec:
  case K::Meta:
  case K::Operator:
  case K::DotDot:
  case K::Dot:
    return false;
  default:
    return true;
  }
}

// ---- rendering
// ---------------------------------------------------------------

namespace {

const char *kindName(Event::Kind k) {
  switch (k) {
  case Event::Kind::Defined:
    return "defined";
  case Event::Kind::Redefined:
    return "redefined";
  case Event::Kind::Removed:
    return "removed";
  case Event::Kind::Value:
    return "value";
  case Event::Kind::Type:
    return "type";
  case Event::Kind::Proof:
    return "proof";
  case Event::Kind::Error:
    return "error";
  case Event::Kind::Info:
    return "info";
  case Event::Kind::Task:
    return "task";
  }
  return "info";
}

std::string counterexample(const Event &e) {
  std::string out;
  for (const auto &[n, v] : e.counterexample)
    out += cat((out.empty() ? "" : ", "), n, " = ", v);
  if (e.folded)
    out += cat((out.empty() ? "" : ", and "), e.folded,
               (e.folded == 1 ? " field" : " fields"),
               " only opaque functions read");
  return out;
}

} // namespace

std::string render(const CellResult &result) {
  std::map<std::string, size_t> proved;
  for (const Event &e : result.events)
    if (e.kind == Event::Kind::Proof && e.status == "proved")
      ++proved[e.name];
  std::ostringstream os;
  for (const Event &e : result.events) {
    std::string at = formatWhere(e.where);
    if (!at.empty())
      at += ": ";
    switch (e.kind) {
    case Event::Kind::Defined:
    case Event::Kind::Redefined: {
      if (e.type == "type" || e.type == "meta" || e.type == "operator" ||
          e.type == "import" || e.type == "static") {
        os << e.type << " " << e.name;
      } else {
        os << e.name << " : " << e.type;
        if (!e.value.empty())
          os << " = " << e.value;
      }
      if (e.kind == Event::Kind::Redefined)
        os << "  (redefined" << (e.text.empty() ? "" : cat(", ", e.text))
           << ")";
      if (proved[e.name])
        os << "  (* " << proved[e.name] << " proved *)";
      os << "\n";
      break;
    }
    case Event::Kind::Removed:
      os << "removed " << e.name << "\n";
      break;
    case Event::Kind::Value:
      os << "- : " << e.type << " = " << e.value << "\n";
      break;
    case Event::Kind::Type:
      os << e.text << " : " << e.type << "\n";
      break;
    case Event::Kind::Proof:
      if (e.status == "proved") {
        // Shown with the definition, unless the user asked for them.
        bool listing = true;
        for (const Event &x : result.events)
          if (x.kind != Event::Kind::Proof)
            listing = false;
        if (listing)
          os << at << "proved: " << e.text << " [" << e.method << "]\n";
        break;
      }
      os << at << e.status << ": " << e.text;
      if (!e.method.empty() && e.method != "counterexample")
        os << " [" << e.method << "]";
      if (!e.name.empty() && e.status != "failed")
        os << " in '" << e.name << "'";
      os << "\n";
      if (!e.counterexample.empty() || e.folded)
        os << "  counterexample: " << counterexample(e) << "\n";
      break;
    case Event::Kind::Error:
      os << at << "error: " << e.text << "\n";
      break;
    case Event::Kind::Task:
      os << "task " << e.name << " (" << e.text << ") ";
      if (e.status == "done")
        os << "done: " << e.type << " = " << e.value << "\n";
      else
        os << "running\n";
      break;
    case Event::Kind::Info:
      os << e.text;
      if (e.text.empty() || e.text.back() != '\n')
        os << "\n";
      break;
    }
  }
  return os.str();
}

lsp::Json toJson(const Event &e) {
  lsp::Json j;
  j["kind"] = kindName(e.kind);
  if (!e.name.empty())
    j["name"] = e.name;
  if (!e.type.empty())
    j["type"] = e.type;
  if (!e.value.empty())
    j["value"] = e.value;
  if (!e.text.empty())
    j["text"] = e.text;
  if (!e.status.empty())
    j["status"] = e.status;
  if (!e.method.empty())
    j["method"] = e.method;
  if (!e.counterexample.empty()) {
    lsp::Json::Object ce;
    for (const auto &[n, v] : e.counterexample)
      ce[n] = v;
    j["counterexample"] = std::move(ce);
  }
  if (e.folded)
    j["folded"] = static_cast<double>(e.folded);
  if (e.where.cell) {
    lsp::Json w;
    w["cell"] = e.where.cell;
    w["line"] = e.where.line;
    w["column"] = e.where.column;
    j["where"] = std::move(w);
  }
  return j;
}

namespace {

// "0.4 ms", "12 ms", "1.3 s".
std::string formatMs(double ms) {
  char buf[32];
  if (ms < 10)
    std::snprintf(buf, sizeof buf, "%.1f ms", ms);
  else if (ms < 1000)
    std::snprintf(buf, sizeof buf, "%.0f ms", ms);
  else
    std::snprintf(buf, sizeof buf, "%.1f s", ms / 1000);
  return buf;
}

lsp::Json toJson(const ProofStats &s) {
  lsp::Json j;
  j["cell_ms"] = s.cellMs;
  j["verify_ms"] = s.verifyMs;
  j["solve_ms"] = s.solveMs;
  j["threads"] = s.threads;
  j["run_ms"] = s.runMs;
  j["compiled"] = s.compiled;
  j["goals"] = s.goals;
  j["cell_goals"] = s.cellGoals;
  j["cell_intervals"] = s.cellIntervals;
  j["cell_smt"] = s.cellSmt;
  j["proved"] = s.proved;
  j["failed"] = s.failed;
  j["unproved"] = s.unproved;
  j["allowed"] = s.allowed;
  j["kept"] = s.kept;
  j["smt"] = s.smt;
  j["cost"] = static_cast<double>(s.cost);
  lsp::Json::Array slow;
  for (const GoalCost &g : s.costliest) {
    lsp::Json c;
    if (!g.function.empty())
      c["name"] = g.function;
    c["text"] = g.claim;
    c["status"] = g.status;
    c["ms"] = g.ms;
    c["cost"] = static_cast<double>(g.cost);
    c["cell"] = g.mine;
    if (g.where.cell) {
      lsp::Json w;
      w["cell"] = g.where.cell;
      w["line"] = g.where.line;
      w["column"] = g.where.column;
      c["where"] = std::move(w);
    }
    slow.push_back(std::move(c));
  }
  j["costliest"] = std::move(slow);
  return j;
}

} // namespace

namespace {

void renderGoals(std::string &out, const ProofStats &s, bool mine) {
  bool first = true;
  for (const GoalCost &g : s.costliest) {
    if (g.mine != mine)
      continue;
    if (first)
      out += mine ? "slowest solver goals in this cell:\n"
                  : "slowest solver goals from the environment:\n";
    first = false;
    out += cat("  ", formatMs(g.ms), "  ");
    if (g.where.cell)
      out += cat(formatWhere(g.where), " ");
    if (!g.function.empty())
      out += cat(g.function, ": ");
    out += cat(g.claim, " (", g.status, ", cost ", g.cost, ")\n");
  }
}

} // namespace

std::string renderStats(const ProofStats &s) {
  if (!s.verified)
    return "";
  // Goals are solved in parallel, so the solver's time is wall clock and
  // can be less than the goals' times added up; the rest of verifying is
  // lowering the module, interval reasoning and building the queries; it
  // is called "preparing" since no finer split is measured.
  std::string out =
      cat("took ", formatMs(s.cellMs), ": verifying ", formatMs(s.verifyMs),
          " (preparing ", formatMs(std::max(0.0, s.verifyMs - s.solveMs)),
          ", solving ", formatMs(s.solveMs));
  if (s.threads > 1)
    out += cat(" on ", s.threads, " threads");
  out += ")";
  if (s.runMs > 0)
    out += cat(", running ", formatMs(s.runMs));
  // The rest is parsing, expansion, IR generation and, for expressions,
  // JIT compilation, which is often most of a cell that runs something.
  double other = s.cellMs - s.verifyMs - s.runMs;
  if (other >= 1)
    out += cat(", parsing and compiling ", formatMs(other));
  out += "\n";
  out += cat("goals: ", s.cellGoals, " from this cell (", s.cellIntervals,
             " by intervals, ", s.cellSmt, " by the solver) and ",
             s.goals - s.cellGoals, " from the environment: ", s.proved,
             " proved");
  if (s.kept)
    out += cat(" (", s.kept, " by kept proofs)");
  if (s.failed)
    out += cat(", ", s.failed, " failed");
  if (s.unproved)
    out += cat(", ", s.unproved, " unproved");
  if (s.allowed)
    out += cat(", ", s.allowed, " allowed");
  out += "\n";
  renderGoals(out, s, true);
  renderGoals(out, s, false);
  return out;
}

lsp::Json toJson(const CellResult &r) {
  lsp::Json j;
  j["cell"] = r.cell;
  j["ok"] = r.ok;
  lsp::Json::Array events;
  for (const Event &e : r.events)
    events.push_back(toJson(e));
  j["events"] = std::move(events);
  if (r.stats.verified)
    j["stats"] = toJson(r.stats);
  return j;
}

} // namespace pia::repl
