#include "codegen/Meanings.h"

#include <map>
#include <optional>
#include <string>

#include "mlir/Dialect/Arith/IR/Arith.h"
#include "mlir/Dialect/Linalg/IR/Linalg.h"
#include "mlir/Dialect/Linalg/Transforms/Transforms.h"
#include "mlir/Dialect/MemRef/IR/MemRef.h"
#include "mlir/IR/AffineExpr.h"
#include "mlir/IR/PatternMatch.h"
#include "support/Cat.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/StringExtras.h"

namespace pia::codegen {
namespace {

constexpr llvm::StringLiteral kName = "pia.lower_name";
constexpr llvm::StringLiteral kAccess = "pia.lower_access";

// A Pia integer type, as `pia.lower_access` names an element type.
struct IntTy {
  bool isSigned = true;
  unsigned width = 0;
  std::string name() const {
    return (isSigned ? "i" : "u") + std::to_string(width);
  }
};

std::optional<IntTy> intTy(llvm::StringRef name) {
  unsigned width = 0;
  if (name.size() < 2 || (name[0] != 'i' && name[0] != 'u') ||
      name.drop_front().getAsInteger(10, width) ||
      (width != 8 && width != 16 && width != 32 && width != 64))
    return std::nullopt;
  return IntTy{name[0] == 'i', width};
}

// An integer literal of Pia type `t`, from MLIR's signless bits.
std::string literal(const llvm::APInt &v, const IntTy &t) {
  if (t.isSigned && v.isNegative())
    return cat("(0", t.name(), " - ", llvm::toString(-v, 10, false), t.name(),
               ")");
  return llvm::toString(v, 10, false) + t.name();
}

// How the meaning names one parameter's elements.
struct Param {
  std::string name; // the parameter
  std::string path; // `a` or `a.data`, indexed by `.[k]`
  IntTy element;
  bool scalar = false;
};

std::optional<Param> paramOf(mlir::func::FuncOp f, unsigned i) {
  auto name = f.getArgAttrOfType<mlir::StringAttr>(i, kName);
  auto access = f.getArgAttrOfType<mlir::DictionaryAttr>(i, kAccess);
  if (!name || !access)
    return std::nullopt;
  std::optional<IntTy> t =
      intTy(access.getAs<mlir::StringAttr>("element").getValue());
  if (!t)
    return std::nullopt;
  return Param{name.getValue().str(),
               access.getAs<mlir::StringAttr>("path").getValue().str(), *t,
               static_cast<bool>(access.get("scalar"))};
}

// A whole view of an argument's buffer: the argument, and the strides of
// the view, whose element `(i, j)` is element `i * s0 + j * s1` of the
// buffer. Only reshapes and casts, which keep every element, are views
// here: a subview would leave elements the op does not write, which the
// meaning would have to say are unchanged.
struct Whole {
  unsigned arg = 0;
  llvm::SmallVector<int64_t> shape, strides;
};

std::optional<Whole> wholeView(mlir::func::FuncOp f, mlir::func::FuncOp body,
                               mlir::Value v) {
  auto view = mlir::dyn_cast<mlir::MemRefType>(v.getType());
  if (!view || !view.hasStaticShape())
    return std::nullopt;
  mlir::Value source = v;
  for (;;) {
    if (auto a = mlir::dyn_cast<mlir::BlockArgument>(source)) {
      if (a.getOwner() != &body.getBody().front())
        return std::nullopt;
      break;
    }
    mlir::Operation *def = source.getDefiningOp();
    if (auto e = mlir::dyn_cast_or_null<mlir::memref::ExpandShapeOp>(def))
      source = e.getSrc();
    else if (auto c =
                 mlir::dyn_cast_or_null<mlir::memref::CollapseShapeOp>(def))
      source = c.getSrc();
    else if (auto c = mlir::dyn_cast_or_null<mlir::memref::CastOp>(def))
      source = c.getSource();
    else
      return std::nullopt;
  }
  unsigned arg = mlir::cast<mlir::BlockArgument>(source).getArgNumber();
  // The view holds every element of the buffer, an array's, which its
  // type counts. A slice's are proved to be the view's when it is in a
  // value of a lowered type (ADR 0074, section 3), but its loan makes
  // the refinement goal slow to prove, so a slice has no meaning yet.
  auto buffer = mlir::cast<mlir::MemRefType>(source.getType());
  if (!buffer.hasStaticShape() ||
      buffer.getNumElements() != view.getNumElements())
    return std::nullopt;
  Whole w;
  w.arg = arg;
  w.shape.assign(view.getShape().begin(), view.getShape().end());
  int64_t offset = 0;
  if (mlir::failed(view.getStridesAndOffset(w.strides, offset)))
    return std::nullopt;
  for (int64_t s : w.strides)
    if (s == mlir::ShapedType::kDynamic)
      return std::nullopt;
  if (offset != 0)
    return std::nullopt;
  return w;
}

// An index map's result as a Pia `usize` expression over the loop
// dimensions, which `dim` names.
std::optional<std::string>
indexText(mlir::AffineExpr e, const std::function<std::string(unsigned)> &dim) {
  if (auto d = mlir::dyn_cast<mlir::AffineDimExpr>(e))
    return dim(d.getPosition());
  if (auto c = mlir::dyn_cast<mlir::AffineConstantExpr>(e)) {
    if (c.getValue() < 0)
      return std::nullopt;
    return std::to_string(c.getValue());
  }
  auto b = mlir::dyn_cast<mlir::AffineBinaryOpExpr>(e);
  if (!b)
    return std::nullopt;
  std::optional<std::string> l = indexText(b.getLHS(), dim);
  std::optional<std::string> r = indexText(b.getRHS(), dim);
  if (!l || !r)
    return std::nullopt;
  if (e.getKind() == mlir::AffineExprKind::Add)
    return cat("(", *l, " + ", *r, ")");
  if (e.getKind() == mlir::AffineExprKind::Mul)
    return cat("(", *l, " * ", *r, ")");
  return std::nullopt;
}

// `path.[k]` for the element of a whole view at the map's indices.
std::optional<std::string>
elementText(const Param &p, const Whole &w, mlir::AffineMap map,
            const std::function<std::string(unsigned)> &dim) {
  std::string flat;
  for (unsigned k = 0; k < map.getNumResults(); ++k) {
    std::optional<std::string> i = indexText(map.getResult(k), dim);
    if (!i)
      return std::nullopt;
    std::string term = w.strides[k] == 1 ? *i : cat(*i, " * ", w.strides[k]);
    flat += (flat.empty() ? "" : " + ") + term;
  }
  return cat(p.path, ".[", (flat.empty() ? "0" : flat), "]");
}

// A scalar body as a Pia spec function over its block's arguments,
// `x0 .. xn`, whose types are `args`. Returns the text, or why not.
struct Body {
  std::string text;
  std::string unknown;
  // Which block arguments the body reads: only those are its parameters,
  // since a spec function's unused parameter keeps the solver from
  // equating it with another that computes the same.
  std::vector<bool> used;
  // The block argument the body yields unchanged, as a fill or a copy
  // does: the meaning names the element itself, which the solver sees
  // through where it would not see through a call.
  std::optional<unsigned> yields;
};

Body bodyText(mlir::Block &block, const std::vector<IntTy> &args,
              const IntTy &result, const std::string &name) {
  llvm::DenseMap<mlir::Value, std::pair<std::string, IntTy>> env;
  llvm::DenseMap<mlir::Value, llvm::APInt> constants;
  std::string params;
  std::vector<bool> used;
  for (unsigned k = 0; k < block.getNumArguments(); ++k) {
    std::string x = cat("x", k);
    env[block.getArgument(k)] = {x, args[k]};
    used.push_back(!block.getArgument(k).use_empty());
    if (used.back())
      params += cat(" (", x, " : ", args[k].name(), ")");
  }
  if (params.empty())
    params = " ()";
  std::string lets;
  unsigned next = 0;
  auto fail = [&](mlir::Operation *op) {
    return Body{"",
                cat("piac has no meaning for '",
                    op->getName().getStringRef().str(),
                    "' in a linalg body yet"),
                {},
                std::nullopt};
  };
  // An operand as text of type `want`, or of its own type when `want` is
  // empty: a constant takes the type its use needs.
  auto operand = [&](mlir::Value v, std::optional<IntTy> want)
      -> std::optional<std::pair<std::string, IntTy>> {
    if (auto c = constants.find(v); c != constants.end()) {
      IntTy t = want ? *want : IntTy{true, c->second.getBitWidth()};
      if (t.width != c->second.getBitWidth())
        return std::nullopt;
      return std::make_pair(literal(c->second, t), t);
    }
    auto e = env.find(v);
    if (e == env.end())
      return std::nullopt;
    if (want && (want->isSigned != e->second.second.isSigned ||
                 want->width != e->second.second.width))
      return std::nullopt;
    return e->second;
  };
  auto bind = [&](mlir::Value v, const std::string &text, IntTy t) {
    std::string n = cat("v", next++);
    lets += cat("  let ", n, " : ", t.name(), " = ", text, " in\n");
    env[v] = {n, t};
  };
  for (mlir::Operation &op : block) {
    if (auto c = mlir::dyn_cast<mlir::arith::ConstantIntOp>(op)) {
      constants[c.getResult()] =
          mlir::cast<mlir::IntegerAttr>(c.getValue()).getValue();
      continue;
    }
    if (mlir::isa<mlir::arith::ExtSIOp, mlir::arith::ExtUIOp>(op)) {
      bool sign = mlir::isa<mlir::arith::ExtSIOp>(op);
      auto from = operand(op.getOperand(0), std::nullopt);
      // Pia widens by value, so the extension must match the source's
      // signedness: `extsi` of an `i8`, `extui` of a `u8`.
      if (!from || from->second.isSigned != sign)
        return fail(&op);
      IntTy to{sign, op.getResult(0).getType().getIntOrFloatBitWidth()};
      bind(op.getResult(0), from->first, to);
      continue;
    }
    std::string sym;
    if (mlir::isa<mlir::arith::AddIOp>(op))
      sym = "+";
    else if (mlir::isa<mlir::arith::SubIOp>(op))
      sym = "-";
    else if (mlir::isa<mlir::arith::MulIOp>(op))
      sym = "*";
    if (!sym.empty()) {
      auto a = operand(op.getOperand(0), std::nullopt);
      std::optional<IntTy> t;
      if (a)
        t = a->second;
      if (!a || constants.count(op.getOperand(0))) {
        auto b0 = operand(op.getOperand(1), std::nullopt);
        if (!b0)
          return fail(&op);
        t = b0->second;
        a = operand(op.getOperand(0), t);
      }
      auto b = operand(op.getOperand(1), t);
      if (!a || !b)
        return fail(&op);
      bind(op.getResult(0), cat(a->first, " ", sym, " ", b->first), *t);
      continue;
    }
    if (mlir::isa<mlir::arith::MaxSIOp, mlir::arith::MinSIOp,
                  mlir::arith::MaxUIOp, mlir::arith::MinUIOp>(op)) {
      bool sign = mlir::isa<mlir::arith::MaxSIOp, mlir::arith::MinSIOp>(op);
      bool max = mlir::isa<mlir::arith::MaxSIOp, mlir::arith::MaxUIOp>(op);
      auto a = operand(op.getOperand(0), std::nullopt);
      if (!a || a->second.isSigned != sign)
        return fail(&op);
      auto b = operand(op.getOperand(1), a->second);
      if (!b)
        return fail(&op);
      bind(op.getResult(0),
           cat("if ", a->first, (max ? " > " : " < "), b->first, " then ",
               a->first, " else ", b->first),
           a->second);
      continue;
    }
    if (auto y = mlir::dyn_cast<mlir::linalg::YieldOp>(op)) {
      if (y.getNumOperands() != 1)
        return fail(&op);
      auto v = operand(y.getOperand(0), result);
      if (!v)
        return fail(&op);
      std::optional<unsigned> yields;
      if (auto a = mlir::dyn_cast<mlir::BlockArgument>(y.getOperand(0));
          a && a.getOwner() == &block && lets.empty())
        yields = a.getArgNumber();
      std::string text =
          cat("let spec ", name, params, " : ", result.name(),
              " @overflow(wrap)\n=\n", lets, "  ", v->first, "\n");
      return Body{text, "", used, yields};
    }
    return fail(&op);
  }
  return Body{"", "a linalg body without a yield", {}, std::nullopt};
}

} // namespace

Meaning meaningOf(mlir::func::FuncOp f, mlir::func::FuncOp original,
                  llvm::StringRef prefix) {
  Meaning m;
  // Generalising rewrites the ops, so it works on a copy.
  mlir::OpBuilder builder(original.getContext());
  auto body = mlir::cast<mlir::func::FuncOp>(builder.clone(*original));
  struct Erase {
    mlir::func::FuncOp f;
    ~Erase() { f.erase(); }
  } erase{body};
  llvm::DenseMap<mlir::Value, llvm::APInt> constants;
  unsigned index = 0;
  mlir::IRRewriter rewriter(body.getContext());
  llvm::SmallVector<mlir::Operation *> ops;
  for (mlir::Operation &op : body.getBody().front())
    ops.push_back(&op);
  auto unknown = [&](mlir::Operation *op, const std::string &why = "") {
    m.unknown = why.empty() ? cat("piac has no meaning for '",
                                  op->getName().getStringRef().str(), "' yet")
                            : why;
    return m;
  };
  for (mlir::Operation *op : ops) {
    if (auto c = mlir::dyn_cast<mlir::arith::ConstantIntOp>(op)) {
      constants[c.getResult()] =
          mlir::cast<mlir::IntegerAttr>(c.getValue()).getValue();
      continue;
    }
    if (mlir::isa<mlir::memref::ExpandShapeOp, mlir::memref::CollapseShapeOp,
                  mlir::memref::CastOp, mlir::func::ReturnOp>(op))
      continue;
    auto named = mlir::dyn_cast<mlir::linalg::LinalgOp>(op);
    if (!named)
      return unknown(op);
    std::string written = op->getName().getStringRef().str();
    mlir::linalg::GenericOp g = mlir::dyn_cast<mlir::linalg::GenericOp>(op);
    if (!g) {
      rewriter.setInsertionPoint(op);
      mlir::FailureOr<mlir::linalg::GenericOp> r =
          mlir::linalg::generalizeNamedOp(rewriter, named);
      if (mlir::failed(r))
        return unknown(op);
      g = *r;
    }
    if (!g.hasPureBufferSemantics() || g.getNumDpsInits() != 1)
      return unknown(op, cat("piac has a meaning only for a '", written,
                             "' with one output buffer yet"));
    llvm::SmallVector<mlir::utils::IteratorType> iters =
        g.getIteratorTypesArray();
    llvm::SmallVector<mlir::AffineMap> maps = g.getIndexingMapsArray();
    llvm::SmallVector<int64_t> ranges = g.getStaticLoopRanges();
    std::vector<unsigned> reductions;
    for (unsigned d = 0; d < iters.size(); ++d) {
      if (ranges[d] == mlir::ShapedType::kDynamic)
        return unknown(op, "piac has a meaning only for static extents yet");
      if (iters[d] == mlir::utils::IteratorType::reduction)
        reductions.push_back(d);
    }
    if (reductions.size() > 1)
      return unknown(op, cat("piac has a meaning only for a '", written,
                             "' with at most one reduction dimension yet"));
    std::optional<unsigned> red;
    if (!reductions.empty())
      red = reductions[0];

    // The output.
    mlir::OpOperand *init = g.getDpsInitOperand(0);
    std::optional<Whole> ow = wholeView(f, body, init->get());
    std::optional<Param> out = ow ? paramOf(f, ow->arg) : std::nullopt;
    if (!out || out->scalar)
      return unknown(op, cat("piac has a meaning only for a '", written,
                             "' that writes a whole buffer of integers, of "
                             "a parameter, yet"));
    // Each input: an element of a parameter's buffer, a scalar parameter,
    // or a constant.
    struct Input {
      std::optional<Param> param;
      std::optional<Whole> view;
      mlir::AffineMap map;
      std::optional<llvm::APInt> constant;
      IntTy type;
    };
    std::vector<Input> inputs;
    std::vector<std::string> reads;
    for (mlir::OpOperand *in : g.getDpsInputOperands()) {
      Input i;
      i.map = g.getMatchingIndexingMap(in);
      mlir::Value v = in->get();
      if (auto c = constants.find(v); c != constants.end()) {
        i.constant = c->second;
        if (c->second.getBitWidth() != out->element.width)
          return unknown(op, "piac has a meaning only for a constant of "
                             "the output's type yet");
        i.type = out->element;
      } else if (mlir::isa<mlir::MemRefType>(v.getType())) {
        i.view = wholeView(f, body, v);
        if (i.view)
          i.param = paramOf(f, i.view->arg);
      } else if (auto a = mlir::dyn_cast<mlir::BlockArgument>(v);
                 a && a.getOwner() == &body.getBody().front()) {
        i.param = paramOf(f, a.getArgNumber());
        if (i.param && !i.param->scalar)
          i.param.reset();
      }
      if (!i.constant && !i.param)
        return unknown(op, cat("piac has a meaning only for a '", written,
                               "' whose inputs are parameters' buffers "
                               "viewed whole, scalars or constants yet"));
      if (i.param) {
        if (i.param->name == out->name)
          return unknown(op, cat("piac has a meaning only for a '", written,
                                 "' whose output is not also an input yet"));
        i.type = i.param->element;
        if (!llvm::is_contained(reads, i.param->name))
          reads.push_back(i.param->name);
      }
      inputs.push_back(std::move(i));
    }

    std::string base = prefix.str() + std::to_string(index);
    std::vector<IntTy> argTypes;
    for (const Input &i : inputs)
      argTypes.push_back(i.type);
    argTypes.push_back(out->element);
    Body b = bodyText(g.getRegion().front(), argTypes, out->element,
                      cat(prefix.str(), "body", index));
    if (!b.unknown.empty())
      return unknown(op, b.unknown);
    if (!b.yields || red)
      m.specs.push_back(b.text);
    std::string bodyName = cat(prefix.str(), "body", index);

    auto dimName = [](unsigned d) { return cat("d", d); };
    // The arguments of the scalar body at the loop point `dim` names.
    auto argsAt = [&](const std::function<std::string(unsigned)> &dim)
        -> std::optional<std::string> {
      std::string args;
      for (size_t k = 0; k < inputs.size(); ++k) {
        const Input &i = inputs[k];
        if (!b.used[k])
          continue;
        if (i.constant) {
          args += cat(" ", literal(*i.constant, i.type));
        } else if (i.param->scalar) {
          args += cat(" ", i.param->name);
        } else {
          std::optional<std::string> e =
              elementText(*i.param, *i.view, i.map, dim);
          if (!e)
            return std::nullopt;
          args += cat(" ", *e);
        }
      }
      if (llvm::none_of(b.used, [](bool u) { return u; }))
        args = " ()";
      return args;
    };
    bool readsOut = b.used.back();
    mlir::AffineMap outMap = g.getMatchingIndexingMap(init);
    std::optional<std::string> outElem =
        elementText(*out, *ow, outMap, dimName);
    if (!outElem)
      return unknown(op, "piac has a meaning only for affine indices of "
                         "sums and constant multiples yet");
    // The loop point of every output element: the parallel dimensions,
    // which the output's map must name one each, in order.
    std::string bound, quantifier;
    std::vector<unsigned> parallel;
    for (unsigned d = 0; d < iters.size(); ++d)
      if (!red || d != *red)
        parallel.push_back(d);
    if (outMap.getNumResults() != parallel.size())
      return unknown(op, cat("piac has a meaning only for a '", written,
                             "' whose output map names each parallel "
                             "dimension yet"));
    for (unsigned k = 0; k < parallel.size(); ++k) {
      auto d = mlir::dyn_cast<mlir::AffineDimExpr>(outMap.getResult(k));
      if (!d || d.getPosition() != parallel[k])
        return unknown(op, cat("piac has a meaning only for a '", written,
                               "' whose output map names each parallel "
                               "dimension yet"));
      quantifier += cat(" (", dimName(parallel[k]), " in 0 .. ",
                        ranges[parallel[k]], ")");
    }
    std::string value;
    std::string old = cat("(old ", *outElem, ")");
    if (!red) {
      std::optional<std::string> args = argsAt(dimName);
      if (!args)
        return unknown(op, "piac has a meaning only for affine indices of "
                           "sums and constant multiples yet");
      value = bodyName + *args + (readsOut ? cat(" ", old) : "");
      if (b.yields)
        value = *b.yields == inputs.size() ? old : args->substr(1);
    } else {
      // The fold over the reduction dimension, from the output's old
      // value, in the order of the loop nest: step `n` adds the element at
      // `n - 1`.
      std::string foldName = cat(prefix.str(), "fold", index);
      std::string r = dimName(*red);
      auto stepDim = [&](unsigned d) {
        return d == *red ? cat("(", r, " - 1)") : dimName(d);
      };
      std::optional<std::string> args = argsAt(stepDim);
      if (!args)
        return unknown(op, "piac has a meaning only for affine indices of "
                           "sums and constant multiples yet");
      std::string decls, names;
      for (const std::string &p : reads) {
        decls += cat(" ${", p, "}");
        names += cat(" ", p);
      }
      std::string dims, dimArgs, requiresText;
      for (unsigned d : parallel) {
        dims += cat(" (", dimName(d), " : usize)");
        dimArgs += cat(" ", dimName(d));
        requiresText += cat(dimName(d), " < ", ranges[d], " && ");
      }
      std::string fold =
          cat("let spec ", foldName, " ${generics}", decls,
              " (init : ", out->element.name(), ")", dims, " (", r,
              " : usize) : ", out->element.name(), "\n  @fuel(1)\n  requires ",
              requiresText, r, " <= ", ranges[*red], "\n  decreases ", r,
              "\n= if ", r, " = 0 then init\n  else ", bodyName, *args,
              (readsOut ? cat(" (", foldName, names, " init", dimArgs, " (", r,
                              " - 1))")
                        : ""),
              "\n");
      m.specs.push_back(fold);
      value = cat(foldName, names, " ", old, dimArgs, " ", ranges[*red]);
    }
    std::string ensures = quantifier.empty() ? cat(*outElem, " = ", value)
                                             : cat("forall", quantifier, ". ",
                                                   *outElem, " = ", value);
    OpMeaning om{written, out->name, reads, ensures, "", {}, "", ""};
    if (red) {
      om.fold = cat(prefix.str(), "fold", index);
      for (const std::string &p : reads)
        om.foldParams.emplace_back(p, cat("${", p, "}"));
      om.foldParams.emplace_back("init", out->element.name());
      std::string requiresText;
      for (unsigned d : parallel) {
        om.foldParams.emplace_back(dimName(d), "usize");
        requiresText += cat(dimName(d), " < ", ranges[d], " && ");
      }
      om.foldParams.emplace_back(dimName(*red), "usize");
      om.foldRequires = cat(requiresText, dimName(*red), " <= ", ranges[*red]);
      om.foldMeasure = dimName(*red);
    }
    m.ops.push_back(std::move(om));
    (void)base;
    ++index;
  }
  return m;
}

} // namespace pia::codegen
