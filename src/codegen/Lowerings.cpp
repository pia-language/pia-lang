#include "codegen/Lowerings.h"
#include "codegen/Codegen.h"
#include "codegen/Vectorize.h"
#include "dialect/LibDialect.h"
#include "dialect/PiaDialect.h"

#include <array>
#include <cctype>
#include <map>
#include <optional>
#include <set>
#include <string>

#include "mlir/AsmParser/AsmParser.h"
#include "mlir/Conversion/AffineToStandard/AffineToStandard.h"
#include "mlir/Conversion/UBToLLVM/UBToLLVM.h"
#include "mlir/Conversion/VectorToLLVM/ConvertVectorToLLVMPass.h"
#include "mlir/Dialect/Affine/IR/AffineOps.h"
#include "mlir/Dialect/Arith/IR/Arith.h"
#include "mlir/Dialect/Arith/Transforms/BufferizableOpInterfaceImpl.h"
#include "mlir/Dialect/Bufferization/IR/Bufferization.h"
#include "mlir/Dialect/Bufferization/Transforms/BufferizableOpInterfaceImpl.h"
#include "mlir/Dialect/Bufferization/Transforms/Bufferize.h"
#include "mlir/Dialect/Bufferization/Transforms/FuncBufferizableOpInterfaceImpl.h"
#include "mlir/Dialect/Bufferization/Transforms/OneShotAnalysis.h"
#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/Dialect/Index/IR/IndexDialect.h"
#include "mlir/Dialect/Linalg/IR/Linalg.h"
#include "mlir/Dialect/Linalg/Passes.h"
#include "mlir/Dialect/Linalg/Transforms/AllInterfaces.h"
#include "mlir/Dialect/Math/IR/Math.h"
#include "mlir/Dialect/MemRef/IR/MemRef.h"
#include "mlir/Dialect/MemRef/Transforms/Passes.h"
#include "mlir/Dialect/SCF/IR/SCF.h"
#include "mlir/Dialect/Tensor/IR/Tensor.h"
#include "mlir/Dialect/Tensor/Transforms/BufferizableOpInterfaceImpl.h"
#include "mlir/Dialect/Tensor/Transforms/SubsetOpInterfaceImpl.h"
#include "mlir/Dialect/Transform/IR/TransformDialect.h"
#include "mlir/Dialect/Utils/StaticValueUtils.h"
#include "mlir/Dialect/Vector/IR/VectorOps.h"
#include "mlir/IR/Diagnostics.h"
#include "mlir/IR/IRMapping.h"
#include "mlir/Interfaces/CallInterfaces.h"
#include "mlir/Interfaces/SideEffectInterfaces.h"
#include "mlir/Interfaces/ViewLikeInterface.h"
#include "mlir/Parser/Parser.h"
#include "mlir/Pass/PassManager.h"
#include "support/Cat.h"
#include "transforms/ScalarizeRecords.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/Support/SHA256.h"
#include "llvm/Support/raw_ostream.h"

namespace pia::codegen {

namespace {

constexpr llvm::StringLiteral kText = "pia.lower";
constexpr llvm::StringLiteral kAt = "pia.lower_at";
constexpr llvm::StringLiteral kProved = "pia.lower_proved";
constexpr llvm::StringLiteral kName = "pia.lower_name";
constexpr llvm::StringLiteral kView = "pia.lower_view";
constexpr llvm::StringLiteral kThreaded = "pia.lower_threaded";
// A function whose result lowers to a vector (ADR 0087): the view of the
// buffer its result is stored into.
constexpr llvm::StringLiteral kResultView = "pia.lower_result_view";
constexpr llvm::StringLiteral kDest = "pia.lower_dest";
// The function's `@fp` licence (ADR 0012), which its lowering's float ops
// carry as fast-math flags, and its linalg ops as `kOpLicence`.
constexpr llvm::StringLiteral kFp = "pia.lower_fp";
constexpr llvm::StringLiteral kLowered = "pia.lowered";
// A function whose body is now its lowering, which a `pia_lib.call` of it
// may substitute (ADR 0078).
constexpr llvm::StringLiteral kRule = "pia.lib_rule";
constexpr llvm::StringLiteral kTmp = "pia_lowering";

std::string where(mlir::Location loc) {
  std::string out = "?";
  loc->walk([&](mlir::Location l) {
    auto f = mlir::dyn_cast<mlir::FileLineColLoc>(l);
    if (!f)
      return mlir::WalkResult::advance();
    out = cat(f.getFilename().str(), ":", f.getLine(), ":", f.getColumn());
    return mlir::WalkResult::interrupt();
  });
  return out;
}

std::string printed(mlir::Type t) {
  std::string s;
  llvm::raw_string_ostream os(s);
  t.print(os);
  return s;
}

bool isNameChar(char c) {
  return std::isalnum(static_cast<unsigned char>(c)) || c == '_' || c == '\'';
}

// `file:line:col`, as IRGen writes a location in an attribute, or `def`.
mlir::Location locationOf(mlir::MLIRContext *ctx, llvm::StringRef text,
                          mlir::Location def) {
  auto [rest, column] = text.rsplit(':');
  auto [file, line] = rest.rsplit(':');
  unsigned l = 0, c = 0;
  if (line.getAsInteger(10, l) || column.getAsInteger(10, c))
    return def;
  return mlir::FileLineColLoc::get(ctx, file, l, c);
}

// What `$a` is for a value of a lowered type (ADR 0074, section 3): a view
// of its buffer, argument `i`, made by ops that go before the lowering.
struct View {
  std::string ops;   // on one line, each followed by a space
  std::string value; // the view's SSA name
  mlir::Type type;
  // For a type that lowers to a tensor, `value` and `type` are the tensor
  // of the view, and these the memref it is of, which bufferisation
  // writes in place for a destination (ADR 0074, step 3b).
  std::string memref;
  mlir::Type memrefType;
};

// The view of argument `i` with the shape of its type's `@lower`. An array
// is a static memref with the identity layout, which `expand_shape` gives
// the shape; a slice may start part way into its storage, so it is cast to
// its length, which the body proved, and its view keeps a dynamic offset.
mlir::FailureOr<View> memrefViewOf(mlir::func::FuncOp f, unsigned i,
                                   mlir::DictionaryAttr d) {
  mlir::MLIRContext *ctx = f.getContext();
  mlir::Location at =
      locationOf(ctx, d.getAs<mlir::StringAttr>("at").getValue(), f.getLoc());
  llvm::StringRef type = d.getAs<mlir::StringAttr>("type").getValue();
  llvm::StringRef text = d.getAs<mlir::StringAttr>("text").getValue();
  llvm::ArrayRef<int64_t> shape =
      d.getAs<mlir::DenseI64ArrayAttr>("shape").asArrayRef();
  auto src = mlir::dyn_cast<mlir::MemRefType>(f.getArgument(i).getType());
  if (!src || src.getRank() != 1)
    return mlir::emitError(at) << "the @lower of '" << type
                               << "' views a buffer that codegen does not "
                                  "hold as one memref";
  mlir::Type elem = src.getElementType();
  if (auto e = d.getAs<mlir::StringAttr>("element")) {
    mlir::Type written;
    {
      // A misspelt element is reported below, as not the buffer's.
      mlir::ScopedDiagnosticHandler quiet(
          ctx, [](mlir::Diagnostic &) { return mlir::success(); });
      written = mlir::parseType(e.getValue(), ctx);
    }
    if (written != elem)
      return mlir::emitError(at)
             << "the @lower of '" << type << "' names '" << text
             << "', but its elements are " << printed(elem) << " in MLIR, not '"
             << e.getValue() << "'";
  }
  int64_t count = 1;
  for (int64_t e : shape)
    count *= e;
  std::string arg = cat("%pia_arg", i);
  std::string name = std::to_string(i);
  View v;
  // A vector is a value (ADR 0087): loaded whole from its lanes, which
  // are an array, so the buffer holds exactly them.
  if (d.get("vector")) {
    if (!src.hasStaticShape() || src.getNumElements() != count)
      return mlir::emitError(at)
             << "the @lower of '" << type << "' names '" << text << "', of "
             << count << " lanes, but its buffer is " << printed(src);
    v.type = mlir::VectorType::get(shape, elem);
    std::string zero = cat("%pia_zero", name);
    v.value = cat("%pia_vector", name);
    v.ops =
        cat(zero, " = arith.constant 0 : index ", v.value, " = vector.load ",
            arg, "[", zero, "] : ", printed(src), ", ", printed(v.type), " ");
    return v;
  }
  mlir::MemRefType from = src;
  if (src.hasStaticShape() && src.getLayout().isIdentity()) {
    if (src.getNumElements() != count)
      return mlir::emitError(at)
             << "the @lower of '" << type << "' names '" << text << "', of "
             << count << " elements, but its buffer holds "
             << src.getNumElements();
    v.value = arg;
    v.type = mlir::MemRefType::get(shape, elem);
  } else {
    auto strided = mlir::dyn_cast<mlir::StridedLayoutAttr>(src.getLayout());
    if (!strided || strided.getStrides() != llvm::ArrayRef<int64_t>{1})
      return mlir::emitError(at) << "the @lower of '" << type
                                 << "' views a buffer that is not contiguous";
    from = mlir::MemRefType::get({count}, elem, strided);
    v.value = cat("%pia_cast", name);
    v.ops = cat(v.value, " = memref.cast ", arg, " : ", printed(src), " to ",
                printed(from), " ");
    llvm::SmallVector<int64_t> strides(shape.size(), 1);
    for (size_t k = shape.size() - 1; k > 0; --k)
      strides[k - 1] = strides[k] * shape[k];
    v.type = mlir::MemRefType::get(
        shape, elem,
        mlir::StridedLayoutAttr::get(ctx, mlir::ShapedType::kDynamic, strides));
  }
  if (shape.size() == 1) {
    if (v.value != arg)
      v.type = from;
    return v;
  }
  std::string group, extents;
  for (size_t k = 0; k < shape.size(); ++k) {
    group += (k ? ", " : "") + std::to_string(k);
    extents += (k ? ", " : "") + std::to_string(shape[k]);
  }
  std::string source = v.value;
  v.value = cat("%pia_view", name);
  v.ops += cat(v.value, " = memref.expand_shape ", source, " [[", group,
               "]] output_shape [", extents, "] : ", printed(from), " into ",
               printed(v.type), " ");
  return v;
}

// The view of argument `i` as its lowering splices it: the memref view,
// or for a type that lowers to a tensor, a tensor of it. The tensor is
// `restrict`, the only tensor of its buffer, and only a destination's is
// `writable`, so bufferisation writes no input in place and copies one
// instead, which lowerOne refuses (ADR 0074, section 4).
mlir::FailureOr<View> viewOf(mlir::func::FuncOp f, unsigned i,
                             mlir::DictionaryAttr d) {
  mlir::FailureOr<View> v = memrefViewOf(f, i, d);
  if (mlir::failed(v) || !d.get("tensor"))
    return v;
  auto m = mlir::cast<mlir::MemRefType>(v->type);
  v->memref = v->value;
  v->memrefType = v->type;
  v->type = mlir::RankedTensorType::get(m.getShape(), m.getElementType());
  v->value = cat("%pia_tensor", i);
  v->ops += cat(v->value, " = bufferization.to_tensor ", v->memref, " restrict",
                (f.getArgAttr(i, kDest) ? " writable" : ""), " : ",
                printed(v->memrefType), " to ", printed(v->type), " ");
  return v;
}

// A lowering after splicing: the text, and the views it uses, which go
// before it.
struct Spliced {
  std::string views;
  std::string text;
  // Whether the text defines `$result`, the value codegen returns.
  bool result = false;
  // For a vector result (ADR 0087): the buffer argument it is stored
  // into, and the store, which follows the text.
  std::optional<unsigned> resultBuffer;
  std::string store;
  // The argument a value of a lowered type is returned in, and its view.
  std::optional<unsigned> dest;
  View destView;
  // Whether a view is a tensor, so that the wrapper is bufferised.
  bool tensors = false;
};

// A vector result (ADR 0087): ArrayResults gave the record result a
// buffer, the last argument, and the lowering's value is stored into it.
// Returns the buffer's argument and the vector's type.
mlir::FailureOr<std::pair<unsigned, std::string>>
vectorResult(mlir::func::FuncOp f, mlir::Location at, Spliced &out) {
  auto d = f->getAttrOfType<mlir::DictionaryAttr>(kResultView);
  unsigned n = f.getNumArguments();
  auto buf =
      n ? mlir::dyn_cast<mlir::MemRefType>(f.getArgument(n - 1).getType())
        : mlir::MemRefType();
  llvm::ArrayRef<int64_t> shape =
      d.getAs<mlir::DenseI64ArrayAttr>("shape").asArrayRef();
  if (f.getNumResults() != 0 || !buf || f.getArgAttr(n - 1, kName) ||
      !buf.hasStaticShape() || buf.getShape() != shape)
    return mlir::emitError(at)
           << "@lower splices '$result', a value of '"
           << d.getAs<mlir::StringAttr>("type").getValue() << "', but '"
           << f.getSymName()
           << "' has no buffer of its lanes for it in the compiled function";
  std::string vector =
      printed(mlir::VectorType::get(shape, buf.getElementType()));
  if (!out.resultBuffer) {
    out.resultBuffer = n - 1;
    std::string arg = cat("%pia_arg", n - 1);
    out.store =
        cat("%pia_result_zero = arith.constant 0 : index\nvector.store "
            "%pia_result, ",
            arg, "[%pia_result_zero] : ", printed(buf), ", ", vector, "\n");
  }
  return std::make_pair(n - 1, vector);
}

// The text with each `$name` replaced by the argument's SSA name in the
// wrapper and each `$name.type` by its core type, or by a view of its
// buffer and the view's type for a value of a lowered type. IRGen has
// already checked that every splice names a parameter, so a name with no
// argument here is one the signature rewrites took away.
mlir::FailureOr<Spliced> splice(mlir::func::FuncOp f, llvm::StringRef text,
                                mlir::Location at) {
  std::map<std::string, unsigned> argOf;
  for (unsigned i = 0; i < f.getNumArguments(); ++i)
    if (auto n = f.getArgAttrOfType<mlir::StringAttr>(i, kName))
      argOf.emplace(n.getValue().str(), i);
  Spliced out;
  std::map<unsigned, View> views;
  std::set<unsigned> addresses;
  auto viewFor = [&](unsigned a, mlir::DictionaryAttr d)
      -> mlir::FailureOr<std::map<unsigned, View>::iterator> {
    auto v = views.find(a);
    if (v != views.end())
      return v;
    mlir::FailureOr<View> made = viewOf(f, a, d);
    if (mlir::failed(made))
      return mlir::failure();
    out.views += made->ops;
    out.tensors |= !made->memref.empty();
    return views.emplace(a, std::move(*made)).first;
  };
  // The destination's view comes first: the result is written into it,
  // and `$result.type` of a tensor is its tensor type.
  for (unsigned a = 0; a < f.getNumArguments(); ++a) {
    if (!f.getArgAttr(a, kDest))
      continue;
    out.dest = a;
    if (auto d = f.getArgAttrOfType<mlir::DictionaryAttr>(a, kView)) {
      auto v = viewFor(a, d);
      if (mlir::failed(v))
        return mlir::failure();
      out.destView = (*v)->second;
    }
  }
  for (size_t i = 0; i < text.size(); ++i) {
    if (text[i] != '$') {
      out.text += text[i];
      continue;
    }
    size_t end = i + 1;
    while (end < text.size() && isNameChar(text[end]))
      ++end;
    std::string name = text.substr(i + 1, end - i - 1).str();
    bool type = text.substr(end).starts_with(".type") &&
                (end + 5 == text.size() || !isNameChar(text[end + 5]));
    if (name == "result" && f->hasAttr(kResultView)) {
      mlir::FailureOr<std::pair<unsigned, std::string>> r =
          vectorResult(f, at, out);
      if (mlir::failed(r))
        return mlir::failure();
      i = (type ? end + 5 : end) - 1;
      out.result = true;
      out.text += type ? r->second : "%pia_result";
      continue;
    }
    if (name == "result") {
      if (f.getNumResults() != 1)
        return mlir::emitError(at)
               << "@lower splices '$result', but '" << f.getSymName()
               << "' has " << f.getNumResults()
               << " results in the compiled function";
      i = (type ? end + 5 : end) - 1;
      out.result = true;
      if (type)
        out.text += out.destView.memref.empty() ? printed(f.getResultTypes()[0])
                                                : printed(out.destView.type);
      else
        out.text += "%pia_result";
      continue;
    }
    auto arg = argOf.find(name);
    if (arg == argOf.end())
      return mlir::emitError(at)
             << "@lower splices '$" << name
             << "', which has no value in the compiled function";
    unsigned a = arg->second;
    i = (type ? end + 5 : end) - 1;
    if (auto d = f.getArgAttrOfType<mlir::DictionaryAttr>(a, kView)) {
      auto v = viewFor(a, d);
      if (mlir::failed(v))
        return mlir::failure();
      out.text += type ? printed((*v)->second.type) : (*v)->second.value;
      continue;
    }
    // A function reference is the function's address. A borrowed one is two
    // values, and `.env` is the second, its closure's address.
    if (mlir::isa<mlir::FunctionType>(f.getArgument(a).getType())) {
      if (text.substr(end).starts_with(".env") &&
          (end + 4 == text.size() || !isNameChar(text[end + 4])) &&
          a + 1 < f.getNumArguments() &&
          f.getArgAttr(a + 1, kName) == f.getArgAttr(a, kName)) {
        i = end + 3;
        out.text += cat("%pia_arg", a + 1);
        continue;
      }
      if (addresses.insert(a).second)
        out.views += cat(
            "%pia_address", a, " = builtin.unrealized_conversion_cast %pia_arg",
            a, " : ", printed(f.getArgument(a).getType()), " to !llvm.ptr ");
      out.text += type ? "!llvm.ptr" : cat("%pia_address", a);
      continue;
    }
    out.text += type ? printed(f.getArgument(a).getType()) : cat("%pia_arg", a);
  }
  return out;
}

// `func.func @pia_lowering(<the arguments>) -> <the results> { <views>
// <text> return }`, with the text on lines of its own, so that line n + 1
// of the wrapper is line n of the text. A function whose results are the
// `out` and `inout` values of lowered types returns them as they came in:
// the lowering wrote through their buffers.
mlir::FailureOr<std::string> wrap(mlir::func::FuncOp f, const Spliced &s,
                                  mlir::Location at) {
  std::string out = cat("func.func @", kTmp.str(), "(");
  mlir::FunctionType ft = f.getFunctionType();
  for (unsigned i = 0; i < ft.getNumInputs(); ++i)
    out +=
        cat((i ? ", %pia_arg" : "%pia_arg"), i, ": ", printed(ft.getInput(i)));
  out += ")";
  if (ft.getNumResults()) {
    out += " -> (";
    for (unsigned i = 0; i < ft.getNumResults(); ++i)
      out += (i ? ", " : "") + printed(ft.getResult(i));
    out += ")";
  }
  out += cat(" { ", s.views, "\n", s.text, "\n");
  // A value of a lowered type is returned in its destination: a tensor
  // `$result` is written into the destination's buffer, and a memref
  // lowering wrote it already (ADR 0074, section 4).
  if (s.dest) {
    unsigned d = *s.dest;
    if (ft.getNumResults() != 1 || ft.getResult(0) != ft.getInput(d))
      return mlir::emitError(at)
             << "the @lower of '" << f.getSymName()
             << "' returns its destination, which codegen cannot return "
                "as it came in";
    if (s.result)
      out += cat("%pia_written = bufferization.materialize_in_destination "
                 "%pia_result in ",
                 s.destView.value, " : (", printed(s.destView.type), ", ",
                 printed(s.destView.type), ") -> ", printed(s.destView.type),
                 "\n");
    out += cat("return %pia_arg", d, " : ", printed(ft.getResult(0)), "\n");
    return cat(out, "}\n");
  }
  llvm::SmallVector<unsigned> threaded;
  for (unsigned i = 0; i < ft.getNumInputs(); ++i)
    if (f.getArgAttr(i, kThreaded))
      threaded.push_back(i);
  if (!threaded.empty()) {
    bool same = threaded.size() == ft.getNumResults();
    for (unsigned k = 0; same && k < threaded.size(); ++k)
      same = ft.getInput(threaded[k]) == ft.getResult(k);
    if (!same)
      return mlir::emitError(at)
             << "the @lower of '" << f.getSymName()
             << "' has 'out' or 'inout' values that codegen cannot return "
                "as they came in";
    std::string values, types;
    for (unsigned k = 0; k < threaded.size(); ++k) {
      values += (k ? ", %pia_arg" : "%pia_arg") + std::to_string(threaded[k]);
      types += (k ? ", " : "") + printed(ft.getResult(k));
    }
    out += cat("return ", values, " : ", types, "\n");
  } else if (s.resultBuffer) {
    // A vector result goes into its buffer (ADR 0087).
    out += cat(s.store, "return\n");
  } else if (s.result) {
    // `$result` is the value (ADR 0078, section 2).
    out += cat("return %pia_result : ", printed(ft.getResult(0)), "\n");
  } else if (!ft.getNumResults()) {
    // A function that returns a value says what with its own `return`, or
    // defines `$result`.
    out += "return\n";
  }
  return cat(out, "}\n");
}

// The ops a lowering uses, for the trust report. A named linalg op's body
// is generated from its definition, not written in the text, so its ops are
// not listed; a `linalg.generic`'s body is written, so its are.
std::vector<std::string> opsOf(mlir::func::FuncOp tmp) {
  std::set<std::string> ops;
  tmp.walk<mlir::WalkOrder::PreOrder>([&](mlir::Operation *op) {
    if (op == tmp.getOperation())
      return mlir::WalkResult::advance();
    llvm::StringRef name = op->getName().getStringRef();
    if (name != "func.return")
      ops.insert(name.str());
    if (mlir::isa<mlir::linalg::LinalgOp>(op) &&
        !mlir::isa<mlir::linalg::GenericOp>(op))
      return mlir::WalkResult::skip();
    return mlir::WalkResult::advance();
  });
  return {ops.begin(), ops.end()};
}

// Line `n` of `text`, counting from 1.
std::string spliceLine(llvm::StringRef text, unsigned n) {
  for (unsigned l = 1; l < n; ++l)
    text = text.split('\n').second;
  return text.split('\n').first.str();
}

std::string sha256(llvm::StringRef text) {
  std::array<uint8_t, 32> digest = llvm::SHA256::hash(llvm::ArrayRef<uint8_t>(
      reinterpret_cast<const uint8_t *>(text.data()), text.size()));
  return llvm::toHex(digest, /*LowerCase=*/true);
}

// The argument of `tmp`'s entry block that `v` is, or views through
// memref's view ops (`expand_shape`, `subview`, `reinterpret_cast`, a
// `cast`), or nothing.
std::optional<unsigned> argumentOf(mlir::func::FuncOp tmp, mlir::Value v) {
  for (;;) {
    if (auto a = mlir::dyn_cast<mlir::BlockArgument>(v)) {
      if (a.getOwner() == &tmp.getBody().front())
        return a.getArgNumber();
      return std::nullopt;
    }
    mlir::Operation *def = v.getDefiningOp();
    if (auto view = mlir::dyn_cast_or_null<mlir::ViewLikeOpInterface>(def)) {
      v = view.getViewSource();
      continue;
    }
    if (auto cast = mlir::dyn_cast_or_null<mlir::memref::CastOp>(def)) {
      v = cast.getSource();
      continue;
    }
    return std::nullopt;
  }
}

// Whether a lowering of `f` may write the buffer of argument `i`: an
// `out` or `inout` parameter, or a buffer codegen added, such as an array
// result's. Other parameters are inputs (ADR 0065, section 1).
bool writable(mlir::func::FuncOp f, unsigned i) {
  if (!f.getArgAttr(i, kName) || f.getArgAttr(i, kDest))
    return true;
  auto mods = f.getArgAttrOfType<mlir::StringAttr>(
      i, PiaDialect::getModifiersAttrName());
  if (!mods)
    return false;
  llvm::SmallVector<llvm::StringRef> words;
  mods.getValue().split(words, ' ', -1, /*KeepEmpty=*/false);
  return llvm::is_contained(words, "out") || llvm::is_contained(words, "inout");
}

// The operand-effect check: the MLIR form writes, frees or hands to code
// whose effects MLIR does not know, only buffers the Pia signature lets it
// write. `linalg` ops write their `outs`, so a read-only buffer among them
// is an error, as is a `memref.store` into one.
// A lowering with `$result` gives only its result, so it may write no
// buffer at all (ADR 0078, section 2).
mlir::LogicalResult checkEffects(mlir::func::FuncOp f, mlir::func::FuncOp tmp,
                                 mlir::Location at, bool resultOnly) {
  auto param = [&](unsigned i) {
    auto n = f.getArgAttrOfType<mlir::StringAttr>(i, kName);
    return n ? n.getValue().str() : cat("#", i);
  };
  auto readOnly = [&](mlir::Value v) -> std::optional<unsigned> {
    if (!mlir::isa<mlir::BaseMemRefType>(v.getType()))
      return std::nullopt;
    std::optional<unsigned> i = argumentOf(tmp, v);
    // A vector result's buffer is codegen's, and only the store after the
    // text writes it. A destination is where `$result` goes (ADR 0074,
    // section 4).
    if (i && !f.getArgAttr(*i, kDest) &&
        ((resultOnly && f.getArgAttr(*i, kName)) || !writable(f, *i)))
      return i;
    return std::nullopt;
  };
  auto refuse = [&](mlir::Operation *op, unsigned i, llvm::StringRef how) {
    if (resultOnly)
      return mlir::emitError(at)
             << "the @lower of '" << f.getSymName() << "' " << how << " '$"
             << param(i) << "' in '" << op->getName()
             << "', but a lowering that defines '$result' gives only its "
                "result and may not write any buffer (ADR 0078)";
    return mlir::emitError(at)
           << "the @lower of '" << f.getSymName() << "' " << how << " '$"
           << param(i) << "' in '" << op->getName() << "', but '" << param(i)
           << "' is not an 'out' or 'inout' parameter, so the lowering may "
              "only read it (ADR 0065)";
  };
  mlir::WalkResult r = tmp.walk([&](mlir::Operation *op) {
    if (op == tmp.getOperation() || mlir::isa<mlir::ViewLikeOpInterface>(op) ||
        mlir::isa<mlir::memref::CastOp>(op))
      return mlir::WalkResult::advance();
    auto effects = mlir::dyn_cast<mlir::MemoryEffectOpInterface>(op);
    if (!effects) {
      // An op whose effects are its regions' is checked op by op inside;
      // any other may do anything with the buffers it is given.
      if (op->hasTrait<mlir::OpTrait::HasRecursiveMemoryEffects>())
        return mlir::WalkResult::advance();
      for (mlir::Value v : op->getOperands())
        if (std::optional<unsigned> i = readOnly(v)) {
          (void)refuse(op, *i, "passes");
          return mlir::WalkResult::interrupt();
        }
      return mlir::WalkResult::advance();
    }
    llvm::SmallVector<mlir::MemoryEffects::EffectInstance> list;
    effects.getEffects(list);
    for (const mlir::MemoryEffects::EffectInstance &e : list) {
      if (!mlir::isa<mlir::MemoryEffects::Write, mlir::MemoryEffects::Free>(
              e.getEffect()))
        continue;
      mlir::Value v = e.getValue();
      if (!v)
        continue;
      if (std::optional<unsigned> i = readOnly(v)) {
        (void)refuse(op, *i,
                     mlir::isa<mlir::MemoryEffects::Free>(e.getEffect())
                         ? "frees"
                         : "writes");
        return mlir::WalkResult::interrupt();
      }
    }
    return mlir::WalkResult::advance();
  });
  return mlir::failure(r.wasInterrupted());
}

// Puts the function's `@fp` licence on its lowering's float ops, where
// LLVM reads it once they are loops, and on each linalg op, where the
// vectoriser reads it (a named op's body is not written in the text, so
// the licence could not be written there).
void license(mlir::func::FuncOp tmp, mlir::arith::FastMathFlagsAttr fp) {
  tmp.walk([&](mlir::Operation *op) {
    if (mlir::isa<mlir::linalg::LinalgOp>(op))
      op->setAttr(kLinalgLicence, fp);
    auto fm = mlir::dyn_cast<mlir::arith::ArithFastMathInterface>(op);
    if (!fm)
      return;
    mlir::StringRef name = fm.getFastMathAttrName();
    auto had = op->getAttrOfType<mlir::arith::FastMathFlagsAttr>(name);
    mlir::arith::FastMathFlags flags =
        had ? had.getValue() | fp.getValue() : fp.getValue();
    op->setAttr(name,
                mlir::arith::FastMathFlagsAttr::get(op->getContext(), flags));
  });
}

mlir::FailureOr<Lowering> lowerOne(mlir::func::FuncOp f) {
  mlir::MLIRContext *ctx = f.getContext();
  llvm::StringRef text = f->getAttrOfType<mlir::StringAttr>(kText).getValue();
  mlir::Location at = f.getLoc();
  if (auto a = f->getAttrOfType<mlir::StringAttr>(kAt))
    at = locationOf(ctx, a.getValue(), at);
  mlir::FailureOr<Spliced> s = splice(f, text, at);
  if (mlir::failed(s))
    return mlir::failure();
  mlir::FailureOr<std::string> wrapper = wrap(f, *s, at);
  if (mlir::failed(wrapper))
    return mlir::failure();
  const std::string *spliced = &s->text;

  // MLIR's first diagnostic, which is the one that names the mistake; the
  // ones after it follow from it.
  std::string message;
  unsigned line = 0, column = 0;
  mlir::OwningOpRef<mlir::ModuleOp> parsed;
  {
    mlir::ScopedDiagnosticHandler handler(ctx, [&](mlir::Diagnostic &d) {
      if (!message.empty() ||
          d.getSeverity() != mlir::DiagnosticSeverity::Error)
        return mlir::success();
      message = d.str();
      d.getLocation()->walk([&](mlir::Location l) {
        auto fl = mlir::dyn_cast<mlir::FileLineColLoc>(l);
        if (!fl)
          return mlir::WalkResult::advance();
        line = fl.getLine();
        column = fl.getColumn();
        return mlir::WalkResult::interrupt();
      });
      return mlir::success();
    });
    mlir::ParserConfig config(ctx);
    parsed =
        mlir::parseSourceString<mlir::ModuleOp>(*wrapper, config, "@lower");
  }
  auto tmp = parsed ? parsed->lookupSymbol<mlir::func::FuncOp>(kTmp)
                    : mlir::func::FuncOp();
  if (!tmp) {
    unsigned lines = 1 + llvm::count(*spliced, '\n');
    // piac prints MLIR's diagnostics without their notes, so where the
    // mistake is goes in the message itself.
    std::string context;
    if (line > 1 && line - 1 <= lines) {
      context = cat(" (line ", line - 1, ", column ", column,
                    " of the MLIR after splicing: '",
                    spliceLine(*spliced, line - 1), "')");
    } else {
      context = cat(" (the MLIR is the body of a function with the signature "
                    "of '",
                    f.getSymName().str(),
                    "', followed by 'return' when it returns nothing; one that "
                    "returns a value ends with its own 'return')");
    }
    mlir::emitError(at) << "the @lower of '" << f.getSymName()
                        << "' is not valid MLIR: " << message << context;
    return mlir::failure();
  }

  // The ops the text uses, before bufferisation, which the trust report
  // lists: `bufferization.to_tensor` says the pass ran, and is trusted as
  // the rest of the pipeline is (ADR 0074, section 5).
  std::vector<std::string> ops = opsOf(tmp);

  // Tensors become the buffers they view. One-shot bufferisation writes a
  // destination in place, and an input is never writable, so any buffer
  // it adds, or copy it makes, is storage the program did not ask for,
  // which nothing allocates behind its back (ADR 0074, section 4). What
  // is left is memref code, which the operand-effect check reads.
  if (s->tensors) {
    mlir::bufferization::OneShotBufferizationOptions options;
    mlir::bufferization::BufferizationState state;
    mlir::bufferization::BufferizationStatistics stats;
    // MLIR's first diagnostic, given in the message, at the attribute.
    std::string first;
    mlir::LogicalResult done = mlir::success();
    {
      mlir::ScopedDiagnosticHandler quiet(ctx, [&](mlir::Diagnostic &d) {
        if (first.empty() && d.getSeverity() == mlir::DiagnosticSeverity::Error)
          first = d.str();
        return mlir::success();
      });
      done =
          mlir::bufferization::runOneShotBufferize(tmp, options, state, &stats);
    }
    if (mlir::failed(done)) {
      mlir::emitError(at) << "the @lower of '" << f.getSymName()
                          << "' could not be bufferised: " << first;
      return mlir::failure();
    }
    // A result computed in place is written into its destination by a
    // copy of the buffer onto itself, which does nothing.
    unsigned copies = 0;
    tmp.walk([&](mlir::memref::CopyOp c) {
      if (c.getSource() == c.getTarget())
        c.erase();
      else
        ++copies;
    });
    if (stats.numBufferAlloc || copies) {
      auto count = [](int64_t n, llvm::StringRef one, llvm::StringRef many) {
        return cat(n, " ", (n == 1 ? one : many).str());
      };
      std::string what =
          stats.numBufferAlloc
              ? cat(count(stats.numBufferAlloc, "buffer", "buffers"),
                    " of its own")
              : std::string();
      if (copies)
        what += (what.empty() ? "" : " and ") + count(copies, "copy", "copies");
      mlir::emitError(at)
          << "the @lower of '" << f.getSymName() << "' needs " << what
          << " after bufferisation; a tensor op may write in place only "
             "into its 'moved mutable' destination, and nothing allocates "
             "behind the program's back (ADR 0074, section 4)";
      return mlir::failure();
    }
  }

  if (mlir::failed(checkEffects(f, tmp, at, s->result)))
    return mlir::failure();

  // The views are part of the code, so the hash covers them.
  std::string code =
      s->views.empty() ? *spliced : cat(s->views, "\n", *spliced);
  Lowering l{f.getSymName().str(),
             where(at),
             code,
             sha256(code),
             std::move(ops),
             meaningOf(f, tmp, "${f}'"),
             static_cast<bool>(f->getAttr(kProved))};
  // Errors in later passes, such as an op the pipeline cannot lower, point
  // at the attribute rather than at the parser's buffer.
  tmp.walk([&](mlir::Operation *op) { op->setLoc(at); });
  if (auto fp = f->getAttrOfType<mlir::arith::FastMathFlagsAttr>(kFp))
    license(tmp, fp);
  for (mlir::Block &b : tmp.getBody())
    for (mlir::BlockArgument a : b.getArguments())
      a.setLoc(at);
  f.getBody().takeBody(tmp.getBody());
  return l;
}

void unmark(mlir::func::FuncOp f) {
  f->removeAttr(kText);
  f->removeAttr(kResultView);
  f->removeAttr(kAt);
  f->removeAttr(kProved);
  f->removeAttr(kFp);
  for (unsigned i = 0; i < f.getNumArguments(); ++i) {
    f.removeArgAttr(i, kName);
    f.removeArgAttr(i, kView);
    f.removeArgAttr(i, kThreaded);
    f.removeArgAttr(i, kDest);
    f.removeArgAttr(i, "pia.lower_access");
  }
}

// Each call of a function with a lowering becomes `pia_lib.call` (ADR
// 0078, step 1), which names the function whose body is its meaning, until
// `lowerLibCalls` substitutes or expands it. Calls from C reach the function
// itself, whose body the lowering replaces.
void markLibCalls(mlir::ModuleOp module,
                  llvm::ArrayRef<mlir::func::FuncOp> marked) {
  llvm::DenseSet<mlir::StringAttr> lowered;
  for (mlir::func::FuncOp f : marked)
    lowered.insert(f.getSymNameAttr());
  llvm::SmallVector<mlir::func::CallOp> calls;
  module.walk([&](mlir::func::CallOp call) {
    if (lowered.contains(call.getCalleeAttr().getAttr()))
      calls.push_back(call);
  });
  for (mlir::func::CallOp call : calls) {
    mlir::OpBuilder b(call);
    auto op = lib::CallOp::create(b, call.getLoc(), call.getResultTypes(),
                                  call.getCalleeAttr(), call.getOperands(),
                                  mlir::UnitAttr());
    for (mlir::NamedAttribute a : call->getDiscardableAttrs())
      op->setAttr(a.getName(), a.getValue());
    call.replaceAllUsesWith(op.getResults());
    call.erase();
  }
}

} // namespace

void loadLoweringDialects(mlir::MLIRContext &ctx) {
  // How a lowering's tensors become buffers (ADR 0074, step 3b).
  mlir::DialectRegistry registry;
  mlir::arith::registerBufferizableOpInterfaceExternalModels(registry);
  mlir::bufferization::registerBufferizableOpInterfaceExternalModels(registry);
  mlir::bufferization::func_ext::registerBufferizableOpInterfaceExternalModels(
      registry);
  mlir::linalg::registerAllDialectInterfaceImplementations(registry);
  mlir::tensor::registerBufferizableOpInterfaceExternalModels(registry);
  mlir::tensor::registerSubsetOpInterfaceExternalModels(registry);
  ctx.appendDialectRegistry(registry);
  ctx.loadDialect<mlir::affine::AffineDialect, mlir::arith::ArithDialect,
                  mlir::bufferization::BufferizationDialect,
                  mlir::func::FuncDialect, mlir::index::IndexDialect,
                  mlir::linalg::LinalgDialect, mlir::math::MathDialect,
                  mlir::memref::MemRefDialect, mlir::scf::SCFDialect,
                  mlir::tensor::TensorDialect,
                  mlir::transform::TransformDialect,
                  mlir::vector::VectorDialect, lib::LibDialect>();
}

mlir::LogicalResult applyLowerings(mlir::ModuleOp module, bool enabled,
                                   std::vector<Lowering> *applied) {
  llvm::SmallVector<mlir::func::FuncOp> marked;
  for (auto f : module.getOps<mlir::func::FuncOp>())
    if (f->hasAttr(kText))
      marked.push_back(f);
  if (marked.empty())
    return mlir::success();
  if (enabled)
    loadLoweringDialects(*module.getContext());
  else
    module.getContext()->loadDialect<lib::LibDialect>();
  markLibCalls(module, marked);
  bool ok = true, lowered = false;
  for (mlir::func::FuncOp f : marked) {
    if (enabled && !f.isExternal()) {
      mlir::FailureOr<Lowering> l = lowerOne(f);
      if (mlir::failed(l)) {
        ok = false;
      } else {
        lowered = true;
        f->setAttr(kRule, mlir::UnitAttr::get(module.getContext()));
        if (applied)
          applied->push_back(std::move(*l));
      }
    }
    unmark(f);
  }
  if (lowered)
    module->setAttr(kLowered, mlir::UnitAttr::get(module.getContext()));
  return mlir::success(ok);
}

mlir::FailureOr<std::vector<Lowering>>
describeLowerings(mlir::ModuleOp module) {
  std::vector<Lowering> out;
  if (llvm::none_of(module.getOps<mlir::func::FuncOp>(),
                    [](mlir::func::FuncOp f) { return f->hasAttr(kText); }))
    return out;
  mlir::OwningOpRef<mlir::ModuleOp> copy = module.clone();
  eraseContracts(*copy);
  if (mlir::failed(transforms::scalarizeRecords(*copy)) ||
      mlir::failed(lowerToCore(*copy)) ||
      mlir::failed(applyLowerings(*copy, /*enabled=*/true, &out)))
    return mlir::failure();
  return out;
}

mlir::LogicalResult checkLowerings(mlir::ModuleOp module) {
  if (llvm::none_of(module.getOps<mlir::func::FuncOp>(),
                    [](mlir::func::FuncOp f) { return f->hasAttr(kText); }))
    return mlir::success();
  mlir::OwningOpRef<mlir::ModuleOp> copy = module.clone();
  {
    // What lowerToCore cannot compile yet is codegen's to report, when
    // and if the program is compiled; the verifier may still prove it.
    mlir::ScopedDiagnosticHandler quiet(
        module.getContext(),
        [](mlir::Diagnostic &) { return mlir::success(); });
    eraseContracts(*copy);
    if (mlir::failed(transforms::scalarizeRecords(*copy)) ||
        mlir::failed(lowerToCore(*copy)))
      return mlir::success();
  }
  return applyLowerings(*copy, /*enabled=*/true);
}

// Whether a call of `f` may be replaced by `f`'s body: one block, ending in
// `return`, that allocates nothing, since a copy inside a loop would
// allocate on every iteration.
static bool substitutable(mlir::func::FuncOp f) {
  if (!f->hasAttr(kRule) || !f.getBody().hasOneBlock() ||
      !mlir::isa<mlir::func::ReturnOp>(f.getBody().front().getTerminator()))
    return false;
  mlir::WalkResult r = f.walk([](mlir::Operation *op) {
    auto effects = mlir::dyn_cast<mlir::MemoryEffectOpInterface>(op);
    if (effects && effects.hasEffect<mlir::MemoryEffects::Allocate>())
      return mlir::WalkResult::interrupt();
    return mlir::WalkResult::advance();
  });
  return !r.wasInterrupted();
}

// Whether a lowering's MLIR ends by its shape alone: no `scf.while`, no
// branch between blocks, no call and no inline assembly, and every
// `scf.for` steps by a positive constant. Linalg, vector, affine and
// arithmetic ops always end.
static bool endsByShape(mlir::func::FuncOp f) {
  mlir::WalkResult r = f.getBody().walk([](mlir::Operation *op) {
    if (op->getNumSuccessors() > 0 ||
        mlir::isa<mlir::scf::WhileOp, mlir::CallOpInterface>(op) ||
        op->getName().getStringRef() == "llvm.inline_asm")
      return mlir::WalkResult::interrupt();
    if (auto loop = mlir::dyn_cast<mlir::scf::ForOp>(op)) {
      std::optional<int64_t> step = mlir::getConstantIntValue(loop.getStep());
      if (!step || *step <= 0)
        return mlir::WalkResult::interrupt();
    }
    return mlir::WalkResult::advance();
  });
  return !r.wasInterrupted();
}

void markLoweringsThatMayNotEnd(mlir::ModuleOp module) {
  llvm::DenseSet<mlir::StringAttr> open;
  mlir::UnitAttr mark = mlir::UnitAttr::get(module.getContext());
  for (auto f : module.getOps<mlir::func::FuncOp>())
    if (f->hasAttr(kRule) && !f.isExternal() && !endsByShape(f)) {
      open.insert(f.getSymNameAttr());
      f->setAttr(kMayNotEnd, mark);
    }
  if (open.empty())
    return;
  module.walk([&](lib::CallOp call) {
    if (open.contains(call.getCalleeAttr().getAttr()))
      if (auto f = call->getParentOfType<mlir::func::FuncOp>())
        f->setAttr(kMayNotEnd, mark);
  });
}

void lowerLibCalls(mlir::ModuleOp module) {
  llvm::SmallVector<lib::CallOp> calls;
  module.walk([&](lib::CallOp call) { calls.push_back(call); });
  for (lib::CallOp call : calls) {
    mlir::OpBuilder b(call);
    auto callee = module.lookupSymbol<mlir::func::FuncOp>(call.getCalleeAttr());
    // Substitute: the rule's MLIR, which is the callee's body, in place of
    // the call.
    if (callee && substitutable(callee)) {
      mlir::Block &body = callee.getBody().front();
      mlir::IRMapping map;
      map.map(body.getArguments(), call.getArgs());
      for (mlir::Operation &op : body.without_terminator())
        b.clone(op, map);
      llvm::SmallVector<mlir::Value> results;
      for (mlir::Value v : body.getTerminator()->getOperands())
        results.push_back(map.lookupOrDefault(v));
      call.replaceAllUsesWith(results);
      call.erase();
      continue;
    }
    // Expand: a call of the function, whose body is the Pia body.
    auto expanded =
        mlir::func::CallOp::create(b, call.getLoc(), call.getCalleeAttr(),
                                   call.getResultTypes(), call.getArgs());
    for (mlir::NamedAttribute a : call->getDiscardableAttrs())
      expanded->setAttr(a.getName(), a.getValue());
    call.replaceAllUsesWith(expanded.getResults());
    call.erase();
  }
  for (auto f : module.getOps<mlir::func::FuncOp>())
    f->removeAttr(kRule);
}

bool takeLoweredMark(mlir::ModuleOp module) {
  return static_cast<bool>(module->removeAttr(kLowered));
}

void addLoweringPasses(mlir::OpPassManager &pm) {
  pm.addPass(mlir::createConvertLinalgToLoopsPass());
  pm.addPass(mlir::memref::createExpandStridedMetadataPass());
  pm.addPass(mlir::createLowerAffinePass());
  // `vector` values of library types (ADR 0087) become LLVM's fixed
  // vectors, which instruction selection maps to NEON and AVX2.
  pm.addPass(mlir::createConvertVectorToLLVMPass());
  // The padding value of a vectorised linalg op's reads (Vectorize.h),
  // never read since every read is in bounds.
  pm.addPass(mlir::createUBToLLVMConversionPass());
}

} // namespace pia::codegen
