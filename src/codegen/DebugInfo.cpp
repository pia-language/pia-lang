#include "codegen/DebugInfo.h"

#include <functional>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <tuple>
#include <vector>

#include "dialect/PiaDialect.h"
#include "mlir/Dialect/LLVMIR/LLVMDialect.h"
#include "mlir/Dialect/LLVMIR/Transforms/Passes.h"
#include "mlir/IR/Builders.h"
#include "mlir/IR/BuiltinAttributes.h"
#include "mlir/IR/Dominance.h"
#include "mlir/IR/Location.h"
#include "mlir/Interfaces/DataLayoutInterfaces.h"
#include "mlir/Interfaces/SideEffectInterfaces.h"
#include "mlir/Pass/PassManager.h"
#include "sema/Sema.h"
#include "support/Cat.h"
#include "transforms/ScalarizeRecords.h"
#include "transforms/WaitLoc.h"
#include "llvm/ADT/MapVector.h"
#include "llvm/BinaryFormat/Dwarf.h"
#include "llvm/IR/DebugInfoMetadata.h"
#include "llvm/IR/InstIterator.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/IntrinsicInst.h"
#include "llvm/IR/Module.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/Path.h"
#include "llvm/TargetParser/Triple.h"
#include "llvm/Transforms/Utils/ModuleUtils.h"

namespace pia::codegen {

namespace {

// A function's Pia name from its symbol. A public function's body is
// `__pia_f`, or `__pia$M$f` in a module, whose C entry point has the source
// name (codegen.md, "C ABI", and abi.md).
llvm::StringRef piaName(llvm::StringRef symbol) {
  llvm::StringRef name = symbol;
  if (name.consume_front("__pia$")) {
    auto [module, function] = name.rsplit('$');
    return function.empty() ? module : function;
  }
  name.consume_front("__pia_");
  return name;
}

// The file and line a location names, looking through the wrappers
// lowering puts around IRGen's FileLineColLoc.
mlir::FileLineColLoc fileLoc(mlir::Location loc) {
  if (auto f = mlir::dyn_cast<mlir::FileLineColLoc>(loc))
    return f;
  if (auto n = mlir::dyn_cast<mlir::NameLoc>(loc))
    return fileLoc(n.getChildLoc());
  if (auto o = mlir::dyn_cast<mlir::OpaqueLoc>(loc))
    return fileLoc(o.getFallbackLocation());
  if (transforms::WaitedAt w = transforms::waitedAt(loc))
    return fileLoc(w.own);
  if (auto c = mlir::dyn_cast<mlir::CallSiteLoc>(loc))
    return fileLoc(c.getCaller());
  if (auto fused = mlir::dyn_cast<mlir::FusedLoc>(loc))
    for (mlir::Location l : fused.getLocations())
      if (mlir::FileLineColLoc f = fileLoc(l))
        return f;
  return {};
}

// A DWARF file as clang writes one: the path piac was given, relative to
// the directory it ran in. A debugger finds the source from the two.
mlir::LLVM::DIFileAttr diFile(mlir::MLIRContext *ctx, llvm::StringRef path) {
  llvm::SmallString<256> cwd;
  if (llvm::sys::path::is_absolute(path) || llvm::sys::fs::current_path(cwd))
    cwd.clear();
  return mlir::LLVM::DIFileAttr::get(ctx, path, cwd);
}

// A local IRGen named (`debugName` in Gen.cpp) that a value holds, or
// holds part of: `q` is the local, and `q.x` its field `x`, which
// ScalarizeRecords keeps once it drops the record. Beside the name is the
// whole local's Pia type, the type's text and, for a type holding variants,
// their constructors.
struct Local {
  llvm::StringRef root, path;
  mlir::Type type;
  mlir::DictionaryAttr meta;
  // For a local of a waited function, the function and the wait it is at.
  mlir::Attribute function;
  mlir::LocationAttr wait;
};

llvm::SmallVector<Local> localsOf(mlir::Location loc) {
  llvm::SmallVector<Local> out;
  if (transforms::WaitedAt w = transforms::waitedAt(loc)) {
    out = localsOf(w.own);
    for (Local &l : out) {
      l.function = w.function;
      l.wait = w.wait;
    }
    return out;
  }
  loc->walk([&](mlir::Location l) {
    auto n = mlir::dyn_cast<mlir::NameLoc>(l);
    if (!n)
      return mlir::WalkResult::advance();
    auto f = mlir::dyn_cast<mlir::FusedLoc>(n.getChildLoc());
    auto meta =
        f ? mlir::dyn_cast_or_null<mlir::DictionaryAttr>(f.getMetadata())
          : mlir::DictionaryAttr();
    mlir::TypeAttr type =
        meta ? meta.getAs<mlir::TypeAttr>("type") : mlir::TypeAttr();
    if (type) {
      auto [root, path] = n.getName().getValue().split('.');
      out.push_back({root, path, type.getValue(), meta, {}, {}});
    }
    return mlir::WalkResult::skip();
  });
  return out;
}

using mlir::LLVM::DITypeAttr;

// What lowering keeps of a Pia value in one LLVM value, and where it is in
// the variable as the debugger sees it. A scalar is one value. A buffer is
// a memref descriptor: five arguments of a function, or one struct an op
// computes. The debugger sees a slice as its data pointer and length, and
// an array as its data.
struct Piece {
  std::string path; // "" for the whole value, "x", "Dot.x"
  uint64_t offset = 0;
  mlir::Type llvm;    // a scalar's LLVM type
  uint64_t bits = 0;  // a scalar's size to the debugger
  mlir::Type element; // a buffer's element
  bool slice = false; // a buffer with a length
};

// A Pia type to the debugger, and its pieces. Records are structs, with
// their fields in order and each aligned to its size, as C lays them out;
// a distinct type is a typedef of the type it wraps; a variant is a struct
// whose `tag` is an enumeration of its constructors, beside each payload.
// A slice is `{ptr, len}`; an array is its elements, behind a pointer
// inside another type.
struct Layout {
  DITypeAttr type;
  DITypeAttr array; // an array's elements, for a variable that is one
  uint64_t size = 0, align = 8;
  llvm::SmallVector<Piece> pieces;
  bool scalar() const {
    return pieces.size() == 1 && pieces[0].path.empty() && pieces[0].llvm;
  }
};

class Types {
public:
  Types(mlir::MLIRContext *ctx, mlir::DictionaryAttr cases, uint64_t ptrBits,
        mlir::DictionaryAttr boxes = {}, mlir::ArrayAttr frames = {})
      : ctx_(ctx), cases_(cases), boxes_(boxes), frames_(frames),
        ptrBits_(ptrBits) {}

  Layout get(mlir::Type t) {
    if (auto i = mlir::dyn_cast<pia::IntType>(t)) {
      unsigned bits = i.getStorageWidth();
      return scalar(t, mlir::IntegerType::get(ctx_, bits), bits,
                    i.isSigned() ? llvm::dwarf::DW_ATE_signed
                                 : llvm::dwarf::DW_ATE_unsigned);
    }
    if (t.isInteger(1))
      return scalar(t, t, 8, llvm::dwarf::DW_ATE_boolean);
    if (auto f = mlir::dyn_cast<mlir::FloatType>(t))
      return scalar(t, t, f.getWidth(), llvm::dwarf::DW_ATE_float);
    if (auto r = mlir::dyn_cast<pia::RecordType>(t))
      return record(r);
    if (auto s = mlir::dyn_cast<pia::SliceType>(t))
      return buffer(t, s.getElementType(), std::nullopt);
    if (auto a = mlir::dyn_cast<pia::ArrayType>(t))
      return buffer(t, a.getElementType(), a.getLength());
    return {};
  }

  // A record whose `@lower` is a vector, such as `simd f32 4`. A local
  // one lives in a buffer of its lanes, which each lowered op loads whole
  // and stores back (ArrayResults.cpp makes it from the call that computes
  // it), so it is described as an array is: its storage, behind the
  // buffer's data pointer. To the debugger it is a struct of its `lanes`
  // field, an array marked as a vector as clang describes a vector type,
  // so gdb prints `{lanes = {1, 2, 3, 4}}` and `print v.lanes[2]` reads
  // one lane.
  Layout vector(pia::RecordType r, llvm::StringRef field) {
    std::optional<unsigned> i = r.fieldIndex(field);
    auto a = i ? mlir::dyn_cast<pia::ArrayType>(r.getFieldTypes()[*i])
               : pia::ArrayType();
    Layout e = a ? get(a.getElementType()) : Layout();
    if (!e.scalar())
      return {};
    uint64_t k = a.getLength(), bits = e.size * k;
    auto count = mlir::IntegerAttr::get(mlir::IntegerType::get(ctx_, 64), k);
    DITypeAttr lanes = mlir::LLVM::DICompositeTypeAttr::get(
        ctx_, llvm::dwarf::DW_TAG_array_type, /*name=*/{}, /*file=*/{},
        /*line=*/0, /*scope=*/{}, e.type, mlir::LLVM::DIFlags::Vector, bits,
        /*align=*/0, /*dataLocation=*/{}, /*rank=*/{}, /*allocated=*/{},
        /*associated=*/{}, /*identifier=*/{}, /*discriminator=*/{},
        {mlir::LLVM::DISubrangeAttr::get(ctx_, count, {}, {}, {})});
    Layout l;
    l.array = composite(
        llvm::dwarf::DW_TAG_structure_type, sema::typeName(r), {}, bits,
        {mlir::cast<mlir::LLVM::DINodeAttr>(
            derived(llvm::dwarf::DW_TAG_member, field, lanes, bits, 0))});
    l.size = l.align = ptrBits_;
    l.type =
        derived(llvm::dwarf::DW_TAG_pointer_type, "", l.array, ptrBits_, 0);
    Piece p;
    p.element = e.pieces[0].llvm;
    l.pieces.push_back(std::move(p));
    return l;
  }

private:
  mlir::StringAttr str(llvm::StringRef s) {
    return mlir::StringAttr::get(ctx_, s);
  }

  DITypeAttr basic(llvm::StringRef name, uint64_t bits, unsigned encoding) {
    return mlir::LLVM::DIBasicTypeAttr::get(ctx_, llvm::dwarf::DW_TAG_base_type,
                                            str(name), bits, encoding);
  }

  DITypeAttr derived(unsigned tag, llvm::StringRef name, DITypeAttr base,
                     uint64_t bits, uint64_t offset) {
    return mlir::LLVM::DIDerivedTypeAttr::get(
        ctx_, tag, name.empty() ? mlir::StringAttr() : str(name),
        /*file=*/{}, /*line=*/0, /*scope=*/{}, base, bits, /*align=*/0, offset,
        /*dwarfAddressSpace=*/std::nullopt, mlir::LLVM::DIFlags::Zero,
        /*extraData=*/{});
  }

  DITypeAttr composite(unsigned tag, llvm::StringRef name, DITypeAttr base,
                       uint64_t bits,
                       llvm::ArrayRef<mlir::LLVM::DINodeAttr> elements) {
    return mlir::LLVM::DICompositeTypeAttr::get(
        ctx_, tag, name.empty() ? mlir::StringAttr() : str(name),
        /*file=*/{}, /*line=*/0, /*scope=*/{}, base, mlir::LLVM::DIFlags::Zero,
        bits, /*align=*/0, /*dataLocation=*/{},
        /*rank=*/{}, /*allocated=*/{}, /*associated=*/{}, /*identifier=*/{},
        /*discriminator=*/{}, elements);
  }

  Layout scalar(mlir::Type pia, mlir::Type llvmType, uint64_t bits,
                unsigned encoding) {
    Layout l;
    l.type = basic(sema::typeName(pia), bits, encoding);
    l.size = l.align = bits;
    Piece p;
    p.llvm = llvmType;
    p.bits = bits;
    l.pieces.push_back(std::move(p));
    return l;
  }

  Layout record(pia::RecordType r) {
    std::string name = sema::typeName(r);
    auto fields = r.getFieldNames();
    // A distinct type (ADR 0064) is a record of one `raw#` field.
    if (fields.size() == 1 && fields[0].getValue().starts_with("raw#")) {
      Layout inner = get(r.getFieldTypes()[0]);
      if (!inner.type)
        return {};
      inner.type = derived(llvm::dwarf::DW_TAG_typedef, name, inner.type,
                           /*bits=*/0, /*offset=*/0);
      prefix(inner.pieces, fields[0].getValue(), 0);
      return inner;
    }
    mlir::ArrayAttr ctors =
        cases_ ? cases_.getAs<mlir::ArrayAttr>(name) : mlir::ArrayAttr();
    Layout l;
    llvm::SmallVector<mlir::LLVM::DINodeAttr> members;
    for (auto [i, field] : llvm::enumerate(fields)) {
      if (r.isSpecField(i))
        continue;
      Layout f = get(r.getFieldTypes()[i]);
      if (!f.type)
        continue;
      if (ctors && field.getValue() == "tag")
        f.type = tags(name, f, ctors);
      uint64_t offset = llvm::alignTo(l.size, f.align);
      members.push_back(mlir::cast<mlir::LLVM::DINodeAttr>(
          derived(llvm::dwarf::DW_TAG_member, field.getValue(), f.type, f.size,
                  offset)));
      prefix(f.pieces, field.getValue(), offset);
      l.pieces.append(f.pieces.begin(), f.pieces.end());
      l.size = offset + f.size;
      l.align = std::max(l.align, f.align);
    }
    l.size = llvm::alignTo(l.size, l.align);
    if (mlir::DictionaryAttr f = frameOf(r)) {
      l.type = frame(r, f, members, l.size);
      return l;
    }
    l.type = composite(llvm::dwarf::DW_TAG_structure_type, name, {}, l.size,
                       members);
    if (auto held =
            boxes_ ? boxes_.getAs<mlir::ArrayAttr>(name) : mlir::ArrayAttr())
      if (DITypeAttr t = box(name, l.size, held))
        l.type = t;
    return l;
  }

  // What `splitGenerators` found that the frame `r` holds, if it is one
  // (`debugFrame` in src/transforms/Generators.cpp).
  mlir::DictionaryAttr frameOf(pia::RecordType r) {
    if (frames_)
      for (mlir::Attribute a : frames_)
        if (auto d = mlir::cast<mlir::DictionaryAttr>(a);
            d.getAs<mlir::TypeAttr>("type").getValue() == r)
          return d;
    return {};
  }

  // A member of a frame, at an offset in bits, and the scalars it holds,
  // named as `p.x` from it.
  struct Part {
    std::string name;
    DITypeAttr type;
    uint64_t size = 0, offset = 0;
    std::vector<Part> scalars;
  };

  // A struct or union of `parts` that starts at `base`. lldb reads no
  // struct whose members overlap, so locals that are one value share an
  // anonymous union, and a record whose fields lie among another's is its
  // scalars.
  Part together(unsigned tag, llvm::StringRef name, const std::string &type,
                std::vector<Part> parts, std::optional<uint64_t> base = {}) {
    Part out;
    out.name = name.str();
    for (const Part &p : parts)
      if (p.scalars.empty()) {
        out.scalars.push_back(p);
      } else {
        for (Part leaf : p.scalars) {
          leaf.name = cat(p.name, ".", leaf.name);
          out.scalars.push_back(std::move(leaf));
        }
      }
    auto byOffset = [](const Part &x, const Part &y) {
      return x.offset < y.offset;
    };
    llvm::stable_sort(parts, byOffset);
    uint64_t end = 0;
    for (size_t i = 0; i < parts.size(); ++i) {
      if (tag == llvm::dwarf::DW_TAG_structure_type && i &&
          parts[i].offset < end && parts[i].offset != parts[i - 1].offset) {
        parts = out.scalars;
        llvm::stable_sort(parts, byOffset);
        break;
      }
      end = std::max(end, parts[i].offset + parts[i].size);
    }
    out.offset = base.value_or(parts.front().offset);
    end = out.offset;
    auto member = [&](const Part &p, uint64_t from) {
      return mlir::cast<mlir::LLVM::DINodeAttr>(derived(
          llvm::dwarf::DW_TAG_member, p.name, p.type, p.size, p.offset - from));
    };
    llvm::SmallVector<mlir::LLVM::DINodeAttr> members;
    for (size_t i = 0; i < parts.size();) {
      size_t j = i;
      Part same;
      llvm::SmallVector<mlir::LLVM::DINodeAttr> shared;
      for (; j < parts.size() && parts[j].offset == parts[i].offset; ++j) {
        shared.push_back(member(parts[j], parts[i].offset));
        same.size = std::max(same.size, parts[j].size);
      }
      same.offset = parts[i].offset;
      end = std::max(end, same.offset + same.size);
      if (j - i == 1 || tag != llvm::dwarf::DW_TAG_structure_type) {
        for (; i < j; ++i)
          members.push_back(member(parts[i], out.offset));
        continue;
      }
      same.type =
          composite(llvm::dwarf::DW_TAG_union_type, "", {}, same.size, shared);
      members.push_back(member(same, out.offset));
      i = j;
    }
    out.size = end - out.offset;
    out.type = composite(tag, type, {}, out.size, members);
    return out;
  }

  // A generator's frame (#77), as what it means and not as the words it is:
  //
  //   { state; item; params { n; .. }; locals { line_5 { i; .. }; .. } }
  //
  // A task's holds what it returned as `value`, and its state names its
  // chain of waits: `line_9_next_4` is stopped at line 4 of `next`, which
  // line 9 waits on, and its locals are a struct for each function of the
  // chain, by its name.
  //
  // `state` is an enumeration, `ended` or the line of the `yield` the
  // generator is stopped at. `locals` is a union with a struct for each
  // `yield` that has locals to resume with, by the same name, since a slot
  // of the frame holds one local at one `yield` and another at the next.
  DITypeAttr frame(pia::RecordType r, mlir::DictionaryAttr info,
                   llvm::ArrayRef<mlir::LLVM::DINodeAttr> fields,
                   uint64_t bits) {
    constexpr unsigned structure = llvm::dwarf::DW_TAG_structure_type;
    std::string name = sema::typeName(r);
    // `gen'state`, `gen'item`, a `gen'n` for each parameter, and the slots,
    // `gen'slot0` and on, which come last.
    std::vector<Part> parts, params;
    // A task that returns nothing holds no value.
    auto returned = info.getAs<mlir::IntegerAttr>("task");
    const size_t fixed = returned && returned.getInt() == 0 ? 1 : 2;
    llvm::SmallVector<uint64_t> slots;
    for (mlir::LLVM::DINodeAttr field : fields) {
      auto d = mlir::cast<mlir::LLVM::DIDerivedTypeAttr>(field);
      Part p;
      llvm::StringRef n = d.getName().getValue();
      if (!n.consume_front("gen'"))
        n.consume_front("task'");
      p.name = n.str();
      p.type = d.getBaseType();
      p.size = d.getSizeInBits();
      p.offset = d.getOffsetInBits();
      if (parts.size() < fixed)
        parts.push_back(std::move(p));
      else if (p.name == cat("slot", slots.size()))
        slots.push_back(p.offset);
      else
        params.push_back(std::move(p));
    }
    std::vector<Part> places;
    llvm::SmallVector<mlir::LLVM::DINodeAttr> states;
    auto state = [&](llvm::StringRef shown, uint64_t value) {
      states.push_back(mlir::LLVM::DIEnumeratorAttr::get(
          ctx_, str(shown),
          mlir::IntegerAttr::get(mlir::IntegerType::get(ctx_, 64), value),
          /*isUnsigned=*/true));
    };
    state("ended", 0);
    if (info.get("task"))
      state("not_started", 0xffffffff);
    std::set<std::string> taken;
    for (auto [k, a] : llvm::enumerate(info.getAs<mlir::ArrayAttr>("yields"))) {
      auto yield = mlir::cast<mlir::DictionaryAttr>(a);
      mlir::Location stop = yield.getAs<mlir::LocationAttr>("at");
      mlir::FileLineColLoc at = fileLoc(stop);
      std::string place = std::to_string(at ? at.getLine() : 0);
      for (mlir::Location l = stop;;) {
        transforms::WaitedAt w = transforms::waitedAt(l);
        if (!w)
          break;
        l = w.wait;
        mlir::FileLineColLoc from = fileLoc(l);
        place = cat(from ? from.getLine() : 0, "_", w.name(), "_", place);
      }
      place = cat("line_", place);
      if (taken.count(place))
        place = cat(place, "_col_", at ? at.getColumn() : 0);
      if (taken.count(place))
        place = cat(place, "_", k + 1);
      taken.insert(place);
      state(place, k + 1);
      // Each local's scalars, by its name, with the wait it is at.
      struct Held {
        Local local;
        std::map<std::string, uint64_t> at;
      };
      llvm::MapVector<std::pair<mlir::Attribute, llvm::StringRef>, Held> held;
      auto used = yield.getAs<mlir::DenseI64ArrayAttr>("slots").asArrayRef();
      for (auto [slot, l] :
           llvm::zip(used, yield.getAs<mlir::ArrayAttr>("locals")))
        for (const Local &local :
             localsOf(mlir::Location(mlir::cast<mlir::LocationAttr>(l))))
          if (size_t(slot) < slots.size()) {
            Held &h = held[{waitOf(local), local.root}];
            h.local = local;
            h.at[local.path.str()] = slots[slot];
          }
      // What each function in the chain of waits keeps, the task's own
      // first, as a debugger lists a stack from its entry.
      std::vector<Part> chain;
      const bool waits = bool(transforms::waitedAt(stop));
      for (mlir::Location l = stop;;) {
        transforms::WaitedAt w = transforms::waitedAt(l);
        std::string function =
            w ? w.name().str() : name.substr(0, name.rfind('\''));
        std::string within = cat(name, ".", place);
        if (waits)
          within = cat(within, ".", function);
        std::vector<Part> here;
        for (auto &[key, h] : held) {
          if (key.first != (w ? mlir::Attribute(mlir::LocationAttr(w.wait))
                              : mlir::Attribute()))
            continue;
          Types types(ctx_, h.local.meta.getAs<mlir::DictionaryAttr>("cases"),
                      ptrBits_, boxes_, frames_);
          if (std::optional<Part> p =
                  types.kept(key.second, h.local.type, "", h.at, within))
            here.push_back(std::move(*p));
        }
        if (!here.empty())
          chain.insert(chain.begin(),
                       together(structure, waits ? function : place, within,
                                std::move(here), slots.front()));
        if (!w)
          break;
        l = w.wait;
      }
      // A slot may hold a local of two of them, such as an argument.
      if (waits && !chain.empty())
        places.push_back(together(llvm::dwarf::DW_TAG_union_type, place,
                                  cat(name, ".", place), std::move(chain)));
      else if (!chain.empty())
        places.push_back(std::move(chain.front()));
    }
    parts[0].type =
        composite(llvm::dwarf::DW_TAG_enumeration_type, cat(name, ".state"),
                  parts[0].type, parts[0].size, states);
    if (!params.empty())
      parts.push_back(together(structure, "params", cat(name, ".params"),
                               std::move(params)));
    if (!places.empty())
      parts.push_back(together(llvm::dwarf::DW_TAG_union_type, "locals",
                               cat(name, ".locals"), std::move(places)));
    llvm::SmallVector<mlir::LLVM::DINodeAttr> members;
    for (const Part &p : parts)
      members.push_back(mlir::cast<mlir::LLVM::DINodeAttr>(derived(
          llvm::dwarf::DW_TAG_member, p.name, p.type, p.size, p.offset)));
    return composite(structure, name, {}, bits, members);
  }

  // The wait whose function `l` is a local of, or null.
  static mlir::Attribute waitOf(const Local &l) {
    return l.wait ? mlir::Attribute(l.wait) : mlir::Attribute();
  }

  // The local or field `name` of type `t`, whose scalars are where `at`
  // says, by their paths in the local: a frame has a slot for each scalar
  // field of a record, wherever there was room. None when it keeps no part
  // of it. Its struct is named for the place, since lldb takes two types of
  // one name for one type.
  std::optional<Part> kept(llvm::StringRef name, mlir::Type t,
                           const std::string &path,
                           const std::map<std::string, uint64_t> &at,
                           const std::string &within) {
    std::string whole = cat(within, ".", name.str());
    auto r = mlir::dyn_cast<pia::RecordType>(t);
    if (!r) {
      auto it = at.find(path);
      Layout l = it == at.end() ? Layout() : get(t);
      // An array is a pointer to its elements, as a record's array field is,
      // and a slice that and its length.
      if (!l.scalar() && l.pieces.size() != 1)
        return std::nullopt;
      return Part{name.str(), l.type, l.size, it->second, {}};
    }
    std::string type = sema::typeName(r);
    auto fields = r.getFieldNames();
    auto inner = [&](size_t i, llvm::StringRef shown) {
      std::string f = fields[i].getValue().str();
      return kept(shown, r.getFieldTypes()[i],
                  path.empty() ? f : cat(path, ".", f), at, whole);
    };
    if (fields.size() == 1 && fields[0].getValue().starts_with("raw#")) {
      std::optional<Part> p = inner(0, name);
      if (p)
        p->type = derived(llvm::dwarf::DW_TAG_typedef, type, p->type, 0, 0);
      return p;
    }
    mlir::ArrayAttr ctors =
        cases_ ? cases_.getAs<mlir::ArrayAttr>(type) : mlir::ArrayAttr();
    std::vector<Part> parts;
    for (size_t i = 0; i < fields.size(); ++i) {
      std::optional<Part> p =
          r.isSpecField(i) ? std::nullopt : inner(i, fields[i].getValue());
      if (!p)
        continue;
      if (ctors && p->name == "tag")
        p->type = tags(type, get(r.getFieldTypes()[i]), ctors);
      parts.push_back(std::move(*p));
    }
    if (parts.empty())
      return std::nullopt;
    return together(llvm::dwarf::DW_TAG_structure_type, name, whole,
                    std::move(parts));
  }

  // A box over a concept is one cache line of words (ADR 0046, the
  // cache-line amendment), which code reads word by word: to the debugger,
  // its descriptor's address, which gdb and lldb print with the
  // descriptor's symbol, `<pia$t$square$Shape>`, so it says what the box
  // holds; the lease's two words; and the inline storage as a union of
  // each type the module boxes there, laid out in C's layout as the box
  // packs it. A type too large for the storage is held out of line, and
  // the storage is then the address of its block.
  DITypeAttr box(llvm::StringRef name, uint64_t bits, mlir::ArrayAttr held) {
    constexpr uint64_t kObjectWord = 3; // kBoxObjectWord in Codegen.cpp
    uint64_t at = kObjectWord * ptrBits_;
    if (bits <= at)
      return {};
    DITypeAttr word =
        derived(llvm::dwarf::DW_TAG_pointer_type, "", {}, ptrBits_, 0);
    auto member = [&](llvm::StringRef field, DITypeAttr type, uint64_t size,
                      uint64_t offset) {
      return mlir::cast<mlir::LLVM::DINodeAttr>(
          derived(llvm::dwarf::DW_TAG_member, field, type, size, offset));
    };
    llvm::SmallVector<mlir::LLVM::DINodeAttr> objects;
    bool outline = false;
    for (mlir::Attribute a : held) {
      auto d = mlir::dyn_cast<mlir::DictionaryAttr>(a);
      auto type = d ? d.getAs<mlir::TypeAttr>("type") : mlir::TypeAttr();
      if (!type)
        continue;
      Layout o = get(type.getValue());
      if (!o.type || o.array)
        continue;
      if (o.size <= bits - at)
        objects.push_back(
            member(sema::typeName(type.getValue()), o.type, o.size, 0));
      else
        outline = true;
    }
    // An object out of line is in a block after its control block, whose
    // address the storage holds.
    if (outline)
      objects.push_back(member("block", word, ptrBits_, 0));
    llvm::SmallVector<mlir::LLVM::DINodeAttr> members{
        member("descriptor", word, ptrBits_, 0),
        member("lease", word, ptrBits_, ptrBits_),
        member("lease_table", word, ptrBits_, 2 * ptrBits_)};
    if (!objects.empty())
      members.push_back(
          member("object",
                 composite(llvm::dwarf::DW_TAG_union_type,
                           (name + ".object").str(), {}, bits - at, objects),
                 bits - at, at));
    return composite(llvm::dwarf::DW_TAG_structure_type, name, {}, bits,
                     members);
  }

  // A variant's tag, as an enumeration of its constructors.
  DITypeAttr tags(llvm::StringRef variant, const Layout &tag,
                  mlir::ArrayAttr ctors) {
    llvm::SmallVector<mlir::LLVM::DINodeAttr> values;
    for (auto [i, c] : llvm::enumerate(ctors))
      values.push_back(mlir::LLVM::DIEnumeratorAttr::get(
          ctx_, mlir::cast<mlir::StringAttr>(c),
          mlir::IntegerAttr::get(mlir::IntegerType::get(ctx_, 64), i),
          /*isUnsigned=*/true));
    return composite(llvm::dwarf::DW_TAG_enumeration_type,
                     (variant + ".tag").str(), tag.type, tag.size, values);
  }

  Layout buffer(mlir::Type t, mlir::Type element,
                std::optional<uint64_t> length) {
    if (auto r = mlir::dyn_cast<pia::RecordType>(element))
      return records(t, r, length);
    Layout e = get(element);
    if (!e.scalar())
      return {};
    DITypeAttr ptr =
        derived(llvm::dwarf::DW_TAG_pointer_type, "", e.type, ptrBits_, 0);
    Layout l;
    Piece p;
    p.element = e.pieces[0].llvm;
    p.slice = !length;
    l.pieces.push_back(std::move(p));
    l.align = ptrBits_;
    if (length) {
      auto count =
          mlir::IntegerAttr::get(mlir::IntegerType::get(ctx_, 64), *length);
      l.array = composite(
          llvm::dwarf::DW_TAG_array_type, "", e.type, e.size * *length,
          {mlir::LLVM::DISubrangeAttr::get(ctx_, count, {}, {}, {})});
      l.size = ptrBits_;
      l.type =
          derived(llvm::dwarf::DW_TAG_pointer_type, "", l.array, ptrBits_, 0);
      return l;
    }
    l.size = 2 * ptrBits_;
    l.type = composite(
        llvm::dwarf::DW_TAG_structure_type, sema::typeName(t), {}, l.size,
        {mlir::cast<mlir::LLVM::DINodeAttr>(
             derived(llvm::dwarf::DW_TAG_member, "ptr", ptr, ptrBits_, 0)),
         mlir::cast<mlir::LLVM::DINodeAttr>(
             derived(llvm::dwarf::DW_TAG_member, "len",
                     basic("usize", ptrBits_, llvm::dwarf::DW_ATE_unsigned),
                     ptrBits_, ptrBits_))});
    return l;
  }

  // A buffer of records is one buffer per field (ScalarizeRecords), as
  // a struct of arrays is in C: to the debugger, a struct with each
  // field's data pointer, named for the field, and a slice's one length
  // after them, so `print ps.x[1]` reads field `x` of element 1. Only
  // records of scalar fields, so far.
  Layout records(mlir::Type t, pia::RecordType r,
                 std::optional<uint64_t> length) {
    if (cases_ && cases_.get(sema::typeName(r)))
      return {};
    Layout l;
    llvm::SmallVector<mlir::LLVM::DINodeAttr> members;
    auto fields = r.getFieldNames();
    for (auto [i, field] : llvm::enumerate(fields)) {
      if (r.isSpecField(i))
        continue;
      Layout f = get(r.getFieldTypes()[i]);
      if (!f.scalar() || field.getValue().starts_with("raw#"))
        return {};
      DITypeAttr ptr =
          derived(llvm::dwarf::DW_TAG_pointer_type, "", f.type, ptrBits_, 0);
      members.push_back(mlir::cast<mlir::LLVM::DINodeAttr>(
          derived(llvm::dwarf::DW_TAG_member, field.getValue(), ptr, ptrBits_,
                  l.size)));
      Piece p;
      p.path = field.getValue().str();
      p.offset = l.size;
      p.element = f.pieces[0].llvm;
      l.pieces.push_back(std::move(p));
      l.size += ptrBits_;
    }
    if (l.pieces.empty())
      return {};
    // The fields' buffers share one length, stored once, after them.
    if (!length) {
      l.pieces.back().slice = true;
      members.push_back(mlir::cast<mlir::LLVM::DINodeAttr>(
          derived(llvm::dwarf::DW_TAG_member, "len",
                  basic("usize", ptrBits_, llvm::dwarf::DW_ATE_unsigned),
                  ptrBits_, l.size)));
      l.size += ptrBits_;
    }
    l.align = ptrBits_;
    l.type = composite(llvm::dwarf::DW_TAG_structure_type, sema::typeName(t),
                       {}, l.size, members);
    return l;
  }

  static void prefix(llvm::SmallVectorImpl<Piece> &pieces,
                     llvm::StringRef field, uint64_t offset) {
    for (Piece &p : pieces) {
      p.path = p.path.empty() ? field.str() : (field + "." + p.path).str();
      p.offset += offset;
    }
  }

  mlir::MLIRContext *ctx_;
  mlir::DictionaryAttr cases_, boxes_;
  mlir::ArrayAttr frames_; // each generator's frame, by type
  uint64_t ptrBits_;
};

mlir::LLVM::DIExpressionAttr expression(
    mlir::MLIRContext *ctx,
    llvm::ArrayRef<std::pair<unsigned, llvm::SmallVector<uint64_t>>> ops) {
  llvm::SmallVector<mlir::LLVM::DIExpressionElemAttr> elems;
  for (auto &[op, args] : ops)
    elems.push_back(mlir::LLVM::DIExpressionElemAttr::get(ctx, op, args));
  return mlir::LLVM::DIExpressionAttr::get(ctx, elems);
}

mlir::LLVM::DIExpressionAttr fragment(mlir::MLIRContext *ctx, uint64_t offset,
                                      uint64_t bits) {
  return expression(ctx, {{llvm::dwarf::DW_OP_LLVM_fragment, {offset, bits}}});
}

bool isZero(mlir::Value v) {
  auto c = v.getDefiningOp<mlir::LLVM::ConstantOp>();
  auto i =
      c ? mlir::dyn_cast<mlir::IntegerAttr>(c.getValue()) : mlir::IntegerAttr();
  return i && i.getValue().isZero();
}

// A memref descriptor of rank 1, as an op computes it.
bool isDescriptor(mlir::Type t) {
  auto s = mlir::dyn_cast<mlir::LLVM::LLVMStructType>(t);
  return s && s.getBody().size() == 5 &&
         mlir::isa<mlir::LLVM::LLVMPointerType>(s.getBody()[1]);
}

// `v` as the LLVM lowering made it: a `pia.debug_local` is no op of LLVM's,
// so a buffer it names is cast back to a memref for it.
mlir::Value lowered(mlir::Value v) {
  auto cast = v.getDefiningOp<mlir::UnrealizedConversionCastOp>();
  return cast && cast.getInputs().size() == 1 ? cast.getInputs()[0] : v;
}

// What an assignment gives a local in optimised code, from the function's
// location (`debugSet` in Gen.cpp).
struct Set {
  Local local;
  mlir::FileLineColLoc from, to; // `to` is null for the function's end
  bool kills;
  mlir::ArrayAttr pieces;

  mlir::DictionaryAttr piece(llvm::StringRef path) const {
    for (auto p : pieces.getAsRange<mlir::DictionaryAttr>())
      if (p.getAs<mlir::StringAttr>("name").getValue().split('.').second ==
          path)
        return p;
    return {};
  }
};

std::vector<Set> setsOf(mlir::Location loc) {
  std::vector<Set> out;
  loc->walk([&](mlir::Location l) {
    auto f = mlir::dyn_cast<mlir::FusedLoc>(l);
    auto list = f ? mlir::dyn_cast_or_null<mlir::ArrayAttr>(f.getMetadata())
                  : mlir::ArrayAttr();
    if (!list)
      return mlir::WalkResult::advance();
    for (auto d : list.getAsRange<mlir::DictionaryAttr>()) {
      auto meta = d.getAs<mlir::DictionaryAttr>("meta");
      out.push_back({{d.getAs<mlir::StringAttr>("name").getValue(),
                      "",
                      meta.getAs<mlir::TypeAttr>("type").getValue(),
                      meta,
                      {},
                      {}},
                     d.getAs<mlir::FileLineColLoc>("from"),
                     d.getAs<mlir::FileLineColLoc>("to"),
                     d.contains("kills"),
                     d.getAs<mlir::ArrayAttr>("pieces")});
    }
    return mlir::WalkResult::interrupt();
  });
  return out;
}

// The ops that run first after the assignment `set` stands for. Lowering
// keeps the program's order for ops with effects and for branches, so the
// first of those from the source after it is one, with the ops before it
// that are from there too: a pure op may have been hoisted, and is no sign
// by itself. A copy of the code that a pass made, such as the loop that
// finishes a vectorised one, has a place of its own.
llvm::SmallVector<mlir::Operation *>
placesOf(mlir::LLVM::LLVMFuncOp f, const Set &set, mlir::DominanceInfo &dom) {
  auto position = [](mlir::FileLineColLoc l) {
    return std::pair(l.getLine(), l.getColumn());
  };
  auto follows = [&](mlir::Operation &op) {
    mlir::FileLineColLoc l = fileLoc(op.getLoc());
    return l && l.getFilename() == set.from.getFilename() &&
           position(l) > position(set.from) &&
           (!set.to || position(l) <= position(set.to));
  };
  llvm::SmallVector<mlir::Operation *> out;
  for (mlir::Block &block : f.getBody()) {
    if (llvm::any_of(out, [&](mlir::Operation *p) {
          return dom.dominates(p->getBlock(), &block);
        }))
      continue;
    for (mlir::Operation &op : block) {
      if (!follows(op) || (!op.hasTrait<mlir::OpTrait::IsTerminator>() &&
                           mlir::isMemoryEffectFree(&op)))
        continue;
      mlir::Operation *place = &op;
      for (mlir::Operation *p = op.getPrevNode(); p; p = p->getPrevNode()) {
        if (follows(*p))
          place = p;
        else if (!p->hasTrait<mlir::OpTrait::ConstantLike>())
          break;
      }
      out.push_back(place);
      break;
    }
  }
  return out;
}

// A Pia constant as one of the LLVM type its local has.
mlir::TypedAttr constantOf(mlir::Attribute value, mlir::Type t) {
  auto i = mlir::dyn_cast<mlir::IntegerAttr>(value);
  auto to = mlir::dyn_cast_or_null<mlir::IntegerType>(t);
  if (!i || !to)
    return {};
  return mlir::IntegerAttr::get(to, i.getValue().sextOrTrunc(to.getWidth()));
}

// Describes each local and parameter IRGen named to the debugger. A
// variable is its name and Pia type within the function: Pia has no
// shadowing, so the name is unique while it is in scope, and each
// assignment of a `mutable` local is one more value of it.
//
// Optimised, each value gets an `llvm.intr.dbg.value` after the op that
// computes it, or at the top of the block whose argument carries it; a
// piece of a record is a fragment of it. Debug records are no uses to
// LLVM, so they change no code, and they are added after every MLIR pass
// for the same reason. At -O0, as clang does, each variable has a stack
// slot that every value of it is stored to, laid out as its DWARF type is,
// and described by `llvm.intr.dbg.declare`, so it can be read anywhere in
// its function.
void addVariables(
    mlir::LLVM::LLVMFuncOp f, mlir::LLVM::DISubprogramAttr sub,
    mlir::LLVM::DIFileAttr file, bool optimised, llvm::ArrayRef<Set> sets,
    llvm::function_ref<mlir::LLVM::DISubprogramAttr(mlir::Attribute)> waited) {
  mlir::MLIRContext *ctx = f.getContext();
  auto ptrType = mlir::LLVM::LLVMPointerType::get(ctx);
  uint64_t ptrBits = mlir::DataLayout::closest(f).getTypeSizeInBits(ptrType);
  struct Def {
    size_t piece;
    llvm::SmallVector<mlir::Value>
        values; // one, a slice's two, or a descriptor's five
    mlir::Location at;
    mlir::Operation *after; // null for a block argument
    // Where an assignment gave the local a value computed before (`Set`).
    mlir::Operation *before = nullptr;
    mlir::TypedAttr constant = {}; // with no `values`, what it is if known
  };
  struct Var {
    std::string name;
    Layout layout;
    unsigned line = 0, arg = 0;
    mlir::LLVM::DIFileAttr file;
    std::vector<Def> defs;
    mlir::Attribute function; // the waited function it is a local of, if any
  };
  std::vector<Var> vars;
  std::map<std::tuple<std::string, const void *, const void *>, size_t> byKey;
  auto module = f->getParentOfType<mlir::ModuleOp>();
  auto boxes =
      module ? module->getAttrOfType<mlir::DictionaryAttr>("pia.debug_boxes")
             : mlir::DictionaryAttr();
  auto frames = module
                    ? module->getAttrOfType<mlir::ArrayAttr>("pia.debug_frames")
                    : mlir::ArrayAttr();
  constexpr size_t none = ~size_t(0);
  // The variable a local names, or `none` for one whose type the debugger
  // is not told of yet.
  auto varOf = [&](const Local &local) -> size_t {
    auto key = std::make_tuple(
        local.root.str(), local.type.getAsOpaquePointer(),
        local.wait ? mlir::Attribute(local.wait).getAsOpaquePointer()
                   : nullptr);
    auto [it, fresh] = byKey.emplace(key, vars.size());
    if (fresh) {
      Types types(ctx, local.meta.getAs<mlir::DictionaryAttr>("cases"), ptrBits,
                  boxes, frames);
      auto lanes = local.meta.getAs<mlir::StringAttr>("vector");
      auto r = mlir::dyn_cast<pia::RecordType>(local.type);
      Layout layout = lanes && r ? types.vector(r, lanes.getValue())
                                 : types.get(local.type);
      vars.push_back({local.root.str(),
                      std::move(layout),
                      0,
                      0,
                      file,
                      {},
                      local.function});
      if (auto arg = local.meta.getAs<mlir::IntegerAttr>("arg"))
        vars.back().arg = unsigned(arg.getInt());
    }
    return vars[it->second].layout.type ? it->second : none;
  };
  auto pieceOf = [&](size_t v, llvm::StringRef path) -> size_t {
    for (auto [i, p] : llvm::enumerate(vars[v].layout.pieces))
      if (p.path == path)
        return i;
    return none;
  };
  // Whether `value` is what lowering made of piece `i`.
  auto fits = [&](size_t v, size_t i, mlir::Value value) {
    const Piece &p = vars[v].layout.pieces[i];
    return p.llvm ? value.getType() == p.llvm : isDescriptor(value.getType());
  };
  // Whether `value` is a loop's counter, kept as an index wider than piece
  // `i`, whose low bits it is.
  auto isWider = [&](mlir::Value value, size_t v, size_t i) {
    auto have = mlir::dyn_cast<mlir::IntegerType>(value.getType());
    auto want = mlir::dyn_cast_or_null<mlir::IntegerType>(
        vars[v].layout.pieces[i].llvm);
    return have && want && have.getWidth() > want.getWidth();
  };
  auto note = [&](size_t v, mlir::Location at, unsigned arg) {
    Var &var = vars[v];
    if (arg)
      var.arg = var.arg ? std::min(var.arg, arg) : arg;
    // The variable is declared where its first value is, wherever codegen
    // moved its storage to (`atStart` in Codegen.cpp).
    mlir::Location first = at;
    at->walk([&](mlir::Location l) {
      auto f = mlir::dyn_cast<mlir::FusedLoc>(l);
      auto meta =
          f ? mlir::dyn_cast_or_null<mlir::DictionaryAttr>(f.getMetadata())
            : mlir::DictionaryAttr();
      if (auto declared =
              meta ? meta.getAs<mlir::LocationAttr>("declared") : nullptr)
        first = mlir::Location(declared);
      return mlir::WalkResult::advance();
    });
    if (mlir::FileLineColLoc where = fileLoc(first))
      if (var.line == 0 || where.getLine() < var.line) {
        var.line = where.getLine();
        var.file = diFile(ctx, where.getFilename().getValue());
      }
  };

  // The values that ops named for each `Set`, by its number and piece.
  std::map<std::pair<int64_t, std::string>, llvm::SmallVector<mlir::Value>>
      given;
  auto isGiven = [&](const Local &local, mlir::Value value) {
    auto set = local.meta.getAs<mlir::IntegerAttr>("set");
    if (set)
      given[{set.getInt(), local.path.str()}].push_back(value);
    return bool(set);
  };

  for (mlir::Block &block : f.getBody()) {
    // A buffer parameter is five arguments, in the descriptor's order.
    llvm::MapVector<std::pair<size_t, size_t>, Def> buffers;
    for (mlir::BlockArgument a : block.getArguments())
      for (const Local &local : localsOf(a.getLoc())) {
        if (isGiven(local, a))
          continue;
        size_t v = varOf(local);
        size_t i = v == none ? none : pieceOf(v, local.path);
        if (i == none)
          continue;
        note(v, a.getLoc(), block.isEntryBlock() ? a.getArgNumber() + 1 : 0);
        if (vars[v].layout.pieces[i].llvm) {
          if (fits(v, i, a))
            vars[v].defs.push_back({i, {a}, a.getLoc(), nullptr});
          continue;
        }
        // A loop carries a buffer as one struct, as an op computes it.
        if (isDescriptor(a.getType())) {
          vars[v].defs.push_back({i, {a}, a.getLoc(), nullptr});
          continue;
        }
        auto it = buffers.insert({{v, i}, Def{i, {}, a.getLoc(), nullptr}});
        it.first->second.values.push_back(a);
      }
    for (auto &[key, def] : buffers) {
      // A slice crosses a Pia call as two words, its pointer (already
      // offset) and its length (SlimSlices.cpp); a descriptor is five.
      bool slim =
          def.values.size() == 2 &&
          mlir::isa<mlir::LLVM::LLVMPointerType>(def.values[0].getType()) &&
          mlir::isa<mlir::IntegerType>(def.values[1].getType());
      if (slim ||
          (def.values.size() == 5 &&
           mlir::isa<mlir::LLVM::LLVMPointerType>(def.values[1].getType())))
        vars[key.first].defs.push_back(std::move(def));
    }

    // Lowering one Pia op may make several LLVM ops with its location; the
    // last of them in the block that has the piece's type computes it.
    // Each Pia op has its own location, so a local assigned twice in the
    // block has both values.
    llvm::MapVector<std::tuple<size_t, size_t, const void *>, mlir::Operation *>
        last;
    for (mlir::Operation &op : block) {
      // What a local holds from here on (`debugPlace` in Gen.cpp): a
      // scalar or a buffer, or a record's, in the order of the pieces.
      if (auto here = mlir::dyn_cast<pia::DebugLocalOp>(op)) {
        for (const Local &local : localsOf(op.getLoc())) {
          size_t v = varOf(local);
          if (v == none)
            continue;
          llvm::SmallVector<size_t> held;
          for (auto [i, p] : llvm::enumerate(vars[v].layout.pieces)) {
            llvm::StringRef path = p.path;
            if (local.path.empty() || (path.consume_front(local.path) &&
                                       (path.empty() || path.starts_with("."))))
              held.push_back(i);
          }
          if (held.size() != here.getValues().size())
            continue;
          note(v, op.getLoc(), 0);
          for (auto [i, value] : llvm::zip(held, here.getValues()))
            if (mlir::Value low = lowered(value);
                fits(v, i, low) || isWider(low, v, i))
              vars[v].defs.push_back({i, {low}, op.getLoc(), &op});
        }
        continue;
      }
      if (op.getNumResults() != 1)
        continue;
      for (const Local &local : localsOf(op.getLoc())) {
        if (isGiven(local, op.getResult(0)))
          continue;
        size_t v = varOf(local);
        if (v == none)
          continue;
        size_t i = pieceOf(v, local.path);
        // A record a call returns is one struct, which lowering takes
        // apart field by field, in the order of the pieces.
        auto extract = mlir::dyn_cast<mlir::LLVM::ExtractValueOp>(op);
        if (i == none && local.path.empty() && extract &&
            extract.getPosition().size() == 1 &&
            size_t(extract.getPosition()[0]) < vars[v].layout.pieces.size())
          i = extract.getPosition()[0];
        if (i != none && fits(v, i, op.getResult(0)))
          last[{v, i, op.getLoc().getAsOpaquePointer()}] = &op;
      }
    }
    for (auto &[key, op] : last) {
      auto [v, i, at] = key;
      note(v, op->getLoc(), 0);
      vars[v].defs.push_back({i, {op->getResult(0)}, op->getLoc(), op});
    }
  }
  // What assignments gave locals, in the order the program has them. Every
  // place is found before any debug record is made.
  mlir::DominanceInfo dominance(f);
  for (auto [number, set] : llvm::enumerate(sets)) {
    size_t v = varOf(set.local);
    if (v == none)
      continue;
    const Layout &layout = vars[v].layout;
    for (mlir::Operation *place : placesOf(f, set, dominance)) {
      for (auto [i, p] : llvm::enumerate(layout.pieces)) {
        Def def{i, {}, set.from, nullptr, place};
        mlir::DictionaryAttr piece = set.piece(p.path);
        if (auto k = piece ? piece.get("value") : mlir::Attribute()) {
          def.constant = constantOf(k, p.llvm);
        } else if (auto holder = piece ? piece.getAs<mlir::StringAttr>("holder")
                                       : mlir::StringAttr()) {
          // One argument, or a buffer's several, of one block.
          auto [root, path] = holder.getValue().split('.');
          const Def *found = nullptr;
          size_t count = 0;
          for (const Var &w : vars)
            if (w.name == root)
              for (const Def &d : w.defs)
                if (!d.after && !d.before &&
                    w.layout.pieces[d.piece].path == path) {
                  found = &d;
                  ++count;
                }
          if (count == 1 && dominance.dominates(found->values[0], place) &&
              (p.llvm ? found->values[0].getType() == p.llvm
                      : found->values.size() > 1))
            def.values = found->values;
        } else {
          for (mlir::Value value : given[{int64_t(number), p.path}])
            if (fits(v, i, value) && dominance.dominates(value, place))
              def.values = {value};
        }
        if (def.values.empty() && !def.constant && !set.kills)
          continue;
        note(v, set.from, 0);
        vars[v].defs.push_back(std::move(def));
      }
    }
  }
  llvm::erase_if(vars, [](const Var &v) { return v.defs.empty(); });
  if (vars.empty())
    return;

  // A spread's body runs as a coroutine of MLIR's async runtime, whose
  // frame LLVM lays out when it splits it; a slot there is not the
  // variable's home, so a coroutine's values are described as they are.
  bool coroutine = false;
  if (auto passthrough = f.getPassthrough())
    for (mlir::Attribute a : *passthrough)
      if (auto s = mlir::dyn_cast<mlir::StringAttr>(a);
          s && s.getValue() == "presplitcoroutine")
        coroutine = true;
  mlir::OpBuilder b(ctx);
  mlir::Block &entry = f.getBody().front();
  auto i8 = mlir::IntegerType::get(ctx, 8);
  mlir::Value one;
  // The slots and the parameters' stores are the function's prologue. They
  // have no line, as clang's have none, so LLVM puts `prologue_end` after
  // them, and a debugger that stops on the function, after its prologue,
  // finds every parameter in its slot. A declaration needs a line, and has
  // the function's.
  mlir::Location prologue = mlir::UnknownLoc::get(ctx);
  mlir::Location declared = f.getLoc();
  if (mlir::FileLineColLoc where = fileLoc(declared))
    declared = where;
  auto whole = mlir::LLVM::DIExpressionAttr::get(ctx, {});
  auto deref = expression(ctx, {{llvm::dwarf::DW_OP_deref, {}}});
  for (Var &v : vars) {
    const Layout &layout = v.layout;
    // An array is its elements, in memory where its data pointer points.
    bool array = bool(layout.array);
    auto info = mlir::LLVM::DILocalVariableAttr::get(
        ctx, v.function ? waited(v.function) : sub,
        mlir::StringAttr::get(ctx, v.name), v.file, v.line, v.arg,
        /*alignInBits=*/0, array ? layout.array : layout.type,
        mlir::LLVM::DIFlags::Zero);
    // The part of the variable at `offset`: all of it, or a fragment.
    auto part = [&](uint64_t offset, uint64_t bits) {
      return offset == 0 && bits >= layout.size ? whole
                                                : fragment(ctx, offset, bits);
    };
    auto at = [&](const Def &d) {
      if (d.before)
        b.setInsertionPoint(d.before);
      else if (d.after)
        b.setInsertionPointAfter(d.after);
      else
        b.setInsertionPointToStart(mlir::Value(d.values[0]).getParentBlock());
    };
    if (optimised || coroutine) {
      for (const Def &d : v.defs) {
        const Piece &p = layout.pieces[d.piece];
        at(d);
        // A constant, or none: neither makes an instruction.
        if (d.values.empty()) {
          auto none = [&](mlir::Type t) {
            return mlir::LLVM::PoisonOp::create(b, d.at, t);
          };
          if (!p.llvm) {
            if (p.slice)
              mlir::LLVM::DbgValueOp::create(b, d.at, none(b.getI64Type()),
                                             info,
                                             part(p.offset + ptrBits, ptrBits));
            mlir::LLVM::DbgValueOp::create(b, d.at, none(ptrType), info,
                                           array ? deref
                                                 : part(p.offset, ptrBits));
            continue;
          }
          mlir::Value value;
          if (d.constant)
            value = mlir::LLVM::ConstantOp::create(b, d.at, p.llvm, d.constant);
          else
            value = none(p.llvm);
          mlir::LLVM::DbgValueOp::create(b, d.at, value, info,
                                         part(p.offset, p.bits));
          continue;
        }
        if (p.llvm) {
          mlir::LLVM::DbgValueOp::create(b, d.at, d.values[0], info,
                                         part(p.offset, p.bits));
          continue;
        }
        // An op's descriptor is one struct, which a debug record cannot
        // take apart; nor can it add an argument's offset to its pointer.
        if (d.values.size() == 2) {
          if (p.slice)
            mlir::LLVM::DbgValueOp::create(b, d.at, d.values[1], info,
                                           part(p.offset + ptrBits, ptrBits));
          mlir::LLVM::DbgValueOp::create(b, d.at, d.values[0], info,
                                         array ? deref
                                               : part(p.offset, ptrBits));
          continue;
        }
        if (d.values.size() != 5)
          continue;
        if (p.slice)
          mlir::LLVM::DbgValueOp::create(b, d.at, d.values[3], info,
                                         part(p.offset + ptrBits, ptrBits));
        if (isZero(d.values[2]))
          mlir::LLVM::DbgValueOp::create(b, d.at, d.values[1], info,
                                         array ? deref
                                               : part(p.offset, ptrBits));
      }
      continue;
    }
    // The slot is made at the top of the entry block, after the arguments'
    // own stores, so it dominates every store. It is laid out as the
    // variable's DWARF type is: bytes, which each piece is stored into at
    // its offset.
    b.setInsertionPointToStart(&entry);
    if (!one)
      one = mlir::LLVM::ConstantOp::create(b, prologue, b.getI64Type(),
                                           b.getI64IntegerAttr(1));
    else
      b.setInsertionPointAfter(one.getDefiningOp());
    mlir::Type slotType =
        layout.scalar() ? layout.pieces[0].llvm
        : array
            ? mlir::Type(ptrType)
            : mlir::Type(mlir::LLVM::LLVMArrayType::get(i8, layout.size / 8));
    auto slot = mlir::LLVM::AllocaOp::create(
        b, prologue, ptrType, slotType, one,
        layout.scalar() ? 0 : unsigned(layout.align / 8));
    mlir::LLVM::DbgDeclareOp::create(b, v.function ? v.defs[0].at : declared,
                                     slot, info, array ? deref : whole);
    for (const Def &d : v.defs) {
      const Piece &p = layout.pieces[d.piece];
      at(d);
      // A block argument's store comes after the slot when both are at
      // the top of the entry block.
      bool param =
          !d.after && mlir::Value(d.values[0]).getParentBlock() == &entry;
      if (param)
        b.setInsertionPointAfter(slot);
      mlir::Location loc = param ? prologue : d.at;
      auto addr = [&](uint64_t offset) -> mlir::Value {
        if (offset == 0)
          return slot;
        return mlir::LLVM::GEPOp::create(
            b, loc, ptrType, i8, slot,
            llvm::ArrayRef<mlir::LLVM::GEPArg>{int32_t(offset / 8)});
      };
      if (p.llvm) {
        mlir::Value value = d.values[0];
        if (value.getType() != p.llvm)
          value = mlir::LLVM::TruncOp::create(b, loc, p.llvm, value);
        mlir::LLVM::StoreOp::create(b, loc, value, addr(p.offset));
        continue;
      }
      mlir::Value aligned, offset, len;
      if (d.values.size() == 2) {
        mlir::LLVM::StoreOp::create(b, loc, d.values[0], addr(p.offset));
        if (p.slice)
          mlir::LLVM::StoreOp::create(b, loc, d.values[1],
                                      addr(p.offset + ptrBits));
        continue;
      }
      if (d.values.size() == 5) {
        aligned = d.values[1];
        offset = d.values[2];
        len = d.values[3];
      } else {
        mlir::Value s = d.values[0];
        aligned = mlir::LLVM::ExtractValueOp::create(b, loc, s, {1});
        offset = mlir::LLVM::ExtractValueOp::create(b, loc, s, {2});
        len = mlir::LLVM::ExtractValueOp::create(b, loc, s, {3, 0});
      }
      mlir::Value data =
          mlir::LLVM::GEPOp::create(b, loc, ptrType, p.element, aligned,
                                    llvm::ArrayRef<mlir::LLVM::GEPArg>{offset});
      mlir::LLVM::StoreOp::create(b, loc, data, addr(p.offset));
      if (p.slice)
        mlir::LLVM::StoreOp::create(b, loc, len, addr(p.offset + ptrBits));
    }
  }
}

// The first line of `.debug_pia_facts`, naming its format's version. Each
// object's section starts with it, so a linked binary's has it once for
// each object that had facts.
constexpr llvm::StringLiteral kFactsVersion = "pia-facts 1";

// The function each fact is about, by the LLVM symbol of its body. A fact
// names the function as resolveFacts saw it; lowering then renames a public
// function's body `__pia$M$f` or `__pia_f` and gives the name to its C
// entry point, which only calls the body.
std::map<std::string, std::string>
bodies(llvm::ArrayRef<llvm::StringRef> symbols) {
  std::map<std::string, std::string> out;
  for (llvm::StringRef symbol : symbols)
    if (llvm::StringRef name = piaName(symbol); name != symbol)
      out[name.str()] = symbol.str();
  for (llvm::StringRef symbol : symbols)
    out.try_emplace(symbol.str(), symbol.str());
  return out;
}

// Each parameter's facts as `pia.fact` annotations of its variable, found
// by its source name among the function's variables, which Pia does not
// let shadow it. A DILocalVariable is uniqued, so it is replaced, in every
// debug record that names it and in the subprogram's retained nodes.
// Returns the facts placed.
std::set<const Fact *>
annotateParameters(llvm::Module &m, llvm::ArrayRef<Fact> facts,
                   const std::map<std::string, std::string> &body) {
  llvm::LLVMContext &ctx = m.getContext();
  std::map<std::pair<llvm::Function *, std::string>, std::vector<const Fact *>>
      byParameter;
  for (const Fact &f : facts) {
    if (!f.arg || f.whole)
      continue;
    auto it = body.find(f.function);
    llvm::Function *fn = it == body.end() ? nullptr : m.getFunction(it->second);
    if (fn && fn->getSubprogram())
      byParameter[{fn, f.name}].push_back(&f);
  }
  std::set<const Fact *> placed;
  for (auto &[key, list] : byParameter) {
    llvm::Function *fn = key.first;
    const std::string &name = key.second;
    llvm::DISubprogram *sub = fn->getSubprogram();
    llvm::SmallVector<llvm::Metadata *> notes;
    for (const Fact *f : list)
      notes.push_back(
          llvm::MDNode::get(ctx, {llvm::MDString::get(ctx, "pia.fact"),
                                  llvm::MDString::get(ctx, describe(*f))}));
    llvm::DenseMap<llvm::DILocalVariable *, llvm::DILocalVariable *> renamed;
    auto replace = [&](llvm::DILocalVariable *v) -> llvm::DILocalVariable * {
      if (!v || v->getArg() == 0 || v->getName() != name ||
          v->getScope() != sub)
        return nullptr;
      llvm::DILocalVariable *&to = renamed[v];
      if (!to)
        to = llvm::DILocalVariable::get(
            ctx, v->getScope(), v->getName(), v->getFile(), v->getLine(),
            v->getType(), v->getArg(), v->getFlags(), v->getAlignInBits(),
            llvm::MDTuple::get(ctx, notes));
      return to;
    };
    for (llvm::Instruction &i : llvm::instructions(*fn)) {
      for (llvm::DbgVariableRecord &r :
           llvm::filterDbgVars(i.getDbgRecordRange()))
        if (llvm::DILocalVariable *to = replace(r.getVariable()))
          r.setVariable(to);
      if (auto *d = llvm::dyn_cast<llvm::DbgVariableIntrinsic>(&i))
        if (llvm::DILocalVariable *to = replace(d->getVariable()))
          llvm::cast<llvm::CallInst>(d)->setArgOperand(
              1, llvm::MetadataAsValue::get(ctx, to));
    }
    if (renamed.empty())
      continue;
    if (auto retained = sub->getRetainedNodes(); retained.get()) {
      llvm::SmallVector<llvm::Metadata *> nodes;
      for (llvm::MDNode *n : retained) {
        auto *v = llvm::dyn_cast<llvm::DILocalVariable>(n);
        auto it = v ? renamed.find(v) : renamed.end();
        nodes.push_back(it == renamed.end() ? n : it->second);
      }
      sub->replaceRetainedNodes(llvm::MDTuple::get(ctx, nodes));
    }
    placed.insert(list.begin(), list.end());
  }
  return placed;
}

// The facts no DIE holds, which is every op's, and any whose function or
// parameter has none, in a section of their own: text, a version line,
// then a record per fact (docs/abi.md, "Facts in debug info"). Its name
// starts with `.debug_`, so `strip -g` removes it with the rest. Mach-O's
// linker leaves the `__DWARF` segment out of a binary, and dsymutil copies
// only the sections it knows into a `.dSYM`, so there it goes in a segment
// of Pia's own (ADR 0098, section 6). It is data, read by `pia-cert facts`
// and never by code.
void addFactSection(llvm::Module &m, const llvm::Triple &triple,
                    llvm::ArrayRef<Fact> facts,
                    const std::map<std::string, std::string> &body,
                    const std::set<const Fact *> &parameters) {
  std::string text;
  for (const Fact &f : facts) {
    auto it = body.find(f.function);
    llvm::Function *fn = it == body.end() ? nullptr : m.getFunction(it->second);
    std::string about = "op";
    if (f.whole) {
      if (fn && fn->getSubprogram())
        continue;
      about = "function";
    } else if (f.arg) {
      if (parameters.count(&f))
        continue;
      about = cat("param ", f.name);
    }
    text += cat((fn ? fn->getName().str() : f.function), "\t", f.file, ":",
                f.line, ":", f.col, "\t", about, "\t", describe(f), "\n");
  }
  if (text.empty())
    return;
  // A global with a named section is allocated, loaded with the program,
  // so the section is assembly, which marks it as debug info is marked:
  // not loaded, and kept by the linker.
  std::string out;
  llvm::raw_string_ostream os(out);
  os << (triple.isOSBinFormatMachO()
             ? "\t.pushsection __PIA,__facts\n"
             : "\t.pushsection .debug_pia_facts,\"\",@progbits\n");
  std::string all = cat(std::string(kFactsVersion), "\n", text);
  llvm::StringRef rest = all;
  while (!rest.empty()) {
    auto [line, next] = rest.split('\n');
    os << "\t.ascii \"";
    os.write_escaped(line, /*UseHexEscapes=*/false);
    os << "\\n\"\n";
    rest = next;
  }
  os << "\t.popsection\n";
  m.appendModuleInlineAsm(out);
}

// How a task's frame lies in the memory of its cell (lib/Pia/Task.pia), for
// tools/debug/pia_fibres.py. The debug info describes a frame as a variable
// holds it, and memory has the same fields in another order (`storedLeaves`).
// So each frame `t` has a table `pia$stored$t` of 32-bit words: how many parts
// it has, and for each where it is in the variable, where in memory, its
// bytes, and 1 for an array, whose elements are there and which the variable
// holds the address of.
constexpr llvm::StringLiteral kStored = "pia$stored$";

void addStoredFrames(mlir::ModuleOp module) {
  auto frames = module->getAttrOfType<mlir::ArrayAttr>("pia.debug_frames");
  if (!frames)
    return;
  mlir::MLIRContext *ctx = module.getContext();
  mlir::OpBuilder b(ctx);
  b.setInsertionPointToEnd(module.getBody());
  uint64_t ptrBits = mlir::DataLayout::closest(module).getTypeSizeInBits(
      mlir::LLVM::LLVMPointerType::get(ctx));
  for (mlir::Attribute a : frames) {
    auto info = mlir::cast<mlir::DictionaryAttr>(a);
    auto r = mlir::dyn_cast<pia::RecordType>(
        info.getAs<mlir::TypeAttr>("type").getValue());
    if (!r || !info.get("task"))
      continue;
    Layout shown = Types(ctx, {}, ptrBits, {}, frames).get(r);
    std::map<llvm::StringRef, uint64_t> at;
    for (const Piece &p : shown.pieces)
      at[p.path] = p.offset / 8;
    llvm::SmallVector<int32_t> words{0};
    for (const transforms::StoredLeaf &leaf : transforms::storedLeaves(r)) {
      auto it = at.find(leaf.path);
      if (it == at.end())
        continue;
      ++words[0];
      words.append({int32_t(it->second), int32_t(leaf.offset),
                    int32_t(leaf.bytes),
                    mlir::isa<pia::ArrayType>(leaf.type) ? 1 : 0});
    }
    std::string name = cat(kStored.str(), sema::typeName(r));
    if (words[0] == 0 || module.lookupSymbol(name))
      continue;
    mlir::LLVM::GlobalOp::create(
        b, module.getLoc(),
        mlir::LLVM::LLVMArrayType::get(b.getI32Type(), words.size()),
        /*isConstant=*/true, mlir::LLVM::Linkage::Internal, name,
        b.getI32TensorAttr(words));
  }
}

// The compile unit's producer. gdb trusts the line table's
// `prologue_end` to skip a function's prologue only for a producer that
// starts "clang " (`producer_is_llvm`), and otherwise reads the machine
// code, which at -O0 stops before the parameters are stored. rustc names
// itself "clang LLVM (rustc version ...)" for the same reason.
constexpr llvm::StringLiteral kProducer = "clang LLVM (piac)";

} // namespace

std::vector<Fact> readFacts(mlir::ModuleOp module) {
  std::vector<Fact> out;
  auto list = module->getAttrOfType<mlir::ArrayAttr>("pia.resolved_facts");
  if (!list)
    return out;
  auto strings = [](mlir::ArrayAttr a) {
    std::vector<std::string> v;
    if (a)
      for (mlir::Attribute e : a)
        if (auto s = mlir::dyn_cast<mlir::StringAttr>(e))
          v.push_back(s.str());
    return v;
  };
  for (mlir::Attribute a : list) {
    auto d = mlir::dyn_cast<mlir::DictionaryAttr>(a);
    if (!d)
      continue;
    auto text = [&](llvm::StringRef key) {
      auto s = d.getAs<mlir::StringAttr>(key);
      return s ? s.str() : std::string();
    };
    Fact f;
    f.kind = text("kind");
    f.cls = text("class");
    f.function = text("function");
    f.name = text("name");
    f.whole = text("about") == "function";
    if (auto kept = d.getAs<mlir::BoolAttr>("kept"))
      f.kept = kept.getValue();
    if (auto arg = d.getAs<mlir::IntegerAttr>("arg"))
      f.arg = unsigned(arg.getInt());
    if (auto loc = d.getAs<mlir::LocationAttr>("loc"))
      if (mlir::FileLineColLoc at = fileLoc(loc)) {
        f.file = at.getFilename().str();
        f.line = at.getLine();
        f.col = at.getColumn();
      }
    f.goals = strings(d.getAs<mlir::ArrayAttr>("goals"));
    f.trusted = strings(d.getAs<mlir::ArrayAttr>("trusted"));
    out.push_back(std::move(f));
  }
  return out;
}

std::string describe(const Fact &f) {
  std::string s = cat(f.kind, "; ", f.cls, "; ");
  if (f.kept)
    s += f.cls == "trusted" ? "kept, by --optimise-from=trusted" : "kept";
  else if (f.cls == "trusted")
    s += "dropped: it rests on a trusted item, without "
         "--optimise-from=trusted";
  else
    s += "dropped: it rests on a goal that was not proved";
  s += "; goals";
  for (const std::string &g : f.goals)
    s += cat(" ", g);
  if (f.goals.empty())
    s += " none";
  for (size_t i = 0; i < f.trusted.size(); ++i)
    s += (i ? ", " : "; trusted: ") + f.trusted[i];
  // One record per line in `.debug_pia_facts`, its fields split by tabs.
  for (char &c : s)
    if (c == '\t' || c == '\n')
      c = ' ';
  return s;
}

void addDebugScopes(mlir::ModuleOp module, bool optimised) {
  mlir::MLIRContext *ctx = module.getContext();
  mlir::FileLineColLoc moduleLoc = fileLoc(module.getLoc());
  mlir::LLVM::DIFileAttr file =
      diFile(ctx, moduleLoc ? moduleLoc.getFilename().getValue() : "<stdin>");
  // DWARF has no code for Pia. C is the language both gdb and lldb print
  // values in without a plugin, and the types keep Pia's names.
  auto unit = mlir::LLVM::DICompileUnitAttr::get(
      mlir::DistinctAttr::create(mlir::UnitAttr::get(ctx)),
      llvm::dwarf::DW_LANG_C11, file, mlir::StringAttr::get(ctx, kProducer),
      optimised, mlir::LLVM::DIEmissionKind::Full);
  module->setLoc(mlir::FusedLoc::get(ctx, {module.getLoc()}, unit));
  addStoredFrames(module);

  // Facts about a whole function, as `pia.fact` annotations of its
  // subprogram, which debuggers that do not know them skip.
  std::vector<llvm::StringRef> symbols;
  for (auto f : module.getOps<mlir::LLVM::LLVMFuncOp>())
    symbols.push_back(f.getSymName());
  std::map<std::string, std::string> body = bodies(symbols);
  std::map<std::string, llvm::SmallVector<mlir::LLVM::DINodeAttr>> notes;
  for (const Fact &fact : readFacts(module))
    if (auto it = body.find(fact.function); fact.whole && it != body.end())
      notes[it->second].push_back(mlir::LLVM::DIAnnotationAttr::get(
          ctx, mlir::StringAttr::get(ctx, "pia.fact"),
          mlir::StringAttr::get(ctx, describe(fact))));

  auto noType =
      mlir::LLVM::DISubroutineTypeAttr::get(ctx, llvm::dwarf::DW_CC_normal, {});
  auto flagsOf = [&](bool local) {
    auto flags = mlir::LLVM::DISubprogramFlags::Definition;
    if (optimised)
      flags = flags | mlir::LLVM::DISubprogramFlags::Optimized;
    if (local)
      flags = flags | mlir::LLVM::DISubprogramFlags::LocalToUnit;
    return flags;
  };
  // A function that is waited on has no code of its own, only copies of it
  // in the tasks that wait on it: to a debugger, inlined calls (#77).
  llvm::DenseMap<mlir::Attribute, mlir::LLVM::DISubprogramAttr> waitedOn;
  auto waited = [&](mlir::Attribute function) {
    mlir::LLVM::DISubprogramAttr &sub = waitedOn[function];
    if (sub)
      return sub;
    auto d = mlir::cast<mlir::DictionaryAttr>(function);
    mlir::FileLineColLoc at = fileLoc(d.getAs<mlir::LocationAttr>("at"));
    unsigned line = at ? at.getLine() : 0;
    sub = mlir::LLVM::DISubprogramAttr::get(
        ctx, mlir::DistinctAttr::create(mlir::UnitAttr::get(ctx)), unit, file,
        d.getAs<mlir::StringAttr>("wait"), mlir::StringAttr(),
        at ? diFile(ctx, at.getFilename().getValue()) : file, line, line,
        flagsOf(true), noType, /*retainedNodes=*/{}, /*annotations=*/{});
    return sub;
  };
  // An index a `pia.debug_local` names is an integer by now, behind a cast.
  module.walk([](pia::DebugLocalOp op) {
    for (mlir::OpOperand &o : op->getOpOperands())
      if (auto cast = o.get().getDefiningOp<mlir::UnrealizedConversionCastOp>();
          cast && cast.getNumOperands() == 1) {
        o.set(cast.getOperand(0));
        if (cast->use_empty())
          cast.erase();
      }
  });
  std::vector<std::pair<mlir::Operation *, mlir::Location>> inWaits;
  for (auto f : module.getOps<mlir::LLVM::LLVMFuncOp>()) {
    if (f.isExternal())
      continue;
    // A function lowering made, such as an entry point's wrapper, has the
    // location of the Pia function it wraps; one with none is the file's.
    mlir::FileLineColLoc at = fileLoc(f.getLoc());
    mlir::LLVM::DIFileAttr where =
        at ? diFile(ctx, at.getFilename().getValue()) : file;
    unsigned line = at ? at.getLine() : 0;
    llvm::StringRef symbol = f.getSymName();
    llvm::StringRef name = piaName(symbol);
    auto flags = flagsOf(f.getLinkage() == mlir::LLVM::Linkage::Internal ||
                         f.getLinkage() == mlir::LLVM::Linkage::Private);
    auto sub = mlir::LLVM::DISubprogramAttr::get(
        ctx, mlir::DistinctAttr::create(mlir::UnitAttr::get(ctx)), unit, file,
        mlir::StringAttr::get(ctx, name),
        name == symbol ? mlir::StringAttr()
                       : mlir::StringAttr::get(ctx, symbol),
        where, line, line, flags, noType, /*retainedNodes=*/{},
        notes[symbol.str()]);
    std::vector<Set> sets = setsOf(f.getLoc());
    f->setLoc(mlir::FusedLoc::get(
        ctx, {sets.empty() ? f.getLoc() : mlir::Location(fileLoc(f.getLoc()))},
        sub));
    addVariables(f, sub, file, optimised, sets, waited);
    // They have said what they had to.
    f.walk([](pia::DebugLocalOp op) {
      llvm::SmallVector<mlir::Value> held(op.getValues());
      op.erase();
      for (mlir::Value v : held)
        if (auto cast = v.getDefiningOp<mlir::UnrealizedConversionCastOp>();
            cast && cast->use_empty())
          cast.erase();
    });
    auto in = [&](mlir::LLVM::DISubprogramAttr scope,
                  mlir::Location l) -> mlir::Location {
      mlir::FileLineColLoc at = fileLoc(l);
      if (!at)
        at = mlir::FileLineColLoc::get(ctx, "<unknown>", 0, 0);
      mlir::Attribute s = scope;
      auto from = diFile(ctx, at.getFilename().getValue());
      if (scope.getFile() != from)
        s = mlir::LLVM::DILexicalBlockFileAttr::get(ctx, scope, from, 0);
      return mlir::FusedLoc::get(ctx, {at}, s);
    };
    std::function<mlir::Location(mlir::Location)> scoped =
        [&](mlir::Location l) -> mlir::Location {
      if (transforms::WaitedAt w = transforms::waitedAt(l))
        return mlir::CallSiteLoc::get(in(waited(w.function), w.own),
                                      scoped(w.wait));
      return in(sub, l);
    };
    f.walk([&](mlir::Operation *op) {
      if (transforms::waitedAt(op->getLoc()))
        inWaits.emplace_back(op, scoped(op->getLoc()));
    });
  }
  // MLIR's own pass scopes what is left: an op from another file (a
  // library function instantiated here) gets a lexical block for its file,
  // and an inlined op its call site. It keeps the subprograms made above.
  mlir::PassManager pm(ctx);
  mlir::LLVM::DIScopeForLLVMFuncOpPassOptions options;
  options.emissionKind = mlir::LLVM::DIEmissionKind::Full;
  pm.addPass(mlir::LLVM::createDIScopeForLLVMFuncOpPass(options));
  (void)pm.run(module);
  // The pass knows no function for a call site, and gives it this one's.
  for (auto &[op, loc] : inWaits)
    op->setLoc(loc);
}

// A call is several nodes to SelectionDAG, all with the call's place in the
// program, and ScheduleDAGSDNodes emits every record of a node whose place
// it has already seen at once, whatever the record's own place.
void dropMisplacedValues(llvm::Module &module) {
  for (llvm::Function &f : module) {
    for (llvm::BasicBlock &block : f) {
      // The calls that are not the last instruction before this one.
      llvm::SmallPtrSet<const llvm::Value *, 16> passed;
      const llvm::Value *previous = nullptr;
      for (llvm::Instruction &i : block) {
        for (llvm::DbgVariableRecord &r :
             llvm::filterDbgVars(i.getDbgRecordRange())) {
          if (r.isDbgValue() &&
              llvm::any_of(r.location_ops(),
                           [&](llvm::Value *v) { return passed.contains(v); }))
            r.setKillLocation();
        }
        if (llvm::isa_and_nonnull<llvm::CallBase>(previous))
          passed.insert(previous);
        previous = &i;
      }
    }
  }
}

void finishDebugInfo(llvm::Module &module, const llvm::Triple &triple,
                     llvm::ArrayRef<Fact> facts) {
  if (module.debug_compile_units().empty())
    return;
  // Apple's tools (dsymutil, lldb) and clang on Darwin default to DWARF 4;
  // Linux to 5, as clang does.
  if (!module.getModuleFlag("Dwarf Version"))
    module.addModuleFlag(llvm::Module::Max, "Dwarf Version",
                         triple.isOSDarwin() ? 4 : 5);
  for (llvm::Function &f : module) {
    llvm::DISubprogram *sub = f.getSubprogram();
    if (!sub)
      continue;
    for (llvm::Instruction &i : llvm::instructions(f))
      if (llvm::isa<llvm::CallBase>(i) && !i.getDebugLoc())
        i.setDebugLoc(llvm::DILocation::get(module.getContext(), 0, 0, sub));
  }
  llvm::SmallVector<llvm::GlobalValue *> stored;
  for (llvm::GlobalVariable &g : module.globals())
    if (g.getName().starts_with(kStored))
      stored.push_back(&g);
  if (!stored.empty())
    llvm::appendToUsed(module, stored);
  if (facts.empty())
    return;
  std::vector<llvm::StringRef> symbols;
  for (llvm::Function &f : module)
    if (!f.isDeclaration())
      symbols.push_back(f.getName());
  std::map<std::string, std::string> body = bodies(symbols);
  std::set<const Fact *> parameters = annotateParameters(module, facts, body);
  addFactSection(module, triple, facts, body, parameters);
}

} // namespace pia::codegen
