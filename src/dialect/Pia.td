//===- Pia.td - The pia dialect: Pia's types and values ----------*- tablegen -*-===//
//
// Range-typed integers, fixed arrays and slices, tagged `dyn` values, and the
// arithmetic, comparison and memory ops IRGen lowers Pia's scalar subset to.
// See docs/architecture.md, "Dialects", and ADR 0018.
//
//===----------------------------------------------------------------------===//

#ifndef PIA_DIALECT_PIA_TD
#define PIA_DIALECT_PIA_TD

include "mlir/IR/AttrTypeBase.td"
include "mlir/IR/DialectBase.td"
include "mlir/IR/EnumAttr.td"
include "mlir/Interfaces/SideEffectInterfaces.td"
include "mlir/Interfaces/InferTypeOpInterface.td"

def Pia_Dialect : Dialect {
  let name = "pia";
  let summary = "Pia's types and values";
  let cppNamespace = "::pia";
  let useDefaultTypePrinterParser = 1;
  let extraClassDeclaration = [{
    void registerTypes();

    /// The argument attribute that carries a parameter's modifiers, e.g.
    /// `{pia.modifiers = "borrowed in mutable"}` (docs/grammar.md).
    static constexpr ::llvm::StringLiteral getModifiersAttrName() {
      return ::llvm::StringLiteral("pia.modifiers");
    }

    /// The unit attribute on spec state (ADR 0058): the `pia.region` of a
    /// `let spec` local, and a spec parameter's argument. Code writes it
    /// and only contracts read it, so codegen erases it, every op that
    /// uses it, and the arguments calls pass for a spec parameter.
    static constexpr ::llvm::StringLiteral getSpecStateAttrName() {
      return ::llvm::StringLiteral("pia.spec_state");
    }

    /// The argument attribute on a field buffer of a slice of records
    /// naming the argument whose length it shares: `{pia.length_of = 0}`
    /// (docs/irgen.md, "Records").
    static constexpr ::llvm::StringLiteral getLengthOfAttrName() {
      return ::llvm::StringLiteral("pia.length_of");
    }

    /// Where a parameter or result holds a variant of two constructors
    /// whose one payload is a function reference, `option op`: pairs of
    /// the tag's leaf, in scalarized order, and the tag of the constructor
    /// with the payload, `{pia.one_address = array<i64: 0, 1>}`. Once
    /// records are scalarized, each such tag's leaf has the tag itself,
    /// `{pia.one_address = 1 : i64}`, and the reference's leaf follows. The C entry point passes the pair as one address,
    /// zero for the other constructor (ADR 0071, amendment of 2026-11-28).
    static constexpr ::llvm::StringLiteral getOneAddressAttrName() {
      return ::llvm::StringLiteral("pia.one_address");
    }

    /// The unit attribute on a field buffer's load, store or slice after
    /// the first, when a buffer of records is split into one buffer per
    /// field: every copy has the same index and the same length, so the
    /// first carries the bounds goal and the verifier only assumes it for
    /// the others (docs/irgen.md, "Records").
    static constexpr ::llvm::StringLiteral getBoundsSharedAttrName() {
      return ::llvm::StringLiteral("pia.bounds_shared");
    }

    /// The unit attribute on a load of an element whose part is then written,
    /// and on the store that puts the element back (#2410). Codegen writes
    /// the part where it lies, and the store back is no code.
    static constexpr ::llvm::StringLiteral getInPlaceAttrName() {
      return ::llvm::StringLiteral("pia.in_place");
    }

    /// The unit attribute on a function whose signature or body had a
    /// buffer of records before it was split into one buffer per field.
    /// The verifier slices its goals automatically (docs/verifier.md,
    /// "Slicing").
    static constexpr ::llvm::StringLiteral getRecordBuffersAttrName() {
      return ::llvm::StringLiteral("pia.record_buffers");
    }

    /// The string attribute on a function that a module exports through
    /// an interface (ADR 0039). Only exported functions get C entry points
    /// when a program is compiled as modules. The value is the module's
    /// path, `"Pixels"`, or empty for a file with no module header. Its C
    /// entry point is mangled `pia$Pixels$blend` unless it has `pia.abi_c`,
    /// and a module's function also keeps its Pia calling convention under
    /// the link symbol `__pia$Pixels$blend`, which importers call.
    static constexpr ::llvm::StringLiteral getExportAttrName() {
      return ::llvm::StringLiteral("pia.export");
    }

    /// The unit attribute on an exported function whose C entry point keeps
    /// its plain name: it is in an `@abi(c)` interface, or it is `main`.
    static constexpr ::llvm::StringLiteral getAbiCAttrName() {
      return ::llvm::StringLiteral("pia.abi_c");
    }

    /// The module path on a function imported from another module's
    /// interface (ADR 0039). Its body is the interface's contract around a
    /// `pia.arbitrary` result, for the verifier; codegen replaces it with
    /// a declaration of the module's link symbol, `__pia$Pixels$blend`.
    static constexpr ::llvm::StringLiteral getImportAttrName() {
      return ::llvm::StringLiteral("pia.import");
    }

    /// The unit attribute on a spec function (`let spec`): pure and total,
    /// usable in contracts, and given to the solver as its definition
    /// (docs/verifier.md, "Spec functions and lemmas").
    static constexpr ::llvm::StringLiteral getSpecAttrName() {
      return ::llvm::StringLiteral("pia.spec");
    }

    /// The unit attribute on a lemma (`let lemma`): proved once, erased
    /// from code; a call adds its postcondition.
    static constexpr ::llvm::StringLiteral getLemmaAttrName() {
      return ::llvm::StringLiteral("pia.lemma");
    }

    /// `@fuel(n)` on a recursive spec function: how many times the
    /// verifier unfolds a recursive call. One by default.
    static constexpr ::llvm::StringLiteral getFuelAttrName() {
      return ::llvm::StringLiteral("pia.fuel");
    }

    // A theory's members (ADR 0036): an abstract spec function has no
    // body, and an axiom is a fact its parameters are quantified over.
    static constexpr ::llvm::StringLiteral getAbstractAttrName() {
      return ::llvm::StringLiteral("pia.abstract");
    }

    static constexpr ::llvm::StringLiteral getAxiomAttrName() {
      return ::llvm::StringLiteral("pia.axiom");
    }
  }];
  let hasRegionArgAttrVerify = 1;
  // Folded `index` values become `arith.constant`; folded Pia integers become
  // `pia.constant`.
  let hasConstantMaterializer = 1;
  let dependentDialects = ["::mlir::arith::ArithDialect"];
}

//===----------------------------------------------------------------------===//
// Types
//===----------------------------------------------------------------------===//

class Pia_Type<string name, string typeMnemonic> : TypeDef<Pia_Dialect, name> {
  let mnemonic = typeMnemonic;
}

def Pia_IntType : Pia_Type<"Int", "int"> {
  let summary = "an integer constrained to the closed range [lo, hi]";
  let description = [{
    `!pia.int<0, 255>` is `u8`; `!pia.int<0, 255>` from `int{0..255}` is the
    same type. Bounds are stored as 128-bit signed integers so every range
    from i64 and u64 fits. `lo <= hi` is checked by the verifier.
  }];
  let parameters = (ins APIntParameter<"lower bound">:$lo,
                        APIntParameter<"upper bound">:$hi);
  let hasCustomAssemblyFormat = 1;
  let genVerifyDecl = 1;
  let extraClassDeclaration = [{
    /// The number of bits a machine representation needs: 8, 16, 32 or 64.
    unsigned getStorageWidth() const;
    /// Whether any value in the range is negative.
    bool isSigned() const;
    /// Whether `value` (any width) lies in [lo, hi].
    bool contains(const ::llvm::APInt &value) const;
    /// Whether every value its storage holds, signed or unsigned as its
    /// bounds are, is in [lo, hi], so that no C function can give one that
    /// is not.
    bool fillsStorage() const;
  }];
}

def Pia_UnboundedIntType : Pia_Type<"UnboundedInt", "integer"> {
  let summary = "a mathematical integer, with no bounds: Pia's spec-only `int`";
  let description = [{
    `int` without a range (ADR 0036). It may appear only in specifications:
    spec functions, lemmas, contracts and quantifiers. The verifier encodes
    it as the SMT `Int` sort, and codegen never sees it.
  }];
}

def Pia_RealType : Pia_Type<"Real", "real"> {
  let summary = "a mathematical real number: Pia's spec-only `real`";
  let description = [{
    `real` (ADR 0036). Spec-only like `int`; the verifier encodes it as the
    SMT `Real` sort. It is not a floating-point type.
  }];
}

def Pia_SortType : Pia_Type<"Sort", "sort"> {
  let summary = "an uninterpreted sort a theory declares (ADR 0036)";
  let description = [{
    `let theory Lip = sig let sort layer ... end` declares
    `!pia.sort<"Lip.layer">`. Values of a sort are spec-only: the verifier
    encodes it as an uninterpreted SMT sort, and nothing else sees it.
  }];
  let parameters = (ins StringRefParameter<"the sort's qualified name">:$name);
  let assemblyFormat = "`<` $name `>`";
}

def Pia_NamesType : Pia_Type<"Names", "names"> {
  let summary = "one spec-only value for each name, a mathematical integer";
  let description = [{
    What a state with a name of its own holds (ADR 0144, section 3):
    `let line (id : int) : mutable Chan.chan` is one state of type
    `!pia.names<!pia.sort<"Chan.chan">>`. Spec-only: the verifier encodes it
    as an SMT array from `Int`, and codegen never sees it.
  }];
  let parameters = (ins "::mlir::Type":$valueType);
  let assemblyFormat = "`<` $valueType `>`";
}

def Pia_ArrayType : Pia_Type<"Array", "array"> {
  let summary = "a fixed-length array whose length the prover knows";
  let parameters = (ins "uint64_t":$length, "::mlir::Type":$elementType);
  let assemblyFormat = "`<` $length `x` $elementType `>`";
}

def Pia_SliceType : Pia_Type<"Slice", "slice"> {
  let summary = "a view of contiguous elements carrying its length at run time";
  let parameters = (ins "::mlir::Type":$elementType);
  let assemblyFormat = "`<` $elementType `>`";
}

def Pia_RecordType : Pia_Type<"Record", "record"> {
  let summary = "a named record of fields, a value like an integer";
  let description = [{
    `!pia.record<"pixel", r : !pia.int<0, 255>, g : !pia.int<0, 255>>` is
    `let pixel = type { r : u8; g : u8 }`. Records are compared by name, so
    two declarations with the same fields are different types.
  }];
  let parameters = (ins StringRefParameter<"the record's name">:$name,
                        ArrayRefParameter<"::mlir::StringAttr", "field names">:$fieldNames,
                        ArrayRefParameter<"::mlir::Type", "field types">:$fieldTypes,
                        OptionalArrayRefParameter<"unsigned", "the positions of its spec fields (ADR 0058), in order">:$specFields,
                        OptionalArrayRefParameter<"unsigned", "the positions of its fields that hold a loan, `src : borrowed c` (ADR 0105), in order">:$lentFields);
  let builders = [
    TypeBuilder<(ins "::llvm::StringRef":$name,
                     "::llvm::ArrayRef<::mlir::StringAttr>":$fieldNames,
                     "::llvm::ArrayRef<::mlir::Type>":$fieldTypes), [{
      return $_get($_ctxt, name, fieldNames, fieldTypes,
                   ::llvm::ArrayRef<unsigned>{}, ::llvm::ArrayRef<unsigned>{});
    }]>,
    TypeBuilder<(ins "::llvm::StringRef":$name,
                     "::llvm::ArrayRef<::mlir::StringAttr>":$fieldNames,
                     "::llvm::ArrayRef<::mlir::Type>":$fieldTypes,
                     "::llvm::ArrayRef<unsigned>":$specFields), [{
      return $_get($_ctxt, name, fieldNames, fieldTypes, specFields,
                   ::llvm::ArrayRef<unsigned>{});
    }]>
  ];
  let hasCustomAssemblyFormat = 1;
  let genVerifyDecl = 1;
  let extraClassDeclaration = [{
    /// The position of the field called `name`, if there is one.
    std::optional<unsigned> fieldIndex(::llvm::StringRef name) const;
    /// Whether field `i` is a spec field (ADR 0058): spec state, which code
    /// writes, only specification reads, and codegen erases.
    bool isSpecField(unsigned i) const {
      return ::llvm::is_contained(getSpecFields(), i);
    }
    /// Whether field `i` holds a loan, `src : borrowed c` (ADR 0105): a
    /// shared, read-only view of a value its record does not own, so it
    /// makes the record neither linear nor give it a drop.
    bool isLentField(unsigned i) const {
      return ::llvm::is_contained(getLentFields(), i);
    }
  }];
}

def Pia_RecType : Pia_Type<"Rec", "rec"> {
  let summary = "a value of a recursive type, named by its datatype";
  let description = [{
    `!pia.rec<"tree">` is a value of `let rec tree = type | Leaf | Node of
    ...` (ADR 0047). It is a leaf: its constructors and their payloads are
    in the module's `pia.datatype @tree`, so a payload may hold the type
    itself, inside a box or vec, without the type containing itself.
    Records stay structural; only recursive variants are named like this.
  }];
  let parameters = (ins StringRefParameter<"the datatype's name">:$name);
  let assemblyFormat = "`<` $name `>`";
}

def Pia_DynType : Pia_Type<"Dyn", "dyn"> {
  let summary = "a tagged value whose tag is one of the listed types";
  let description = [{
    `!pia.dyn<[!pia.int<0, 255>, f32]>`. Lowering may erase the tag once the
    prover has fixed it; the verifier keeps it (ADR 0003).
  }];
  let parameters = (ins ArrayRefParameter<"::mlir::Type", "tag types">:$tags);
  let assemblyFormat = "`<` `[` $tags `]` `>`";
}

def Pia_AtomicType : Pia_Type<"Atomic", "atomic"> {
  let summary = "a cell holding one integer or bool, changed only atomically";
  let description = [{
    `!pia.atomic<!pia.int<0, 4294967295>>` is `atomic u32` (ADR 0052). The
    value is a place, not a copy: the atomic ops name it, and the verifier
    assumes nothing about what it holds between two of them, since another
    task may write it at any time. Its size and alignment are those of its
    element, and codegen lowers it to a one-element memref.
  }];
  let parameters = (ins "::mlir::Type":$elementType);
  let assemblyFormat = "`<` $elementType `>`";
}

def Pia_AnyInt : Type<CPred<"::llvm::isa<::pia::IntType>($_self)">,
                      "Pia range-typed integer", "::pia::IntType">;
def Pia_Buffer : Type<CPred<"::llvm::isa<::pia::ArrayType, ::pia::SliceType>($_self)">,
                      "Pia array or slice">;
def Pia_Record : Type<CPred<"::llvm::isa<::pia::RecordType>($_self)">,
                       "Pia record", "::pia::RecordType">;
def Pia_Rec : Type<CPred<"::llvm::isa<::pia::RecType>($_self)">,
                    "Pia recursive value", "::pia::RecType">;
def Pia_Exact : Type<CPred<"::llvm::isa<::pia::UnboundedIntType, ::pia::RealType>($_self)">,
                     "Pia spec-only int or real">;
def Pia_Comparable : Type<CPred<"::llvm::isa<::pia::UnboundedIntType, ::pia::RealType, ::pia::SortType, ::pia::NamesType>($_self)">,
                          "Pia spec-only int, real or sort value">;
def Pia_IntOrExact : Type<CPred<"::llvm::isa<::pia::IntType, ::pia::UnboundedIntType, ::pia::RealType>($_self)">,
                          "Pia integer, int or real">;
def Pia_Atomic : Type<CPred<"::llvm::isa<::pia::AtomicType>($_self)">,
                      "Pia atomic cell", "::pia::AtomicType">;
def Pia_Dyn : Type<CPred<"::llvm::isa<::pia::DynType>($_self)">,
                   "Pia dyn value", "::pia::DynType">;

//===----------------------------------------------------------------------===//
// Enums
//===----------------------------------------------------------------------===//

def Pia_OverflowMode : I32EnumAttr<"OverflowMode",
    "what happens when an integer result leaves its type's range", [
      // The default: the verifier must prove it cannot happen (ADR 0004).
      I32EnumAttrCase<"proof", 0>,
      I32EnumAttrCase<"wrap", 1>,
      I32EnumAttrCase<"saturate", 2>,
      I32EnumAttrCase<"trap", 3>,
    ]> {
  let cppNamespace = "::pia";
}

// The orders of ADR 0052, section 2, which each atomic op checks in IRGen.
def Pia_MemoryOrder : I32EnumAttr<"MemoryOrder", "a memory order", [
      I32EnumAttrCase<"relaxed", 0>,
      I32EnumAttrCase<"acquire", 1>,
      I32EnumAttrCase<"release", 2>,
      I32EnumAttrCase<"acq_rel", 3>,
      I32EnumAttrCase<"seq_cst", 4>,
    ]> {
  let cppNamespace = "::pia";
}

def Pia_RmwKind : I32EnumAttr<"RmwKind", "an atomic read-modify-write", [
      I32EnumAttrCase<"swap", 0>,
      I32EnumAttrCase<"add", 1>,
      I32EnumAttrCase<"sub", 2>,
      I32EnumAttrCase<"band", 3>,
      I32EnumAttrCase<"bor", 4>,
      I32EnumAttrCase<"bxor", 5>,
      I32EnumAttrCase<"min", 6>,
      I32EnumAttrCase<"max", 7>,
    ]> {
  let cppNamespace = "::pia";
}

def Pia_CmpPredicate : I32EnumAttr<"CmpPredicate", "an integer comparison", [
      I32EnumAttrCase<"eq", 0>, I32EnumAttrCase<"ne", 1>,
      I32EnumAttrCase<"lt", 2>, I32EnumAttrCase<"le", 3>,
      I32EnumAttrCase<"gt", 4>, I32EnumAttrCase<"ge", 5>,
    ]> {
  let cppNamespace = "::pia";
}

//===----------------------------------------------------------------------===//
// Ops
//===----------------------------------------------------------------------===//

class Pia_Op<string mnemonic, list<Trait> traits = []>
    : Op<Pia_Dialect, mnemonic, traits>;

def Pia_ConstantOp : Pia_Op<"constant", [Pure, ConstantLike]> {
  let summary = "an integer constant of a range type";
  let description = [{
    `%c = pia.constant 42 : !pia.int<0, 255>`. The value must lie in range.
  }];
  let arguments = (ins APIntAttr:$value);
  let results = (outs Pia_AnyInt:$result);
  let hasCustomAssemblyFormat = 1;
  let hasVerifier = 1;
  let hasFolder = 1;
}

class Pia_ArithOp<string mnemonic, list<Trait> traits = []>
    : Pia_Op<mnemonic, !listconcat(traits, [Pure])> {
  let arguments = (ins Pia_AnyInt:$lhs, Pia_AnyInt:$rhs,
                       DefaultValuedAttr<Pia_OverflowMode,
                                         "::pia::OverflowMode::proof">:$overflow);
  let results = (outs Pia_AnyInt:$result);
  let assemblyFormat = [{
    $lhs `,` $rhs (`overflow` `(` $overflow^ `)`)? attr-dict
    `:` type($lhs) `,` type($rhs) `->` type($result)
  }];
}

def Pia_AddOp : Pia_ArithOp<"add", [Commutative]> {
  let summary = "integer addition with an overflow mode";
  let description = [{
    Under `overflow(proof)`, the default, the verifier must prove the exact
    sum lies in the result type. `wrap`, `saturate` and `trap` are the
    opt-in weaker modes (`@overflow(...)`).
  }];
}
def Pia_SubOp : Pia_ArithOp<"sub"> { let summary = "integer subtraction"; }
def Pia_MulOp : Pia_ArithOp<"mul", [Commutative]> { let summary = "integer multiplication"; }

def Pia_DivOp : Pia_ArithOp<"div"> {
  let summary = "integer division, rounding toward zero";
  let description = [{
    The divisor must be proved non-zero, whatever the overflow mode.
  }];
}
def Pia_RemOp : Pia_ArithOp<"rem"> {
  let summary = "the remainder of division, with the sign of the dividend";
  let description = [{
    Pia's `%` and `mod`. The divisor must be proved non-zero.
  }];
}

def Pia_BAndOp : Pia_ArithOp<"band", [Commutative]> {
  let summary = "bitwise and";
  let description = [{
    Bitwise operations act on the two's-complement form of the exact
    integers, as if it extended forever to the left, so the exact result
    never depends on a machine width. The result type is checked like any
    other arithmetic result.
  }];
}
def Pia_BOrOp : Pia_ArithOp<"bor", [Commutative]> { let summary = "bitwise or"; }
def Pia_BXorOp : Pia_ArithOp<"bxor", [Commutative]> { let summary = "bitwise exclusive or"; }

def Pia_ShlOp : Pia_ArithOp<"shl"> {
  let summary = "shift left: `lhs * 2^rhs`";
  let description = [{
    The amount must be proved to lie in [0, w), w the storage width of the
    left operand's type, whatever the overflow mode. Under `overflow(proof)`
    the exact product must also fit the result type, so no bit is lost.
  }];
}
def Pia_ShrOp : Pia_ArithOp<"shr"> {
  let summary = "arithmetic shift right: `floor(lhs / 2^rhs)`";
  let description = [{
    The amount must be proved to lie in [0, w) as for `shl`. Unsigned
    values shift in zeros and signed ones copy the sign bit.
  }];
}

// Bit counting, byte swapping and rotation (docs/stdlib.md, group 2). Each
// works on the storage bits of an unsigned operand, whose width w is that
// of its type's machine integer (8, 16, 32 or 64), and its result type is
// exact, so none can overflow.
class Pia_BitOp<string mnemonic> : Pia_Op<mnemonic, [Pure]> {
  let arguments = (ins Pia_AnyInt:$input);
  let results = (outs Pia_AnyInt:$result);
  let assemblyFormat = [{
    $input attr-dict `:` type($input) `->` type($result)
  }];
}

def Pia_ClzOp : Pia_BitOp<"clz"> {
  let summary = "count leading zero bits: w for zero; result in [0, w]";
}
def Pia_CtzOp : Pia_BitOp<"ctz"> {
  let summary = "count trailing zero bits: w for zero; result in [0, w]";
}
def Pia_PopcountOp : Pia_BitOp<"popcount"> {
  let summary = "count set bits; result in [0, w]";
}
def Pia_BSwapOp : Pia_BitOp<"bswap"> {
  let summary = "reverse the order of the w / 8 bytes; result in [0, 2^w)";
}

class Pia_RotateOp<string mnemonic> : Pia_Op<mnemonic, [Pure]> {
  let arguments = (ins Pia_AnyInt:$value, Pia_AnyInt:$amount);
  let results = (outs Pia_AnyInt:$result);
  let assemblyFormat = [{
    $value `,` $amount attr-dict `:` type($value) `,` type($amount) `->` type($result)
  }];
}

def Pia_RotlOp : Pia_RotateOp<"rotl"> {
  let summary = "rotate the w storage bits left";
  let description = [{
    The amount must be proved to lie in [0, w), as for `shl`. The result is
    in [0, 2^w).
  }];
}
def Pia_RotrOp : Pia_RotateOp<"rotr"> {
  let summary = "rotate the w storage bits right";
  let description = [{
    The amount must be proved to lie in [0, w), as for `shr`.
  }];
}

def Pia_ToIndexOp : Pia_Op<"to_index", [Pure]> {
  let summary = "use a range-typed integer as an index";
  let description = [{
    Indices are MLIR `index` values. The input must be proved non-negative
    when its type allows negative values, unless `loop_bound` is set: a
    `for` loop's bounds may be negative, because `scf.for` compares its
    bounds and induction variable as signed values and the variable goes
    back to the bounds' own type through `from_index` (#888).
  }];
  let arguments = (ins Pia_AnyInt:$input, UnitAttr:$loop_bound);
  let results = (outs Index:$result);
  let assemblyFormat =
      "(`loop_bound` $loop_bound^)? $input attr-dict `:` type($input)";
}

def Pia_FromIndexOp : Pia_Op<"from_index", [Pure]> {
  let summary = "read an index as a range-typed integer";
  let description = [{
    The index must be proved to lie in the result type's range, which is
    immediate for `usize`.
  }];
  let arguments = (ins Index:$input);
  let results = (outs Pia_AnyInt:$result);
  let assemblyFormat = "$input attr-dict `:` type($result)";
}

def Pia_CmpOp : Pia_Op<"cmp", [Pure]> {
  let summary = "compare two range-typed integers by value";
  let arguments = (ins Pia_CmpPredicate:$predicate, Pia_AnyInt:$lhs, Pia_AnyInt:$rhs);
  let results = (outs I1:$result);
  let assemblyFormat = "$predicate $lhs `,` $rhs attr-dict `:` type($lhs) `,` type($rhs)";
}

def Pia_ConvertOp : Pia_Op<"convert", [Pure]> {
  let summary = "convert between range types";
  let description = [{
    Widening (the source range lies inside the result range) always holds.
    Narrowing is a proof obligation under the default overflow mode.
  }];
  let arguments = (ins Pia_AnyInt:$input,
                       DefaultValuedAttr<Pia_OverflowMode,
                                         "::pia::OverflowMode::proof">:$overflow);
  let results = (outs Pia_AnyInt:$result);
  let assemblyFormat = [{
    $input (`overflow` `(` $overflow^ `)`)? attr-dict `:` type($input) `->` type($result)
  }];
  let extraClassDeclaration = [{
    /// True when every source value is representable in the result type.
    bool isWidening();
  }];
}

// Floats and integers (M11). A float is a builtin `f32` or `f64`, and its
// arithmetic is the `arith` dialect's; these ops cross to and from range
// integers, which only codegen knows the storage of.
def Pia_IntToFloatOp : Pia_Op<"int_to_float", [Pure]> {
  let summary = "an integer as the nearest float, ties to even";
  let arguments = (ins Pia_AnyInt:$input);
  let results = (outs AnyFloat:$result);
  let assemblyFormat = "$input attr-dict `:` type($input) `->` type($result)";
}

def Pia_FloatToIntOp : Pia_Op<"float_to_int", [Pure]> {
  let summary = "a float truncated toward zero";
  let description = [{
    A proof obligation: the float is not NaN, and truncated toward zero it
    lies in the result's range.
  }];
  let arguments = (ins AnyFloat:$input);
  let results = (outs Pia_AnyInt:$result);
  let assemblyFormat = "$input attr-dict `:` type($input) `->` type($result)";
}

def Pia_ToBitsOp : Pia_Op<"to_bits", [Pure]> {
  let summary = "a float's IEEE 754 encoding, as an unsigned integer";
  let arguments = (ins AnyFloat:$input);
  let results = (outs Pia_AnyInt:$result);
  let assemblyFormat = "$input attr-dict `:` type($input) `->` type($result)";
}

def Pia_FromBitsOp : Pia_Op<"from_bits", [Pure]> {
  let summary = "the float an unsigned integer encodes";
  let arguments = (ins Pia_AnyInt:$input);
  let results = (outs AnyFloat:$result);
  let assemblyFormat = "$input attr-dict `:` type($input) `->` type($result)";
}

def Pia_LenOp : Pia_Op<"len", [Pure]> {
  let summary = "the length of an array or slice";
  let arguments = (ins Pia_Buffer:$buffer);
  let results = (outs Index:$result);
  let assemblyFormat = "$buffer attr-dict `:` type($buffer)";
  let hasFolder = 1;
}

def Pia_LoadOp : Pia_Op<"load", [MemoryEffects<[MemRead]>]> {
  let summary = "read an element; the index must be proved in bounds";
  let description = [{
    `as_long_as other` says that the slice read is as long as the one
    `other` holds at the same index: both are fields of one buffer of
    records, kept in an element of a buffer. Only the verifier reads it.
  }];
  let arguments = (ins Pia_Buffer:$buffer, Index:$index,
                   Optional<Pia_Buffer>:$as_long_as);
  let results = (outs AnyType:$result);
  let builders = [
    OpBuilder<(ins "mlir::Type":$type, "mlir::Value":$buffer,
                   "mlir::Value":$index),
              [{ build($_builder, $_state, type, buffer, index, {}); }]>
  ];
  // The result type is the buffer's element type, so the format leaves it
  // out; custom<ElementType> recovers it when parsing.
  let assemblyFormat = [{
    $buffer `[` $index `]` (`as_long_as` $as_long_as^ `:` type($as_long_as))?
    attr-dict `:` type($buffer)
    custom<ElementType>(ref(type($buffer)), type($result))
  }];
  let hasVerifier = 1;
}

def Pia_StoreOp : Pia_Op<"store", [MemoryEffects<[MemWrite]>]> {
  let summary = "write an element; the index must be proved in bounds";
  let arguments = (ins AnyType:$value, Pia_Buffer:$buffer, Index:$index);
  let assemblyFormat = [{
    $value `,` $buffer `[` $index `]` attr-dict `:` type($buffer)
    custom<ElementType>(ref(type($buffer)), type($value))
  }];
  let hasVerifier = 1;
}

def Pia_MovedOp : Pia_Op<"moved", [MemoryEffects<[MemRead]>]> {
  let summary = "whether a buffer's element was moved out of its slot";
  let description = [{
    `moved s.[i]` in a contract (#1227): an element of a buffer whose type
    is `@linear` or has a drop but holds no slices leaves its slot when it
    is read as a value (a store marked `pia.moved_out`), and a store of a
    whole element (`pia.fills`) puts one back. The verifier keeps which
    slots are empty; the op is spec-only and never reaches codegen.
  }];
  let arguments = (ins Pia_Buffer:$buffer, Index:$index);
  let results = (outs I1:$result);
  let assemblyFormat = "$buffer `[` $index `]` attr-dict `:` type($buffer)";
}

def Pia_ConstArrayOp : Pia_Op<"const_array", [Pure]> {
  let summary = "an array of constant integers, placed in read-only data";
  let description = [{
    `[1; 2; 3]` where an array is expected, and module-level constant
    arrays such as `let crc_table : [u32; 256] = [...]`. Each value is an
    integer attribute; `label`, when present, is the constant's Pia name.
  }];
  let arguments = (ins ArrayAttr:$values, OptionalAttr<StrAttr>:$label);
  let results = (outs Pia_ArrayType:$result);
  let assemblyFormat = "$values (`label` $label^)? attr-dict `:` type($result)";
  let hasVerifier = 1;
}

def Pia_ArrayOfOp : Pia_Op<"array_of", [Pure]> {
  let summary = "a specification's array of computed elements";
  let description = [{
    `[a.[i] + 1 for i < 4]` in a specification (ADR 0088, section 5): the
    array whose element i is the i-th operand. Only specifications make
    one, so codegen never sees it; the verifier stores each element into
    an array of zeros.
  }];
  let arguments = (ins Variadic<AnyType>:$elements);
  let results = (outs Pia_ArrayType:$result);
  let assemblyFormat = "$elements attr-dict `:` type($elements) `->` type($result)";
}

def Pia_EmbedOp : Pia_Op<"embed", [Pure]> {
  let summary = "a fixed read-only byte slice backed by an embedded binary blob";
  let description = [{
    `let blob : [u8] @embed(file = "...")` (ADR 0070): a read-only `[u8]` slice
    of exact length `length` backed by static binary data emitted directly as an
    LLVM `ConstantDataArray` under `symbol`. The verifier sees an opaque,
    deterministic byte array of exact length `length` with no per-byte axioms.
  }];
  let arguments = (ins StrAttr:$symbol, I64Attr:$length);
  let results = (outs Pia_SliceType:$result);
  let assemblyFormat = "$symbol `len` $length attr-dict `:` type($result)";
  let hasVerifier = 1;
}

def Pia_StateOp : Pia_Op<"state"> {
  let summary = "a module state's storage: a one-element array in a writable global";
  let description = [{
    Module state (ADR 0039 section 7, ADR 0120): `let s : mutable t
    invariant P = e` in a module is one writable global `symbol`, holding
    `init` when the program starts: the element's scalars in layout order,
    each an integer attribute (a `bool` is 0 or 1).
    Functions that use the state take it as a one-element buffer
    (sema::rewriteState); only an entry wrapper, which binds the global to
    that parameter, makes this op. The verifier sees an unknown element,
    and the wrapper assumes the state's invariant of it.
  }];
  let arguments = (ins StrAttr:$symbol, ArrayAttr:$init);
  let results = (outs Pia_ArrayType:$result);
  let assemblyFormat = "$symbol `=` $init attr-dict `:` type($result)";
  let hasVerifier = 1;
}

def Pia_CellsOp : Pia_Op<"cells", [Pure]> {
  let summary = "module state made of atomic cells: `count` of them in a global";
  let description = [{
    `let hits : atomic u64 = atomic_new 0` or `let inbox : [atomic u64; 64] =
    zeros` in a module (ADR 0132, section 9): the global `symbol`, which holds
    `count` cells, the first of which starts as `first` and the others as 0.
    Every thread may use the cells at once, so this op may stand anywhere, and
    the verifier knows how many there are and nothing of what they hold.
  }];
  let arguments = (ins StrAttr:$symbol, I64Attr:$count, I64Attr:$first);
  let results = (outs Pia_SliceType:$result);
  let assemblyFormat = [{
    $symbol `[` $count `]` `=` $first attr-dict `:` type($result)
  }];
  let hasVerifier = 1;
}

def Pia_SliceOp : Pia_Op<"slice", [Pure]> {
  let summary = "a view of elements [lo, hi) of a buffer";
  let description = [{
    `xs.[lo .. hi]`. The view shares the buffer's storage, so a write
    through it is a write to the buffer. The bounds must be proved:
    `0 <= lo <= hi <= len xs`, in every mode.
  }];
  let arguments = (ins Pia_Buffer:$buffer, Index:$lo, Index:$hi);
  let results = (outs Pia_SliceType:$result);
  let assemblyFormat = [{
    $buffer `[` $lo `,` $hi `]` attr-dict `:` type($buffer) `->` type($result)
  }];
  let hasVerifier = 1;
}

def Pia_EmptyOp : Pia_Op<"empty", [Pure]> {
  let summary = "a slice with no elements";
  let description = [{
    The value of a slice that nothing reads: an unused payload of a variant,
    such as the `Ok` field of `Err e` in `result [u8] e`. It has length 0,
    so every load or store through it is out of bounds.
  }];
  let results = (outs Pia_SliceType:$result);
  let assemblyFormat = "attr-dict `:` type($result)";
}

def Pia_RegionOp : Pia_Op<"region"> {
  let summary = "a fresh array of zeroed elements: a `with_arena`'s memory";
  let description = [{
    `with_arena 256 (let (a) => body)` (#70): storage of a fixed size that
    lives until `body` ends, and that nothing allocated in it outlives.
    Each time it is reached it is a new array, distinct from every other
    buffer, with every element zero. It lowers to stack memory.
  }];
  let results = (outs Pia_ArrayType:$result);
  let assemblyFormat = "attr-dict `:` type($result)";
}

def Pia_CopyOp : Pia_Op<"copy", [MemoryEffects<[MemRead, MemWrite]>]> {
  let summary = "copy every element of one array into another of its type";
  let description = [{
    Arrays are values: binding one to a `mutable` local copies it into
    storage of its own, so a write through the local reaches nothing else.
    The verifier sees `dst` become `src`'s elements.
  }];
  let arguments = (ins Pia_ArrayType:$src, Pia_ArrayType:$dst);
  let assemblyFormat = "$src `,` $dst attr-dict `:` type($src) `,` type($dst)";
  let hasVerifier = 1;
}

def Pia_ViewOp : Pia_Op<"view"> {
  let summary = "a slice of foreign memory: `unsafe view addr n`";
  let description = [{
    The `n` elements at the address `addr`, such as pages a foreign `mmap`
    returned. Nothing proves that the memory is there, or that it overlaps
    no other buffer: `unsafe` says the caller vouches for both, and the
    trust report lists it. The verifier sees a new buffer of `n` elements
    whose contents it does not know.
  }];
  let arguments = (ins Pia_AnyInt:$address, Index:$length);
  let results = (outs Pia_SliceType:$result);
  let assemblyFormat = [{
    $address `,` $length attr-dict `:` type($address) `->` type($result)
  }];
}

def Pia_LoanOp : Pia_Op<"loan"> {
  let summary = "a view of a buffer that someone else may write: `unsafe loan b`";
  let description = [{
    All of `buffer`, lent outside the loan rules, as Pia.Coro lends a slot
    to the code on another stack: `unsafe` says the caller vouches for what
    may be read and written and when, and the trust report lists it. The
    verifier sees a new buffer of the same length whose contents and moved
    slots it does not know. Codegen hides where the address came from, so
    LLVM too takes the contents to be anyone's.
  }];
  let arguments = (ins Pia_Buffer:$buffer);
  let results = (outs Pia_SliceType:$result);
  let assemblyFormat = "$buffer attr-dict `:` type($buffer) `->` type($result)";
}

def Pia_ShareOp : Pia_Op<"share"> {
  let summary = "code that this function cannot name may use a buffer here";
  let description = [{
    Before and after a call that may run such code, on the buffer of a
    static the function holds (ADR 0120): what was stored is in memory
    before it, and what was loaded is loaded again after it. The verifier
    forgets the contents by a `havoc_others` of its own.
  }];
  let arguments = (ins Pia_Buffer:$buffer);
  let assemblyFormat = "$buffer attr-dict `:` type($buffer)";
}

def Pia_AddressOp : Pia_Op<"address", [Pure]> {
  let summary = "the address of a slice's first element";
  let description = [{
    Codegen only: an element of a buffer of slices is stored as its
    address and its length, each in a buffer of its own (ADR 0048,
    section 4). The address of an empty slice is not read again.

    A buffer of records that a cast gives back as bytes is one buffer per
    field, in `$slice` and `$rest`. They are those bytes only where `rest[i]`
    starts `pia.offsets[i]` bytes per element after `$slice`, as a cast lays
    them; elsewhere the address is 0, and the cast's view, marked
    `pia.together`, is empty (#2397).
  }];
  let arguments = (ins Pia_SliceType:$slice, Variadic<Pia_SliceType>:$rest);
  let results = (outs Index:$result);
  let builders = [OpBuilder<(ins "mlir::Type":$result, "mlir::Value":$slice), [{
    build($_builder, $_state, result, slice, mlir::ValueRange{});
  }]>];
  let assemblyFormat = [{
    $slice (`then` $rest^)? attr-dict `:` type($slice) (`,` type($rest)^)?
  }];
}

def Pia_AtAddressOp : Pia_Op<"at_address", [Pure]> {
  let summary = "the slice of `length` elements at `address`";
  let description = [{
    Codegen only: an element read from a buffer of slices, rebuilt from
    the address and length `pia.address` and `pia.len` stored (ADR 0048,
    section 4).
  }];
  let arguments = (ins Index:$address, Index:$length);
  let results = (outs Pia_SliceType:$result);
  let assemblyFormat = [{
    $address `,` $length attr-dict `:` type($result)
  }];
}

def Pia_ClosureEnvOp : Pia_Op<"closure_env"> {
  let summary = "a closure's address, for a borrowed reference to it";
  let description = [{
    A borrowed reference to a lambda that captures is two words, its
    code and the closure's address (ADR 0071, section 4). The operands
    are the closure, the result that address: codegen stores the closure
    in a slot of the function's frame, which lives as long as the call
    the reference is passed to. The verifier knows nothing of the result.
  }];
  let arguments = (ins Variadic<AnyType>:$closure);
  let results = (outs AnyType:$result);
  let assemblyFormat = [{
    `(` $closure `)` attr-dict `:` functional-type($closure, $result)
  }];
}

def Pia_StackDepthOp : Pia_Op<"stack_depth", [Pure]> {
  let summary = "the bytes of stack a call of a function uses";
  let description = [{
    The operand is a function's address, a constant, and the result the
    deepest a call of it goes, its own frame included (ADR 0119, section
    1). Only the object knows it: codegen reads it from a word that the
    stack check fills once every frame is laid out, and fails the module
    when the function's depth has no number. With `beside`, a call of a
    function whose bound is over its arguments counts nothing: the caller
    adds what those need. The verifier knows nothing of the result.
  }];
  let arguments = (ins AnyType:$code, UnitAttr:$beside);
  let results = (outs AnyType:$result);
  let assemblyFormat = [{
    `(` $code `)` (`beside` $beside^)? attr-dict `:`
    functional-type($code, $result)
  }];
}

def Pia_ClosureUnpackOp : Pia_Op<"closure_unpack"> {
  let summary = "the closure at an address `closure_env` gave";
  let description = [{
    The body of the function a borrowed reference's code calls to read
    its closure (ADR 0071, section 4): the operand is the address, the
    results the closure's fields, loaded as `closure_env` stored them. The
    verifier never looks inside: the function is a proxy. It is not pure,
    since a lambda that writes what it captures stores its closure back.
  }];
  let arguments = (ins AnyType:$env);
  let results = (outs Variadic<AnyType>:$closure);
  let assemblyFormat = [{
    `(` $env `)` attr-dict `:` functional-type($env, $closure)
  }];
}

def Pia_ReferenceEnvOp : Pia_Op<"reference_env"> {
  let summary = "a stored function reference as a borrowed one's word";
  let description = [{
    A stored function reference passed for a borrowed one (ADR 0071,
    section 4): the operand is the reference, the result its address as
    the borrowed reference's second word, which `pia.env_reference` turns
    back into the reference. The verifier knows nothing of the result.
  }];
  let arguments = (ins AnyType:$reference);
  let results = (outs AnyType:$result);
  let assemblyFormat = [{
    `(` $reference `)` attr-dict `:` functional-type($reference, $result)
  }];
}

def Pia_EnvReferenceOp : Pia_Op<"env_reference"> {
  let summary = "the stored function reference `reference_env` gave";
  let description = [{
    In the code of a borrowed reference made from a stored one: the
    operand is the word `pia.reference_env` made, the result the stored
    reference, which the code calls through.
  }];
  let arguments = (ins AnyType:$env);
  let results = (outs AnyType:$reference);
  let assemblyFormat = [{
    `(` $env `)` attr-dict `:` functional-type($env, $reference)
  }];
}

def Pia_ToOneAddressOp : Pia_Op<"to_one_address", [Pure]> {
  let summary = "an `option` of a function reference as one address";
  let description = [{
    An `option` of a function reference passed to C (ADR 0071, amendment
    of 2026-11-28): the operands are its tag and its reference, the result
    the reference when the tag is `some`, and C's `NULL` otherwise.
  }];
  let arguments = (ins AnyType:$tag, AnyType:$reference, I64Attr:$some);
  let results = (outs AnyType:$result);
  let assemblyFormat = [{
    $tag `,` $reference `some` $some attr-dict `:` type($tag) `,`
    type($reference) `->` type($result)
  }];
}

def Pia_FromOneAddressOp : Pia_Op<"from_one_address", [Pure]> {
  let summary = "an `option` of a function reference C gave, as its tag";
  let description = [{
    An `option` of a function reference C returned: the operand is the
    address, the result the tag, `none` for `NULL` and `some` otherwise;
    the reference is the address itself.
  }];
  let arguments = (ins AnyType:$reference, I64Attr:$some, I64Attr:$none);
  let results = (outs AnyType:$tag);
  let assemblyFormat = [{
    $reference `some` $some `none` $none attr-dict `:` type($reference) `->`
    type($tag)
  }];
}

def Pia_ClosureStoreOp : Pia_Op<"closure_store"> {
  let summary = "a closure stored back at an address `closure_env` gave";
  let description = [{
    The body of the function a borrowed reference's code calls after a
    lambda that writes what it captures (ADR 0071, section 4): the
    closure's fields are stored at the address in the words
    `closure_env` used, so its maker reads the writes back after the call.
  }];
  let arguments = (ins AnyType:$env, Variadic<AnyType>:$closure);
  let assemblyFormat = [{
    `(` $env `,` $closure `)` attr-dict `:` type($env) `,` type($closure)
  }];
}

def Pia_GeneratorOp : Pia_Op<"generator"> {
  let summary = "run a stackless generator to its next yield";
  let description = [{
    The body of the two functions that run a generator f (#77), which
    `body` names by the function that proves it, f'body. With `start`, the
    operands are f's parameters and the result is f's frame, suspended at
    the first value it yields or finished. Without it, the operands are the
    frame and the results are the frame after one more step. A frame is its
    state (0 when finished), the value last yielded, the parameters, and
    what the body keeps across its yields, in that order. The verifier never
    looks inside: both functions are proxies, whose contracts the proof of
    f'body justifies. `splitGenerators` gives the op its code.

    With `task`, f is a function that may suspend, run as a task, and `body`
    is f itself. It stops where a call it waits on does, and the frame's
    values are what it returned.
  }];
  let arguments = (ins StrAttr:$body, UnitAttr:$start, UnitAttr:$task,
                       Variadic<AnyType>:$args);
  let results = (outs Variadic<AnyType>:$frame);
  let assemblyFormat = [{
    (`start` $start^)? (`task` $task^)? $body `(` $args `)` attr-dict `:`
    functional-type($args, $frame)
  }];
}

def Pia_GeneratorYieldOp : Pia_Op<"generator_yield"> {
  let summary = "a suspension point, while a generator is split";
  let description = [{
    The values a generator's body yields here, a record's fields as one
    each. It stands only inside `splitGenerators`.
  }];
  let arguments = (ins Variadic<AnyType>:$values);
  let assemblyFormat = "($values^ `:` type($values))? attr-dict";
}

def Pia_DebugLocalOp : Pia_Op<"debug_local", [MemoryEffects<[MemWrite]>]> {
  let summary = "the value a local holds here, for the debugger";
  let description = [{
    With `piac -g` only. The op's location names the local, as `debugName` in
    IRGen names the op that computes a value. At -O0 IRGen makes one where a
    local gets a value computed before, as `m <- b` does, so the debugger
    shows what `m` held until then (#1853). It also makes one for each local
    in scope at a generator's `yield` (#77): `splitGenerators` learns from
    them what each slot of the frame holds at each yield, and leaves one for
    each value a step starts a block with. The operand is the whole value, a
    record's fields once ScalarizeRecords has run. Codegen turns the op into
    debug records, so it makes no code.
  }];
  let arguments = (ins Variadic<AnyType>:$values);
  let assemblyFormat = "($values^ `:` type($values))? attr-dict";
}

def Pia_MarkOp : Pia_Op<"mark", [MemoryEffects<[MemWrite]>]> {
  let summary = "from here on these values are secret, or public";
  let description = [{
    IRGen makes one after each read of a `@secret` record's field in code, and
    one before a function that `@secret(f)` names returns (ADR 0104,
    src/irgen/Secrets.cpp). It has no result, so the verifier's view of the
    values is as it was. Codegen puts a `pia.marked` in its place once the
    proofs are erased.
  }];
  let arguments = (ins Variadic<AnyType>:$values, UnitAttr:$released);
  let assemblyFormat = [{
    (`released` $released^)? ($values^ `:` type($values))? attr-dict
  }];
}

def Pia_MarkedOp : Pia_Op<"marked", [SameOperandsAndResultType]> {
  let summary = "a value, which is secret, or public, from here on";
  let description = [{
    The value itself. No pass may see through it, or it would learn what the
    value is: codegen makes a call of it that the optimiser knows nothing of
    but that it reads and writes no memory (src/codegen/SecretCheck.h).
  }];
  let arguments = (ins AnyType:$input, UnitAttr:$released);
  let results = (outs AnyType:$result);
  let assemblyFormat = [{
    (`released` $released^)? $input attr-dict `:` type($input)
  }];
  let hasFolder = 0;
}

def Pia_BoxPackOp : Pia_Op<"box_pack", [Pure]> {
  let summary = "put an object in a box over a concept's inline storage";
  let description = [{
    The body of the function a `widen` into `box c` calls (ADR 0046, the
    cache-line amendment). The operands are the object, the result is the
    box: one word holding the address of `descriptor`, the constant
    describing the object's type, and the object in its C layout in the
    words after it. `thunks` names, in the concept's order, the Pia
    function that calls each requirement on a value of the type; codegen
    makes the descriptor from them. `drop`, for a type with a drop, names
    the Pia function that drops a value of it, the descriptor's drop entry;
    without it the entry does nothing. With `lease`, the box is made
    through that lease's table (ADR 0046, the 2026-11-30 amendment): the
    first operand is the block `pia.box_give` returned, which holds an
    object too large for the line, and the box keeps the block's address
    and the lease. The verifier never looks inside: the function is a
    proxy, and the box's contents are abstract.
  }];
  let arguments = (ins StrAttr:$descriptor, ArrayAttr:$thunks,
                       OptionalAttr<StrAttr>:$drop,
                       OptionalAttr<StrAttr>:$lease,
                       Variadic<AnyType>:$object);
  let results = (outs Variadic<AnyType>:$box);
  let assemblyFormat = [{
    $descriptor $thunks (`drop` $drop^)? (`lease` $lease^)? `(` $object `)`
    attr-dict `:` functional-type($object, $box)
  }];
}

def Pia_BoxGiveOp : Pia_Op<"box_give"> {
  let summary = "a block for a box's object, from a lease";
  let description = [{
    The body of the function `make` calls first (ADR 0046, the 2026-11-30
    amendment): the operands are the object, read only for its layout.
    When the object fits a box's line, the result is 1 and nothing is
    allocated; otherwise it is the address of a block of the object's size
    and alignment from the lease's `give`, `lease` naming its table, or 0
    when the allocator has no room. The verifier never looks inside.
  }];
  let arguments = (ins StrAttr:$lease, Variadic<AnyType>:$object);
  let results = (outs AnyType:$block);
  let assemblyFormat = [{
    $lease `(` $object `)` attr-dict `:` functional-type($object, $block)
  }];
}

def Pia_BoxCallOp : Pia_Op<"box_call"> {
  let summary = "call a requirement through a box over a concept";
  let description = [{
    The body of a requirement's call through a `box c` (ADR 0046): the
    first `words` operands are the box, the rest the requirement's other
    arguments. Codegen loads the requirement's entry, number `entry`, from
    the descriptor the box's first word points to, and calls it with the
    address of the object in the box. The verifier never looks inside: the
    function is a proxy with the requirement's contract.
  }];
  let arguments = (ins I64Attr:$entry, I64Attr:$words, Variadic<AnyType>:$args);
  let results = (outs Variadic<AnyType>:$results);
  let assemblyFormat = [{
    $entry $words `(` $args `)` attr-dict `:` functional-type($args, $results)
  }];
}

def Pia_BoxHoldsOp : Pia_Op<"box_holds", [Pure]> {
  let summary = "whether a box over a concept holds a given type";
  let description = [{
    The body of the function `take` asks before it unpacks (ADR 0046, the
    cache-line amendment): true when the box's first word is the address
    of `descriptor`, the constant describing one type under the concept.
    Descriptors are link-once, so every module that boxes the type agrees
    on the address. The verifier never looks inside: the function is a
    proxy, and its result is an uninterpreted function of the box. With
    `entries`, the descriptor is the concept's empty control block, which
    has that many entries (`is_full` asks for it).
  }];
  let arguments = (ins StrAttr:$descriptor, OptionalAttr<I64Attr>:$entries,
                       Variadic<AnyType>:$box);
  let results = (outs I1:$result);
  let assemblyFormat = [{
    $descriptor (`entries` $entries^)? `(` $box `)` attr-dict `:`
    functional-type($box, $result)
  }];
}

def Pia_BoxUnpackOp : Pia_Op<"box_unpack"> {
  let summary = "copy the object out of a box over a concept";
  let description = [{
    The body of the function `take` calls once it knows the type the box
    holds (ADR 0046): the operands are the box's words, the results the
    object's fields, loaded from their offsets in its C layout after the
    descriptor's word, as `box_pack` stored them, or from the block an
    object too large for the line is in, which it then gives back through
    the box's lease, since the box is emptied next. Its precondition, that
    the box holds that type, is the verifier's to prove.
  }];
  let arguments = (ins Variadic<AnyType>:$box);
  let results = (outs Variadic<AnyType>:$object);
  let assemblyFormat = [{
    `(` $box `)` attr-dict `:` functional-type($box, $object)
  }];
}

def Pia_BoxEmptyOp : Pia_Op<"box_empty", [Pure]> {
  let summary = "the empty box over a concept";
  let description = [{
    The box `take` and `consume` leave behind (ADR 0046, the cache-line
    amendment): its first word is the address of `descriptor`, the
    concept's one static control block, whose size is 0 and whose entries
    are null, and its other words are 0. The operands, the box it
    replaces, are not read. The compiler treats the box as moved from, so
    nothing calls through it until it is refilled.
  }];
  let arguments = (ins StrAttr:$descriptor, I64Attr:$entries,
                       Variadic<AnyType>:$box);
  let results = (outs Variadic<AnyType>:$empty);
  let assemblyFormat = [{
    $descriptor $entries `(` $box `)` attr-dict `:` functional-type($box, $empty)
  }];
}

def Pia_BoxDropOp : Pia_Op<"box_drop"> {
  let summary = "drop a box over a concept and the object it holds";
  let description = [{
    The body of a box's drop (ADR 0046, the cache-line amendment): the
    operands are the box's words. Codegen calls the drop entry of the
    descriptor the box's first word points to with the address of the
    object, which drops it; for a type with no drop, and for the empty
    box's control block, the entry does nothing.
  }];
  let arguments = (ins Variadic<AnyType>:$box);
  let assemblyFormat = [{
    `(` $box `)` attr-dict `:` type($box)
  }];
}

def Pia_AbortOp : Pia_Op<"abort"> {
  let summary = "stop the program; proved unreachable in proof mode";
  let description = [{
    `abort ()`. Its precondition is `false`, so the verifier proves that no
    path reaches it. Reached anyway (through `--allow-unproved`), it traps.
    Its result, when the context wants one, is never produced.
  }];
  let results = (outs Variadic<AnyType>:$results);
  let assemblyFormat = "attr-dict (`:` type($results)^)?";
}

def Pia_ArbitraryOp : Pia_Op<"arbitrary"> {
  let summary = "a value the verifier knows nothing about";
  let description = [{
    The result of an imported function (ADR 0039), whose body lives in
    another module: between the interface's `requires` and `ensures`, it
    stands for whatever that body returns. Only the verifier sees it, since
    codegen replaces an imported function's body with a declaration.
  }];
  let results = (outs AnyType:$result);
  let assemblyFormat = "attr-dict `:` type($result)";
}

def Pia_ErasedOp : Pia_Op<"erased", [Pure]> {
  let summary = "a spec-only value that codegen has erased";
  let description = [{
    Spec-only state (ADR 0041): a parameter, local or record field whose
    type is spec-only (`int`, `real` or a theory's sort) is visible to the
    verifier and absent from the program. Before lowering, codegen replaces
    each spec computation that feeds such a place with this op, which holds
    no information and lowers to a constant.
  }];
  let results = (outs AnyType:$result);
  let assemblyFormat = "attr-dict `:` type($result)";
}

// What executable contracts compile to (ADR 0101, section 3): a contract's
// integers are held as signed 128-bit ones whatever their range types, so
// that `result + 1` means what the proof means by it.
def Pia_WidenOp : Pia_Op<"widen", [Pure]> {
  let summary = "a range-typed integer as a signed 128-bit one";
  let arguments = (ins Pia_AnyInt:$input);
  let results = (outs I128:$result);
  let assemblyFormat = "$input attr-dict `:` type($input)";
}

def Pia_NarrowOp : Pia_Op<"narrow", [Pure]> {
  let summary = "a signed 128-bit integer known to lie in a range, as that range type";
  let arguments = (ins I128:$input);
  let results = (outs Pia_AnyInt:$result);
  let assemblyFormat = "$input attr-dict `:` type($result)";
}

def Pia_SnapshotOp : Pia_Op<"snapshot", [SameOperandsAndResultType,
                                      MemoryEffects<[MemAlloc, MemRead]>]> {
  let summary = "a copy of a buffer as it is here, for a contract's `old`";
  let description = [{
    Only a test build makes one, at the entry of a function whose `ensures`
    reads `old` elements. It comes from malloc and is never freed: the
    process ends with the test.
  }];
  let arguments = (ins Pia_Buffer:$buffer);
  let results = (outs Pia_Buffer:$result);
  let assemblyFormat = "$buffer attr-dict `:` type($buffer)";
}

def Pia_ForeignOp : Pia_Op<"foreign"> {
  let summary = "call a C function: the body of an `extern` declaration";
  let description = [{
    `%r = pia.foreign "crc32_z"(%crc, %buf, %n) : (...) -> ...` is the whole
    body of `let crc32_z ... = extern "crc32_z"` (#55). The verifier never
    looks inside: callers rely on the declaration's contract, which is
    trusted. Codegen calls the C symbol, passing a buffer as its data
    pointer. `pia.inout` lists the arguments C takes by address, the
    `inout` and `out` scalars, counted as C counts them: codegen passes a stack slot that holds each,
    and the op's last results are what C left in the slots.
  }];
  let arguments = (ins StrAttr:$symbol, Variadic<AnyType>:$args);
  let results = (outs Variadic<AnyType>:$results);
  let assemblyFormat = [{
    $symbol `(` $args `)` attr-dict `:` functional-type($args, $results)
  }];
}

def Pia_RecordOp : Pia_Op<"record", [Pure]> {
  let summary = "build a record from its fields, in declaration order";
  let description = [{
    `%p = pia.record(%r, %g : !pia.int<0, 255>, !pia.int<0, 255>) : !pia.record<...>`
  }];
  let arguments = (ins Variadic<AnyType>:$fields);
  let results = (outs Pia_Record:$result);
  let assemblyFormat = [{
    `(` ($fields^ `:` type($fields))? `)` attr-dict `:` type($result)
  }];
  let hasVerifier = 1;
}

def Pia_DatatypeOp : Pia_Op<"datatype"> {
  let summary = "the constructors of a recursive type";
  let description = [{
    `pia.datatype @tree ctors ["Leaf", "Node"] payloads [none, !pia.record<...>]`
    declares the constructors of `!pia.rec<"tree">`, in tag order, and each
    one's payload type (`none` for a constructor without one). Payloads
    keep their record types after ScalarizeRecords, which flattens only
    the values: the verifier and codegen read the datatype from here.

    A `pia.wheres` attribute marks one that a quantifier or an axiom ranges
    over. For each constructor whose payload has slices of records with a
    `where`, it names the spec function that says what the payload's records
    say of it, those elements included, or is empty. `pia.owns` names one that
    says it without those elements, for each payload with a `where`.
  }];
  let arguments = (ins SymbolNameAttr:$sym_name, StrArrayAttr:$ctors,
                       TypeArrayAttr:$payloads);
  let assemblyFormat = [{
    $sym_name `ctors` $ctors `payloads` $payloads attr-dict
  }];
  let hasVerifier = 1;
  let extraClassDeclaration = [{
    /// The tag of the constructor called `name`, if there is one.
    std::optional<unsigned> tagOf(::llvm::StringRef name);
    /// The payload type of a constructor, null for none.
    ::mlir::Type payloadOf(unsigned tag);
  }];
}

def Pia_RecMakeOp : Pia_Op<"rec_make", [Pure]> {
  let summary = "build a value of a recursive type with one constructor";
  let description = [{
    `%t = pia.rec_make "Node"(%p : !pia.record<"tree_Node", ...>) : !pia.rec<"tree">`.
    A constructor without a payload takes no operands. After
    ScalarizeRecords a record payload is passed as its fields, in order.
    `pia.kept` marks one that code makes, whose payload a goal shows to be of
    its type; a contract may make any.
  }];
  let arguments = (ins StrAttr:$ctor, Variadic<AnyType>:$payload);
  let results = (outs Pia_Rec:$result);
  let assemblyFormat = [{
    $ctor (`(` $payload^ `:` type($payload) `)`)? attr-dict `:` type($result)
  }];
  let hasVerifier = 1;
}

def Pia_RecTagOp : Pia_Op<"rec_tag", [Pure]> {
  let summary = "the constructor a recursive value was built with";
  let description = [{
    `%k = pia.rec_tag %t : !pia.rec<"tree"> -> !pia.int<0, 1>`: the
    constructor's position in its datatype.
  }];
  let arguments = (ins Pia_Rec:$input);
  let results = (outs Pia_AnyInt:$result);
  let assemblyFormat = "$input attr-dict `:` type($input) `->` type($result)";
  let hasVerifier = 1;
}

def Pia_RecPayloadOp : Pia_Op<"rec_payload", [NoMemoryEffect]> {
  let summary = "the payload of a recursive value built with `ctor`";
  let description = [{
    `%p = pia.rec_payload %t, "Node" : !pia.rec<"tree"> -> (!pia.record<...>)`.
    Only `match` makes it, under a test of the tag, so the value was built
    with `ctor`. After ScalarizeRecords a record payload is its fields.
  }];
  let arguments = (ins Pia_Rec:$input, StrAttr:$ctor);
  let results = (outs Variadic<AnyType>:$results);
  let assemblyFormat = [{
    $input `,` $ctor attr-dict `:` type($input) `->` `(` type($results) `)`
  }];
  let hasVerifier = 1;
}

def Pia_RecMeasureOp : Pia_Op<"rec_measure", [Pure]> {
  let summary = "the depth or size of a recursive value, spec-only";
  let description = [{
    `%d = pia.rec_measure "depth" %t : !pia.rec<"tree">` is `depth t`, and
    `"size"` is `size t` (ADR 0047, section 3): an `int`, for `decreases`
    and other contracts. The verifier knows only that each is at least 0
    (size at least 1) and that a component's is smaller than its
    holder's, which is what a measure needs.
  }];
  let arguments = (ins StrAttr:$kind, Pia_Rec:$input);
  let results = (outs Pia_UnboundedIntType:$result);
  let assemblyFormat = "$kind $input attr-dict `:` type($input)";
  let hasVerifier = 1;
}

def Pia_RecEqOp : Pia_Op<"rec_eq", [Pure, AllTypesMatch<["lhs", "rhs"]>]> {
  let summary = "whether two recursive values are equal, in a contract";
  let description = [{
    `%e = pia.rec_eq %a, %b : !pia.rec<"tree">` is `a = b` in a contract
    (ADR 0047): the same constructor and equal payloads, a buffer by its
    contents. Codegen never sees it; equality in code comes with
    `@derive(eq)` on recursive types (step 4).
  }];
  let arguments = (ins Pia_Rec:$lhs, Pia_Rec:$rhs);
  let results = (outs I1:$result);
  let assemblyFormat = "$lhs `,` $rhs attr-dict `:` type($lhs)";
}

def Pia_FieldOp : Pia_Op<"field", [Pure]> {
  let summary = "read a field of a record";
  let description = [{ `%r = pia.field %p, "r" : !pia.record<...> -> !pia.int<0, 255>` }];
  let arguments = (ins Pia_Record:$input, StrAttr:$field);
  let results = (outs AnyType:$result);
  let assemblyFormat = [{
    $input `,` $field attr-dict `:` type($input) `->` type($result)
  }];
  let hasVerifier = 1;
  let hasFolder = 1;
  let extraClassDeclaration = [{
    /// The field's position in the record type.
    unsigned getIndex();
  }];
}

def Pia_DynWrapOp : Pia_Op<"dyn.wrap", [Pure]> {
  let summary = "tag a value as dyn";
  let arguments = (ins AnyType:$input);
  let results = (outs Pia_Dyn:$result);
  let assemblyFormat = "$input attr-dict `:` type($input) `->` type($result)";
  let hasVerifier = 1;
}

def Pia_DynIsOp : Pia_Op<"dyn.is", [Pure]> {
  let summary = "test a dyn value's tag";
  let arguments = (ins Pia_Dyn:$input, TypeAttr:$tag);
  let results = (outs I1:$result);
  let assemblyFormat = "$input `,` $tag attr-dict `:` type($input)";
  let hasVerifier = 1;
}

def Pia_DynUnwrapOp : Pia_Op<"dyn.unwrap", [Pure]> {
  let summary = "extract the payload; the tag must be proved to match";
  let arguments = (ins Pia_Dyn:$input);
  let results = (outs AnyType:$result);
  let assemblyFormat = "$input attr-dict `:` type($input) `->` type($result)";
  let hasVerifier = 1;
}

//===----------------------------------------------------------------------===//
// Spec-only arithmetic on int and real (ADR 0036, step 1)
//===----------------------------------------------------------------------===//

def Pia_ExactConstantOp : Pia_Op<"exact.constant", [Pure]> {
  let summary = "a constant of the spec-only int or real";
  let description = [{
    `%c = pia.exact.constant "3/2" : !pia.real`. The value is an exact
    rational in lowest terms, written `n` or `n/d` with `d > 1`. An `int`
    constant has no denominator.
  }];
  let arguments = (ins StrAttr:$value);
  let results = (outs Pia_Exact:$result);
  let assemblyFormat = "$value attr-dict `:` type($result)";
  let hasVerifier = 1;
}

class Pia_ExactArithOp<string mnemonic, list<Trait> traits = []>
    : Pia_Op<"exact." # mnemonic, !listconcat(traits, [Pure, SameOperandsAndResultType])> {
  let arguments = (ins Pia_Exact:$lhs, Pia_Exact:$rhs);
  let results = (outs Pia_Exact:$result);
  let assemblyFormat = "$lhs `,` $rhs attr-dict `:` type($result)";
}

def Pia_ExactAddOp : Pia_ExactArithOp<"add", [Commutative]> {
  let summary = "exact addition of ints or reals; it cannot overflow";
}
def Pia_ExactSubOp : Pia_ExactArithOp<"sub"> {
  let summary = "exact subtraction of ints or reals";
}
def Pia_ExactMulOp : Pia_ExactArithOp<"mul", [Commutative]> {
  let summary = "exact multiplication of ints or reals";
}
def Pia_ExactDivOp : Pia_ExactArithOp<"div"> {
  let summary = "real division; the divisor must be proved non-zero";
  let hasVerifier = 1;
}

def Pia_ExactCmpOp : Pia_Op<"exact.cmp", [Pure, SameTypeOperands]> {
  let summary = "compare two ints or two reals, or two values of a sort for equality";
  let arguments = (ins Pia_CmpPredicate:$predicate, Pia_Comparable:$lhs, Pia_Comparable:$rhs);
  let hasVerifier = 1;
  let results = (outs I1:$result);
  let assemblyFormat = "$predicate $lhs `,` $rhs attr-dict `:` type($lhs)";
}

def Pia_ExactConvertOp : Pia_Op<"exact.convert", [Pure]> {
  let summary = "an integer as an int or a real, or a float as a real, exactly";
  let description = [{
    A range-typed integer to `int` or `real`, an `int` to `real`, or an
    `f32` or `f64` to `real` (`to_real`, ADR 0038), which is the float's
    value when it is finite and an unknown real otherwise. Every such
    conversion is exact, so it raises no goal.
  }];
  let arguments = (ins AnyTypeOf<[Pia_IntOrExact, AnyFloat]>:$input);
  let results = (outs Pia_Exact:$result);
  let assemblyFormat = "$input attr-dict `:` type($input) `->` type($result)";
  let hasVerifier = 1;
}

// The states with a name of their own (ADR 0144, section 3).
def Pia_NamesAtOp : Pia_Op<"names.at", [Pure]> {
  let summary = "what the state of one name holds";
  let arguments = (ins Pia_NamesType:$names, Pia_UnboundedIntType:$name);
  let results = (outs AnyType:$result);
  let assemblyFormat = "$names `[` $name `]` attr-dict `:` type($names) `->` type($result)";
  let hasVerifier = 1;
}

def Pia_NamesPutOp : Pia_Op<"names.put", [Pure, AllTypesMatch<["names", "result"]>]> {
  let summary = "the states with one name's changed, and every other as it was";
  let arguments = (ins Pia_NamesType:$names, Pia_UnboundedIntType:$name, AnyType:$value);
  let results = (outs Pia_NamesType:$result);
  let assemblyFormat = "$value `into` $names `[` $name `]` attr-dict `:` type($value) `,` type($names)";
  let hasVerifier = 1;
}

def Pia_NamesFillOp : Pia_Op<"names.fill", [Pure]> {
  let summary = "the states where every name holds one value, as at the start";
  let arguments = (ins AnyType:$value);
  let results = (outs Pia_NamesType:$result);
  let assemblyFormat = "$value attr-dict `:` type($value) `->` type($result)";
  let hasVerifier = 1;
}

def Pia_NamesFreshOp : Pia_Op<"names.fresh", [Pure]> {
  let summary = "a name that no state has used";
  let description = [{
    `fresh line` (ADR 0144, section 4), read from the state that says which
    names of `line` were used. There is always one, as a name is an integer
    and a program has used finitely many. Which one it is depends on the
    names used alone.
  }];
  let arguments = (ins Pia_NamesType:$used);
  let results = (outs Pia_UnboundedIntType:$result);
  let assemblyFormat = "$used attr-dict `:` type($used)";
  let hasVerifier = 1;
}

//===----------------------------------------------------------------------===//
// Atomics (ADR 0052)
//===----------------------------------------------------------------------===//

// Every atomic op reads and writes memory, so that nothing moves, merges or
// drops one: even an unused `acquire` load orders the accesses after it.
class Pia_AtomicOp<string mnemonic>
    : Pia_Op<"atomic." # mnemonic, [MemoryEffects<[MemRead, MemWrite]>]>;

def Pia_AtomicNewOp : Pia_AtomicOp<"new"> {
  let summary = "a new cell holding the value: a plain store";
  let description = [{
    `atomic_new v`. Nothing else can see the cell yet, so the first value is
    stored without an order. It must be of the cell's element type.
  }];
  let arguments = (ins AnyType:$value);
  let results = (outs Pia_Atomic:$result);
  let assemblyFormat = "$value attr-dict `:` type($value) `->` qualified(type($result))";
  let hasVerifier = 1;
}

def Pia_AtomicAtOp : Pia_Op<"atomic.at", [Pure]> {
  let summary = "a cell of a buffer of cells";
  let description = [{
    `c.[i]` where an atomic op names it, with `c` a `[atomic t]`. It is a
    place and reads nothing. IRGen asserts that the index is in bounds.
  }];
  let arguments = (ins Pia_Buffer:$buffer, Index:$index);
  let results = (outs Pia_Atomic:$result);
  let assemblyFormat = [{
    $buffer `[` $index `]` attr-dict `:` type($buffer) `->`
    qualified(type($result))
  }];
  let hasVerifier = 1;
}

def Pia_AtomicLoadOp : Pia_AtomicOp<"load"> {
  let summary = "read the cell";
  let description = [{
    `atomic_load o c`. To the verifier, the result is a fresh value of the
    element type, with the type's range assumed (ADR 0052, section 3).
    `ordered` is `@ordered (atomic_load relaxed c)`: the load is ordered
    before every later access of its thread, which is what rules out values
    out of thin air (ADR 0052, notes from step 3).
  }];
  let arguments = (ins Pia_MemoryOrder:$order, Pia_Atomic:$cell,
                       UnitAttr:$ordered);
  let results = (outs AnyType:$result);
  let assemblyFormat = [{
    $order (`ordered` $ordered^)? $cell attr-dict `:` qualified(type($cell))
    `->` type($result)
  }];
  let hasVerifier = 1;
}

def Pia_AtomicStoreOp : Pia_AtomicOp<"store"> {
  let summary = "write the cell";
  let arguments = (ins Pia_MemoryOrder:$order, AnyType:$value,
                       Pia_Atomic:$cell);
  let assemblyFormat = [{
    $order $value `,` $cell attr-dict `:` type($value) `,` qualified(type($cell))
  }];
  let hasVerifier = 1;
}

def Pia_AtomicRmwOp : Pia_AtomicOp<"rmw"> {
  let summary = "read, modify and write the cell; the result is the old value";
  let description = [{
    `atomic_swap`, `atomic_add`, `atomic_sub`, `atomic_and`, `atomic_or`,
    `atomic_xor`, `atomic_min` and `atomic_max`. `overflow` is the stated
    mode of an `add` or `sub` (ADR 0052, section 2); the other kinds cannot
    overflow and keep `proof`. `min` and `max` compare signed when the
    element type is signed.
  }];
  let arguments = (ins Pia_RmwKind:$kind, Pia_MemoryOrder:$order,
                       Pia_Atomic:$cell, AnyType:$value,
                       DefaultValuedAttr<Pia_OverflowMode,
                                         "::pia::OverflowMode::proof">:$overflow);
  let results = (outs AnyType:$result);
  let assemblyFormat = [{
    $kind $order $cell `,` $value (`overflow` `(` $overflow^ `)`)? attr-dict
    `:` qualified(type($cell)) `,` type($value) `->` type($result)
  }];
  let hasVerifier = 1;
}

def Pia_AtomicCasOp : Pia_AtomicOp<"cas"> {
  let summary = "strong compare and swap; the result is the old value";
  let description = [{
    `atomic_cas ok fail c expected desired`: if the cell holds `expected`,
    write `desired`. It succeeded exactly when the old value it returns
    equals `expected`, and it never fails spuriously.
  }];
  let arguments = (ins Pia_MemoryOrder:$success, Pia_MemoryOrder:$failure,
                       Pia_Atomic:$cell, AnyType:$expected, AnyType:$desired);
  let results = (outs AnyType:$result);
  let assemblyFormat = [{
    $success $failure $cell `,` $expected `,` $desired attr-dict `:`
    qualified(type($cell)) `,` type($expected) `,` type($desired) `->` type($result)
  }];
  let hasVerifier = 1;
}

def Pia_FenceOp : Pia_Op<"fence", [MemoryEffects<[MemRead, MemWrite]>]> {
  let summary = "order the atomics around it: `fence o`";
  let arguments = (ins Pia_MemoryOrder:$order);
  let assemblyFormat = "$order attr-dict";
}

def Pia_StateLockOp
    : Pia_Op<"state_lock", [MemoryEffects<[MemRead, MemWrite]>]> {
  let summary = "take or give back the lock of a `@locked` module state";
  let description = [{
    A module state marked `@locked` (ADR 0132, section 9) is behind a lock of
    its own, a word beside the global `symbol`. The wrapper of a function that
    names the state takes it before it binds the global, and gives it back
    (`give`) before it returns. The verifier need not know of it: what the
    wrapper assumes of the state is what the last holder proved.
  }];
  let arguments = (ins StrAttr:$symbol, UnitAttr:$give);
  let assemblyFormat = "$symbol (`give` $give^)? attr-dict";
}

#endif // PIA_DIALECT_PIA_TD
