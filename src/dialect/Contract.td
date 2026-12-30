//===- Contract.td - The pia_contract dialect --------------------*- tablegen -*-===//
//
// Contracts and proof obligations as ops, so they can reference SSA values
// and be verified, transformed and erased by ordinary passes (ADR 0018). The
// dialect lives from IRGen to the end of verification, then is erased.
//
// MLIR dialect namespaces cannot contain '.', so the docs' `pia.contract` is
// spelled `pia_contract` in IR.
//
//===----------------------------------------------------------------------===//

#ifndef PIA_DIALECT_CONTRACT_TD
#define PIA_DIALECT_CONTRACT_TD

include "mlir/IR/DialectBase.td"
include "mlir/IR/EnumAttr.td"
include "mlir/IR/OpBase.td"
include "mlir/Interfaces/InferTypeOpInterface.td"
include "mlir/Interfaces/SideEffectInterfaces.td"

def Contract_Dialect : Dialect {
  let name = "pia_contract";
  let summary = "Pia contracts, quantifiers and proof obligations";
  let cppNamespace = "::pia::contract";
}

class Contract_Op<string mnemonic, list<Trait> traits = []>
    : Op<Contract_Dialect, mnemonic, traits>;

// Clauses. Each takes an i1 predicate computed from SSA values in scope.

def Contract_RequiresOp : Contract_Op<"requires"> {
  let summary = "a precondition: callers must prove it, the body may assume it";
  let arguments = (ins I1:$predicate);
  let assemblyFormat = "$predicate attr-dict";
}

def Contract_ReadsOp : Contract_Op<"reads"> {
  let summary = "a spec function's footprint: the cells lo up to hi of a buffer";
  let description = [{
    `reads xs.[lo .. hi]` on a spec function (ADR 0060, section 3). Where a
    buffer's contents change only outside the footprint, a call on the new
    contents equals the call on the old; the generated frame lemma
    `f'frame` proves it.
  }];
  // With an owner, the footprint is the cells c with owner[c] = lo, and
  // hi is unused: `reads xs.[c] where owner.[c] = v`.
  let arguments = (ins AnyType:$buffer, AnyType:$lo, AnyType:$hi,
                       Optional<AnyType>:$owner);
  let assemblyFormat = "$buffer `[` $lo `,` $hi `]` (`by` $owner^)? attr-dict `:` type($buffer) `,` type($lo) `,` type($hi) (`,` type($owner)^)?";
}

def Contract_TellsOp : Contract_Op<"tells"> {
  let summary = "a value that a run of the function may tell of its secrets";
  let description = [{
    `tells e` on a function (ADR 0104, section 2). Two runs of the function
    from the same public arguments, in which `e` is the same, make the same
    values public. A call proves that the values its callee tells are the
    same in two such runs of the caller. A record is its fields, and a buffer
    is its elements at entry.
  }];
  let arguments = (ins Variadic<AnyType>:$values);
  let assemblyFormat = "$values attr-dict `:` type($values)";
}

def Contract_EnsuresOp : Contract_Op<"ensures"> {
  let summary = "a postcondition the body must establish at every return";
  let arguments = (ins I1:$predicate);
  let assemblyFormat = "$predicate attr-dict";
}

def Contract_CheckOp : Contract_Op<"check"> {
  let summary = "a condition a test build evaluates at run time";
  let description = [{
    The `ensures` of a caller that `piac --test` runs (ADR 0101, section 3).
    It is neither proved nor assumed: the verifier passes it by, and
    `executeContracts` (src/codegen/ExecutableContracts.h) compiles it to
    code that reports whether it held.
  }];
  let arguments = (ins I1:$predicate);
  let assemblyFormat = "$predicate attr-dict";
}

def Contract_HoldsOp : Contract_Op<"holds"> {
  let summary = "whether a condition holds, evaluated at run time in a test build";
  let description = [{
    How a property's harness decides whether a drawn row meets the
    property's `requires` (ADR 0101, section 2). The result is true only
    when the predicate was evaluated and held, so the verifier knows that a
    true result implies the predicate, and nothing of a false one.
    `executeContracts` compiles it as it does a `pia_contract.check`.
  }];
  let arguments = (ins I1:$predicate);
  let results = (outs I1:$result);
  let assemblyFormat = "$predicate attr-dict";
}

def Contract_ShowOp : Contract_Op<"show"> {
  let summary = "report a value by name in a test build";
  let description = [{
    Prints `label = value` for the row that broke a property (ADR 0101,
    section 4). `executeContracts` compiles it to calls of the harness's
    `pia_test_char`, `pia_test_int` and `pia_test_float`. A record is passed
    as its fields once records are scalarized, and `type` is still the type
    the program gave it. `variants` has the constructors of each variant in
    it, in tag order, under the name of the record that lays it out.
  }];
  let arguments = (ins Variadic<AnyType>:$values, StrAttr:$label,
                       TypeAttr:$type,
                       OptionalAttr<DictionaryAttr>:$variants);
  let assemblyFormat = [{
    $label `,` $values attr-dict `:` type($values) `as` $type
    (`variants` $variants^)?
  }];
}

def Contract_InvariantOp : Contract_Op<"invariant"> {
  let summary = "a loop invariant: holds on entry and is preserved by each iteration";
  let arguments = (ins I1:$predicate);
  let assemblyFormat = "$predicate attr-dict";
}

def Contract_DecreasesOp : Contract_Op<"decreases"> {
  let summary = "a termination measure that strictly decreases and is bounded below";
  let arguments = (ins AnyType:$measure);
  let assemblyFormat = "$measure attr-dict `:` type($measure)";
}

def Contract_TriggerOp : Contract_Op<"trigger"> {
  let summary = "a trigger of the enclosing axiom: the terms that instantiate it";
  let description = [{
    `@trigger(seq f g)` on a theory's axiom (ADR 0036). Its terms form one
    pattern, which together must mention every parameter of the axiom.
  }];
  let arguments = (ins Variadic<AnyType>:$terms);
  let assemblyFormat = "$terms attr-dict `:` type($terms)";
}

def Contract_AssertOp : Contract_Op<"assert"> {
  let summary = "a goal the verifier must prove at this point";
  let description = [{
    A `spread`'s ownership goal (ADR 0060) also says which cells the access
    reaches: `access` is the iteration, the first cell and, for a call, the
    one after the last. `pia.races` names the buffer and `pia.var` the loop
    variable, `pia.writes` marks a write, and `pia.passes` a call, which may
    write or read any of the cells. They change neither the goal
    nor its proof: a failed one is explained with two iterations that reach
    one cell (#76).
  }];
  let arguments = (ins I1:$predicate, Variadic<AnyType>:$access);
  let assemblyFormat = "$predicate (`of` $access^ `:` type($access))? attr-dict";
  let builders = [OpBuilder<(ins "::mlir::Value":$predicate), [{
    build($_builder, $_state, predicate, ::mlir::ValueRange());
  }]>];
}

def Contract_HavocOthersOp
    : Contract_Op<"havoc_others", [AttrSizedOperandSegments]> {
  let summary = "forget the cells of a buffer that another iteration owns";
  let description = [{
    At the end of a `spread` iteration (ADR 0060): every cell of `buffer`
    that iteration `iv` does not own takes an unknown value, so that the
    `spread`'s `ensures` is proved whatever the other iterations write.
    Iteration `iv` owns cell `c` when `owner[c] = iv`, or, without an
    owner, when `c = iv`. An iteration may own a tile instead (#76): the
    cells `base + size * iv .. base + size * iv + size`, or the cell `c`
    with `c + lead = iv`. An absent `base` or `lead` is 0 and an absent
    `size` is 1.

    With `pia.written`, a lambda wrote the slice `buffer` in place, and
    `iv` is a slice that holds its elements after the call. With `pia.filled`
    too, the `cast` after it filled the memory of `buffer`, whose elements are
    unknown, and `iv` is `buffer`.

    With `pia.lent`, something wrote memory that `buffer` may view, so its
    elements are unknown. With `pia.unless_apart` too, they are as they were
    where `iv`, a boolean, holds. With `pia.captured` too, a lambda wrote it
    through a record that it captures. With `pia.written_by`, only a call of
    that function may have, and the elements stand if its code stores to
    nothing that it is lent.
  }];
  let arguments = (ins AnyType:$buffer, AnyType:$iv, Optional<AnyType>:$owner,
                       Optional<AnyType>:$base, Optional<AnyType>:$size,
                       Optional<AnyType>:$lead);
  let assemblyFormat = [{
    $buffer `,` $iv (`by` $owner^ `:` type($owner))?
    (`from` $base^ `:` type($base))? (`tile` $size^ `:` type($size))?
    (`plus` $lead^ `:` type($lead))?
    attr-dict `:` type($buffer) `,` type($iv)
  }];
}

def Contract_RevealOp : Contract_Op<"reveal"> {
  let summary = "an opaque spec function's definition, a fact from here on";
  let description = [{
    `with f` (ADR 0063): from this point to the end of the enclosing
    block, a call to the `@opaque` spec function `f` gets its definition
    as a fact, as if `f` were not opaque; the calls already met get it too.
    With `pia.end`, it ends a `with f in e` instead. Codegen erases it.
  }];
  let arguments = (ins FlatSymbolRefAttr:$callee);
  let assemblyFormat = "$callee attr-dict";
}

def Contract_AssumeOp : Contract_Op<"assume"> {
  let summary = "a fact the verifier may use without proof";
  let arguments = (ins I1:$predicate);
  let assemblyFormat = "$predicate attr-dict";
}

def Contract_OldOp : Contract_Op<"old", [Pure, SameOperandsAndResultType]> {
  let summary = "the value of an SSA value on function entry";
  let arguments = (ins AnyType:$value);
  let results = (outs AnyType:$result);
  let assemblyFormat = "$value attr-dict `:` type($value)";
}

// Quantifiers. The body region takes the bound variables as block arguments
// and yields the i1 predicate. The yield carries that predicate, so it is
// always written out: SingleBlock, not SingleBlockImplicitTerminator, which
// needs a terminator it can build with no operands.

class Contract_QuantifierOp<string mnemonic>
    : Contract_Op<mnemonic, [Pure, SingleBlock, RecursiveMemoryEffects]> {
  let arguments = (ins);
  let results = (outs I1:$result);
  let regions = (region SizedRegion<1>:$body);
  let assemblyFormat = "$body attr-dict";
  let hasVerifier = 1;
}

def Contract_ForallOp : Contract_QuantifierOp<"forall"> {
  let summary = "universal quantification over the body's block arguments";
}

def Contract_ExistsOp : Contract_QuantifierOp<"exists"> {
  let summary = "existential quantification over the body's block arguments";
}

def Contract_YieldOp : Contract_Op<"yield", [Pure, Terminator,
    ParentOneOf<["ForallOp", "ExistsOp"]>]> {
  let summary = "yield a quantifier body's predicate";
  let arguments = (ins I1:$predicate);
  let assemblyFormat = "$predicate attr-dict";
}

// Who may hold a piece of memory (ADR 0141, section 2).

def Contract_WritableOp : Contract_Op<"writable"> {
  let summary = "whether nothing else may hold the memory of a value";
  let description = [{
    `writable x`, or `readable x` with `readable`, which allows others to hold
    it to read. The walk over the function (Kept.cpp) finds what may have
    given the memory to another holder, and leaves the numbers of these in
    `pia.held`: calls, by `pia.keeps`, places where a state was given it
    (`placed`), and the loops whose invariant says who holds it, by
    `pia.event`. The verifier reads each as a boolean on its path. An op with
    no `pia.held` is not known: neither true nor false. In a loop's invariant
    `pia.entry` and `pia.after` say the same of its start and of a round's end.

    `pia.param` names the parameter that it asks about, for a caller. The
    value is dropped once IRGen is done.
  }];
  let arguments = (ins Variadic<AnyType>:$value, UnitAttr:$readable);
  let results = (outs I1:$result);
  let assemblyFormat = "(`readable` $readable^)? ($value^ `:` type($value))? attr-dict";
}

def Contract_PlacedOp : Contract_Op<"placed"> {
  let summary = "the op before put memory in a module state";
  let arguments = (ins I64Attr:$event);
  let assemblyFormat = "$event attr-dict";
}

// Obligations: one op per proof goal, implicit or explicit, so the verifier
// has a single kind of goal to discharge (docs/architecture.md, "Verifier").

def Contract_ObligationKind : I32EnumAttr<"ObligationKind", "where a proof goal came from", [
      I32EnumAttrCase<"requires_", 0, "requires">, // a callee's precondition at a call site
      I32EnumAttrCase<"ensures", 1>,    // a postcondition at a return
      I32EnumAttrCase<"invariant", 2>,
      I32EnumAttrCase<"decreases", 3>,
      I32EnumAttrCase<"assert_", 4, "assert">,
      I32EnumAttrCase<"inbounds", 5>,   // an index is within its buffer
      I32EnumAttrCase<"nooverflow", 6>, // an `overflow(proof)` result fits its type
      I32EnumAttrCase<"exhaustive", 7>, // a match covers every tag
      I32EnumAttrCase<"outwritten", 8>, // an `out` parameter is fully written
      I32EnumAttrCase<"law", 9>,        // a concept law for one instance
      I32EnumAttrCase<"nonzero", 10>,   // a divisor is not zero
      I32EnumAttrCase<"shift", 11>,     // a shift amount is below the width
      I32EnumAttrCase<"emptyslot", 12>, // an owning element written over owns nothing
      I32EnumAttrCase<"cleanup", 13>,   // an exit's cleanup loses no error
      I32EnumAttrCase<"told", 14>,      // what a run makes public is in its `tells`
    ]> {
  let cppNamespace = "::pia::contract";
}

def Contract_ObligationOp : Contract_Op<"obligation"> {
  let summary = "a proof goal tied to its source location";
  let description = [{
    `pia_contract.obligation nooverflow %ok loc("pixels.pia":3:42)`. The
    verifier proves `%ok` or reports a counterexample at the op's location.
  }];
  let arguments = (ins Contract_ObligationKind:$kind, I1:$goal);
  let assemblyFormat = "$kind $goal attr-dict";
}

#endif // PIA_DIALECT_CONTRACT_TD
