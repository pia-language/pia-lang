#ifndef PIA_CODEGEN_BYREFERENCE_H
#define PIA_CODEGEN_BYREFERENCE_H

// An `inout` or `out` parameter that is not a buffer is threaded: the
// callee hands its final value back after its result, and the caller
// rebinds its variable (IRGen's `threaded`). Once records are scalarised,
// that is one argument and one result per field, so a call of a function
// that takes a large record `inout`, such as a map, copies the whole
// record in and back out (#1021). LLVM inlines such a call where there is
// one, and pays the copy everywhere else.
//
// `passByReference` passes the threaded values of each large private
// function through one pointer instead, as C++ passes a `T&`: the callee
// loads them on entry and stores their final values on return, and each
// caller stores the arguments into a block of its own memory and loads
// the results back. A caller that is passed by reference itself uses the
// block its own caller gave it, and a caller in a loop uses one block for
// every iteration, so the values a call hands back are where the next call
// wants them. Stores of a value the block already holds are then dropped,
// and so are loads nothing uses: a value nobody changes is never copied.
// The verifier has already run on the value form, so this is codegen's own.

#include "mlir/IR/BuiltinOps.h"
#include "llvm/ADT/BitVector.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/ADT/StringSet.h"

namespace pia::codegen {

// The threaded arguments of each function, by position: those IRGen
// marked `pia.threaded`, a mark scalarising a record copies to each of its
// fields. Read before codegen drops Pia's attributes.
struct Threaded {
  llvm::SmallVector<unsigned> args;
  llvm::BitVector erased; // which of `args` only the verifier reads
};
using ThreadedArgs = llvm::DenseMap<mlir::Operation *, Threaded>;
ThreadedArgs collectThreaded(mlir::ModuleOp module);

// Passes by reference the threaded values of each private function in
// core MLIR that has more than a few words of them and that only `fixed`
// does not name, whose every use is a call outside any parallel loop.
// Returns, for each function changed, the new position of each old
// argument, or -1 where it is now passed in memory.
//
// A declaration of another module's Pia export (its `__pia$` link symbol)
// is a callee too: its calls go to the export's by-reference entry, the
// link symbol and `byReferenceSuffix()`, which the exporting module makes
// for every export `hasByReferenceEntry` says has one. `forced` names
// those entries in the exporting module, which go by reference whatever
// they wrap (#1153).
llvm::DenseMap<mlir::Operation *, llvm::SmallVector<int>>
passByReference(mlir::ModuleOp module, const ThreadedArgs &threaded,
                const llvm::StringSet<> &fixed,
                const llvm::StringSet<> &forced = {});

// Whether a function of type `ft`, threading the arguments `threaded`, has
// a by-reference entry: more than a few words of threaded values, all of
// types this pass handles. Decided from the signature alone, so that a
// module and its importers agree.
bool hasByReferenceEntry(mlir::FunctionType ft,
                         llvm::ArrayRef<unsigned> threaded);

llvm::StringRef byReferenceSuffix();

} // namespace pia::codegen

#endif // PIA_CODEGEN_BYREFERENCE_H
