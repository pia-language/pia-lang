#ifndef PIA_TRANSFORMS_WAITLOC_H_
#define PIA_TRANSFORMS_WAITLOC_H_

#include "mlir/IR/Builders.h"
#include "mlir/IR/Location.h"

// With -g, where an op of a waited function is once the function's code
// stands in the place of the wait (#77, src/transforms/Generators.cpp): a
// call site whose callee is the op's own location, marked with the function,
// and whose caller is the wait's. A wait in a waited function nests, so the
// callers of a location are its chain of waits.
namespace pia::transforms {

struct WaitedAt {
  mlir::Location own;       // in the waited function
  mlir::Attribute function; // {wait = "f", at = loc(f)}
  mlir::Location wait;
  bool in = false;
  explicit operator bool() const { return in; }
  llvm::StringRef name() const {
    return mlir::cast<mlir::DictionaryAttr>(function)
        .getAs<mlir::StringAttr>("wait")
        .getValue();
  }
};

inline mlir::Attribute waitedFunction(llvm::StringRef name, mlir::Location at) {
  mlir::Builder b(at.getContext());
  return b.getDictionaryAttr({b.getNamedAttr("wait", b.getStringAttr(name)),
                              b.getNamedAttr("at", mlir::LocationAttr(at))});
}

inline mlir::Location inWait(mlir::Location own, mlir::Attribute function,
                             mlir::Location wait) {
  return mlir::CallSiteLoc::get(
      mlir::FusedLoc::get(own.getContext(), {own}, function), wait);
}

inline WaitedAt waitedAt(mlir::Location loc) {
  WaitedAt none{loc, {}, loc};
  auto site = mlir::dyn_cast<mlir::CallSiteLoc>(loc);
  auto own = site ? mlir::dyn_cast<mlir::FusedLoc>(site.getCallee())
                  : mlir::FusedLoc();
  auto function =
      own ? mlir::dyn_cast_or_null<mlir::DictionaryAttr>(own.getMetadata())
          : mlir::DictionaryAttr();
  if (!function || !function.get("wait"))
    return none;
  return {own.getLocations().front(), function, site.getCaller(), true};
}

} // namespace pia::transforms

#endif // PIA_TRANSFORMS_WAITLOC_H_
