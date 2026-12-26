#ifndef PIA_IRGEN_REGIONS_H
#define PIA_IRGEN_REGIONS_H

#include <set>
#include <string>

#include "syntax/Diagnostics.h"
#include "syntax/Syntax.h"

namespace pia::irgen {

// Whether `program` has a region parameter, `(r : region)` (ADR 0042,
// step 2), so that eraseRegions has something to do.
bool hasRegions(const syntax::Node &program);

// Region parameters name where borrowed memory comes from without naming
// a value, so that a record can hold both an allocator and the buffers it
// lent: `let vec = let (t : type) (r : region) => type { alloc : bump t r;
// buf : borrowed(r) mutable [t]; len : usize }`. They are erased from
// types, so `vec u16 r` and `vec u16` are one type, and the borrow checker
// keeps them as marks on the syntax that Sema reads:
//
// - each `(r : region)` parameter of a function or a generic type is
//   removed, and so is each region argument of a type application;
// - a function parameter whose type mentions regions is flagged
//   "regions:r,s", and so is the result annotation;
// - a `borrowed(r)` lender that names a region is flagged "region", and a
//   parameter's before `moved` goes, once its flags name the region;
// - a record field `borrowed(r) [t]` loses its modifiers, and `vec.buf`
//   is recorded in `lentFields`, since a value holding it may borrow.
//
// `program`, the region of module state (ADR 0120, section 3), is a region of
// every function without a parameter for it.
struct RegionInfo {
  std::set<std::string> lentFields;  // "type.field"
  std::set<std::string> readFields;  // those of them that are not `mutable`
  // Fields whose type passes on a region of the type they are in, as `alloc`
  // does, and those whose type names `program` and no other: whatever holds
  // one of these, what is in it outlives every call (#1941).
  std::set<std::string> regionFields;
  std::set<std::string> programFields;
};
void eraseRegions(syntax::Node &program, syntax::Diagnostics &diags,
                  RegionInfo &info);

}  // namespace pia::irgen

#endif  // PIA_IRGEN_REGIONS_H
