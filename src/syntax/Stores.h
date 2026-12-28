// Which arguments a call may keep, as an interface says it (ADR 0141,
// section 4). A parameter that borrows from `program` may be kept in a module
// state for good. Its function's interface entry says whether it is: the
// author by `@stores("x")`, a promise, or else piac, which reads it from the
// source and writes `@derived(stores("x"))`. With neither, it may be kept.
#ifndef PIA_SYNTAX_STORES_H
#define PIA_SYNTAX_STORES_H

#include <map>
#include <optional>
#include <set>
#include <string>

#include "syntax/Syntax.h"

namespace pia::syntax {

struct StoresMark {
  std::set<std::string> kept; // the parameters' names
  bool derived = false;       // piac wrote it
};

// Whether `type` is that of a number or a truth value, which borrows nothing.
bool plainType(const Node &type);

// The mark among `attrs`, an author's before piac's.
std::optional<StoresMark> storesMark(const Node &attrs);

// For each function that an interface of `resolved` lists with a parameter
// that borrows from `program`, and that says nothing itself: whether a call may
// keep the argument for each such parameter, by its position. Read from the
// syntax tree, so it may say that a call keeps what it does not. IRGen refuses
// a function that keeps more than this says (Gen::checkStores).
std::map<std::string, std::map<size_t, bool>>
storedArguments(const Node &resolved);

} // namespace pia::syntax

#endif // PIA_SYNTAX_STORES_H
