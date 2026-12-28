// The value of a contract expression at known arguments, for compile-time
// calls (ADR 0097): a callee's `requires` is checked, and its `costs`
// bounds evaluated, on the arguments a metaprogram passes, before it runs.
//
// The expression is expanded syntax (operators are the prelude's builtins:
// `lt a b`, `add a b`) over integers and booleans. Integers are
// mathematical, as in a contract, held in 128 bits. A call of an ordinary
// function goes to `call`, which runs it compiled, or evaluates the body of
// a spec function. Anything with no value here, such as a quantifier or an
// integer past 128 bits, makes evalPure throw PureUnknown with the reason.

#ifndef PIA_META_PURE_H
#define PIA_META_PURE_H

#include <functional>
#include <map>
#include <string>
#include <vector>

#include "meta/Interpreter.h"
#include "syntax/Syntax.h"

namespace pia::meta {

struct PureUnknown {
  std::string why;
};

using PureCall = std::function<ValuePtr(const std::string &name,
                                        const std::vector<ValuePtr> &args)>;

ValuePtr evalPure(const syntax::Node &e,
                  const std::map<std::string, ValuePtr> &vars,
                  const PureCall &call);

} // namespace pia::meta

#endif // PIA_META_PURE_H
