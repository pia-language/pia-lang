#include "meta/Pure.h"
#include "support/Cat.h"

namespace pia::meta {

using syntax::Node;
using syntax::NodeKind;
using K = Value::Kind;

namespace {

MetaInt needInt(const ValuePtr &v, const std::string &op) {
  if (v->kind != K::Int)
    throw PureUnknown{cat("'", op, "' is given ",
                          std::string(Interpreter::kindName(v->kind)),
                          ", not an integer")};
  return v->i;
}

bool needBool(const ValuePtr &v, const std::string &op) {
  if (v->kind != K::Bool)
    throw PureUnknown{cat("'", op, "' is given ",
                          std::string(Interpreter::kindName(v->kind)),
                          ", not a bool")};
  return v->b;
}

ValuePtr overflow(const std::string &op) {
  throw PureUnknown{cat("'", op, "' leaves 128 bits")};
}

// A builtin of the prelude's operators, or null when `name` is none.
ValuePtr builtin(const std::string &name, const std::vector<ValuePtr> &a) {
  auto I = [](MetaInt v) { return Interpreter::intValue(v); };
  auto B = [](bool v) { return Interpreter::boolValue(v); };
  if (a.size() == 1 && name == "not")
    return B(!needBool(a[0], name));
  if (a.size() != 2)
    return nullptr;
  static const char *const logic[] = {"and", "or", "implies", "iff"};
  for (const char *op : logic)
    if (name == op) {
      bool x = needBool(a[0], name), y = needBool(a[1], name);
      if (name == "and")
        return B(x && y);
      if (name == "or")
        return B(x || y);
      if (name == "implies")
        return B(!x || y);
      return B(x == y);
    }
  if (name == "eq" || name == "ne") {
    if (a[0]->kind == K::Bool && a[1]->kind == K::Bool)
      return B((a[0]->b == a[1]->b) == (name == "eq"));
    return B((needInt(a[0], name) == needInt(a[1], name)) == (name == "eq"));
  }
  static const char *const known[] = {"lt",  "gt",  "le",  "ge",  "add", "sub",
                                      "mul", "div", "rem", "min", "max"};
  bool isKnown = false;
  for (const char *op : known)
    isKnown |= name == op;
  if (!isKnown)
    return nullptr;
  MetaInt x = needInt(a[0], name), y = needInt(a[1], name), r = 0;
  if (name == "lt")
    return B(x < y);
  if (name == "gt")
    return B(x > y);
  if (name == "le")
    return B(x <= y);
  if (name == "ge")
    return B(x >= y);
  if (name == "min")
    return I(x < y ? x : y);
  if (name == "max")
    return I(x > y ? x : y);
  if (name == "add")
    return __builtin_add_overflow(x, y, &r) ? overflow(name) : I(r);
  if (name == "sub")
    return __builtin_sub_overflow(x, y, &r) ? overflow(name) : I(r);
  if (name == "mul")
    return __builtin_mul_overflow(x, y, &r) ? overflow(name) : I(r);
  // Division in a contract rounds as the solver's does, which agrees with
  // C's only when neither side is negative, so only that case has a value.
  if (y == 0)
    throw PureUnknown{cat("'", name, "' divides by zero")};
  if (x < 0 || y < 0)
    throw PureUnknown{cat("'", name, "' of a negative integer")};
  return I(name == "div" ? x / y : x % y);
}

} // namespace

ValuePtr evalPure(const Node &e, const std::map<std::string, ValuePtr> &vars,
                  const PureCall &call) {
  switch (e.kind) {
  case NodeKind::IntLit: {
    MetaInt v = 0;
    if (!parseIntLiteral(e.text, v))
      overflow(e.text);
    return Interpreter::intValue(v);
  }
  case NodeKind::BoolLit:
    return Interpreter::boolValue(e.text == "true");
  case NodeKind::Name: {
    auto v = vars.find(e.text);
    if (v != vars.end())
      return v->second;
    throw PureUnknown{cat("it names '", e.text, "'")};
  }
  case NodeKind::Neg: {
    MetaInt x = needInt(evalPure(*e.kids[0], vars, call), "-"), r = 0;
    if (__builtin_sub_overflow(MetaInt(0), x, &r))
      overflow("-");
    return Interpreter::intValue(r);
  }
  case NodeKind::Index: {
    ValuePtr xs = evalPure(*e.kids[0], vars, call);
    MetaInt i = needInt(evalPure(*e.kids[1], vars, call), ".[]");
    if (xs->kind != K::List)
      throw PureUnknown{
          cat("it indexes ", std::string(Interpreter::kindName(xs->kind)))};
    if (i < 0 || static_cast<size_t>(i) >= xs->list.size())
      throw PureUnknown{cat("it indexes outside its slice, at ", decimal(i))};
    return xs->list[static_cast<size_t>(i)];
  }
  // A record crosses as a list of its fields; `vars` also names each
  // field of a record parameter, as `p.x`.
  case NodeKind::Field: {
    if (e.kids[0]->kind == NodeKind::Name) {
      auto v = vars.find(cat(e.kids[0]->text, ".", e.text));
      if (v != vars.end())
        return v->second;
    }
    throw PureUnknown{cat("it reads the field '", e.text, "'")};
  }
  case NodeKind::If: {
    bool c = needBool(evalPure(*e.kids[0], vars, call), "if");
    if (c)
      return evalPure(*e.kids[1], vars, call);
    if (e.kids.size() < 3)
      throw PureUnknown{"an 'if' has no 'else'"};
    return evalPure(*e.kids[2], vars, call);
  }
  case NodeKind::Apply: {
    if (e.kids[0]->kind != NodeKind::Name)
      throw PureUnknown{"it applies something other than a name"};
    const std::string &name = e.kids[0]->text;
    // `and` and `or` short-circuit, as `&&` does, so a guard keeps a call
    // after it from running where it has no value.
    if ((name == "and" || name == "or" || name == "implies") &&
        e.kids.size() == 3) {
      bool x = needBool(evalPure(*e.kids[1], vars, call), name);
      if (name == "and" && !x)
        return Interpreter::boolValue(false);
      if (name == "or" && x)
        return Interpreter::boolValue(true);
      if (name == "implies" && !x)
        return Interpreter::boolValue(true);
      return Interpreter::boolValue(
          needBool(evalPure(*e.kids[2], vars, call), name));
    }
    std::vector<ValuePtr> args;
    for (size_t i = 1; i < e.kids.size(); ++i)
      args.push_back(evalPure(*e.kids[i], vars, call));
    if (name == "len" && args.size() == 1) {
      const ValuePtr &x = args[0];
      if (x->kind == K::List)
        return Interpreter::intValue(static_cast<MetaInt>(x->list.size()));
      if (x->kind == K::Arena)
        return Interpreter::intValue(x->i);
    }
    if (ValuePtr v = builtin(name, args))
      return v;
    return call(name, args);
  }
  default:
    throw PureUnknown{
        cat(std::string("it has "), syntax::nodeKindName(e.kind), " in it")};
  }
}

} // namespace pia::meta
