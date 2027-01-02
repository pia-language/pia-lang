// The metaprogram interpreter (milestone M7): a tree-walking evaluator for
// `let meta` functions over the syntax tree. docs/meta.md describes the
// values, the builtins, quotes, splices and hygiene.

#ifndef PIA_META_INTERPRETER_H
#define PIA_META_INTERPRETER_H

#include <cstdint>
#include <functional>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <vector>

#include "meta/Stats.h"
#include "support/Cat.h"
#include "syntax/Diagnostics.h"
#include "syntax/Embeds.h"
#include "syntax/Syntax.h"

namespace pia::meta {

struct Value;
using ValuePtr = std::shared_ptr<const Value>;
struct Env;
using EnvPtr = std::shared_ptr<Env>;

// A metaprogram's integer. It holds every bound of every Pia integer type,
// u64's and i64's included, with room to spare for arithmetic on them;
// arithmetic that leaves its range is an error, not a wrap.
using MetaInt = __int128;

// The decimal spelling of an integer, with a minus when negative.
std::string decimal(MetaInt v);

// The value of an integer literal: decimal, or 0x, 0o or 0b, with `_` or
// `'` between digits; a suffix such as u8 ends the digits. False when it
// does not fit a MetaInt.
bool parseIntLiteral(const std::string &text, MetaInt &v);

struct Value {
  enum class Kind {
    Unit,
    Int,
    Bool,
    Str,
    Bytes,
    Syntax,
    List,
    Closure,
    Builtin,
    Type,
    // `arena`: the expansion's memory, passed for a mutable slice
    // parameter of a compile-time call (ADR 0097, section 3). For a
    // contract at the call, `i` is the slice's length in elements.
    Arena
  };
  Kind kind = Kind::Unit;
  MetaInt i = 0;
  bool b = false;
  std::string s;                          // Str; Builtin: its name; Type: its
                                          // spelling, `u8` or `option<u8>`
  std::shared_ptr<const std::vector<uint8_t>> bytes; // Bytes (`@embed`)
  std::shared_ptr<syntax::Node> syntax;   // Syntax
  std::vector<ValuePtr> list;             // List; Closure, Builtin: bound args
  // Closure: a lambda or a `let` with parameters. An empty parameter name
  // stands for `()`.
  std::vector<std::string> params;
  const syntax::Node *body = nullptr;
  EnvPtr env;
  std::string name;                       // Closure: the metaprogram's name
};

// A chain of local bindings. A `let` with parameters binds itself, so its
// value is set after the node exists.
struct Env {
  std::string name;
  ValuePtr value;
  EnvPtr parent;
};

// A failure inside a metaprogram, reported at the expansion site.
struct MetaError {
  syntax::SourceLoc loc;
  std::string message;
  std::string unknown = {}; // the name that nothing defines, if that is why
};

// Thrown when a metaprogram asks for a type that is not defined yet. The
// expansion loop runs it again in the next pass.
struct Deferred {
  std::string type;
};

// What a type-level metaprogram can ask about types (ADR 0035). Types are
// values spelled as Pia spells them; the compiler maps a spelling back to
// its type. Outside the compiler's type checking these are unset, and type
// names are not values.
struct TypeInfo {
  // "int", "bool", "unit", "array", "slice", "record" or "variant".
  std::string kind;
  std::optional<std::string> element;  // an array's or a slice's
  // A record's field types, or a variant's payload types, in order.
  std::vector<std::string> fields;
  // A generic instance's type arguments, as in `pair<u8, u16>`.
  std::vector<std::string> args;
  // Its size in bytes, or nothing when it has no fixed size.
  std::optional<int64_t> size;
  // An array's length, and the generic an instance comes from (`option`).
  std::optional<int64_t> length;
  std::string generic;
};

struct TypeHost {
  // The spelling of the type a name denotes, such as `u8` or `pixel`.
  std::function<std::optional<std::string>(const std::string &)> named;
  // What a type is made of, by its spelling.
  std::function<TypeInfo(const std::string &)> info;
  // The value the model of the target being compiled for gives the
  // `Target` spec `name`, such as 128 for `vector_bits` on arm64
  // (ADR 0049, ADR 0087), or nothing when it gives none.
  std::function<std::optional<int64_t>(const std::string &)> target;
};

class Interpreter;

// What compiling for a compile-time call cost: the time, and the functions
// compiled, of which `cached` came from the compiled-code cache.
struct CompileCost {
  uint64_t ns = 0;
  uint64_t built = 0;
  uint64_t cached = 0;
};

// Compile-time calls (ADR 0097): a metaprogram that applies an ordinary
// function of the program, `gcd 12 18`, runs it compiled. The host proves,
// compiles and calls it (src/comptime). Without one, as in a build without
// MLIR or the language server, such a call is an error.
struct ComptimeHost {
  // Calls the function `fn` (its item, as the listing holds it) on `args`,
  // which match its parameters in number. It charges the call's cost bound
  // to the interpreter (`charge`) before running anything, adds what it
  // spent compiling to `cost`, and throws MetaError on failure.
  std::function<ValuePtr(Interpreter &, const syntax::Node &fn,
                         const std::vector<ValuePtr> &args, CompileCost &cost)>
      call;
};

class Interpreter {
 public:
  // `isTypeDefined` says whether a type name resolves now: a builtin type or
  // a type item in the program.
  explicit Interpreter(std::function<bool(const std::string &)> isTypeDefined)
      : isTypeDefined_(std::move(isTypeDefined)) {}

  // Makes a top-level `let meta` item callable by name.
  void define(const syntax::Node &item);

  bool isMeta(const std::string &name) const { return globals_.count(name); }
  // The metaprograms imported from other modules whose own name is
  // `name`, as `Pia.Text.Json.Derive.derive_json` for `derive_json`.
  std::vector<std::string> importedMetas(const std::string &name) const {
    std::vector<std::string> out;
    for (const auto &[g, item] : globals_)
      if (g.size() > name.size() + 1 &&
          g.compare(g.size() - name.size(), name.size(), name) == 0 &&
          g[g.size() - name.size() - 1] == '.')
        out.push_back(g);
    return out;
  }

  // Evaluates an expression with no local bindings.
  ValuePtr eval(const syntax::Node &expr);

  // Evaluates an expression with `bindings` in scope, as a fresh run.
  ValuePtr evalWith(
      const syntax::Node &expr,
      const std::vector<std::pair<std::string, ValuePtr>> &bindings);

  // evalWith for a call the program writes, `m place`, where a name is the
  // program's item before it is a builtin of that name.
  ValuePtr
  evalCall(const syntax::Node &call,
           const std::vector<std::pair<std::string, ValuePtr>> &bindings = {});

  // Calls the top-level metaprogram `name`, as a fresh run.
  ValuePtr call(const std::string &name, std::vector<ValuePtr> args);

  // The number of parameters of the metaprogram `name`.
  size_t arity(const std::string &name) const;

  void setTypeHost(TypeHost host) { host_ = std::move(host); }
  static ValuePtr typeValue(std::string spelling);
  static const char *kindName(Value::Kind k);

  ValuePtr apply(const ValuePtr &fn, std::vector<ValuePtr> args);

  // Code built by quotes takes the location of the expansion site.
  void setSite(syntax::SourceLoc site) { site_ = site; }

  // What `listing ()` sees: the program's items as the current pass found
  // them, and the program node, whose comments end the file (ADR 0029).
  void setListing(std::vector<const syntax::Node *> items,
                  const syntax::Node *program) {
    listing_ = std::move(items);
    program_ = program;
  }
  // An item made during the pass, such as a lifted payload record, that
  // the pass's later metaprograms can see.
  void addToListing(const syntax::Node *item) { listing_.push_back(item); }
  // The functions in the listing named `name`, more than one when it is
  // overloaded.
  std::vector<const syntax::Node *>
  functionsNamed(const std::string &name) const;
  // While set, `name` in a top-level call stands for `item`, one of its
  // overloads, which Expand runs the call once for each of (ADR 0093).
  void pin(const std::string &name, const syntax::Node *item) {
    if (item)
      pins_[name] = item;
    else
      pins_.erase(name);
  }
  // An attribute a derive has read, taken off the member of the type
  // `owner` (Expand's settleAttrs): field_attrs and ctor_attrs still
  // return it, for another type's derive that reads this one's members.
  void settleAttr(const std::string &owner, const std::string &member,
                  syntax::NodePtr attr) {
    settled_[cat(owner, ".", member)].push_back(std::move(attr));
  }

  // Makes the REPL-only builtins of Pia.Live available (ADR 0031).
  void setLive(bool live) { live_ = live; }

  // Hermetic lookup options for reading `@embed` blobs in `let meta` (ADR
  // 0070).
  void setEmbedOptions(const syntax::EmbedOptions *options) {
    embedOptions_ = options;
  }

  // Names a quote leaves free resolve to these builtins wherever the code
  // lands (docs/meta.md, "Hygiene").
  static bool isCoreBuiltin(const std::string &name);

  static ValuePtr syntaxValue(syntax::NodePtr node);
  static ValuePtr intValue(MetaInt i);
  static ValuePtr boolValue(bool b);

  // The names of the metaprograms that ran since the last call.
  std::vector<std::string> takeRan();

  // Lets metaprograms call ordinary functions, run compiled (ADR 0097).
  void setComptime(ComptimeHost host) { comptime_ = std::move(host); }
  // Expands one binary operator node as the program's operators do, or
  // gives null. A quoted pattern in a `match` is written with operators,
  // and the code it meets has had them expanded.
  void setOperatorExpander(
      std::function<syntax::NodePtr(const syntax::Node &)> expand) {
    expandOperator_ = std::move(expand);
  }

  // The steps one expansion may take before it is stopped (design.md,
  // "Termination").
  static constexpr uint64_t kStepBudget = 1000000;

  // For a ComptimeHost: the items the current pass sees, where the
  // expansion is, and the step budget, which a compile-time call is
  // charged from by its cost bound before it runs.
  const std::vector<const syntax::Node *> &listing() const { return listing_; }
  syntax::SourceLoc site() const { return site_; }
  uint64_t stepsLeft() const {
    return fuel_ >= kStepBudget ? 0 : kStepBudget - fuel_;
  }
  // Takes `steps` from the budget, or throws, naming `what`, when that
  // would exceed it.
  void charge(uint64_t steps, const std::string &what);
  // Whether `item` is an ordinary function a metaprogram may call: a `let`
  // of the program with parameters that is not a metaprogram.
  static bool isOrdinaryFunction(const syntax::Node &item);

  // Counts runs, steps and time per metaprogram into `stats`
  // (`piac --meta-stats`, ADR 0097); null, the default, counts nothing.
  void setStats(MetaStats *stats) { stats_ = stats; }
  // Where `note` puts what it reports; null drops it.
  void setNotes(std::vector<syntax::Diagnostic> *notes) { notes_ = notes; }
  void setTestSeed(uint64_t seed) { testSeed_ = seed; }

private:
  ValuePtr eval(const syntax::Node &n, const EnvPtr &env);
  ValuePtr lookup(const syntax::Node &n, const EnvPtr &env);
  // Whether `n`, written in the call evalCall is running, names an item of
  // the program.
  bool namesItem(const syntax::Node &n) const;
  ValuePtr closure(std::vector<std::string> params, const syntax::Node &body,
                   EnvPtr env, std::string name);
  ValuePtr callBuiltin(const std::string &name,
                       const std::vector<ValuePtr> &args,
                       const syntax::Node *at);
  ValuePtr binary(const syntax::Node &n, const EnvPtr &env);
  ValuePtr binop(const std::string &op, const ValuePtr &a, const ValuePtr &b);
  ValuePtr quote(const syntax::Node &n, const EnvPtr &env);
  ValuePtr match(const syntax::Node &n, const EnvPtr &env);
  bool matches(const syntax::Node &p, const ValuePtr &v, EnvPtr &env);
  // Whether the code `v` has the shape of the quoted pattern `p`, binding
  // each `$x` in `p` to the code in its place.
  bool matchesCode(const syntax::Node &p, const syntax::Node &v, EnvPtr &env);
  // The code a value stands for when it is put into syntax: syntax itself,
  // a string as a name, a non-negative integer or a bool as a literal.
  syntax::NodePtr toCode(const ValuePtr &v, const std::string &who);
  // The type item `t` names: an item, or a type's name, found in the
  // listing.
  const syntax::Node *findTypeItem(const ValuePtr &t);
  // `range_of t`: the bounds of an integer type, as `[lo; hi]`.
  ValuePtr rangeOf(const ValuePtr &named);
  void tick(const syntax::Node &n);
  // A compile-time call of the ordinary function `fn` (ADR 0097).
  ValuePtr compiledCall(const syntax::Node &fn,
                        const std::vector<ValuePtr> &args);
  // Brackets the body of the named metaprogram `name` for --meta-stats.
  void enter(const std::string &name);
  void leave();

  std::function<bool(const std::string &)> isTypeDefined_;
  std::function<syntax::NodePtr(const syntax::Node &)> expandOperator_;
  std::map<std::string, const syntax::Node *> globals_;
  syntax::SourceLoc site_;
  std::vector<const syntax::Node *> listing_;
  std::map<std::string, const syntax::Node *> pins_;
  // The names in the call evalCall is running that may be the program's
  // items, though a builtin has the same name.
  std::set<const syntax::Node *> programNames_;
  std::map<std::string, std::vector<syntax::NodePtr>> settled_;
  const syntax::Node *program_ = nullptr;
  std::vector<syntax::Diagnostic> *notes_ = nullptr;
  uint64_t testSeed_ = 0;
  bool live_ = false;
  const syntax::EmbedOptions *embedOptions_ = nullptr;
  std::map<std::string, std::shared_ptr<const std::vector<uint8_t>>>
      embedCache_;
  TypeHost host_;
  uint64_t fuel_ = 0;
  unsigned fresh_ = 0;
  std::vector<std::string> ran_;
  // --meta-stats: the named metaprograms being run, innermost last, and
  // how deeply each is in that stack, so recursion counts its time once.
  struct Frame {
    MetaStats::Entry *entry;
    uint64_t start; // steady clock, ns
  };
  ComptimeHost comptime_;
  MetaStats *stats_ = nullptr;
  std::vector<Frame> frames_;
  std::map<MetaStats::Entry *, unsigned> depth_;
  friend class QuoteBuilder;
};

}  // namespace pia::meta

#endif  // PIA_META_INTERPRETER_H
