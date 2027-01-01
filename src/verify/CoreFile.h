#ifndef PIA_VERIFY_COREFILE_H
#define PIA_VERIFY_COREFILE_H

#include <cstdint>
#include <map>
#include <string>
#include <string_view>
#include <tuple>
#include <vector>

// The core file (ADR 0122, amendment 1): what the contract checker reads of
// a verified module. It holds each function's core operations in the order
// the verifier walks them, what each one works on and gives, the goals it
// raised, how a function that raised none was settled, and what each goal
// assumes and asks.
// docs/verifier.md, "The core file", gives the layout.
namespace pia::verify::core {

// How a function is settled. The numbers are the file's.
enum class Settled : std::uint32_t {
  Own = 0,       // by the goals listed at its operations
  Instance = 1,  // by the generic's proof, the function `why` (ADR 0043)
  Lean = 2,      // by a receipt for the Lean theorem that `why` names
  Axiom = 3,     // it is an axiom of the theory that `why` names
  Elsewhere = 4, // for the reason `why` names, the mark on the function
  Dropped = 5,   // it is a shared proof that did not hold, and proves nothing
  Copy = 6,      // a copy at a proof's stand-ins, by the proof `why`
  Contract = 7,  // it is no function, but what the contract of `why` says
  Meaning = 8,   // it is no function, but what calls of `why` in a
                 // specification state of its value, or, for `division`,
                 // what a quotient and a remainder are, or, for `recursive`,
                 // what a value of a recursive type is
  Laws = 9,      // it is no function, but the axioms that queries assume
  Met = 10,      // it is no function, but the functions that meet `why`, a
                 // requirement of a concept, at the instances of the generics
                 // whose proofs call it: one operation, `pia.meets`, for each,
                 // right after `why`
  Target = 11,   // it is no function, but the function that gives what `why`,
                 // a constant of a theory, is on the target compiled for: one
                 // operation, `pia.meets`, right after `why`
};

// A term of a query: an operator with its attributes, a declared constant
// or a bound variable, its sort, and the terms it is applied to, each made
// before it.
struct Term {
  std::string op;
  std::string sort;
  std::vector<std::uint32_t> args;
  bool operator<(const Term &t) const {
    return std::tie(op, sort, args) < std::tie(t.op, t.sort, t.args);
  }
};

// One more fact of a query: `term`, after the facts that end at `before`.
struct Fact {
  std::uint32_t before = 0; // 0 for none, or 1 more than a fact's index
  std::uint32_t term = 0;
  // The operation whose step assumed it, as Op::parent names one; 0 for a
  // fact of the parameters, a definition or an axiom.
  std::uint32_t from = 0;
  std::string axiom; // the axiom or `assume` it is, or empty
  bool operator<(const Fact &f) const {
    return std::tie(before, term, from, axiom) <
           std::tie(f.before, f.term, f.from, f.axiom);
  }
};

// The terms and facts of a function's queries, each held once. Goals that
// start with the same facts share them.
class Terms {
public:
  std::uint32_t term(Term t);
  std::uint32_t fact(Fact f);
  const std::vector<Term> &terms() const { return terms_; }
  const std::vector<Fact> &facts() const { return facts_; }

private:
  std::vector<Term> terms_;
  std::vector<Fact> facts_;
  std::map<Term, std::uint32_t> termAt_;
  std::map<Fact, std::uint32_t> factAt_;
};

// What a goal asks, by Terms, also of one that intervals decided: 0 for a goal
// that was skipped or proved from a signed manifest, or 1 more than the index
// of its last fact and of what it asks, which is the negated claim with the
// conditions of the path to it.
struct Asked {
  std::uint32_t facts = 0;
  std::uint32_t asks = 0;
};

struct Goal {
  std::uint32_t kind = 0;   // contract::ObligationKind
  std::uint32_t status = 0; // verify::Status
  std::string claim;
  Asked asked = {};
};

// What a loop does. `term` is 1 more than a term, `loop` for a `while` loop
// and `rounds` for a `for` loop: of the path to it and to an iteration, what
// it goes on by, over the constants of the iteration, or for a `for` loop the
// path again, `made`, of the others there that the iteration made, and for
// each value it carries four terms, the constant for it where an iteration
// starts, its first value, the one that an iteration leaves, and the constant
// for it after the loop. `enter` and `again` are 1 more than the last fact
// before the loop and at the end of an iteration, or 0 for no facts.
struct Loop {
  std::uint32_t term = 0; // 0 for an operation that no such term is known of
  std::uint32_t enter = 0;
  std::uint32_t again = 0;
};

struct Op {
  std::string name; // "pia_contract.ensures"
  // The operation it is nested in: 0 for none, or 1 more than its index in
  // the function.
  std::uint32_t parent = 0;
  // The function a call names, or the one that gives what a module's state with
  // an invariant starts as, or empty.
  std::string callee;
  Loop loop = {};     // for a loop that a goal comes after
  std::vector<Goal> goals = {};
  // Its attributes, "predicate=0 : i64", or what a store does to its slot,
  // "pia.fills" or "pia.moved_out", or "pia.unchanged" of a listed state that
  // importers take the function to leave as it was. A float constant gives its
  // bits, as a signed number: "bits=1065353216 : i32".
  std::string detail = {};
  std::uint32_t region = 0; // which of its parent's regions it is in
  // What it works on, by the numbers of Function::values.
  std::vector<std::uint32_t> operands = {};
  // How many results it gives, and how many values the function has by then:
  // its parameters, and for each operation up to this one its results and
  // the arguments of its regions, in that order.
  std::uint32_t results = 0;
  std::uint32_t values = 0;
  // Of a call, which operands it may write what they hold of: bit i for
  // operand i, and bit 31 for any from the 32nd on.
  std::uint32_t writes = 0;
  // Which operands it may keep after it returns, in the same way, and which of
  // those it may keep to write (ADR 0141).
  std::uint32_t keeps = 0;
  std::uint32_t keepsToWrite = 0;
};

// A value of the code: its type, and 1 more than the term that goals have for
// it, or 0 when none reads it or it is not one number or `bool`, and the same
// for its length when it is a buffer. In a contract, `inner` is the same for
// what its elements have beside their contents: the lengths of the slices it
// holds, or which of its slots are full.
struct Code {
  std::string type = {};
  std::uint32_t term = 0;
  std::uint32_t length = 0;
  std::uint32_t inner = 0;
};

struct Function {
  std::string name;
  Settled settled = Settled::Own;
  std::string why;
  std::vector<Op> ops;
  std::vector<Code> values;
  std::uint32_t params = 0; // how many of them are its parameters
  // A specification, in whose code the right side of `&&`, `||` and `==>` is
  // worked out whatever the left is, though its goals assume the left.
  bool spec = false;
  Terms terms;
  // For a contract, 1 more than its last clause: facts over constants for
  // the parameters, the results and the buffers after a call, whose `axiom`
  // is `requires`, `ensures`, `always` for one that needs no `requires`,
  // `typed` for what a parameter's type says, `cells` for what it says of
  // each element of a buffer, over a constant `any ` that any index may be
  // put for, or `new` for a constant that the call makes. A meaning has none
  // of the last three. A contract's values, all counted as parameters, are the
  // function's parameters, its results, and its parameters again as a call
  // leaves them, with a buffer's contents for its term. A meaning's are the
  // parameters and the results, whose term is the function's name of the
  // parameters, where its code is in the file. For axioms, `axiom` is
  // the one that a clause states, and no term reads a constant but a function
  // of a specification.
  std::uint32_t contract = 0;
};

// Numbers the function's terms and facts by the order its goals read them,
// so that the file does not depend on the order the queries were built in,
// and drops those that no goal reads.
void arrange(Function &function);

// The file's bytes. One value has one encoding.
std::string write(const std::vector<Function> &functions);

} // namespace pia::verify::core

#endif // PIA_VERIFY_COREFILE_H
