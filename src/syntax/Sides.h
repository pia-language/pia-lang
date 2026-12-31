// What other threads may do to a state (ADR 0144, section 4). A theory's sides,
// `let side receiver = recv`, say who may take which steps of a state with a
// name, and a value of a type marked `@side(Chan.receiver id)` holds a side of
// the state of its name. What a function that takes a step says of such a state
// must stand: it holds after any step that somebody else may take.

#ifndef PIA_SYNTAX_SIDES_H
#define PIA_SYNTAX_SIDES_H

#include <functional>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <vector>

#include "syntax/Syntax.h"

namespace pia::syntax {

class Diagnostics;

// The flag of a lemma made to ask that a function's clauses stand.
inline constexpr const char *kStandsFlag = "stands";
// The flag of an `assert` made to ask that an assignment is a step that the
// function may take.
inline constexpr const char *kOwnStepFlag = "own_step";

// The flag of the type of a state that threads share.
inline constexpr const char *kSharedFlag = "shared";
// The flag of an assignment that leaves a shared state as it is, in a function
// that takes over a side: its callers take the state for changed.
inline constexpr const char *kGivenFlag = "given";
// How the flag of a record literal starts that may make the only holder of a
// side: which function it is in, and which literal of it, follow.
inline constexpr const char *kSiteFlag = "side_site:";

class Sides {
public:
  Sides(Node &program, Diagnostics &diags) : program_(program), diags_(diags) {}

  // Before takeNamedStates: takes the sides out of the theories, checks what
  // the marks say, and asks of each assignment to a state that threads share
  // that it is a step its function may take.
  void take();
  // After it, and before definitions take their interface's clauses: says that
  // the name a handle carries was used, and that an `inout` one keeps it.
  void clauses();
  // After that: asks that what each function that takes a step ensures stands.
  void stands();

private:
  struct Step {
    std::string name;
    const Node *entry = nullptr;
  };
  struct Side {
    bool many = false;
    std::vector<Step> steps;
  };
  struct Theory {
    std::string sort; // of the state
    std::map<std::string, Side> sides;
  };
  struct Shared {
    std::string theory;
    NodePtr type; // of one name's value
  };
  struct Handle {
    std::string state, side, field;
    bool many = false;
  };
  // Where a parameter or a result holds a side: `id` is the name it is of.
  struct Held {
    NodePtr id;
    const Handle *handle = nullptr;
  };
  struct Mark {
    bool any = false;
    std::set<std::string> whole;
    std::map<std::string, std::vector<NodePtr>> names;
  };

  void theories(Node &of);
  void states();
  void invariants();
  void handles();
  void concepts();
  void inferred();
  void marks();
  void assigns(Node &item);
  void oneStep(SourceLoc at);
  unsigned ownSteps(NodePtr &n, const std::vector<Held> &held, bool &shares,
                    const Node *repeats);
  void held(const Node &type, NodePtr at, std::vector<Held> &out,
            unsigned depth = 0) const;
  // How many sides a value of `type` may hold, and of which states.
  unsigned holds(const Node &type, std::set<std::string> &of,
                 unsigned depth = 0) const;
  void kept();
  void sites(Node &n, const std::string &fn, unsigned &count) const;
  void sayOfNames(const Node &type, const NodePtr &at,
                  const std::function<NodePtr(Held &)> &of,
                  const std::function<void(NodePtr)> &say,
                  unsigned depth = 0) const;
  void addClauses(Node &contracts, const std::vector<const Node *> &params,
                  const Node *result) const;
  void standsOf(const Node &item, std::vector<NodePtr> &made);
  std::string usesShared(const Node &n) const;

  Node &program_;
  Diagnostics &diags_;
  std::map<std::string, Theory> theories_;
  std::map<std::string, Shared> shared_;  // by state
  std::map<std::string, Handle> handles_; // by type
  std::map<const Node *, Mark> marks_;    // by definition or entry
  std::vector<const Node *> steppers_;    // definitions that take steps
  std::map<std::string, const Node *> records_, types_;
  std::map<std::string, std::vector<std::string>> typeParams_; // by type
  // The definitions that take over a side, and the states of those.
  std::map<Node *, std::set<std::string>> givers_;
};

} // namespace pia::syntax

#endif // PIA_SYNTAX_SIDES_H
