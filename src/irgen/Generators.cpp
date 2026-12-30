#include "irgen/Generators.h"

#include <algorithm>
#include <functional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "sema/Sema.h"
#include "sema/State.h"
#include "support/Cat.h"
#include "syntax/Parser.h"

namespace pia::irgen {

using syntax::makeNode;
using syntax::Node;
using syntax::NodePtr;
using N = syntax::NodeKind;

namespace {

constexpr const char *kSequence = "yielded";

// What the frame of the generator `f` is named after. An imported generator
// is `M.f`, whose frame's names keep no dot, which would read as a field.
std::string frameBase(const std::string &f) {
  if (f.find('.') == std::string::npos)
    return f;
  std::string base = cat("from'", f);
  for (char &c : base)
    if (c == '.')
      c = '\'';
  return base;
}

bool isName(const Node &n, const char *name) {
  return n.kind == N::Name && n.text == name && n.flags.empty();
}

NodePtr name(syntax::SourceLoc at, const char *text) {
  return makeNode(N::Name, at, text);
}

// `sequence`, `result` in a contract or `yielded` in the body, as the
// buffer and its length: `len result` and `result.[k]`. Any other use of it
// is an error, since the sequence is no value of the program's.
void readSequence(NodePtr &n, const char *sequence,
                  syntax::Diagnostics &diags) {
  if (n->kind == N::Apply && n->kids.size() == 2 &&
      isName(*n->kids[0], "len") && isName(*n->kids[1], sequence)) {
    n = name(n->loc, kYieldedLength);
    return;
  }
  if (n->kind == N::Index && isName(*n->kids[0], sequence)) {
    n->kids[0] = name(n->kids[0]->loc, kSequence);
    for (size_t i = 1; i < n->kids.size(); ++i)
      readSequence(n->kids[i], sequence, diags);
    return;
  }
  if (isName(*n, sequence)) {
    diags.error(n->loc, cat("'", sequence,
                            "' is the sequence this generator yields, "
                            "read only as 'len ",
                            sequence, "' or '", sequence, ".[k]'"));
    return;
  }
  for (NodePtr &k : n->kids)
    if (k)
      readSequence(k, sequence, diags);
}

bool binds(const Node &n) {
  switch (n.kind) {
  case N::Param:
  case N::LParam:
  case N::LetIn:
  case N::PVar:
  case N::PAs:
  case N::Binder:
  case N::RangeBinder:
    return n.text == kSequence;
  default:
    return false;
  }
}

// `yielded` in a generator's body: the sequence so far, for its loops'
// annotations and its asserts. The compiled code keeps no such sequence.
void readYielded(NodePtr &n, syntax::Diagnostics &diags) {
  switch (n->kind) {
  case N::Invariant:
  case N::Decreases:
  case N::Assert:
  case N::Assume:
    readSequence(n, kSequence, diags);
    return;
  default:
    break;
  }
  if (isName(*n, kSequence)) {
    diags.error(n->loc, "'yielded' is the sequence this generator has yielded "
                        "so far, which only its invariants and asserts may "
                        "read; keep what the code needs in a local");
    return;
  }
  for (NodePtr &k : n->kids)
    if (k)
      readYielded(k, diags);
}

// `yield e` as the write of e at the next position. A function written in
// the body has no `yield` of its own (the parser reads it as a name).
void writeYields(NodePtr &n, syntax::Diagnostics &diags) {
  if (n->kind != N::Yield) {
    for (NodePtr &k : n->kids)
      if (k)
        writeYields(k, diags);
    return;
  }
  syntax::SourceLoc at = n->loc;
  if (syntax::containsNode(*n->kids[0],
                           [](const Node &k) { return k.kind == N::Yield; })) {
    diags.error(at, "the value of a 'yield' cannot itself yield; yield the "
                    "inner value first, in a statement of its own");
    return;
  }
  auto place = makeNode(N::Index, at);
  place->add(name(at, kSequence));
  place->add(name(at, kYieldedLength));
  auto write = makeNode(N::Assign, at);
  write->flags = "yield";
  write->add(std::move(place));
  write->add(std::move(n->kids[0]));
  // Operators are calls of the prelude's functions by now.
  auto next = makeNode(N::Apply, at);
  NodePtr add = name(at, "add");
  add->flags = "prelude";
  next->add(std::move(add));
  next->add(name(at, kYieldedLength));
  next->add(makeNode(N::IntLit, at, "1"));
  auto count = makeNode(N::Assign, at);
  count->flags = "yield";
  count->add(name(at, kYieldedLength));
  count->add(std::move(next));
  n = makeNode(N::Sequence, at);
  n->add(std::move(write));
  n->add(std::move(count));
}

NodePtr annot(syntax::SourceLoc at, const char *modifiers, NodePtr type) {
  auto a = makeNode(N::Annot, at);
  a->add(makeNode(N::Modifiers, at, modifiers));
  a->add(std::move(type));
  a->add(makeNode(N::None, at));
  return a;
}

NodePtr usizeResult(syntax::SourceLoc at, const char *modifiers) {
  auto r = makeNode(N::RetAnnot, at);
  r->add(annot(at, modifiers, makeNode(N::TypeName, at, "usize")));
  r->add(makeNode(N::Attrs, at));
  return r;
}

NodePtr bodyOf(const Node &gen, syntax::Diagnostics &diags) {
  syntax::SourceLoc at = gen.loc;
  const Node *taken = nullptr;
  syntax::preorder(gen, [&](const Node &n) {
    if (!taken && binds(n))
      taken = &n;
    return !taken;
  });
  if (taken) {
    diags.error(taken->loc, "'yielded' names the sequence that a generator "
                            "has yielded so far; give this another name");
    return syntax::clone(gen);
  }
  NodePtr f = syntax::clone(gen);
  f->text = generatorBody(gen.text);
  NodePtr element = std::move(f->kids[1]->kids[0]->kids[1]->kids[1]);
  auto slice = makeNode(N::SliceType, at);
  slice->add(std::move(element));
  auto param = makeNode(N::Param, at, kSequence);
  param->add(annot(at, "inout mutable", std::move(slice)));
  f->kids[0]->add(std::move(param));
  f->kids[1] = usizeResult(at, "");
  for (NodePtr &c : f->kids[2]->kids)
    if (c->kind == N::Ensures) {
      readSequence(c, "result", diags);
      // The body gives back the sequence's length.
      syntax::preorder(*c, [](Node &n) {
        if (isName(n, kYieldedLength))
          n.text = "result";
        return true;
      });
    }
  readYielded(f->kids[3], diags);
  writeYields(f->kids[3], diags);
  auto run = makeNode(N::Sequence, at);
  run->add(std::move(f->kids[3]));
  run->add(name(at, kYieldedLength));
  auto let = makeNode(N::LetIn, at, kYieldedLength);
  let->add(makeNode(N::Params, at));
  let->add(usizeResult(at, "mutable"));
  let->add(makeNode(N::Contracts, at));
  let->add(makeNode(N::IntLit, at, "0"));
  let->add(std::move(run));
  f->kids[3] = std::move(let);
  return f;
}

// The type names in generated source that stand for the generator's own
// types, which are put in as they were written.
constexpr const char *kItemType = "gen'item_type";

std::string paramType(size_t i) { return cat("gen'param_type", i); }

// The types written in the generator go where the source names them, and a
// type parameter gets the constraint it was written with.
void placeTypes(NodePtr &n, const Node &item, const Node &params) {
  if (sema::isTypeParam(*n)) {
    for (const NodePtr &p : params.kids)
      if (sema::isTypeParam(*p) && p->text == n->text)
        n = syntax::clone(*p);
    return;
  }
  if (n->kind == N::TypeName) {
    if (n->text == kItemType) {
      n = syntax::clone(item);
      return;
    }
    for (size_t i = 0; i < params.kids.size(); ++i)
      if (params.kids[i]->kind == N::Param && n->text == paramType(i)) {
        n = syntax::clone(*params.kids[i]->kids[0]->kids[1]);
        return;
      }
  }
  for (NodePtr &k : n->kids)
    if (k)
      placeTypes(k, item, params);
}

void relocate(Node &n, syntax::SourceLoc at) {
  syntax::preorder(n, [&](Node &k) {
    k.loc = at;
    return true;
  });
}

// `len result` and `result.[k]` in f's own contract, as the theory's
// functions of the frame it returns.
void readFrame(NodePtr &n, const std::string &theory) {
  auto call = [&](syntax::SourceLoc at, const char *spec, NodePtr arg) {
    auto field = makeNode(N::Field, at, spec);
    field->add(makeNode(N::Name, at, theory));
    auto c = makeNode(N::Apply, at);
    c->add(std::move(field));
    c->add(std::move(arg));
    return c;
  };
  auto of = [&](syntax::SourceLoc at, const char *spec) {
    return call(at, spec, call(at, "gen'run_of", name(at, "result")));
  };
  if (n->kind == N::Apply && n->kids.size() == 2 &&
      isName(*n->kids[0], "len") && isName(*n->kids[1], "result")) {
    n = of(n->loc, "gen'length");
    return;
  }
  for (NodePtr &k : n->kids)
    if (k)
      readFrame(k, theory);
  if (n->kind == N::Index && isName(*n->kids[0], "result")) {
    NodePtr value = of(n->loc, "gen'value");
    value->add(std::move(n->kids[1]));
    n = std::move(value);
  }
}

bool contains(const std::vector<std::string> &names, const std::string &n) {
  return std::find(names.begin(), names.end(), n) != names.end();
}

// Whether a frame may hold the parameters of `gen`; those that borrow are
// what the frame is lent from.
bool frameable(const Node &gen, std::vector<std::string> &lenders,
               syntax::Diagnostics &diags) {
  for (const NodePtr &c : gen.kids[2]->kids)
    if (c->kind == N::Costs && c->text == "stack") {
      diags.error(c->loc, "a generator runs one step at a time on its "
                          "caller's stack, so the stack bound goes on the "
                          "function that walks it");
      return false;
    }
  // The module state its body reads, itself or through a call (sema/State.h).
  if (std::vector<std::string> states = sema::statesTaken(gen);
      !states.empty()) {
    std::string_view name = gen.text;
    if (name.rfind(sema::kStatefulPrefix, 0) == 0)
      name.remove_prefix(std::string_view(sema::kStatefulPrefix).size());
    diags.error(gen.loc,
                cat("the generator '", name, "' reads module state, '",
                    states[0],
                    "', which may change between its steps; read what it "
                    "needs first and pass that"));
    return false;
  }
  for (const NodePtr &p : gen.kids[0]->kids) {
    if (p->kind == N::ParamUnit)
      continue;
    if (p->kind != N::Param || p->kids.empty() ||
        p->kids[0]->kind != N::Annot) {
      diags.error(p->loc, "a generator's parameter needs a name and a type, "
                          "which its frame keeps");
      return false;
    }
    const Node &a = *p->kids[0];
    const std::string &mods = a.kids[0]->text;
    const Node &t = *a.kids[1];
    if (t.kind == N::TypeKind)
      continue;
    if (!mods.empty() && mods != "in" && mods != "borrowed") {
      diags.error(p->loc,
                  cat("a generator cannot take '", p->text, "' as '", mods,
                      "': its caller runs between its steps, so it may only "
                      "read what it is given"));
      return false;
    }
    if (t.kind != N::SliceType && mods != "borrowed")
      continue;
    lenders.push_back(p->text);
  }
  return true;
}

// Says that what `maker` returns is lent from its parameters `lenders`.
void lendFrom(Node &maker, const std::vector<std::string> &lenders) {
  if (lenders.empty())
    return;
  Node &mods = *maker.kids[1]->kids[0]->kids[0];
  mods.text = "borrowed";
  for (const std::string &l : lenders)
    mods.add(makeNode(N::Name, maker.loc, l));
}

// The frame of a generator $f and the functions over it. A frame is a place,
// `at`, along one run of the body, `run_of`: a step moves the place and
// leaves the run, so no goal about a step needs a quantifier. The run is the
// parameters' alone, since a body may only compute, and the parameters are
// in the frame, so both are functions of the frame's value.
constexpr const char *kFrameSource = R"(@trusted
let $frame = $overtype { gen'state : u32; gen'item : $lent_itemgen'item_type$fields }

let theory $seq = $oversig
  let sort gen'run
  let spec gen'run_of : (gen'it : $of) -> gen'run
  let spec gen'at : (gen'it : $of) -> usize
  let spec gen'length : (gen'r : gen'run) -> usize
  let spec gen'value : (gen'r : gen'run) -> (gen'k : usize) -> gen'item_type
end

let spec taken $tp(gen'it : $of) : usize = $seq.gen'at gen'it

let spec same_run $tp(gen'it : $of) (gen'as : $of) : bool
= $seq.gen'run_of gen'it = $seq.gen'run_of gen'as

let spec ok $tp(gen'it : $of) : bool
= $seq.gen'at gen'it <= $seq.gen'length ($seq.gen'run_of gen'it)
  && (gen'it.gen'state > 0) = ($seq.gen'at gen'it < $seq.gen'length ($seq.gen'run_of gen'it))
  && (gen'it.gen'state > 0
      ==> gen'it.gen'item = $seq.gen'value ($seq.gen'run_of gen'it) ($seq.gen'at gen'it))

let spec rest_len $tp(gen'it : $of) : usize
= $seq.gen'length ($seq.gen'run_of gen'it) -| $seq.gen'at gen'it

let spec rest_at $tp(gen'it : $of) (gen'k : usize) : gen'item_type
= $seq.gen'value ($seq.gen'run_of gen'it) ($seq.gen'at gen'it +| gen'k)

let spec left $tp(gen'it : $of) : usize
= $seq.gen'length ($seq.gen'run_of gen'it) -| $seq.gen'at gen'it

let more $tp(gen'it : $of) : bool
  requires ok gen'it
  ensures result = ($seq.gen'at gen'it < $seq.gen'length ($seq.gen'run_of gen'it))
= gen'it.gen'state > 0

let item $tp(gen'it : $of) : $item_ofgen'item_type
  requires ok gen'it && more gen'it
  ensures result = $seq.gen'value ($seq.gen'run_of gen'it) ($seq.gen'at gen'it)
= gen'it.gen'item

let $f'next $tp(gen'it : inout mutable $of) : unit
  requires ok gen'it && more gen'it
  ensures ok gen'it
  ensures $seq.gen'run_of gen'it = old ($seq.gen'run_of gen'it)
  ensures $seq.gen'at gen'it = old ($seq.gen'at gen'it) + 1
  ensures left gen'it < old (left gen'it)
= abort ()

let step $tp(gen'it : inout mutable $of) : unit
  requires ok gen'it && more gen'it
  ensures ok gen'it
  ensures $seq.gen'run_of gen'it = old ($seq.gen'run_of gen'it)
  ensures $seq.gen'at gen'it = old ($seq.gen'at gen'it) + 1
  ensures left gen'it < old (left gen'it)
= $f'next gen'it

let $f $tp(gen'n : u8) : $of
  ensures ok result && $seq.gen'at result = 0
= abort ()
)";

// The frame of a function $f that may suspend, for a caller that runs it as a
// task, and the functions over it. A task is linear, so it runs to its end
// once. Its `course` is this one run of it, of which all that is known is
// what $f promises of the value it ends with: another run, given the same,
// may end with another value. `left` is how many more times it stops, which
// is finite because $f's body is proved to end.
constexpr const char *kTaskSource = R"(@trusted
let $frame = type { task'state : u32$value$fields } @linear @concurrent

let theory $seq = sig
  let sort task'course
  let spec task'course_of : (task'it : $frame) -> task'course
  let spec task'stops : (task'it : $frame) -> usize
  let spec task'post : (task'c : task'course) -> (task'v : gen'item_type) -> bool
end

let spec ended (task'it : $frame) : bool = task'it.task'state = 0

let spec ok (task'it : $frame) : bool
= ended task'it ==> $seq.task'post ($seq.task'course_of task'it) $outcome

let spec promised (task'it : $frame) (task'v : gen'item_type) : bool
= $seq.task'post ($seq.task'course_of task'it) task'v

let spec left (task'it : $frame) : usize = $seq.task'stops task'it

let spec same_task (task'it : $frame) (task'was : $frame) : bool
= $seq.task'course_of task'it = $seq.task'course_of task'was

let is_done (task'it : $frame) : bool
  ensures result = ended task'it
= task'it.task'state = 0

let $f'next (task'it : inout mutable $frame) : unit
  requires ok task'it && ended task'it = false
  ensures ok task'it && same_task task'it (old task'it)
  ensures left task'it < old (left task'it)
= abort ()

let resume (task'it : inout mutable $frame) : unit
  requires ok task'it && ended task'it = false
  ensures ok task'it && same_task task'it (old task'it)
  ensures left task'it < old (left task'it)
= $f'next task'it

let outcome (task'it : moved $frame) : gen'item_type
  requires ok task'it && ended task'it
  ensures promised task'it result
= let { $taken; _ } = task'it in $given

let $make (gen'n : u8) : $frame
  ensures ok result
= abort ()
)";

// `text` with each `$name` replaced.
std::string
filled(std::string text,
       const std::vector<std::pair<std::string, std::string>> &names) {
  for (const auto &[name, value] : names)
    for (size_t at = text.find(name); at != std::string::npos;
         at = text.find(name, at + value.size()))
      text.replace(at, name.size(), value);
  return text;
}

// The module an imported generator came from, as its `from:M` flag, or "".
std::string fromFlag(const Node &gen) {
  size_t at = gen.flags.find("from:");
  return at == std::string::npos
             ? ""
             : gen.flags.substr(at, gen.flags.find(' ', at) - at);
}

// The declarations of the frame of `gen` and the functions over it.
bool addFrame(const Node &gen, const std::vector<std::string> &slots,
              std::vector<NodePtr> &items, syntax::Diagnostics &diags) {
  std::vector<std::string> lenders;
  if (!frameable(gen, lenders, diags))
    return false;
  const Node &params = *gen.kids[0];
  const Node &item = *gen.kids[1]->kids[0]->kids[1]->kids[1];
  const std::string f = frameBase(gen.text);
  const std::string from = fromFlag(gen);
  const std::string frame = cat(f, "'gen");
  const std::string seq = cat(f, "'seq");
  // `t u`, `(t : type) (u : type) `, for a generic one.
  std::string types;
  std::string typeParams;
  std::string fields;
  for (size_t i = 0; i < params.kids.size(); ++i) {
    const Node &p = *params.kids[i];
    if (sema::isTypeParam(p)) {
      types += cat(" ", p.text);
      typeParams += cat("(", p.text, " : type) ");
    } else if (p.kind == N::Param)
      fields += cat("; gen'", p.text, " : ",
                    contains(lenders, p.text) ? "borrowed " : "", paramType(i));
  }
  for (size_t i = 0; i < slots.size(); ++i)
    fields += cat("; gen'slot", i, " : ", slots[i]);
  const std::string src = filled(
      kFrameSource,
      {{"$overtype",
        types.empty() ? "type" : cat("let ", typeParams, "=> type")},
       {"$oversig", types.empty() ? "sig" : cat("let ", typeParams, "=> sig")},
       {"$tp", typeParams},
       {"$of", cat(frame, types)},
       {"$frame", frame},
       {"$seq", seq},
       {"$fields", fields},
       // A slice it yields is lent to it, so its walkers only read it.
       {"$lent_item", item.kind == N::SliceType ? "borrowed " : ""},
       {"$item_of", item.kind == N::SliceType ? "borrowed(gen'it) " : ""},
       {"$f", f}});
  syntax::Diagnostics local;
  NodePtr made = syntax::parseProgram(src, local);
  if (local.hasErrors() || !made) {
    diags.error(gen.loc, cat("the frame of the generator '", f,
                             "' could not be made:\n", src));
    return false;
  }
  for (NodePtr &k : made->kids) {
    if (k->kind == N::FileAttr)
      continue;
    placeTypes(k, item, params);
    relocate(*k, gen.loc);
    if (k->kind == N::Theory)
      k->flags += k->flags.empty() ? "box" : " box";
    if (k->kind == N::LetItem && k->text == cat(f, "'next"))
      k->flags = "generator_next";
    // The names a View is walked by, which the source never wrote, so a
    // local may still be called `item` or `left`.
    else if (k->kind == N::LetItem && k->text != f && k->text != frame)
      k->flags += k->flags.empty() ? kFrameFunction : cat(" ", kFrameFunction);
    if (k->kind == N::LetItem && k->text == f) {
      k->flags = "generator_start";
      k->kids[0] = syntax::clone(params);
      lendFrom(*k, lenders);
      // What piac says of a new frame is no part of the contract as written.
      for (NodePtr &c : k->kids[2]->kids)
        c->flags = kFrameFunction;
      k->kids[2]->flags = gen.kids[2]->flags;
      for (const NodePtr &c : gen.kids[2]->kids) {
        if (c->kind != N::Requires && c->kind != N::Ensures &&
            c->kind != N::Tells)
          continue;
        NodePtr own = syntax::clone(*c);
        if (own->kind == N::Ensures)
          readFrame(own, seq);
        k->kids[2]->add(std::move(own));
      }
    }
    // An imported generator's functions were proved by its own module.
    if (k->kind == N::LetItem && k->text != frame && !from.empty())
      k->flags += cat(" ", from);
    if (k->kind == N::LetItem && k->text == f)
      k->text = gen.text;
    items.push_back(std::move(k));
  }
  return true;
}

bool hasWord(std::string_view words, std::string_view w) {
  while (!words.empty()) {
    size_t end = words.find(' ');
    if (words.substr(0, end) == w)
      return true;
    words = end == std::string_view::npos ? "" : words.substr(end + 1);
  }
  return false;
}

void rename(Node &n, const char *from, const char *to) {
  syntax::preorder(n, [&](Node &k) {
    if (isName(k, from))
      k.text = to;
    return true;
  });
}

bool isUnitType(const Node &t) {
  return t.kind == N::UnitType || (t.kind == N::TypeName && t.text == "unit");
}

// `ensures E` of a function run as a task, of the frame it is given: any
// value the task may end with, `v`, has `E` of it.
NodePtr promise(const Node &ensures, const Node &value,
                const std::string &theory) {
  syntax::Diagnostics local;
  // `()` is the only value of its type, so there is none to say `forall` of.
  const bool unit = isUnitType(value);
  NodePtr made = syntax::parseProgram(
      cat("let f (x : u8) : u8 ensures ",
          unit ? "" : "forall (task'v : gen'item_type). ", theory,
          ".task'post (", theory, ".task'course_of result) ",
          unit ? "()" : "task'v", " ==> gen'claim\n= x\n"),
      local);
  NodePtr c = std::move(made->kids[0]->kids[2]->kids[0]);
  placeTypes(c, value, *makeNode(N::Params, ensures.loc));
  NodePtr claim = syntax::clone(*ensures.kids[0]);
  if (unit)
    syntax::preorder(*claim, [&](Node &k) {
      if (isName(k, "result")) {
        k.kind = N::Unit;
        k.text.clear();
      }
      return true;
    });
  else
    rename(*claim, "result", "task'v");
  relocate(*c, ensures.loc);
  std::function<void(NodePtr &)> place = [&](NodePtr &n) {
    if (isName(*n, "gen'claim")) {
      n = std::move(claim);
      return;
    }
    for (NodePtr &k : n->kids)
      if (k && claim)
        place(k);
  };
  place(c);
  return c;
}

// Says which fields of the frame `type` hold what the task owns. They are
// written `borrowed` so that nothing drops them with the frame, yet nobody else
// reads them (collectCrossing).
void markOwned(Node &type, const Node &params) {
  syntax::preorder(type, [&](Node &k) {
    if (k.kind != N::FieldDecl)
      return true;
    for (const NodePtr &p : params.kids)
      if (p->kind == N::Param && k.text == cat("task'", p->text) &&
          p->kids[0]->kids[0]->text == "moved")
        k.kids[0]->kids[0]->flags = kOwnedField;
    return false;
  });
}

// Before the name of what makes a task of a function, in its flags.
constexpr std::string_view kMaker = "task_maker:";

// The declarations of the frame of `f`, which may suspend and is run as a
// task, and the functions over it.
bool addTask(const Node &f, const std::vector<std::string> &slots,
             std::vector<NodePtr> &items, syntax::Diagnostics &diags) {
  const syntax::SourceLoc at = f.loc;
  const Node &params = *f.kids[0];
  auto refuse = [&](syntax::SourceLoc where, const std::string &why) {
    diags.error(where,
                cat("'", taskName(f.text), "' cannot be run as a task: ", why));
    return false;
  };
  if (f.kids[1]->kind != N::RetAnnot || f.kids[1]->kids.empty() ||
      f.kids[1]->kids[0]->kind != N::Annot)
    return refuse(at, "its result type must be written");
  const Node &ret = *f.kids[1]->kids[0];
  const Node &value = *ret.kids[1];
  const bool unit = isUnitType(value);
  if (value.kind == N::SliceType || !ret.kids[0]->text.empty())
    return refuse(at, "its result is borrowed, and the frame it would be "
                      "read from is gone when the task ends");
  std::string fields;
  // The parameters the frame borrows, which stay lent until it has ended.
  std::vector<std::string> lenders;
  for (size_t i = 0; i < params.kids.size(); ++i) {
    const Node &p = *params.kids[i];
    if (p.kind == N::ParamUnit)
      continue;
    if (sema::isTypeParam(p))
      return refuse(p.loc, "it is generic, and a task's frame has a fixed "
                           "type for now");
    if (p.kind != N::Param || p.kids.empty() || p.kids[0]->kind != N::Annot)
      return refuse(p.loc, "each parameter needs a name and a type");
    const std::string &mods = p.kids[0]->kids[0]->text;
    // The task writes the cells it is lent. Nobody else reads or writes them
    // until it has ended (checkTaskCells in TaskCells.cpp).
    const bool writes =
        p.kids[0]->kids[1]->kind == N::SliceType &&
        (mods == "inout mutable" || mods == "borrowed inout mutable");
    if (!mods.empty() && mods != "in" && mods != "borrowed" &&
        mods != "moved" && !writes)
      return refuse(p.loc, cat("it takes '", p.text, "' as '", mods,
                               "', and what makes a task runs between its "
                               "steps, so the task may only read what it is "
                               "lent"));
    const bool lent =
        p.kids[0]->kids[1]->kind == N::SliceType || mods == "borrowed";
    if (lent)
      lenders.push_back(p.text);
    // What the task owns, its body consumes or drops, on the way to its end.
    // So the frame only holds it: nothing drops it with the frame.
    const bool held = lent || mods == "moved";
    fields +=
        cat("; task'", p.text, " : ", held ? "borrowed " : "", paramType(i));
  }
  for (size_t i = 0; i < slots.size(); ++i)
    fields += cat("; task'slot", i, " : ", slots[i]);
  const std::string base = frameBase(f.text);
  // One of several functions of a name has its frame under a name of its own,
  // and is made a task under the name they share (Suspends.cpp).
  const size_t shared = f.flags.find(kMaker);
  const std::string make =
      shared == std::string::npos
          ? cat(base, "'task")
          : f.flags.substr(shared + kMaker.size(),
                           f.flags.find(' ', shared) - shared - kMaker.size());
  // A task that returns `()` has nothing to keep of it.
  const std::string src = filled(
      kTaskSource, {{"$frame", cat(base, "'frame")},
                    {"$seq", cat(base, "'seq")},
                    {"$value", unit ? "" : "; task'value : gen'item_type"},
                    {"$outcome", unit ? "()" : "task'it.task'value"},
                    {"$taken", unit ? "task'state" : "task'value"},
                    {"$given", unit ? "()" : "task'value"},
                    {"$fields", fields},
                    {"$make", make},
                    {"$f", base}});
  syntax::Diagnostics local;
  NodePtr made = syntax::parseProgram(src, local);
  if (local.hasErrors() || !made)
    return refuse(at, cat("its frame could not be made:\n", src));
  for (NodePtr &k : made->kids) {
    if (k->kind == N::FileAttr)
      continue;
    placeTypes(k, value, params);
    relocate(*k, at);
    if (k->kind == N::Theory)
      k->flags += k->flags.empty() ? "box" : " box";
    else if (k->text == cat(base, "'next"))
      k->flags = cat("task_next of:", f.text);
    else if (k->text == make) {
      k->flags = cat("task_start of:", f.text);
      k->kids[0] = syntax::clone(params);
      lendFrom(*k, lenders);
      for (NodePtr &c : k->kids[2]->kids)
        c->flags = kFrameFunction;
      for (const NodePtr &c : f.kids[2]->kids) {
        if (c->kind == N::Requires || c->kind == N::Tells)
          k->kids[2]->add(syntax::clone(*c));
        if (c->kind == N::Ensures)
          k->kids[2]->add(promise(*c, value, cat(base, "'seq")));
      }
    } else if (k->text == cat(base, "'frame")) {
      markOwned(*k, params);
    } else {
      k->flags += k->flags.empty() ? kFrameFunction : cat(" ", kFrameFunction);
      if (k->text == "outcome")
        k->flags += " task_outcome";
    }
    items.push_back(std::move(k));
  }
  return true;
}

} // namespace

std::string taskMaker(const std::string &name) {
  return frameBase(name) + "'task";
}

std::string taskName(const std::string &name) {
  return name.substr(0, name.find(kOwnTask));
}

bool isTask(const Node &item) {
  return item.kind == N::LetItem && hasWord(item.flags, "task");
}

std::string generatorBody(const std::string &name) {
  return frameBase(name) + "'body";
}

namespace {

// The last arrow of a sig entry whose result is `gen t`, or null.
Node *generatorArrow(const Node &sig) {
  if (sig.kind != N::SigVal || sig.kids.size() < 3 ||
      sig.kids[0]->kids.size() < 2 ||
      sig.kids[0]->kids[1]->kind != N::ArrowType)
    return nullptr;
  Node *cur = sig.kids[0]->kids[1].get();
  while (cur->kids[1]->kind == N::ArrowType)
    cur = cur->kids[1].get();
  const Node &t = *cur->kids[1];
  return t.kind == N::TypeApp && t.kids.size() == 2 &&
                 t.kids[0]->kind == N::TypeName && t.kids[0]->text == "gen"
             ? cur
             : nullptr;
}

// An interface's `let f : (x : t) -> gen u` as a function that returns f's
// frame, which its definition is by now, so that the module meets its
// interface as it does for any function.
void exportFrames(Node &iface, const std::vector<NodePtr> &generators) {
  for (NodePtr &k : iface.kids) {
    Node *last = generatorArrow(*k);
    if (!last)
      continue;
    std::vector<std::string> lenders;
    for (const Node *a = k->kids[0]->kids[1].get(); a->kind == N::ArrowType;
         a = a->kids[1].get()) {
      const Node &d = *a->kids[0];
      if (d.kids.size() > 1 &&
          (d.kids[1]->kind == N::SliceType || d.kids[0]->text == "borrowed"))
        lenders.push_back(d.text);
    }
    const syntax::SourceLoc at = last->kids[1]->loc;
    for (const NodePtr &g : generators) {
      if (g->text != k->text)
        continue;
      const std::string base = frameBase(g->text);
      NodePtr type = makeNode(N::TypeName, at, cat(base, "'gen"));
      for (const Node *a = k->kids[0]->kids[1].get(); a->kind == N::ArrowType;
           a = a->kids[1].get()) {
        const Node &d = *a->kids[0];
        if (d.kids.size() < 2 || d.kids[1]->kind != N::TypeKind)
          continue;
        if (type->kind != N::TypeApp) {
          auto app = makeNode(N::TypeApp, at);
          app->add(std::move(type));
          type = std::move(app);
        }
        type->add(makeNode(N::TypeName, at, d.text));
      }
      if (!lenders.empty()) {
        type = annot(at, "borrowed", std::move(type));
        for (const std::string &l : lenders)
          type->kids[0]->add(makeNode(N::Name, at, l));
      }
      last->kids[1] = std::move(type);
      for (NodePtr &c : k->kids[2]->kids)
        if (c->kind == N::Ensures)
          readFrame(c, cat(base, "'seq"));
      break;
    }
  }
}

} // namespace

bool isGenerator(const Node &item) {
  if (item.kind != N::LetItem || item.kids.size() < 4 ||
      item.kids[1]->kind != N::RetAnnot || item.kids[1]->kids.empty() ||
      item.kids[1]->kids[0]->kind != N::Annot ||
      item.kids[1]->kids[0]->kids.size() < 2)
    return false;
  const Node &t = *item.kids[1]->kids[0]->kids[1];
  return t.kind == N::TypeApp && t.kids.size() == 2 &&
         t.kids[0]->kind == N::TypeName && t.kids[0]->text == "gen";
}

void checkListedGenerators(const Node &program, syntax::Diagnostics &diags) {
  for (const NodePtr &iface : program.kids) {
    if (iface->kind != N::Interface)
      continue;
    for (const NodePtr &k : iface->kids) {
      if (!generatorArrow(*k))
        continue;
      bool found = false;
      for (const NodePtr &item : program.kids)
        found = found || (item->text == k->text && isGenerator(*item));
      if (!found)
        diags.error(k->loc, cat("'", k->text,
                                "' is listed as a generator, so its "
                                "definition must write its result as "
                                "'gen t' too: that is what makes "
                                "'yield' a step in its body"));
    }
  }
}

void expandGenerators(Node &program, const GeneratorFrames *frames,
                      syntax::Diagnostics &diags) {
  std::vector<NodePtr> items;
  std::vector<NodePtr> made;
  std::vector<NodePtr> generators;
  bool refused = false;
  for (NodePtr &item : program.kids) {
    if (isTask(*item)) {
      std::vector<std::string> slots;
      if (frames)
        if (auto it = frames->find(item->text); it != frames->end())
          slots = it->second;
      refused |= !addTask(*item, slots, made, diags);
      item->flags = cat(item->flags, "_body");
      items.push_back(std::move(item));
      continue;
    }
    if (!isGenerator(*item)) {
      items.push_back(std::move(item));
      continue;
    }
    std::vector<std::string> slots;
    if (frames)
      if (auto it = frames->find(item->text); it != frames->end())
        slots = it->second;
    if (!addFrame(*item, slots, made, diags)) {
      refused = true;
      continue;
    }
    NodePtr body = bodyOf(*item, diags);
    std::string from = fromFlag(*item);
    body->flags = "generator_body";
    if (!from.empty())
      body->flags += cat(" ", from);
    items.push_back(std::move(body));
    generators.push_back(std::move(item));
  }
  if (refused)
    return;
  for (NodePtr &m : made)
    items.push_back(std::move(m));
  for (NodePtr &item : items)
    if (item && item->kind == N::Interface)
      exportFrames(*item, generators);
  program.kids = std::move(items);
}

} // namespace pia::irgen
