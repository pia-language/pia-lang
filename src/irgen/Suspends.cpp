#include "irgen/Suspends.h"

#include <algorithm>
#include <map>
#include <set>
#include <string>
#include <utility>
#include <vector>

#include "irgen/Generators.h"
#include "support/Cat.h"
#include "syntax/Parser.h"

namespace pia::irgen {

using syntax::Node;
using syntax::NodePtr;
using N = syntax::NodeKind;

namespace {

bool isSuspends(const NodePtr &a) {
  return a->kind == N::Attribute && a->text == "suspends" && a->kids.empty();
}

// The attributes of a definition or of an interface's entry, or null.
const Node *attrsOf(const Node &item) {
  if (item.kind == N::LetItem && item.kids.size() > 1 &&
      item.kids[1]->kind == N::RetAnnot && item.kids[1]->kids.size() > 1)
    return item.kids[1]->kids[1].get();
  if (item.kind == N::SigVal && item.kids.size() > 1 &&
      item.kids[1]->kind == N::Attrs)
    return item.kids[1].get();
  return nullptr;
}

// The code of a `main` that waits (runMain).
constexpr const char *kWaitingMain = "main'waits";

// Takes `@suspends` off `item`, and says whether it was there.
bool takeSuspends(Node &item) {
  if (!attrsOf(item))
    return false;
  Node *attrs = item.kind == N::LetItem ? item.kids[1]->kids[1].get()
                                        : item.kids[1].get();
  auto gone =
      std::remove_if(attrs->kids.begin(), attrs->kids.end(), isSuspends);
  bool found = gone != attrs->kids.end();
  attrs->kids.erase(gone, attrs->kids.end());
  return found;
}

} // namespace

bool listsSuspends(const Node &entry) {
  const Node *attrs = attrsOf(entry);
  return attrs && std::any_of(attrs->kids.begin(), attrs->kids.end(),
                              [](const NodePtr &a) {
                                return a->kind == N::Attribute &&
                                       a->text == kListedSuspends;
                              });
}

namespace {

// `g` or `M.g`, the function a call names, or "".
std::string calleeOf(const Node &call) {
  const Node *f = &call;
  if (f->kind == N::Apply && !f->kids.empty())
    f = f->kids[0].get();
  // `g<u32> a` names its type arguments.
  if (f->kind == N::Instantiate && !f->kids.empty())
    f = f->kids[0].get();
  if (f->kind == N::Name)
    return f->text;
  if (f->kind == N::Field && f->kids.size() == 1 && f->kids[0]->kind == N::Name)
    return cat(f->kids[0]->text, ".", f->text);
  return "";
}

// The module an imported item came from, as its `from:M` flag, or "".
std::string moduleOf(const Node &item) {
  size_t at = item.flags.find("from:");
  if (at == std::string::npos)
    return "";
  at += 5;
  return item.flags.substr(at, item.flags.find(' ', at) - at);
}

// The symbol, quoted, of a function that is `extern "sym"`, or "".
std::string foreign(const Node &item) {
  if (item.kids.size() < 4)
    return "";
  const Node &body = *item.kids[3];
  if (body.kind != N::Apply || body.kids.size() != 2 ||
      body.kids[0]->kind != N::Name || body.kids[0]->text != "extern")
    return "";
  return body.kids[1]->text;
}

// Whether C calls what `iface` lists: `interface I @abi(c)`.
bool forC(const Node &iface) {
  for (const NodePtr &k : iface.kids)
    if (k->kind == N::Attrs)
      for (const NodePtr &a : k->kids)
        if (a->text == "abi")
          return true;
  return false;
}

// Whether `n` binds its text as a name.
bool binds(const Node &n) {
  switch (n.kind) {
  case N::Param:
  case N::LParam:
  case N::LetIn:
  case N::PVar:
  case N::PAs:
  case N::Binder:
  case N::RangeBinder:
  case N::For:
    return true;
  default:
    return false;
  }
}

// Whether any function or entry says `@suspends`.
bool saysSuspends(const Node &item) {
  const Node *attrs = attrsOf(item);
  return attrs &&
         std::any_of(attrs->kids.begin(), attrs->kids.end(), isSuspends);
}
bool isWait(const Node &n) {
  return n.kind == N::Apply && n.kids.size() == 2 &&
         n.kids[0]->kind == N::Name && n.kids[0]->text == "wait" &&
         n.kids[0]->flags.empty();
}

// The names `item` binds: its parameters, and its body's locals.
std::set<std::string> boundIn(const Node &item) {
  std::set<std::string> names;
  syntax::preorder(item, [&](const Node &n) {
    if (&n != &item && binds(n))
      names.insert(n.text);
    return true;
  });
  return names;
}

class Waits {
public:
  Waits(Node &program, syntax::Diagnostics &diags)
      : program_(program), diags_(diags) {}

  void run() {
    for (const NodePtr &item : program_.kids) {
      if (item->kind != N::LetItem)
        continue;
      ++definitions_[item->text];
      if (takeSuspends(*item))
        add(*item);
      if (!item->kids.empty() &&
          std::none_of(item->kids[0]->kids.begin(), item->kids[0]->kids.end(),
                       [](const NodePtr &p) { return p->kind == N::Param; }))
        takesNothing_.insert(item->text);
    }
    infer();
    for (const NodePtr &item : program_.kids)
      if (item->kind == N::LetItem && !waits_.contains(item.get()))
        neverWaits_.insert(item->text);
    listed();
    nobodyRuns();
    if (suspending_.empty())
      return;
    for (NodePtr &item : program_.kids) {
      if (item->kind != N::LetItem || item->kids.size() < 4)
        continue;
      function_ = item->text;
      module_ = moduleOf(*item);
      locals_ = boundIn(*item);
      refuseIn(*item->kids[2], "a contract");
      rewrite(item->kids[3]);
      if (waits_.contains(item.get()))
        item->flags += item->flags.empty() ? kSuspends : cat(" ", kSuspends);
    }
    std::vector<NodePtr> named;
    for (NodePtr &item : program_.kids) {
      if (!tasks_.contains(item->text) || !waits_.contains(item.get()))
        continue;
      if (definitions_[item->text] == 1)
        item->flags += " task";
      else
        named.push_back(ownTask(*item, named.size()));
    }
    for (NodePtr &item : named)
      program_.kids.push_back(std::move(item));
    for (const auto &[f, at] : at_) {
      std::set<std::string> seen;
      if (reaches(f, f, seen)) {
        diags_.error(at, cat("'", f,
                             "' waits on itself, so its frame would have no "
                             "fixed size; spawn the inner call as a task"));
        break;
      }
    }
  }

private:
  void add(const Node &item) {
    waits_.insert(&item);
    suspending_.insert(item.text);
  }

  // A function that only waits on `item`, one of several of its name, and has
  // a name of its own, so that its frame has one too. What makes it a task is
  // named after `item`, and so is itself one of several, which the types of
  // its arguments pick from.
  static NodePtr ownTask(const Node &item, size_t nth) {
    NodePtr own = syntax::clone(item);
    own->text = cat(item.text, kOwnTask, nth);
    own->flags += cat(" task_maker:", taskMaker(item.text), " task");
    auto call = syntax::makeNode(N::Apply, item.loc);
    call->flags = kWaitedCall;
    call->add(syntax::makeNode(N::Name, item.loc, item.text));
    for (const NodePtr &p : item.kids[0]->kids)
      call->add(p->kind == N::Param ? syntax::makeNode(N::Name, p->loc, p->text)
                                    : syntax::makeNode(N::Unit, p->loc));
    own->kids[3] = std::move(call);
    return own;
  }

  // Whether only some of the functions named `f` may suspend.
  bool mixed(const std::string &f) const {
    return suspending_.contains(f) && neverWaits_.contains(f);
  }

  // The function a call names, or "". A body imported from another module
  // names its own module's functions as they are written there, and never one
  // of this program's.
  std::string named(const Node &call) const {
    std::string f = calleeOf(call);
    if (module_.empty() || f.empty())
      return f;
    if (std::string own = cat(module_, ".", f); suspending_.count(own))
      return own;
    return f.find('.') == std::string::npos ? "" : f;
  }

  // Adds each function that waits on one that suspends, until none is left.
  void infer() {
    for (bool more = true; more;) {
      more = false;
      for (const NodePtr &item : program_.kids) {
        if (item->kind != N::LetItem || item->kids.size() < 4 ||
            waits_.contains(item.get()))
          continue;
        module_ = moduleOf(*item);
        if (syntax::containsNode(*item->kids[3], [&](const Node &n) {
              return isWait(n) && suspending_.count(named(*n.kids[1]));
            })) {
          add(*item);
          more = true;
        }
      }
    }
  }

  // An importer reads only the interface, so that says who suspends.
  void listed() {
    for (const NodePtr &iface : program_.kids) {
      if (iface->kind != N::Interface)
        continue;
      for (const NodePtr &k : iface->kids) {
        if (k->kind != N::SigVal)
          continue;
        bool says = takeSuspends(*k);
        if (mixed(k->text)) {
          if (says)
            k->kids[1]->add(
                syntax::makeNode(N::Attribute, k->loc, kListedSuspends));
          continue;
        }
        bool does = suspending_.count(k->text) != 0;
        if (says && !does)
          diags_.error(k->loc, cat("'", k->text,
                                   "' is listed '@suspends', and its "
                                   "definition never waits"));
        if (!says && does)
          diags_.error(k->loc, cat("'", k->text,
                                   "' may suspend, which each caller must "
                                   "know; say '@suspends' after its type"));
      }
    }
  }

  // What only C or the REPL calls has nobody to resume it, and C code has no
  // frame to stop in.
  void nobodyRuns() {
    for (const NodePtr &item : program_.kids) {
      if (waits_.contains(item.get())) {
        const bool cell = item->text.rfind("__pia_eval_", 0) == 0;
        if (cell || item->text == "main")
          diags_.error(item->loc,
                       cat(cell ? "this cell" : "'main'",
                           " waits, and nothing would resume it once it "
                           "stops; give the task to a function that runs "
                           "it, as in 'run (g a)'",
                           cell ? "" : ", or import Pia.Task, which runs it"));
        std::string c = foreign(*item);
        if (!c.empty() && c != "\"pia_task_pause\"")
          diags_.error(item->loc,
                       cat("'", item->text,
                           "' is C code, which cannot stop in the middle; "
                           "the one foreign function that suspends is "
                           "'extern \"pia_task_pause\"', which stops the "
                           "task that waits on it"));
      }
      if (item->kind != N::Interface || !forC(*item))
        continue;
      for (const NodePtr &k : item->kids)
        if (k->kind == N::SigVal && suspending_.contains(k->text) &&
            (!mixed(k->text) || listsSuspends(*k)))
          diags_.error(k->loc, cat("'", k->text,
                                   "' may suspend, so C cannot call it; "
                                   "export a function that runs it"));
    }
  }

  void refuseIn(const Node &root, const char *where) {
    syntax::preorder(root, [&](const Node &n) {
      if (isWait(n) && suspends(named(*n.kids[1])))
        diags_.error(n.loc, cat("'wait' in ", where,
                                ", which cannot suspend; wait in the body "
                                "of the function itself"));
      return true;
    });
  }

  // `g a` given to a function, such as the one that runs tasks: the frame
  // of `g`, which nothing has stepped yet.
  bool makesTask(NodePtr &n) {
    std::string f = named(*n);
    // Which of the overloads runs is not known yet, so none is a task.
    if (!suspends(f) || mixed(f))
      return false;
    if (n->kind != N::Apply && !takesNothing_.count(f))
      return false;
    NodePtr &callee = n->kind == N::Apply ? n->kids[0] : n;
    if (callee->kind == N::Instantiate)
      return false;
    callee = syntax::makeNode(N::Name, callee->loc, taskMaker(f));
    tasks_.insert(f);
    return true;
  }

  void rewrite(NodePtr &n) {
    if (n->kind == N::Lambda) {
      refuseIn(*n, "a lambda");
      return;
    }
    if (n->kind == N::Spread) {
      refuseIn(*n, "a 'spread'");
      return;
    }
    if (isWait(*n)) {
      std::string callee = named(*n->kids[1]);
      if (suspends(callee)) {
        NodePtr call = std::move(n->kids[1]);
        // One that takes nothing is called by its bare name.
        if (call->kind != N::Apply) {
          auto apply = syntax::makeNode(N::Apply, call->loc);
          apply->add(std::move(call));
          apply->add(syntax::makeNode(N::Unit, apply->loc));
          call = std::move(apply);
        }
        n = std::move(call);
        n->flags += n->flags.empty() ? kWaitedCall : cat(" ", kWaitedCall);
        // Gen follows a call of an overload, once it knows which it is.
        if (definitions_[callee] == 1)
          waitsOn_[function_].insert(callee);
        at_.emplace(function_, n->loc);
        // Its arguments, which are made before it is waited on.
        rewriteArguments(*n);
        return;
      }
    }
    std::string f = named(*n);
    if (suspends(f) && mixed(f) &&
        (n->kind == N::Apply || takesNothing_.contains(f))) {
      if (n->kind != N::Apply) {
        auto apply = syntax::makeNode(N::Apply, n->loc);
        apply->add(std::move(n));
        apply->add(syntax::makeNode(N::Unit, apply->loc));
        n = std::move(apply);
      }
      n->flags += n->flags.empty() ? kUnwaitedCall : cat(" ", kUnwaitedCall);
      rewriteArguments(*n);
      return;
    }
    if (suspends(f) && mixed(f)) {
      diags_.error(n->loc, cat("one of the functions named '", f,
                               "' may suspend, so the name alone is no "
                               "value; pass a lambda that calls the one you "
                               "mean"));
      return;
    }
    if (suspends(f)) {
      diags_.error(n->loc, cat("'", f,
                               "' may suspend, so naming it runs nothing; "
                               "write 'wait (",
                               f, " ...)' to run it and go on once it ends"));
      return;
    }
    if (n->kind == N::Apply) {
      rewrite(n->kids[0]);
      rewriteArguments(*n);
      return;
    }
    for (NodePtr &k : n->kids)
      if (k)
        rewrite(k);
  }

  // What a call is given: a task, or a value.
  void rewriteArguments(Node &call) {
    for (size_t i = 1; i < call.kids.size(); ++i) {
      NodePtr &k = call.kids[i];
      if (k && !(makesTask(k) && k->kind != N::Apply))
        rewrite(k);
    }
  }

  // Whether `f` is, here, a function that may suspend.
  bool suspends(const std::string &f) const {
    return suspending_.count(f) != 0 && locals_.count(f) == 0;
  }

  bool reaches(const std::string &from, const std::string &to,
               std::set<std::string> &seen) {
    if (!seen.insert(from).second)
      return false;
    for (const std::string &g : waitsOn_[from])
      if (g == to || reaches(g, to, seen))
        return true;
    return false;
  }

  Node &program_;
  syntax::Diagnostics &diags_;
  std::set<const Node *> waits_;     // the definitions that may suspend
  std::set<std::string> suspending_; // the names of those
  std::set<std::string> neverWaits_; // the names of the others
  std::map<std::string, size_t> definitions_; // how many have each name
  std::set<std::string> takesNothing_;
  std::set<std::string> tasks_;  // those run as tasks
  std::string module_;           // the module it was imported from, or ""
  std::string function_;         // whose body `rewrite` is in
  std::set<std::string> locals_; // the names it binds
  std::map<std::string, std::set<std::string>> waitsOn_;
  std::map<std::string, syntax::SourceLoc> at_; // its first wait
};

} // namespace

void runMain(Node &program) {
  Node *main = nullptr;
  size_t at = 0;
  bool runs = false;
  for (size_t i = 0; i < program.kids.size(); ++i) {
    Node &k = *program.kids[i];
    if (k.kind != N::LetItem)
      continue;
    runs = runs || k.text == "Pia.Task.run";
    // The program's own `wait` is an ordinary function.
    if (k.text == "wait")
      return;
    if (k.text != "main")
      continue;
    if (main)
      return; // overloads, which are reported elsewhere
    main = &k;
    at = i;
  }
  if (!runs || !main || main->kids.size() < 4)
    return;
  const Node *attrs = attrsOf(*main);
  const bool says =
      attrs && std::any_of(attrs->kids.begin(), attrs->kids.end(), isSuspends);
  if (!says && !syntax::containsNode(*main->kids[3], isWait))
    return;
  NodePtr entry = syntax::clone(*main);
  takeSuspends(*entry);
  const syntax::SourceLoc loc = main->loc;
  NodePtr task = syntax::makeNode(N::Name, loc, kWaitingMain);
  const Node &params = *main->kids[0];
  if (std::any_of(params.kids.begin(), params.kids.end(),
                  [](const NodePtr &p) { return p->kind == N::Param; })) {
    NodePtr call = syntax::makeNode(N::Apply, loc);
    call->add(std::move(task));
    for (const NodePtr &p : params.kids)
      if (p->kind == N::Param)
        call->add(syntax::makeNode(N::Name, p->loc, p->text));
    task = std::move(call);
  }
  NodePtr run = syntax::makeNode(N::Apply, loc);
  run->add(syntax::makeNode(N::Name, loc, "Pia.Task.run"));
  run->add(std::move(task));
  entry->kids[3] = std::move(run);
  main->text = kWaitingMain;
  program.kids.insert(program.kids.begin() + at + 1, std::move(entry));
}

namespace {

// Whether a `main` of the written type `t`, or null for none, whose code is
// `body` gives a unit, a `bool` or an integer, as far as syntax shows.
bool plainStatus(const Node *t, const Node &body) {
  static const std::set<std::string> plain = {"unit", "bool", "u8",    "u16",
                                              "u32",  "u64",  "i8",    "i16",
                                              "i32",  "i64",  "usize", "isize"};
  if (t)
    return t->kind == N::UnitType || t->kind == N::RangeType ||
           (t->kind == N::TypeName && plain.contains(t->text));
  if (syntax::containsNode(body,
                           [](const Node &n) { return n.kind == N::Try; }))
    return false;
  const Node *end = &body;
  while (end->kind == N::Sequence || end->kind == N::LetIn)
    end = end->kids.back().get();
  return end->kind == N::IntLit || end->kind == N::BoolLit ||
         end->kind == N::Unit;
}

} // namespace

void reportMain(Node &program) {
  Node *main = nullptr;
  size_t at = 0;
  for (size_t i = 0; i < program.kids.size(); ++i) {
    Node &k = *program.kids[i];
    if (k.kind != N::LetItem || k.text != "main")
      continue;
    if (main)
      return; // overloads, which are reported elsewhere
    main = &k;
    at = i;
  }
  if (!main || main->kids.size() < 4 || !main->flags.empty())
    return;
  const Node &ret = *main->kids[1];
  const Node *type = ret.kids.empty() || ret.kids[0]->kids.size() < 2
                         ? nullptr
                         : ret.kids[0]->kids[1].get();
  if (type && type->kind == N::None)
    type = nullptr;
  if (plainStatus(type, *main->kids[3]))
    return;

  const syntax::SourceLoc loc = main->loc;
  syntax::Diagnostics none;
  NodePtr made = syntax::parseProgram(
      cat("let ", kMainSay,
          " (fd : i32) (text : [u8]) (n : usize) : isize\n"
          "  ensures true\n= extern \"write\"\nlet main () : i32 = 0\n"),
      none);
  syntax::preorder(*made, [&](Node &n) {
    n.loc = loc;
    return true;
  });
  NodePtr entry = std::move(made->kids[1]);
  entry->kids[0] = syntax::clone(*main->kids[0]);
  for (const NodePtr &c : main->kids[2]->kids)
    if (c->kind == N::Requires)
      entry->kids[2]->add(syntax::clone(*c));
  NodePtr call = syntax::makeNode(N::Name, loc, kMainResult);
  const Node &params = *main->kids[0];
  if (std::any_of(params.kids.begin(), params.kids.end(),
                  [](const NodePtr &p) { return p->kind == N::Param; })) {
    NodePtr with = syntax::makeNode(N::Apply, loc);
    with->add(std::move(call));
    for (const NodePtr &p : params.kids)
      if (p->kind == N::Param)
        with->add(syntax::makeNode(N::Name, p->loc, p->text));
    call = std::move(with);
  }
  NodePtr status = syntax::makeNode(N::Apply, loc);
  status->add(syntax::makeNode(N::Name, loc, "#status"));
  status->kids[0]->flags = "prelude";
  status->add(std::move(call));
  entry->kids[3] = std::move(status);
  main->text = kMainResult;
  program.kids.insert(program.kids.begin() + at + 1, std::move(entry));
  program.kids.insert(program.kids.begin() + at, std::move(made->kids[0]));
}

bool mentionsSuspends(const Node &program) {
  return std::any_of(
      program.kids.begin(), program.kids.end(), [](const NodePtr &item) {
        if (item->kind != N::Interface)
          return saysSuspends(*item);
        return std::any_of(item->kids.begin(), item->kids.end(),
                           [](const NodePtr &k) { return saysSuspends(*k); });
      });
}

void expandWaits(Node &program, syntax::Diagnostics &diags) {
  Waits(program, diags).run();
}

} // namespace pia::irgen
