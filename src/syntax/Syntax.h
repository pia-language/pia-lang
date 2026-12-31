// The syntax tree produced by the parser.
//
// It is uniform: every node has a kind, an optional text (a name, a literal
// spelling, an operator), a source location and ordered children. Sema (M4)
// builds its typed AST from this tree. The child layout of each kind is
// listed below; `?` marks an optional child, which is a `None` node when
// absent so positions stay fixed.

#ifndef PIA_SYNTAX_SYNTAX_H
#define PIA_SYNTAX_SYNTAX_H

#include <memory>
#include <optional>
#include <ostream>
#include <string>
#include <string_view>
#include <vector>

#include "syntax/Token.h"

namespace pia::syntax {

// The node kinds and what each holds, aligned by hand for reading: clang-format
// would reflow the table, and does not reach a fixed point on it.
// clang-format off
#define PIA_NODE_KINDS(X)                                                    \
  X(None)                                                                    \
  /* items */                                                                \
  X(Program)       /* item* */                                               \
  X(LetItem)       /* text=name, flags; Params, RetAnnot?, Contracts, body */ \
  X(MetaOperator)  /* text=op; Fixity?, for-type?, body */                   \
  X(Fixity)        /* text="prec level assoc" */                             \
  X(Interface)     /* text=name; Attrs, sig items */                         \
  X(Module)        /* text=name; Paths, item* */                             \
  X(ModuleHeader)  /* text=A.B; Attrs, Paths: the file's module (ADR 0039) */ \
  X(Import)        /* text=path; flags="trusting"; Name[as]?, Name* */      \
  X(ExprItem)      /* expr */                                                \
  X(SigVal)        /* text=name; Annot, Attrs, Contracts, shown value? */   \
  X(SigType)       /* text=name; TypeValue, or Lambda for a generic type */  \
  X(Sig)           /* a signature value: sig items */                        \
  X(SigInclude)    /* text=concept; type arguments */                        \
  X(SigLemma)      /* text=name; Params, Contracts */                        \
  X(SigTheory)     /* text=name; Attrs: `let theory T` (ADR 0088) */         \
  X(ArrayFor)      /* text=index; body, bound: `[e for i < n]` (ADR 0088) */ \
  X(Adapter)       /* text=name; concept type, item* */                      \
  X(Theory)        /* text=name; SortItem|LetItem* (ADR 0036) */            \
  X(SortItem)      /* text=name; abbreviated type? */                        \
  X(SideItem)      /* text=name, flags=many; step Name* (ADR 0144) */        \
  X(Model)         /* text=name; TypeName theory, SortItem|LetItem*|ByLean */\
  X(FileAttr)      /* text=name: `@trusted` for the file; `@test` holds an item */ \
  X(Paths)         /* Path* */                                               \
  X(Path)          /* text=A.B.C */                                          \
  /* bindings */                                                             \
  X(Params)        /* Param* */                                              \
  X(Param)         /* text=name; Annot? */                                   \
  X(ParamUnit)                                                               \
  X(ParamHole)                                                               \
  X(RetAnnot)      /* Annot?, Attrs */                                       \
  X(Contracts)     /* Requires|Ensures|Decreases|Costs|Tells* */             \
  X(Requires)      /* predicate */                                           \
  X(Ensures)       /* predicate */                                           \
  X(Reads)         /* footprint: `xs.[lo .. hi]` (ADR 0060) */               \
  X(Decreases)     /* measure */                                             \
  X(Costs)         /* text=counter; bound: `costs c <= e` (ADR 0062) */      \
  X(Tells)         /* value: `tells e` (ADR 0104) */                         \
  X(Invariant)     /* predicate */                                           \
  X(Attrs)         /* Attribute* */                                          \
  X(Attribute)     /* text=name; args */                                     \
  X(NamedArg)      /* text=name; value */                                    \
  /* annotations and types */                                                \
  X(Annot)         /* Modifiers, type, where-predicate? */                   \
  X(Modifiers)     /* "borrowed in mutable"; Name? = lender of borrowed(m) */\
  X(TypeName)      /* text=name */                                           \
  X(TypeKind)      /* the type of types */                                   \
  X(TypeInst)      /* text=name; type arguments */                           \
  X(RangeType)     /* text=name; lo, hi; flags: u32 for u32{1..} */          \
  X(SliceType)     /* element */                                             \
  X(ArrayType)     /* element, length */                                     \
  X(RecordType)    /* FieldDecl* */                                          \
  X(FieldDecl)     /* text=name; Annot */                                    \
  X(RefinementType) /* text=name; type, predicate */                         \
  X(UnitType)                                                                \
  X(UnionType)     /* type* */                                               \
  X(ArrowType)     /* Domain, result, Contracts? (innermost, ADR 0044) */    \
  X(Domain)        /* text=parameter name or empty; Modifiers, type, where? */ \
  X(TypeApp)       /* head, argument* */                                     \
  X(TypeValue)     /* body, Attrs, where-predicate?, with-theory? */         \
  X(Variants)      /* Ctor* */                                               \
  X(Ctor)          /* text=name; payload? */                                 \
  /* expressions */                                                          \
  X(Name)          /* text=name */                                           \
  X(IntLit) X(FloatLit) X(StringLit) X(BoolLit) /* text=spelling */          \
  X(QuotedIdent)   /* text=name */                                           \
  X(Hole)                                                                    \
  X(Unit)                                                                    \
  X(OperatorValue) /* text=op */                                             \
  X(ListLit)       /* element* */                                            \
  X(RecordLit)     /* FieldInit* */                                          \
  X(RecordUpdate)  /* base, FieldInit* */                                    \
  X(FieldInit)     /* text=name; value */                                    \
  X(Quote)         /* quoted items, QuotedDecl or expression */              \
  X(QuotedDecl)    /* text=name; type */                                     \
  X(Splice)        /* text=name, or one expression child */                  \
  X(Apply)         /* function, argument+ */                                 \
  X(Field)         /* text=field (or $name); object */                       \
  X(Index)         /* object, index */                                       \
  X(Instantiate)   /* function, type argument+ */                            \
  X(Binary)        /* text=op; lhs, rhs */                                   \
  X(Neg)           /* operand */                                             \
  X(Range)         /* lo, hi */                                              \
  X(Assign)        /* place, value */                                        \
  X(If)            /* cond, then, else? */                                   \
  X(For)           /* pattern, iterable, step?, LoopAnnots, body */          \
  X(Spread)        /* pattern, iterable, Attrs, LoopAnnots, body */          \
  X(While)         /* cond, LoopAnnots, body */                              \
  X(Reading)       /* Name, body: `read x do e done` (ADR 0141) */          \
  X(LoopAnnots)    /* Invariant|Decreases* */                                \
  X(Quantifier)    /* text=forall|exists; Binder+, body */                   \
  X(Binder)        /* text=name; type? (typed) */                            \
  X(RangeBinder)   /* text=name; range */                                    \
  X(Assert) X(Assume) /* predicate */                                        \
  X(ByLean)        /* text=Lean theorem: a lemma's body `by lean N` (ADR 0061) */ \
  X(Reveal)        /* Name+, then the body (none in a clause): ADR 0063 */   \
  X(Try)           /* operand: `e?` (ADR 0028) */                            \
  X(Handle)        /* body, Arm+: `body handle | p -> e ...` (ADR 0028) */   \
  X(Defer)         /* cleanup: `defer e`, first part of a Sequence */        \
  X(Yield)         /* value: `yield e` in a generator's own body (#77) */    \
  X(Cleanup)       /* value, cleanup+: IRGen only, an exit running cleanup */ \
  X(Sequence)      /* stmt, stmt (right-nested) */                           \
  X(LetIn)         /* text=name, flags; Params, RetAnnot?, Contracts, value, body */ \
  X(Lambda)        /* Captures?, LParam+, RetAnnot?, Contracts?, body */     \
  X(Captures)      /* Capture+: `[lo, borrowed keys, inout n]` (ADR 0044) */ \
  X(Capture)       /* text=name; flags="" (copied), "borrowed" or "inout" */ \
  X(LParam)        /* pattern, Annot? */                                     \
  X(Match)         /* scrutinee, Arm+ */                                     \
  X(Arm)           /* pattern, body, Contracts? */                            \
  /* patterns */                                                             \
  X(PVar)          /* text=name */                                           \
  X(PLit)          /* text=spelling */                                       \
  X(PCtor)         /* text=ctor; pattern+ */                                 \
  X(PTyped)        /* pattern, type */                                       \
  X(PAs)           /* text=name; pattern */                                  \
  X(PSlice)        /* element pattern: `[e]` */                              \
  X(PArray)        /* element pattern, length pattern: `[e; n]` */           \
  X(PRecord)       /* PField* */                                             \
  X(PField)        /* text=field; pattern? */                                \
  X(PSplice)       /* text=name */                                           \
  /* comments, kept beside a node's children, never among them */            \
  X(Comment)       /* text=content; flags="<style> <place>" (ADR 0029) */
// clang-format on

enum class NodeKind : uint8_t {
#define PIA_NODE_ENUM(name) name,
  PIA_NODE_KINDS(PIA_NODE_ENUM)
#undef PIA_NODE_ENUM
};

// The value of a string literal from its spelling, quotes included: the bytes
// between the quotes, with each escape decoded. An escape that Pia does not
// have stands for its own character, once badEscape has reported it.
std::string stringValue(std::string_view spelling);

// A string literal's spelling, quotes included, whose value is `bytes`.
std::string stringSpelling(std::string_view bytes);

// The spelling with escapes of a string literal's token, which a raw one,
// `R"re(...)re"`, does not have. A line end in a raw one is `\n`, however the
// file writes it. So the parser is the last to know that a literal was raw.
std::string escapedSpelling(std::string_view token);

// Where in a string literal's spelling its first unknown escape starts, or
// npos. The escapes are \n, \t, \r, \0, \", \\ and \x with two hex digits.
size_t badEscape(std::string_view spelling);

const char *nodeKindName(NodeKind kind);

struct Node;
using NodePtr = std::unique_ptr<Node>;

struct Node {
  NodeKind kind = NodeKind::None;
  // Which node of the program this is, or is a copy of: numbered from 1 by
  // numberNodes, and 0 for a node made since. A mark, not syntax, so it is
  // set through a const program.
  mutable unsigned id = 0;
  std::string text;
  // LetItem/LetIn: "rec", "meta" or "rec meta". Name: "prelude" or
  // "toplevel" when a quote made it (docs/meta.md, "Hygiene").
  std::string flags;
  SourceLoc loc;
  std::vector<NodePtr> kids;
  // The comments attached to this node, in source order (ADR 0029). They
  // are Comment nodes, and no pass but the meta engine looks at them.
  std::vector<NodePtr> comments;

  Node() = default;
  Node(Node &&) = default;
  Node &operator=(Node &&) = default;
  // Frees the subtree with its own stack: a chain of operators is one node
  // deeper per link, and freeing it by recursion overflowed the stack
  // (#642).
  ~Node();

  Node *add(NodePtr kid) {
    kids.push_back(std::move(kid));
    return kids.back().get();
  }
};

// The flag of a parameter whose function is taken by reference although its
// type does not say so: one that the function's `@lower` splices (#2187).
inline constexpr const char *kByReference = "by_reference";

// Calls `visit` on `root` and on each node under it, a parent before its
// children and children in order, with an explicit stack rather than a
// recursion, so a chain of thousands of operators, one node deeper per
// link, cannot overflow the stack (#642). `visit` returns whether to go on
// into the node's children, which it may change first.
template <typename NodeT, typename Visit>
void preorder(NodeT &root, Visit &&visit) {
  std::vector<NodeT *> todo{&root};
  while (!todo.empty()) {
    NodeT &n = *todo.back();
    todo.pop_back();
    if (!visit(n))
      continue;
    for (auto k = n.kids.rbegin(); k != n.kids.rend(); ++k)
      if (*k)
        todo.push_back(k->get());
  }
}

// Numbers `root` and the nodes under it from 1. clone keeps a node's number.
void numberNodes(const Node &root);

// Whether `pred` holds for `root` or a node under it, found with preorder.
template <typename Pred> bool containsNode(const Node &root, Pred &&pred) {
  bool found = false;
  preorder(root, [&](const Node &n) {
    if (found)
      return false;
    found = pred(n);
    return !found;
  });
  return found;
}

NodePtr makeNode(NodeKind kind, SourceLoc loc, std::string text = "");

// Whether `name` is a function the compiler itself defines, such as `len`,
// which no program may define again.
bool isCoreBuiltin(std::string_view name);

// Whether `name` is a type the compiler itself defines, such as `u8`.
bool isBuiltinTypeName(std::string_view name);

// A deep copy of `node`.
NodePtr clone(const Node &node);

// Renames the names `root` binds itself (match patterns, quantifier
// binders, `let ... in`) to `name#tag`, and their uses with them, so the
// expression can be copied into a function whose own locals may share
// those names (#1306). A name with a `#` is always fresh (ADR 0022).
void renameBindersApart(Node &root, const std::string &tag);

// Whether a top-level `let` defines a concept (ADR 0034):
// `let meta C (t : type) : concept = sig ... end`.
bool isConceptItem(const Node &item);

// Whether an interface's `let f : ... @inline` asks for its definition to
// be exported, so importers expand the view it returns (ADR 0105, views
// as boxes).
bool sigInline(const Node &sig);

// Whether a top-level `let meta` is a type-level metaprogram (ADR 0035):
// its parameters are all types and it returns a type or a bool, as in
// `let meta widen (t : type) : type = ...`. Such metaprograms outlive
// expansion, since types and `where` predicates call them.
bool isTypeLevelMetaItem(const Node &item);

// The least and greatest values of the machine integer type `name`, such as
// "0" and "255" for u8, in decimal; none for any other name.
struct MachineBounds {
  std::string lo, hi;
};
std::optional<MachineBounds> machineBounds(const std::string &name);

// Writes the tree as an indented S-expression, one node per line. This is the
// `piac --dump-ast` format that the golden tests compare. With `comments`,
// each node's comments come first among its children (`--comments`).
void dump(std::ostream &os, const Node &node, bool comments = false);

// A term as Pia writes it, for a report: `Stack.depth (Stack.push s 3)`.
// What it has no short form for, such as a `match`, shows as `...`.
std::string show(const Node &e);

}  // namespace pia::syntax

#endif  // PIA_SYNTAX_SYNTAX_H
