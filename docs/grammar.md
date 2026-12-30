# Pia grammar

Status: accepted for milestone M1 ([#2](https://github.com/pia-language/pia-lang/issues/2)), 2026-11-20. The disambiguation rules are recorded in [ADR 0019](adr/0019-grammar-disambiguation.md).

This document is the specification. Two files make it executable:

- [`grammar/pia_lexer.py`](../grammar/pia_lexer.py) is the reference lexer, including the layout rule.
- [`grammar/pia.lark`](../grammar/pia.lark) is the reference phrase grammar, run by Lark's Earley parser.

[`tests/grammar/test_grammar.py`](../tests/grammar/test_grammar.py) parses every `ocaml` code block in [`design.md`](design.md), the cases in `tests/grammar/valid/`, and checks that every case in `tests/grammar/invalid/` is rejected. The C++ front end (M2) must accept and reject the same corpus.

Run the tests with `pip install -r tests/grammar/requirements.txt` and then `python3 tests/grammar/test_grammar.py`. Bazel will wrap this as a `py_test` in M0.

## Notation

The phrase grammar uses EBNF. `x?` is optional, `x*` is zero or more, `x+` is one or more, `( ... )` groups, `|` separates alternatives, and quoted text is a literal token. Names in `UPPER_CASE` are tokens from the lexical grammar.

## Lexical grammar

### Whitespace and comments

Spaces, tabs and newlines separate tokens. There are three kinds of comment ([ADR 0029](adr/0029-comments-as-syntax-and-literate-pia.md)):

| Comment | Spelling | Notes |
| --- | --- | --- |
| Block | `(* ... *)` | Nests, as in OCaml. Because `(*` always opens a comment, the multiplication operator value is written `( * )` with spaces |
| Doc | `(** ... *)` | A block comment that documents the code after it. `(**)` and `(***` are ordinary comments |
| Line | `\` to the end of the line | Backslash is used nowhere else outside strings. `//` and `--` stay free for operators, and `#` for directives |

Comments never change how a program parses, and they do not count for the layout rule. They are not thrown away either.

### Comments in the syntax tree

The parser keeps every comment as a `Comment` node attached to the node it describes, beside that node's children. Each has a style (`line`, `block`, `doc` or `prose`), a place and its text, which is the content without delimiters, trimmed, and with the indentation its later lines share removed. Line comments alone on consecutive lines are one comment.

- A **trailing** comment has code before it on its line and none after it. It goes to the outermost node that ends at the token before it and starts on that line; if none starts on that line, as after `done`, to the innermost node that ends there. A `;`, `,` or `in` before the comment is skipped, so `let m = n + 1 in  \ one more` documents `n + 1`. After a token that leads into what follows (`=`, `->`, `=>`, `<-`, `then`, `else`, `with`, `|` or an opening bracket), a comment leads instead.
- Any other comment is **leading** on the outermost node that starts at the next token, looking past opening brackets. A blank line in between makes it **detached**, like a section heading. Sequences, parameter lists, contract lists and other groups never take a comment; their first member does.
- A comment with no code after it is detached on the program.

`piac --dump-ast --comments` shows where each comment went.

### Literate files

A file whose name ends in `.pia.md`, or any file with `piac --literate`, is Markdown. Only fenced blocks whose info string is `pia` are code; other fences are prose. A code block must close every bracket it opens, and the last one needs its closing fence. Lines and columns are those of the Markdown file.

The prose between two code blocks is one `prose` comment, leading on the first item of the block after it. Prose after the last block is detached on the program.

### Identifiers and keywords

```ebnf
IDENT = ( letter | "_" ) { letter | digit | "_" | "'" } ;
```

A prime (`'`) may follow the first character, as in `x'` and `x''`. Pia has no shadowing ([ADR 0022](adr/0022-metaprogram-hygiene.md)), so primes are the usual way to name a value related to `x`. Nothing else in the language uses `'`: there are no character literals, and type variables are written `<T>`.

Reserved words:

```
let rec meta in type of where if then else match with for spread while do done
requires ensures invariant decreases assert assume forall exists
interface sig module struct end import operator true false
borrowed moved out inout fixed mutable mod handle defer as
```

`step` is a keyword only inside a `for` or `spread` header, between the keyword and `do`. Everywhere else it is an ordinary identifier, so a function can still be called `step`. Likewise `reads` is a keyword only first on a line and before a name, where a spec function's `reads` clause starts.

`costs` is a keyword only before a name and `<=`, where a cost clause starts, `costs iterations <= len xs` ([verifier.md](verifier.md#cost-bounds), [ADR 0062](adr/0062-cost-bounds-in-contracts.md)), so a function can still be called `costs`. Its counters `iterations` and `calls` are names only after `costs` and after `spent`, as in `spent iterations`. `tells` is a keyword only where a contract clause may start and an expression follows, `tells k.raw & 1` ([what a reveal tells](hardware-attacks.md#what-a-reveal-tells), [ADR 0104](adr/0104-hardware-attacks-are-theories.md)). As with `requires`, put the body's `=` on a line of its own, since `tells k = e` on one line is a comparison.

`theory`, `sort` and `axiom` are keywords only right after `let`, when a name follows, and `model` only in `let model m :` ([verifier.md](verifier.md#theories)). `spec` and `lemma` are keywords only right after `let` or `let rec`, when a name follows: `let spec sorted ...` defines a spec function and `let lemma split ...` a lemma ([verifier.md](verifier.md#spec-functions-and-lemmas)). `let spec = 3` binds a value called `spec`. Inside a body, `let spec ref : mutable [u8; 4096] = zeros in ...` binds spec state, and `(spec log : inout [u16; 64])` is a spec parameter, where `spec` is a keyword only when a name and a colon follow it, so `(spec : u8)` is still a parameter called `spec`; likewise `spec seen : [u8; 256]` in a record type is a spec field ([verifier.md](verifier.md#spec-state), ADR 0058).

A lemma's body may be `by lean T`, where `T` is a dotted Lean name: `let lemma sum_nonneg (n : int) : unit requires n >= 0 ensures sum n >= 0 = by lean Proofs.sum_nonneg` is proved by the Lean theorem `Proofs.sum_nonneg` ([verifier.md](verifier.md#spec-functions-and-lemmas), [ADR 0061](adr/0061-lean-proved-facts.md)). A model's body may be `by lean N` too, `let model m : T = by lean N with f = "Real.sin"`, a model given in Lean, with the Lean term of each function or sort it pins. `by` and `lean` mean this only right after a lemma's or a model's `=`; everywhere else they are ordinary identifiers. The reference grammar reads the form as an application.

Names such as `result`, `old`, `dyn`, `concept`, `adapter`, `item`, `ident`, `prec`, `left` and `right` are ordinary identifiers that the prelude or the contract checker gives meaning to.

### Literals

```ebnf
INT    = digits [ suffix ] | "0x" hexdigits [ suffix ] | "0b" bindigits [ suffix ] | "0o" octdigits [ suffix ] ;
FLOAT  = digits "." digits [ exponent ] [ suffix ] | digits exponent [ suffix ] ;
suffix = ( "u" | "i" | "f" ) digits | "usize" | "isize" ;     (* 42u8, 1i64, 0.5f32, 3usize *)
STRING = '"' { char | escape } '"' | 'R"' word "(" { any character } ")" word '"' ;   (* the same word, of 0 to 16 characters, at both ends *)
escape = "\" ( "n" | "t" | "r" | "0" | '"' | "\" | "x" hex hex ) ;   (* any other is an error *)
```

A raw string, `R"re(\d+)re"`, has no escapes and may span lines ([tour](tour.md#raw-string-literals)). `R` is an ordinary name anywhere else.

Digits may be grouped with `'` or `_` (`100'000`, `0xFFFF'FFFF`, `1_000_000`), which mean nothing to the value. A `'` must sit between two digits of the literal's base, as in C++14, so `100'` and `1'_0` are errors. `,` cannot group digits, because it already separates tuple elements and arguments: `f (1,000)` would be ambiguous. A `'` after a name is a prime, as in `x'`, which is part of the name. A float needs a digit after the point, so `0..n` lexes as `0`, `..`, `n`.

### Operators

An operator is a maximal run of `+ - * / < > = | & ^ ~ ! % ?`. A few spellings are reserved by the grammar:

| Token | Meaning |
| --- | --- |
| `=` | Binding, and the equality operator |
| `->` | Function type, match arm |
| `=>` | Function literal |
| `<-` | Assignment |
| `\|` | Variant, match arm, union type, refinement |
| `?` | Passes an error on: `e?` ([ADR 0028](adr/0028-error-propagation-and-cleanup.md)) |

Every other operator gets its precedence from the operator table. The table comes from the `let meta operator` declarations in the prelude ([meta.md](meta.md#operators)) and in the program. Operators not in the table get a level from their first character, as in OCaml.

| Level | Operators | Associativity |
| --- | --- | --- |
| 1 | `==>` `<==>` | right |
| 2 | `\|\|` | right |
| 3 | `&&` | right |
| 4 | `=` `<>` `<` `>` `<=` `>=` `~=` (`≈`) | none |
| 5 | `..` (range) | none |
| 5.5 | `<<` `>>` | left |
| 6 | `+` `-` `+\|` `-\|` `++` | left |
| 6.3 | `\|` (bitwise or, inside brackets or a loop header) | left |
| 6.4 | `^` | left |
| 6.5 | `&` | left |
| 7 | `*` `/` `%` `mod` | left |
| prefix | `-` `~` | |
| | application | left |
| | `.f` `.[i]` `name<...>` | postfix |

The levels match the design's `let meta operator ( + ) : prec 6 left`. A level may have one decimal place, as in `prec 6.5`. A user operator declared at a level above 7 binds tighter than `*` and looser than application.

Unlike C, the bit operators bind tighter than comparisons, so `x & mask = 0` is `(x & mask) = 0`. Because `|` also separates variants and match arms, it is bitwise or only inside parentheses, brackets or braces, and in a loop's header, as in `for x in a | b`, and not directly in a match arm's body there: `| A -> (x | y)` needs its parentheses. `~x` is the builtin `bnot x`. `a ~= e within b`, also spelled `a ≈ e within b`, is the tolerance form of a float against a real: `finite a && to_real a - e <= b && e - to_real a <= b` ([ADR 0038](adr/0038-float-kernels-against-real-theories.md)). `within` is a word only after a `~=`'s real, where it ends that expression, so it is free as a name elsewhere; the bound is an expression above the comparisons, so `&&` after it ends it. Without `within`, `a ~= e` in a function's `ensures` takes the bound derived from its body (src/syntax/Tolerance.cpp). The lexer reads a run of operator characters as one token, so `a&~b` is the operator `&~`; write `a & ~b`.

### Other punctuation

| Token | Spelling | Notes |
| --- | --- | --- |
| `QUOTE_OPEN` | `` `( `` | Quoted syntax, closed by `)` |
| `QIDENT` | `` `name `` | A quoted identifier, e.g. `` `sgemm_4x16 `` |
| `SPLICE_IDENT` | `$name`, `$!name` | Splice a metaprogram value. `$!name` escapes hygiene ([meta.md](meta.md#hygiene)) |
| `SPLICE_OPEN` | `$(` | Splice an expression, closed by `)` |
| `ATTR`, `ATTR_OPEN` | `@name`, `@name(` | Attributes; arguments follow `(` with no space |
| `TARGS_OPEN` | `<` straight after an identifier | Explicit type arguments, see below |
| `LBRACE_ADJ` | `{` straight after an identifier | Range types such as `int{0..255}` |
| `DOT_LBRACKET` | `.[` | Indexing and slicing |
| `QDOT` | `.` followed by whitespace | Ends quantifier binders |
| `DOT` | `.` followed by anything else | Field access and paths |
| `DOTDOT` | `..` | Ranges |
| `HOLE` | `...` | A hole, see below |
| `SEMI`, `SEP` | `;`, `;;` | Sequencing; explicit item separator |

### Adjacency rules

Spacing decides three things.

1. **`name<` opens type arguments.** `sum<i64> xs` and `vec<u8, 16>` instantiate. Less-than must be written with a space: `a < b`. Writing `x<y` is an error that names the rule. Inside the list, `>` closes it, and `>>` closes two lists.
2. **`name{` opens a range type.** `int{0..255}` is a range-refined integer, and `u32{1..}`, a machine type with one side left open, is that type from 1 up. Bare `int`, with no brace straight after it, is the spec-only unbounded integer ([verifier.md](verifier.md#spec-only-int-and-real)). A record literal passed to a function is written with a space, `f { x = 1 }`.
3. **A dot followed by whitespace ends quantifier binders.** In `forall i in 0..n. p i` the dot is `QDOT`. Field access never has a space after the dot.

### Layout rule

Pia is not indentation-sensitive, except in one place. Top-level items start in column 1, and the lexer inserts an item separator (`SEP`) before a token in column 1 when three things hold:

- it is outside every bracket, `sig`/`struct ... end` and `do ... done`
- it can start an item: an identifier, literal, `let`, `interface`, `module`, `import`, `(`, `[`, a quote or a splice
- it is not the first token in the file

So a continuation line is either indented or starts with a token that cannot start an item, such as `=`, `|`, `&&` or `end`. This matches every example in the design: `= for i in 0..n do ... done` in column 1 continues the definition above it, and `tiled_matmul ...` in column 1 starts a new item. `;;` is an explicit separator for anyone who wants to put two items on one line.

Without this rule, a bare top-level metaprogram call would be read as further arguments to the expression that ends the previous item.

## Phrase grammar

### Programs and items

```ebnf
program   = [ ( module_header | item ) { SEP item } ] ;  (* ADR 0039 *)
item      = let_item | meta_operator | interface | module | import | theory | model | file_attr | expr_item ;
expr_item = application ;                         (* a compile-time call that yields items *)
import    = "import" path [ "as" IDENT ] [ "{" IDENT { "," IDENT } "}" ] [ "trusting" ] ;   (* as, { }: ADR 0039; trusting: ADR 0036 *)
path      = IDENT { "." IDENT } ;
```

### Bindings

```ebnf
let_item  = "let" [ "rec" ] [ "meta" ] binder { param } [ ret_annot ] { contract } [ "with" names ] "=" handled ;   (* with: reveal, ADR 0063 *)
let_in    = "let" [ "rec" ] [ "spec" ] binder { param } [ ret_annot ] { contract } "=" handled "in" seq ;
let_pat   = "let" top_pattern "=" handled "in" seq ;   (* takes a value apart, ADR 0112 *)
handled   = seq [ "handle" [ "|" ] arm { "|" arm } ] ;
binder    = IDENT | SPLICE_IDENT ;
param     = IDENT | SPLICE_IDENT
          | "(" [ "spec" ] ( IDENT | SPLICE_IDENT ) ":" annot { contract } ")"
          | "(" ( "(" tpat "," tpat { "," tpat } ")" | "{" pfield { ";" pfield } [ ";" ] "}" ) ":" annot ")"
                     (* taken apart by a pattern, ADR 0112 *)
          | "(" ")" | "(" "..." ")" ;
ret_annot = ":" annot { attribute } | attribute { attribute } ;
contract  = "requires" stmt | "ensures" stmt | "decreases" stmt
          | "reads" stmt     (* a spec function's footprint, ADR 0060 *)
          | "costs" IDENT "<=" stmt     (* a cost bound, ADR 0062 *)
          | "tells" stmt ;              (* what it lets out of a secret, ADR 0104 *)

lambda    = "let" [ captures ] lparam { lparam } [ ":" annot ] { contract } "=>" seq ;
captures  = "[" capture { "," capture } "]" ;
capture   = [ "borrowed" | "inout" | "moved" ] IDENT ;   (* copied, borrowed, referenced or moved *)
lparam    = "(" pattern [ ":" annot ] ")" | "(" ")" ;

meta_operator = "let" "meta" "operator" "(" operator ")"
                [ ":" "prec" ( INT | FLOAT ) ( "left" | "right" | "none" ) ]
                [ "for" type ] "=" seq ;
```

A parameter whose type is a function type may end with contracts, which belong to its innermost arrow and may name the arrow's parameters and `result`: `(f : (x : u8) -> u8 requires x < 255 ensures result > x)`. Only a parameter's annotation takes them; after an item's result type, contracts are the item's own.

`let` followed by `(` is a function literal, a lambda. Like a named function, it may give its result type and contracts before the `=>`, as in `let (x : u8) : u8 requires x < 255 => x + 1` ([ADR 0044](adr/0044-function-values-and-lambdas.md)). `let` followed by a name is a binding. `let` followed by a pattern takes a value apart ([ADR 0112](adr/0112-core-tuples-and-multiple-results.md)): `let q, r = divmod a b in ...`, `let (x, (y : u8)) = t in ...` or `let { at; found } = e in ...`. A pattern there is a name and a comma, a `{`, a binder mode (`moved`, `borrowed`, `inout`), or parentheses that hold a comma or are followed by one, so `let (x) => ...` and `let (x : u8) : u8 => ...` stay function literals. It is the one-arm `match e with | p -> body`, so its pattern must match every value: a literal or a constructor in it is an error that says to use `match`.

A function's result type may name a tuple's elements for its contracts, `: (q : u32, r : u32)`: `ensures r < b` there means `ensures result.1 < b`. The names are not part of the type, which is `(u32, u32)`.

### Annotations and types

```ebnf
annot      = modifiers union_type [ "where" stmt ]
           | arrow_type [ "where" stmt ] ;
modifiers  = [ "borrowed" [ lender ] | "moved" ] [ "in" | "out" | "inout" ] [ "fixed" | "mutable" ] ;
lender     = "(" IDENT ")" ;                      (* borrowed(m), with no space before "(" *)

type       = arrow_type | union_type ;
arrow_type = arrow_dom "->" type ;
arrow_dom  = modifiers union_type | "(" [ "spec" ] IDENT ":" annot ")" ;
union_type = app_type { "|" app_type } ;
app_type   = type_atom { type_arg } ;             (* pair u8 f32, adapter Eq f32 *)
type_arg   = type_atom | INT | "(" expr ")"
           | "(" "borrowed" lender [ "in" | "out" | "inout" ] [ "fixed" | "mutable" ] union_type ")" ;

type_atom  = IDENT
           | "type"                               (* the type of types *)
           | "@level(" INT ")"                    (* a lock's level: spin_mutex t @level(2) *)
           | IDENT "." IDENT { "." IDENT }        (* a theory's sort: Lip.layer *)
           | IDENT { "." IDENT } "<" targ { "," targ } ">" [ "." IDENT ] (* vec<u8, 16>, M.lanes_theory<f32, 4>.vec *)
           | IDENT "{" expr ".." expr "}"         (* int{0..255} *)
           | "[" type "]"                         (* slice, length carried at run time *)
           | "[" type ";" expr "]"                (* array, length known to the prover *)
           | "{" field_decl { ";" field_decl } [ ";" ] "}"
           | "{" IDENT ":" type "|" stmt "}"      (* refinement *)
           | "(" type ")" | "(" ")"
           | "(" tuple_elem "," tuple_elem { "," tuple_elem } ")"   (* a tuple type, ADR 0112 *)
           | SPLICE_IDENT | "$(" expr ")" ;
tuple_elem = [ IDENT ":" ] type ;                 (* a name, in a result type only: (q : u32, r : u32) *)
targ       = type | elem | IDENT "=" elem ;
field_decl = [ "spec" ] IDENT ":" annot { attribute } ;   (* attributes a derive reads; spec: ADR 0058 *)
```

Modifiers come in a fixed order: ownership, then access, then mutability. Each one is optional. Before a function type they belong to its first parameter: `borrowed in [pixel] -> [u8]` takes a borrowed input slice.

`borrowed(m)` in a function's result type names the parameter `m` that the result is borrowed from, as in `let alloc (m : borrowed arena) (n : usize) : result (borrowed(m) out mutable [u8]) OutOfMemory` (#70). It is written with no space before the parenthesis: `borrowed (t)` is `borrowed` before a parenthesised type. Inside a type argument, such as `result`'s, the parenthesised argument carries the modifiers.

A type value is an expression. A `let` whose value names a type, such as `let byte = u8`, `let percent = int{0..100}` or `let bytes = option byte`, is another name for that type, and `type` makes a new one ([ADR 0064](adr/0064-distinct-types.md)). A `let` whose value is a lambda of types, regions or integer values to a type, `let same = let (t : type) => pair t t`, or the same written as a function, `let same (t : type) = pair t t`, names a family of types: `same u8` is `pair u8 u8` ([ADR 0131](adr/0131-type-aliases-with-parameters.md)). A generic type may be written as a function too, `let cell (t : type) = type { v : t }`. So `let length = type u32` is a type distinct from `u32`, and `length 5` and `u32 l` convert between them.

The type value:

```ebnf
type_value = "type" ( variants | type ) { attribute | "where" stmt | "with" app } ;
variants   = "|" ctor { "|" ctor } ;
ctor       = IDENT { attribute } [ "of" app_type ] ;
attribute  = "@" IDENT [ "(" attr_arg { "," attr_arg } ")" ] ;
attr_arg   = stmt | IDENT "=" stmt ;
```

A constructor's payload is one type application. A union or function payload needs parentheses, since `| A of t | B` already means two constructors. A record type written in place, `| Rect of { w : u16; h : u16 }`, is a type of its own named `<variant>_<Ctor>`, here `shape_Rect` ([irgen.md](irgen.md)).

Attributes on a field, `x : i32 @json(name = "x")`, and on a constructor, between its name and `of` or the next `|`, as in `| Rect @json(name = "r") of rect`, are for a derive to read ([meta.md](meta.md#derives)). Attributes after the last constructor's name, when it has no payload, are the type's, so `| A | B @derive(eq)` derives `eq` for the type as it always did.

### Expressions

Constructs that extend as far right as possible sit at the sequence level. The rest are ordered by the operator table.

```ebnf
expr   = seq ;
seq    = stmt [ ";" [ seq ] ] | let_in | match | lambda | "with" names "in" seq ;   (* reveal in one expression, ADR 0063 *)
names  = IDENT { "." IDENT } { "," IDENT { "." IDENT } } ;
elem   = stmt | "let" lparam { lparam } "=>" elem ;     (* list, record and argument elements *)

stmt   = postfix "<-" stmt
       | "if" seq "then" stmt [ "else" stmt ]
       | "for" pattern "in" or_e [ "step" add_e ] { attribute } { loop_annot } "do" handled "done"   (* @place(gpu): a placed sequence, ADR 0068 *)
       | "spread" pattern "in" or_e { attribute } { loop_annot } "do" handled "done"
       | "while" seq { loop_annot } "do" handled "done"
       | quantifier
       | "assert" imp_e | "assume" imp_e
       | "defer" [ "?" ] imp_e
       | type_value
       | sig_value
       | imp_e ;
loop_annot = "invariant" stmt | "decreases" stmt ;

quantifier = ( "forall" | "exists" ) qbinder { qbinder } QDOT stmt ;
qbinder    = IDENT [ ":" type ] | IDENT "in" range_e
           | "(" IDENT ":" type ")" | "(" IDENT "in" range_e ")" ;

imp_e   = or_e [ "==>" ( imp_e | quantifier ) ] ;
or_e    = and_e [ "||" ( or_e | quantifier ) ] ;
and_e   = cmp_e [ "&&" ( and_e | quantifier ) ] ;
cmp_e   = range_e [ cmp_op ( range_e | quantifier ) ] ;
range_e = add_e [ ".." add_e ] ;
add_e   = mul_e { add_op mul_e } ;
mul_e   = unary { mul_op unary } ;
unary   = "-" unary | "~" unary | mode unary | application ;
mode    = "@wrap" | "@trap" | "@saturate" | "@proof"    (* one expression's overflow mode *)
        | "@ordered" ;                                   (* a relaxed load ordered before the rest of its thread *)
application = postfix { postfix } { "?" } ;   (* f x? is (f x)? *)

postfix = atom
        | postfix "." ( IDENT | SPLICE_IDENT )
        | postfix "." INT                         (* t.0, a tuple's element *)
        | postfix ".[" seq "]"                    (* xs.[i], frame.[0 .. w] *)
        | postfix "<" targ { "," targ } ">" ;     (* sum<i64> *)

atom = IDENT | INT | FLOAT | STRING | "true" | "false"
     | IDENT "{" [ add_e ] ".." [ add_e ] "}"        (* a range type as a value: let percent = int{0..100} *)
     | QIDENT | "..."
     | "(" handled ")" | "(" ")" | "(" operator ")"
     | "(" handled "," handled { "," handled } ")"   (* a tuple, ADR 0112 *)
     | "[" [ elem { ";" elem } [ ";" ] ] "]"
     | "[" elem "for" IDENT "<" elem "]"     (* spec comprehension, ADR 0088 *)
     | "{" field_init { ";" field_init } [ ";" ] "}"
     | "{" postfix "with" field_init { ";" field_init } [ ";" ] "}"
     | "`(" quoted ")"
     | SPLICE_IDENT | "$(" seq ")" ;
field_init = IDENT "=" elem ;

quoted = let_item { [ SEP ] let_item }            (* items *)
       | IDENT ":" type                            (* a declaration: `( add : $t -> $t -> $t ) *)
       | seq ;                                     (* an expression *)

match = "match" seq "with" [ "|" ] arm { "|" arm } ;
arm   = top_pattern { ( "requires" | "ensures" ) stmt } "->" seq ;
```

`e?` passes an error on ([ADR 0028](adr/0028-error-propagation-and-cleanup.md)): it applies to the whole application before it, so `read_all m f?` is `(read_all m f)?`, and it binds tighter than every binary operator. `handle` ends the expression before it and attaches to what encloses it: a function body, a `let` value, a parenthesised expression (which is how a `let ... in` scope gets one) or a loop body. Its arms are parsed like a `match`'s. `defer e; rest` registers `e` as cleanup for `rest`, the rest of the sequence it starts; `defer? e; rest` registers cleanup that can fail, `e : result unit c`, whose error joins the scope's own as a `cleanup_error`; `defer` with nothing after it is an error.

### Patterns

```ebnf
pattern      = pattern_core [ "as" IDENT ] ;                          (* NoEntry as e *)
pattern_core = IDENT pattern_atom { pattern_atom } | pattern_atom ;   (* Num n *)
pattern_atom = IDENT | INT | STRING | "true" | "false" | SPLICE_IDENT
             | binder_mode IDENT                                    (* moved buf, ADR 0112 *)
             | "(" pattern ":" type ")" | "(" pattern ")"
             | "(" tpat "," tpat { "," tpat } ")"                  (* a tuple, ADR 0112 *)
             | "{" pfield { ";" pfield } [ ";" ] "}"
             | "[" pattern "]" | "[" pattern ";" pattern "]" ;       (* types *)
tpat         = pattern [ ":" type ] ;
pfield       = IDENT [ "=" pattern ] | binder_mode IDENT ;          (* a last "_" leaves the rest *)
binder_mode  = "moved" | "borrowed" [ "inout" ] | "inout" ;
top_pattern  = pattern { "," pattern } ;                            (* a tuple without parentheses *)
```

A tuple pattern takes a tuple apart element by element, and a record pattern a record field by field; they nest, and a name in either may carry a type, `(q : u32)`. A tuple pattern must have as many elements as the tuple. In a `match`, an element or field may be a literal, which the arm tests, and the last arm must match every value. In a `let` every piece must match every value. A record pattern names every field, or ends with `; _` to leave the rest, as in `{ at; _ }`. A parameter, a lambda's parameter or a `for` may take its value apart with a pattern that matches every value: `let span ((x0, y0) : (u32, u32)) = ...`, `let ((k, v) : (u8, u8)) => k`, `for k, v in pairs do ... done`. The parameter's type is written whole, so signatures and interfaces do not change, and its contracts, or the loop's invariants, may name the pieces. The parameter itself is named after its pieces, `x0_y0`, or by its position, `p0`, when the pattern binds fewer than two names. A binder may carry a mode, as parameters do: `moved x` takes the element out of the value, `borrowed x` refers to it in place, and `inout x` (or `borrowed inout x`) refers to it writably, writing it back after its last use; a plain name copies the element, or takes it out when it cannot be copied. `_` is an ordinary identifier pattern that binds nothing. `p as x` matches `p` and also binds `x` to the whole value, as in a handler arm `| NoEntry as e -> Err (Wrapped e)`.

### Modules and interfaces

```ebnf
interface = "interface" IDENT { attribute } "=" "sig" { sig_item } "end" ;   (* @abi(c), @within(...) *)
sig_item  = "let" binder ":" annot { attribute } { contract } [ "=" seq ]   (* exported symbol; "= v" shows a value *)
          | "let" "meta" binder ":" annot                         (* exported concept, "let meta Ord : concept" *)
          | "let" "spec" binder ":" annot { attribute } { contract }   (* exported spec function, with its definition *)
          | "let" binder "=" type_value                           (* exported type *)
          | "let" binder "=" type                                 (* exported alias, "let byte = u8" (ADR 0064) *)
          | "let" binder "=" "let" lparam { lparam } "=>" type_value   (* exported generic type *)
          | "let" binder "=" "let" lparam { lparam } "=>" type     (* exported alias with parameters (ADR 0131) *)
          | "let" binder lparam { lparam } "=" ( type_value | type )   (* the same, written as a function *)
          | "..." ;
sig_value = "sig" { sig_item | concept_item } "end" ;          (* a concept's body *)
concept_item = "include" type                                  (* "include" is contextual *)
             | "let" "lemma" IDENT { param } { contract } ;   (* a law *)
adapter   = "let" "adapter" IDENT ":" type "=" "struct" { item } "end" ;  (* "adapter" is contextual *)
module    = "module" IDENT [ ":" path { "," path } ] "=" "struct" { item } "end" ;
module_header = "module" path { attribute } [ ":" path { "," path } ] ;  (* a file's first item only *)
theory    = "let" "theory" IDENT "=" ( "sig" { theory_member } "end"   (* ADR 0036 *)
                                      | application ) ;               (* a metaprogram builds it *)
theory_member = "let" "sort" IDENT [ "=" type ]
              | "let" "spec" binder ":" annot { attribute }           (* abstract: no body *)
              | "let" "axiom" IDENT { param } [ ret_annot ] contract { contract }
              | let_item ;
model     = "let" "model" IDENT ":" IDENT "=" "struct" { model_member } "end" ;
model_member = "let" "sort" IDENT "=" type | let_item ;
file_attr = ATTR [ item ] ;                                    (* `@trusted`, on its own line; `@test item` *)
```

A file is one module. Its first item may be a module header, `module Pixels : PixelOps, PixelCodec`, which names the module and the interfaces it claims; the rest of the file is the module's body. A `let` is private unless one of those interfaces lists it, and each item an interface lists is checked against the module, with contracts proved ([ADR 0039](adr/0039-module-and-interface-syntax.md)). A header anywhere but first is an error. `module M : I = struct ... end` is a module nested in a file.

## Disambiguation

The grammar is ambiguous in a few places. Each one is settled by a rule, and each rule has a test in `Disambiguation` in the test file.

1. **Contract predicate before the body.** A definition with contracts reads `let f ... ensures p = body`, and `p` may itself contain `=`. The predicate takes the longest reading: if it can end after a top-level comparison, it does, and the next `=` starts the body. `ensures total g = old (total g) - drained g = step g` therefore ensures `total g = old (total g) - drained g`. If the last predicate has no comparison (`requires sorted xs = body`), there is only one reading. A body that is itself a comparison, after a predicate that is not, needs parentheses. A hand-written parser does this by parsing the predicate greedily and, if no body `=` follows, splitting the last top-level `=` of the final clause. A clause that ends in a quantifier or an `if` is split inside it, since those extend as far right as they can (rule 7): `ensures forall (m : u8). (m <= 255) = ()` has the body `()`. An `=` inside parentheses is never the body's.
2. **Comparisons do not associate.** `a = b = c` is an error. This is what makes rule 1 work.
3. **Layout.** A column-1 token that can start an item starts one. See [Layout rule](#layout-rule).
4. **`name<` is instantiation.** See [Adjacency rules](#adjacency-rules).
5. **Named type arguments.** In `tiled<cell, 256, halo = 1>`, `halo = 1` is a named argument, not a comparison.
6. **Type or value.** Since types are values, `sum<f32, eq_f32>`, `pair u8 f32` and `adapter Numeric (fast f32)` have arguments that could be types or expressions. The parser accepts both readings and Sema decides.
7. **Right-extending constructs.** `let ... in`, `match`, function literals, `if` and quantifiers extend as far right as they can, as in OCaml. Inside a list, record or argument list, a function literal stops at the next `;` or `,`. A nested `match` needs parentheses.
8. **Modifiers before a function type** belong to its first parameter.

## Holes

`...` is a hole. The parser accepts it as an expression, a parameter list, a contract predicate, an interface item or a module body, so sketches like the ones in the design parse. Sema reports every hole as an unfinished definition, so a program with holes never compiles.

## Not yet in the grammar

These are in the design's direction but have no syntax yet. Each will get an ADR when it is needed.

- Guards on match arms (`when`)
- Placement and task-graph syntax beyond `spread` and `@place` (M12)
- Doc comments
