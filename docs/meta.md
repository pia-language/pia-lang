# Metaprograms

Status: implemented in M7 ([#8](https://github.com/pia-language/pia-lang/issues/8)). Decisions: [ADR 0007](adr/0007-metaprogramming-fixed-point-expansion.md) and [ADR 0008](adr/0008-operators-via-metaprograms.md).

A metaprogram is a `let meta` function that runs at compile time. It takes and returns values, and syntax is one kind of value. `src/meta` holds the engine: a tree-walking interpreter (`Interpreter.cpp`) and the expansion loop (`Expand.cpp`). Expansion runs after parsing and before Sema, so everything a metaprogram produces is type checked and proved like hand-written code.

`piac --dump-expanded file.pia` prints the syntax tree after expansion. `--dump-ast` still prints it as parsed.

## Operators

Pia has no built-in infix operators. Each one is a `let meta operator` declaration that gives a symbol its fixity and expands it to a call of a core builtin:

```ocaml
let meta operator ( + ) : prec 6 left = let (a) (b) => `( add $a $b )
```

The standard operators live in the prelude ([`src/syntax/Prelude.cpp`](../src/syntax/Prelude.cpp)), which every program imports:

| Level | Operators | Associativity | Builtins |
| --- | --- | --- | --- |
| 1 | `==>` `<==>` | right | `implies` `iff` |
| 2 | `\|\|` | right | `or` |
| 3 | `&&` | right | `and` |
| 4 | `=` `<>` `<` `>` `<=` `>=` | none | `eq` `ne` `lt` `gt` `le` `ge` |
| 5.5 | `<<` `>>` | left | `shl` `shr` |
| 6 | `+` `-` `+\|` `-\|` `++` | left | `add` `sub` `add_sat` `sub_sat` `join_literals` |
| 6.3 | `\|` | left | `bor` |
| 6.4 | `^` | left | `bxor` |
| 6.5 | `&` | left | `band` |
| 7 | `*` `/` `%` `mod` | left | `mul` `div` `rem` `rem` |

Prefix `~x` is built into the parser, like `-x`, and stands for `bnot x`. `|` is bitwise or only inside brackets ([grammar.md](grammar.md#operators)).

The parser reads the fixities from these declarations. A program can declare its own operators, or redeclare a prelude one. When it does, `parseProgram` parses the program again with the new table. An operator nobody declares still parses, with a level from its first character ([grammar.md](grammar.md#operators)), and expansion then reports it as undeclared.

```ocaml
let meta operator ( ** ) : prec 8 right = let (a) (b) => `( pow $a $b )
let pow (a : u8) (b : u8) : u8 = ...
let times : u16 = 2 * 3 ** 1        (* 2 * (3 ** 1) *)
```

Expansion replaces each binary node with the operator's result, innermost first. The new call takes the location of the operator token, so diagnostics and proof reports point where they did before. The builtins can also be called by name, as in `add_sat x y`. IRGen lowers a builtin call exactly like the operator it stands for ([irgen.md](irgen.md#integers)).

`-x` is still built in. Operators declared for a type (`let meta operator ( + ) for vec<T, k>`) are not supported yet.

## The interpreter

Values are integers (128-bit, so every bound of every Pia integer type fits, `u64`'s included; arithmetic that leaves that range is an error, not a wrap), bools, strings, syntax, lists, functions and unit. A metaprogram can use literals, names, application (curried, with partial application), `let ... in` (a local function may recurse), lambdas, `if`, `;`, list literals, quotes, and `+ - * / % mod < > <= >= = <> && ||` on its own values. Inside a metaprogram these operators act on its values directly. They are not expanded. `=` and `<>` compare two pieces of syntax as code, so two trees are equal when they have the same kinds, names and literals, wherever they were written.

The names of these builtins are not reserved. In a call the program writes, `small place`, a name is the program's own item first, so a function called `place` can be passed to a metaprogram (`tests/meta/builtin_item_names.pia`). In a metaprogram's body it is the builtin.

| Builtin | Meaning |
| --- | --- |
| `map f xs` | apply `f` to each element |
| `fold f init xs` | `f (... (f init x0) ...) xn` |
| `length xs` | the number of elements |
| `fields t` | the field names of the record type item `t`, or of the record type it names, as strings |
| `name t` | the name of an item or a name, as a string; also of a theory, a model, a concept, a sort, a record's field, a constructor, a pattern's variable, a parameter, an arrow type's named domain, an axiom and a concept's member |
| `concat a b` | two strings joined (an integer counts as its digits), or two lists |
| `param name type` | a parameter `(name : type)`, for a quote's parameter list; `type` is a type's name or its syntax |
| `nth xs i` | the element at index `i`, counting from 0; outside the list is an error |
| `zip xs ys` | the pairs `[x; y]` of two lists of one length; different lengths are an error |
| `range n` | `[0; 1; ...; n - 1]` |
| `reverse xs` | the elements in the opposite order |
| `filter p xs` | the elements for which `p` returns `true` |
| `product xss` | every list that takes one element from each list of `xss`, the first varying slowest |

Each expansion has a fuel budget of a million steps. Running out is an error.

### What metaprograms cost

`piac --meta-stats` prints what each metaprogram spent during expansion to stderr ([ADR 0097](adr/0097-metaprograms-call-proved-library-code.md), section 7), first a line of totals and then a line per metaprogram, the one with the most steps first:

```
meta-stats: metaprograms=3 runs=4 steps=135 max_run_steps=90 interp_ms=0.143 compiled_calls=0 compiled_ms=0.000 compile_ms=0.000 compiled_functions=0 cached=0
meta-stats-meta: count runs=1 calls=12 steps=114 max_run_steps=44 ms=0.103 compiled_calls=0 compiled_ms=0.000 compile_ms=0.000
meta-stats-meta: twice runs=1 calls=1 steps=7 max_run_steps=89 ms=0.051 compiled_calls=0 compiled_ms=0.000 compile_ms=0.000
meta-stats-meta: konst runs=2 calls=2 steps=2 max_run_steps=90 ms=0.032 compiled_calls=0 compiled_ms=0.000 compile_ms=0.000
```

That is `tests/meta/meta_stats.pia`, where `count` recurses, `twice` calls it twice and `konst` makes an item of the result.

`runs` counts the expansions a metaprogram started (a derive, a top-level call, a theory builder, a lowering or a tactic), and `calls` every time it was applied, from an expansion or from another metaprogram. `steps` are those of its own body, not of the metaprograms it called, and `max_run_steps` is the most steps its expansion had taken when one of its runs ended, every metaprogram and argument in it included: how close it came to the budget of a million. A metaprogram only ever called by others shows 0 there. `ms` is the time from entering it to leaving it, counted once however deeply it recurses. The totals line's `interp_ms` is the time of all runs. A step takes about half a microsecond, so a run that uses the whole budget takes about half a second. Lists are the only collection, so membership is a linear `fold`: removing duplicates from `range 600` that way takes 908,115 steps, most of the budget. The `compiled_` and `compile_` fields count the calls a metaprogram makes of proved functions ([Compile-time calls](#compile-time-calls)), and the totals line's `compiled_functions` and `cached` the functions compiled for them and how many of those the compiled-code cache had. The lines are printed even when expansion fails, so a metaprogram that ran out of steps shows `max_run_steps=1000001`. `tests/meta/meta_stats.pia` checks the counts.

## Type-level metaprograms

A `let meta` whose parameters are types, or types and `usize` values, and that returns a `type`, a `bool` or a `usize` is type-level ([ADR 0035](adr/0035-substitution-failure-and-total-constraints.md)). It stays in the program after expansion, because types and `where` predicates call it while the compiler checks types ([irgen.md](irgen.md#functions)):

```ocaml
let meta widen (t : type) : type =
  if t = u8 then u16 else if t = u16 then u32 else if t = u32 then u64
  else fail (concat "no integer type is wider than " (name t))

let meta small (t : type) : bool = size_of t <= 2

let add_wide (t : type where small t) (a : t) (b : t) : widen t = a + b
```

There, types are values. A type's name, such as `u8` or `pixel`, denotes the type, `=` and `<>` compare types, and `name t` spells one as Pia does (`u8`, `option<u8>`, `[u8]`).

| Builtin | Meaning |
| --- | --- |
| `size_of t` | the bytes a value of `t` takes: an integer the smallest of 1, 2, 4 or 8 that holds its range, a float its width (4 or 8), a bool 1, an array its elements', a record the sum of its fields'; a slice has no fixed size, which is an error |
| `type_kind t` | `"int"`, `"float"`, `"bool"`, `"unit"`, `"array"`, `"slice"`, `"record"` or `"variant"` |
| `element t` | an array's or a slice's element type |
| `field_types t` | a record's field types, or a variant's payload types, as a list |
| `type_args t` | a generic instance's type arguments, as a list (empty for any other type) |
| `type_named s` | the type named `s`, as `Pia.Text.Json.Derive`'s `json_errors` names the error type a derive defined |
| `eq ne lt gt le ge add sub mul div rem and or implies iff` | the core builtins that a `where` predicate's operators expand to |
| `target_value s` | what the model of the target being compiled for gives the `Target` spec named `s`, such as `target_value "vector_bits"`: 128 on arm64, 256 on x86-64-v3 ([ADR 0087](adr/0087-simd-vectors-as-a-library-type.md), [ADR 0049](adr/0049-targets-are-theories.md)); in a metaprogram, a type or a constraint of a program piac compiles or the REPL runs (there the target is the host), and an error in the language server, which has no target |

`match` takes a type too, which reads better than a cascade of `if`s:

```ocaml
let meta widen (t : type) : type =
  match t with
  | u8 ensures size_of result = 2 -> u16
  | u16 -> u32
  | u32 -> u64
  | _ -> fail (concat "no integer type is wider than " (name t))

let meta small (t : type) : bool =
  match t with
  | int -> size_of t <= 2
  | [e; n] requires n > 0 -> n <= 16 && small e
  | option e -> small e
  | _ -> false
```

- A type's name matches that type, and `int` every integer type. `[e]` matches a slice and `[e; n]` an array, binding the element type and the length. A generic's name applied to patterns, as in `option e`, matches its instances, binding their type arguments. `record fs` and `variant cs` bind the list of field or payload types. Any other name binds the whole type, and `p as x` binds it as well as matching `p`.
- Types are an open set, so a match on a type must end with a catch-all.
- An arm's `requires` is not a guard: if a type reaches the arm and it does not hold, that is an error (or, during overload resolution, the candidate's reason). An arm's `ensures` is checked of the arm's value, `result`, when the arm is taken.
- The same arm contracts work on a value `match` in ordinary code, where they are proof goals ([irgen.md](irgen.md#variants)).

### Matching code

`match` takes code too. A quote is a pattern: `` `( ... ) `` matches code of that shape, `$x` binds the code in its place, `$_` matches anything there, and `$!x` matches the plain name `x`. So an identity is one arm: a DSL can drop a sort of what is already sorted, or a negation of a negation, and a regular expression library can simplify its terms step by step as they expand.

```ocaml
let meta operator ( |? ) : prec 5 left =
  let (a) (b) =>
    match a with
    | `( $x * 1 ) -> x                  (* x * 1 is x *)
    | `( -(-$x) ) -> x                  (* negating twice undoes itself *)
    | `( $xs.[$_] ) -> `( $xs.[$b] )    (* the same buffer at index b *)
    | _ -> a
```

- An operator in a pattern is expanded as the code it meets was: by the time a metaprogram sees `x * 1`, it is `mul x 1`, and `` `( $x * 1 ) `` matches that, as does `` `( mul $x 1 ) ``. That holds for a program's own operators too.
- A name matches the same name, whatever expansion has marked it as (a core builtin or a top-level definition). The pattern is the quote as written, so its binders are not renamed: `` `( let t = $e in $_ ) `` matches a `let` that binds `t`.
- A splice in a pattern binds a name: `$x` or `$_`, not `$(expression)`. Each `$x` binds the code it meets, even if the name appears twice; compare the two with `=` in the arm when they must be the same.
- There are no guards. Test in the arm, with `if`, and fall through by giving back the input.

tests/meta/syntax_match.pia has these arms and what they expand to.

A type-level metaprogram that returns a `usize` gives a type its value argument, and one that returns a `bool` may constrain a generic type's arguments in its `where`. That constraint is checked where an instance of the type is formed, for the target being compiled for, and the prover never sees it. So the width of a block of native vector lanes depends on the target, and a block wider than the target's vectors is a type error where it is used. A metaprogram that writes code may read the target the same way while it expands, as `tiled_matmul_simd` sizes its tile by `target_value "vector_bits" / 32` ([tests/codegen/target_meta.pia](../tests/codegen/target_meta.pia)); what it writes is then code for that target only.

<!-- untested: its result depends on the target; tests/verify/target_queries.pia proves it on arm64 and x86, and tests/irgen/target_query_errors.pia has the errors -->
```ocaml
let meta bits (t : type) : usize = 8 * size_of t
let meta lanes (t : type) : usize = target_value "vector_bits" / bits t
let meta fits (t : type) (k : usize) : bool =
  k > 0 && k * bits t <= target_value "vector_bits"

let block = let (t : type) (k : usize) => type { cells : [t; k] } where fits t k

(* 4 cells on arm64, 8 on x86. *)
let last (b : block f32 (lanes f32)) : f32 = b.cells.[len b.cells - 1]
```

A metaprogram that runs during expansion has no type values: a type's name there is an unknown name, as before.

A type-level metaprogram that a type or a constraint uses must terminate, so that which overloads a call can choose never depends on the step budget. The compiler checks this where it is defined, and an error is reported only where one that may not terminate is used:

- it may call the builtins, except `listing` and `redefine`, and other type-level metaprograms that terminate;
- a recursive call must be on a component of a type parameter, in one parameter position that all its recursive calls share: `element t`, an element of `field_types t` or `type_args t` that `map` or `fold` hands to a lambda, a name that a `match` on `t` binds below its top (`e` in `[e]` or `option e`), or a component of one of those. Types are finite trees, so this always ends;
- local functions may not recurse, it may refer to itself only by calling itself, and a cycle of metaprograms calling each other is rejected (it would need a measure they all decrease, which is not supported yet).

```ocaml
let meta plain (t : type) : bool =
  if type_kind t = "int" || type_kind t = "bool" then true
  else if type_kind t = "array" then plain (element t)
  else if type_kind t = "record" then
    fold (let (ok) (f) => ok && plain f) true (field_types t)
  else false
```

Running out of steps in such a metaprogram is an internal compiler error.

## Quotes and splices

`` `( ... ) `` builds syntax: an expression, one item, or several items. Inside a quote:

- `$x` splices the value of `x`. Syntax is copied in. A string becomes a name, or a type name in a type position such as `(a : $t)`. A type item in a type position becomes its name. An integer becomes a literal, and a bool becomes `true` or `false`.
- `$(e)` splices the value of the expression `e`.
- `$x` in a binder or field position (`let $n`, `a.$f`, a quantifier's `exists ($n : t)`) splices a string, or the name of an item, as that name.
- `$ps` alone in a parameter list, as in `let lemma $n $ps : unit = ()`, splices a list of parameters made by `param`, so a metaprogram can make a function with as many parameters as it needs. The prelude's `litmus` uses it for a test's registers.
- `[ $xs ]` splices a list's elements into a list literal, `{ $fs }` a list of `[name; value]` pairs into a record literal's fields, `type { $fs }` a list of `[name; type]` pairs into a record type's, `| $c of t` a string as a constructor's name, `type | $cs` a list of names and `[name; type]` pairs as a variant's constructors, and `| $c x -> ...` one as the constructor a pattern matches, so a derive can write bytes it computed, build a value of the type it was given, declare the records it needs, make an error set with one constructor per field it found, and name and match its own constructors (`tests/meta/list_splices.pia`). A nullary constructor in a quoted pattern is written `$!None`, since a bare name there is a variable that hygiene renames. `with $f` after a quoted function's contracts reveals the opaque spec function a metaprogram named, so a derive can keep the spec functions it writes opaque and reveal each only where it is proved (`tests/meta/reveal_splice.pia`).

The code a quote builds takes the location of the expansion site: the operator, the `@derive` attribute, or the top-level call. Spliced code keeps its own locations.

## Hygiene

The rules are [ADR 0022](adr/0022-metaprogram-hygiene.md). Pia has no shadowing: a binding written in the source may not reuse the name of a local in scope, a function, a type or a core builtin. So an unqualified name always means its one visible binding. On top of that, hygiene keeps a quote from capturing, or being captured by, names at the expansion site:

- **Names a quote binds are renamed.** A `let ... in`, a parameter, a lambda or loop variable, or a quantifier binder inside a quote gets a fresh name such as `t#1`, so code spliced into its scope still sees the caller's `t`. The names of quoted top-level items are not renamed, since they are meant to be used.
- **Free names refer to the definition site.** A free name in a quote is marked `[prelude]` when it is a core builtin, and `[toplevel]` otherwise. IRGen resolves a `[prelude]` name to the builtin and a `[toplevel]` name to a top-level function, never to a local. With modules (M8), these become module-qualified paths such as `prelude.add`.
- **Operators and derives for a type will use argument-dependent lookup.** They are found in the module that defines the type and in adapter modules the program imports. Two candidates are an ambiguity error. This arrives with modules.
- **`$!name` opts out.** It stands for the plain name `name`, bound or resolved where the code lands. `derive_eq` uses it for the parameters `a` and `b`, which two separate quotes share:

```ocaml
let meta derive_eq (t : type_decl) : item =
  let n = concat "eq_" (name t) in
  let c = fold_and (map (let (f) => `( $!a.$f = $!b.$f )) (fields t)) in
  `( let $n ($!a : $t) ($!b : $t) : bool ensures $!result <==> $c = $c )
```

## Theory-building metaprograms

`let theory T = gen args` runs the metaprogram `gen` ([ADR 0036](adr/0036-library-theories.md), step 5). It returns a list of items: exactly one `let theory ... = sig ... end`, under any name, and any number of models of it (`let model m : ... = struct ... end`) and other items. The theory is named `T`, and the models are models of `T`.

```ocaml
let conn_state = type | Closed | Open | Draining

let theory Conn = machine "conn" conn_state Closed
  [ edge Closed "connect" Open
  ; edge Open "send" Open
  ; edge Open "shutdown" Draining
  ; edge Draining "close" Closed ]
```

- **Total and pure.** What the metaprogram returns becomes hypotheses of proofs, so it must terminate and read nothing of the program, by the rules for type-level metaprograms ([ADR 0035](adr/0035-substitution-failure-and-total-constraints.md), `src/meta/Totality.cpp`). It may not recurse except on a component of a parameter, may not call `listing` or `redefine`, and the same holds for the metaprograms it calls. A violation is an error at the `let theory` that says why.
- **Arguments.** In a top-level call, the name of one of the program's items stands for that item, and a variant's constructor stands for its name. So `conn_state` above is the type item and `Closed` is the name `Closed`.
- **Quotes of theories.** A quote can hold `let theory`, `let model` and theory members (`let sort`, an abstract `let spec f : ...`, `let axiom`). In a theory's or a model's body, `$xs` splices a list of members. `let sort $s`, `let spec $f` and `let axiom $n` splice names.
- **Hygiene.** The members' names are kept, since they are meant to be used. Their parameters and binders are renamed as in any quote ([Hygiene](#hygiene)).
- **One theory per argument tuple.** A second `let theory U = gen args` with the same call, written the same way, does not build again: `U` is another name for the first theory, so `U.x` is `T.x`.

The prelude's `machine` builds a state machine's theory and its model from a table of `edge`s ([theories.md](theories.md#state-machines)). It is written in Pia with `map` and `fold`, so it is total.

The prelude's `litmus` is a top-level call that builds a lemma from a litmus test, a small concurrent program given as data: threads of `write`, `read`, `store`, `load`, `swap`, `fetch_add` and `barrier` events, and an outcome of `is` and `final` conditions ([theories.md](theories.md#the-memory-model-rc11)). It writes the test's RC11 consistency as boolean matrices over its events, so the lemma is a finite query.

## Lowerings

`@lower(gen args)` on a function runs the metaprogram `gen`, which returns a string of MLIR, and the string becomes the function's lowering, as if `@lower("...")` were written ([ADR 0065](adr/0065-lowerings-written-in-pia.md), [codegen.md](codegen.md#lowerings-written-in-pia)). Among the arguments, the function's parameters stand for themselves, as names, so `concat "$" (name a)` splices the parameter `a`. There are no type values during expansion, so a shape or an element type is passed as an integer or a string (tests/codegen/lower_meta.pia).

## Tactics

`@by(t args)` on a lemma runs the metaprogram `t`, a tactic, on the lemma's goal ([ADR 0036](adr/0036-library-theories.md), step 6). The tactic gets the goal first, then the arguments. Among the arguments, the lemma's parameters stand for themselves, as names. It returns a list of proof steps, which go before the lemma's body, and the verifier proves them like any others ([verifier.md](verifier.md#solver-strategies-and-tactics)). So a tactic can make a proof possible, or faster, but not wrong.

```ocaml
let meta induction (g : syntax) (on : syntax) : list =
  let args = map (let (p) => if p = name on then `( $on - 1 ) else p) (params g) in
  [ `( if $on > 0 then $(make_call (name g) args) ) ]

let spec count (xs : [u8]) (n : usize) (v : u8) : usize
  requires n <= len xs
  ensures result <= n
  decreases n
= if n = 0 then 0 else count xs (n - 1) v + (if xs.[n - 1] = v then 1 else 0)

let lemma split_count (xs : [u8]) (n : usize) (v : u8) (w : u8) : unit @by(induction n)
  requires n <= len xs && v <> w
  ensures count xs n v + count xs n w <= n
  decreases n
= ()
```

The goal is the lemma, as written, before its operators expand:

| Builtin | Meaning |
| --- | --- |
| `hypotheses g` | the goal's `requires` clauses, as a list of syntax |
| `conclusion g` | its `ensures` clauses, joined by `&&` (`true` when there are none) |
| `params g` | its parameters' names, as strings; of a concept, its type parameters |
| `name g` | the lemma's name |
| `children x` | the parts of the syntax `x`, as a list: an operator's two operands, a call's function and arguments, an `if`'s condition and branches |
| `op x` | an operator's spelling (`"&&"`), the name a call applies, a name's text, a quantifier's word, the name it binds, a parameter's modifiers (`"inout mutable"`), or `""` |
| `make_call f args` | the call of `f` (a name, as a string or syntax) on the list `args` (syntax, or strings for names) |

A step is an expression: a lemma call, an `assert`, an `if` for a case split, or a call or `assert` that instantiates a quantified fact at particular arguments. `` `( fuel 4 ) `` is a hint rather than code: it puts `@fuel(4)` on the lemma. A tactic that returns an item or a value that is not syntax is an error.

**Total and pure.** A tactic writes what a proof assumes, so, as for a theory-building metaprogram, the rules for type-level metaprograms apply ([ADR 0035](adr/0035-substitution-failure-and-total-constraints.md)): it may not call `listing` or `redefine`, and it may recurse only on a component of a parameter. For syntax, the components are the elements of `children p` and `hypotheses p` that `map` or `fold` hands to a lambda, and `conclusion p`. This one recurses on the operands of `&&` and asserts each conjunct of the goal as its own step:

```ocaml
let meta conjuncts (e : syntax) : list =
  if op e = "&&" then fold (let (acc) (c) => concat acc (conjuncts c)) [] (children e)
  else [e]

let meta split (g : syntax) : list =
  map (let (c) => `( assert $c )) (conjuncts (conclusion g))

let lemma each (x : u8) : unit @by(split)
  requires x < 10
  ensures x < 11 && x + 1 < 12
= ()
```

## Comments and literate programs

Comments are syntax ([ADR 0029](adr/0029-comments-as-syntax-and-literate-pia.md), [grammar.md](grammar.md#comments-in-the-syntax-tree)), and metaprograms can read them:

| Builtin | Meaning |
| --- | --- |
| `listing ()` | the program's items in source order, as the current pass found them, then the comments at the end of the file |
| `comments x` | the comments attached to the syntax `x`, in source order |
| `doc x` | the text of the `doc` and `prose` comments leading `x`, joined by blank lines; `""` when there are none |
| `text c` | a comment's text (also a string literal's value) |
| `style c` | `"line"`, `"block"`, `"doc"` or `"prose"` |
| `place c` | `"leading"`, `"trailing"` or `"detached"` |
| `kind x` | the kind of a syntax value, such as `"LetItem"`, `"Apply"` or `"Comment"`, or `"Unit"` for unit, as `variants` gives for a constructor with no payload; of any other value, `"int"`, `"bool"`, `"string"`, `"list"`, `"bytes"`, `"type"` or `"function"` |
| `with_doc s x` | a copy of the syntax `x` (or the first of a list of items) with a leading doc comment `s` |
| `fail s` | stop with the error `s`, reported at the expansion site |
| `note at s` | print the note `s` and go on, at the syntax `at` (or, given `()`, at the expansion site), as a generator reports a comparison its cases never decide both ways |

In the REPL, metaprograms can also change definitions that already exist, through `Pia.Live` ([ADR 0031](adr/0031-verified-repl-and-live-environment.md)). `listing ()` there lists the whole environment.

| Builtin | Meaning |
| --- | --- |
| `redefine x` | the definitions in the syntax `x`, marked to replace the environment's definitions of the same names; the REPL proves the change like a `:redef` cell before it commits it ([repl.md](repl.md#live-redefinition)) |

`piac` has no `Pia.Live`: a compiled program cannot redefine anything, so `redefine` fails there.

Comments survive everything expansion does:

- **Quotes** keep the comments written inside them, at the expansion site like the rest of the quote.
- **Splices** keep the comments on the spliced code. A comment on the splice itself, as in `` `( (** the sum *) $e ) ``, moves to the code that replaces it.
- **Expansion** moves the comments on a replaced node to its replacement: an operator's comments to the builtin call, and a top-level call's comments to the first item it makes.
- **Hygiene** never looks inside a comment. Comments bind no names and refer to none.

A comment can be read but not spliced into code. To document generated code, use `with_doc`, as the prelude's `derive_eq` does, so `eq_pixel` reads "Field-by-field equality for pixel, made by @derive(eq)." on hover.

`tests/meta/doc_lint.pia` walks `listing ()` and fails on an undocumented function, and `tests/meta/literate.pia.md` is a literate program that `piac --verify` proves. Rendering listings to LaTeX, HTML, SVG and DOT ([#63](https://github.com/pia-language/pia-lang/issues/63)) and a Jupyter kernel ([#64](https://github.com/pia-language/pia-lang/issues/64)) build on these.

## Derives

`@derive(x)` on a type item calls the metaprogram `derive_x` with the item and adds the items it returns after the type. The prelude defines `derive_eq`, `derive_drop` (a `drop` for a record or a variant, [tour](tour.md#records)), and for a distinct type `derive_ord`, `derive_add`, `derive_scale` and `derive_bounds` (ADR 0064, section 4), which make `lt_<t>`, `add_<t>`, `mul_<t>` and the rest that `<`, `+` and `*` on the type call. For `let pixel = type { r : u8; g : u8 } @derive(eq)` it makes:

```ocaml
let eq_pixel (a : pixel) (b : pixel) : bool
  ensures result <==> (true && a.r = b.r) && a.g = b.g
  = (true && a.r = b.r) && a.g = b.g
```

`=` on two values of a record type calls `eq_<name>`, and `<>` is its negation. Without the derive, comparing records in code is an error that suggests `@derive(eq)`; in a contract they compare as values ([irgen.md](irgen.md#records)). Because `eq_pixel` has a postcondition, callers can prove facts about `p = q`, such as `ensures result ==> p.r = q.r`.

`Pia.Text.Json.Derive` exports `derive_json` ([ADR 0045](adr/0045-json-derived-codecs-and-conforming-dom.md), steps 4 and 5): `@derive(x)` finds `derive_x` among the program's own metaprograms, or among those its imported interfaces export, and two imported ones of one name are an error that names both. For a record of integers, range types, `bool`, and `option`s (`Pia.Core.Option`) or fixed arrays `[t; n]` of them, it makes:

- `write_json_<t> (dst) (pos) (v : t) : usize`, which writes `v` as a JSON object with `Pia.Text.Json.Write`, one function per member, into room its precondition states as a constant;
- `read_json_<t> (s) (pos) : result <t>_json_read <t>_json_error`, which reads one with `Pia.Text.Json.Read`. It finds a member by a decision tree built at compile time, on the name's length, then on the first byte where the names left differ, then one full compare. It keeps a flag per field, so a member given twice is `Duplicate_<t>` and one never given is `Missing_<t>`, and it checks each integer's range as its digits are read (`Range_<t>`). An unknown member is `Unknown_<t>`, and anything else `Syntax_<t>`, each with its position. The error type has exactly the constructors its type can raise: no `Range_<t>` without an integer field. The value is built only once every field has been read, so it is fully initialised.

A fixed-array field is a JSON array of exactly n values: too few or too many is `Length_<t>`, at the `]` or at the value past the last, and the error type has that constructor only when there is an array field (`tests/std/json_derive_array.pia`, `tests/std/Inputs/json_array_run.pia`). An `option` field writes `null` for None, and reads `null`, or a missing member, as None (`tests/std/json_derive_option.pia`, `tests/std/Inputs/json_option_run.pia`). A member's name is its field's, or `@json(name = "...")` on the field, in printable ASCII with no quote or backslash. The generated code calls the JSON modules by their full paths, so a program that derives `json` imports the interfaces of `Pia.Text.Json.Spec`, `Lex`, `Read`, `Write` and `Derive`. Each derived type also gets `read_json`, the instance of the concept `Json`, so `Json.read<point> text` reads the whole text as a `point`, with only whitespace after it (anything else is `Syntax_point` where the value ends), and `Json.json_errors point`, a type-level metaprogram, is its error type, `point_json_error`; the error constructors still carry the type's name, since constructors are names of the module. `tests/std/json_derive.pia` proves the code it makes, and `tests/std/Inputs/json_derive_run.pia` runs it.

On a variant, `derive_json` follows ADR 0045, section 2. Untagged, the default, each constructor must be told apart from every other by its JSON: a record payload is an object, a number or `bool` payload is that, and a constructor with no payload is `null`; two objects are apart when one requires a member the other cannot have, and two numbers when their ranges do not meet. Any other pair is an error that names the two and suggests a tag. The reader scans an object's members into slots for every object constructor's members, by position, in a function of its own, then picks the one constructor they fit and reads each value with that payload's field readers, so a member whose type differs between constructors is read only once the constructor is known. `@json(tag = "kind")` on the type writes `"kind": "<name>"` first and accepts it anywhere among the members; each payload must then be a record, or none. A constructor's name is its own, or `@json(name = "...")` on it. A record payload, in place or named, derives json too, and the variant's codec calls it (`tests/std/json_derive_variant.pia`, `tests/std/Inputs/json_variant_run.pia`).

`@derive(hash)` and `@derive(arbitrary)` ([random values](#random-values)) come from the library, and `@derive(drop)` writes a type's [drop](tour.md#records). `serialise` and `deserialise` come later, and so does `ord` for records. A user can write their own `derive_x`.

A derive reads the type it is given with these builtins, besides `fields`, `constructors` and `range_of` ([ADR 0045](adr/0045-json-derived-codecs-and-conforming-dom.md), step 3). `t` is a type item, or its name as a string:

| Builtin | Meaning |
| --- | --- |
| `field_type t f` | the type of the field `f` of the record `t`, as written, as syntax |
| `variants t` | the constructors of the variant `t`, each `[name; payload]`, with its payload type as syntax, or unit when it has none |
| `attrs t` | the attributes on a type item, or on a function's return annotation, as written, `@derive` included |
| `field_attrs t f` | the attributes on the field `f` of the record `t` |
| `ctor_attrs t c` | the attributes on the constructor `c` of the variant `t` |
| `bytes s` | the UTF-8 bytes of the string `s`, as integers |
| `value x` | the value of a literal's syntax, such as an array type's length: an integer, a bool or a string |

An attribute is `[name; args]`, and each argument `[key; value]`, with `""` as the key of a positional one. A literal argument is its value and a name its spelling as a string, so `@json(name = "x", ignore_unknown)` is `["json"; [["name"; "x"]; [""; "ignore_unknown"]]]`; any other argument is syntax.

A derive's own attributes are its options: `@json(name = "x")` on a field, `| Rect @json(name = "r") of rect` on a constructor ([grammar.md](grammar.md)), or `@json(tag = "kind")` on the type. Once every derive of the type has run, the attributes named after one leave the type, its fields and its constructors, so the rest of the compiler never sees them. An attribute on a field or a constructor that no derive of its type reads is an error that names the derive to add, rather than one that is ignored (`tests/meta/derive_builtins.pia`, `tests/meta/derive_builtin_errors.pia`).

## Generators

A generator is a metaprogram that reads a function's signature and contract and writes tests for it ([ADR 0056](adr/0056-tests-generated-from-contracts-and-theories.md)). Besides `params`, `hypotheses` and `conclusion` (see [Tactics](#tactics)), which work on any function item, it has:

| Builtin | Meaning |
| --- | --- |
| `param_types f` | the type of each parameter of the function `f`, as written, as a list of syntax |
| `symbol f` | `f`'s name, with its parameters' types when the name is overloaded (`bit_floor_u16`), for naming what a generator writes for each overload |
| `return_type f` | `f`'s return type, as written; a function without one is an error |
| `range_of t` | the bounds `[lo; hi]` of an integer type: `u8`, `u64`, `i16`, a range `int{-2..2}`, a type value, or a name for one of these, `let small = int{0..9}`. A distinct type, `type u8`, has none |
| `constructors t` | the constructor names of the variant type `t` (an item, or its name), as strings |
| `subst e n v` | the syntax `e` with every name `n` replaced by `v`: syntax, a string (a name), an integer or a bool. `n` may also be code, `` `( $s.view ) ``, which is replaced wherever the same code stands. Where `v` is a type, the type `n` is replaced too, which instantiates a generic's body. Pia has no shadowing, so this cannot capture |
| `subst_after e p v` | the same, but leaving what `old` reads: `e` is an `ensures`, and `v` stands for the value of the parameter `p` after the call |
| `ownership p` | who holds the parameter `p` after the call: `"borrowed"`, the caller, or `"moved"`, the function |
| `access p` | how a call uses the parameter `p` (a `Param`, from `children`): `"in"`, `"out"` or `"inout"` |

On an item from `listing ()` or a top-level call's argument, the operators have already expanded, so `hypotheses` returns calls such as `le lo hi`, and `conclusion` joins the clauses with a call of `and` too. On a tactic's goal, which is the lemma as written, both keep the operators.

`tests/meta/generators.pia` has a generator that writes one case per combination of its parameters' bounds, and a runner that returns the number of the first case that fails:

```ocaml
let clamp (v : u8) (lo : u8) (hi : int{0..9}) : u8
  requires lo <= hi
  ensures lo <= result && result <= hi
= if v < lo then lo else if v > hi then hi else v

let meta conj (xs : list) : syntax = fold (let (a) (h) => `( $a && $h )) `( true ) xs

let meta check (f : syntax) (r : list) : syntax =
  let res = concat (name f) "_result" in
  let ret = return_type f in
  let call = make_call (name f) (params f) in
  let post = subst (conclusion f) "result" res in
  let body = `( if $(conj (hypotheses f)) then (let $res : $ret = $call in $post) else true ) in
  fold (let (acc) (pv) =>
         let p = nth (nth pv 0) 0 in
         let t = nth (nth pv 0) 1 in
         let v = nth pv 1 in
         `( let $p : $t = $v in $acc ))
       body (reverse (zip (zip (params f) (param_types f)) r))

let meta cases (f : syntax) : list =
  let rows = product (map range_of (param_types f)) in
  map (let (k) => let n = concat (concat (name f) "_case_") (k + 1) in
                  `( let $n () : bool = $(check f (nth rows k)) ))
      (range (length rows))

cases clamp
```

### Tests from contracts

`Pia.Test.Gen` ([ADR 0056](adr/0056-tests-generated-from-contracts-and-theories.md), step 2) packages a generator like the one above. `G.cases f`, after `import Pia.Test.Gen.Gen as G`, writes cases for `f` from its signature and contract, and the verifier decides each one where it lands:

- **Domains.** `edges f` gives each parameter's boundary values: `lo`, `lo + 1`, `0`, `hi - 1` and `hi` of its integer type, `c - 1`, `c` and `c + 1` for each constant `c` its `requires` compares it with, and `false` and `true` for a `bool`.
- **Rows.** `combine doms budget` is their product, or, when the product has more than `budget` rows, a pairwise covering array: every pair of values of every two parameters appears in some row. `cases` uses a budget of 64. A row whose constants make `f`'s `requires` false is dropped. One the constants do not decide keeps the `requires` as a hypothesis.
- **Two lemmas per row.** `f_spec_k`, the **specification check**, says that some value of `f`'s result type meets its `ensures` at the row's inputs. `f_case_k`, the **oracle**, is the `ensures` with the call in place of `result`. Each takes `f`'s parameters with their own types, and its `requires` pins them to the row, so a failed case prints its inputs as the counterexample.
- **Parameters `f` writes.** An `inout` parameter's row value is what it holds before the call. The specification check then asks for a final value of it as well as a result, and `f_case_k` is a function that calls `f`, since a lemma has no parameter to write. An `out` parameter is no input and gets one value (`tests/std/test_gen_inout.pia`).

Both lemmas are contracts, so they are read over unbounded integers, as every contract is. `result + 1 = d` on a result of type `int{-3..1}` at `d = 2` is `1 + 1 = 2`, true, where the same expression run as code would overflow. What `cases dec` writes for that row is, by hand:

```ocaml
let dec (d : int{-2..2}) : int{-3..1}
  ensures result + 1 = d
= d - 1

let lemma dec_spec_5 (d : int{-2..2}) : unit @case(spec, dec, 5)
  requires d = 2
  ensures (exists (dec_result : int{-3..1}). dec_result + 1 = d)
= ()

let lemma dec_case_5 (d : int{-2..2}) : unit @case(oracle, dec, 5)
  requires d = 2
  ensures dec d + 1 = d
= ()
```

`@case(spec, f, k)` and `@case(oracle, f, k)` name what a lemma checks, so the report says `case 5: some result can meet the ensures of 'dec'` and `case 5: 'dec' meets its ensures` rather than "the postcondition holds".

**A specification failure** is a contract that no result can meet. `ensures result = a + b` on a `u8` result cannot hold at `a = b = 255`, whatever the body does. For a function with a body, the body's own goals fail too, but for an `extern` nothing else would notice: every proof that assumes its `ensures` there follows from a contradiction, and so does its oracle. So the specification check comes first, and when it fails its goal carries the hint `specification failure: no value of 'f''s result type satisfies its ensures at these inputs`, with the inputs as the counterexample (`tests/std/Inputs/test_gen_spec.pia`). The fix is in the contract: correct the `ensures`, widen the result type, or add a `requires`. An `extern`'s oracle can be decided only by running it, so it gets a run case instead (below). `tests/std/test_gen.pia` proves the cases of a function with a precondition, a range-typed result, a `bool` parameter, an `extern` and a pairwise array.

### Run cases

Some cases can only be decided by running code ([ADR 0093](adr/0093-theory-case-spaces-covering-arrays-and-sampling.md), sections 1 and 5). For each row whose `requires` the row's constants decide to be true, `cases` writes a **run case**, `f_run_k`: a lemma that takes `f`'s parameters, pinned to the row, and `f`'s result as its last parameter, with `f`'s `ensures` of that result. Its `@case` says which kind it is:

| Kind | Written for | Run by |
| --- | --- | --- |
| `@case(run, f, k)` | an `extern`, which nothing proves, and an imported function, whose module proved it | `piac --test` |
| `@case(compiled, f, k)` | a function proved in this file, to check what codegen made of it | `piac --test --run-proved` |
| `@case(example, f, k)` | a row of `examples f rows` | `piac --test` |
| `@case(law_run, T.axiom, k)` | an instance of an axiom of a theory whose model is foreign, from `laws T` ([theories](theories.md#laws-against-a-foreign-model)) | `piac --test` |

A `law_run` case has no `f` and no result: its parameters are the axiom's other than its sorts', pinned to the row, and its `ensures` is the whole instance. piac compiles a caller, `pia_test_law_i_j`, for each call of the theory's spec functions in it, which calls the foreign model's `extern` through a plain declaration of it with `ensures true`, and the harness checks the instance on what they returned.

An imported function gets only run cases. Its module's proof of its body already witnesses its specification check, and its oracle would only restate its contract. A run case is never proved, and `piac --verify` drops it.

`examples f [[inputs...; expected]; ...]` checks values a contract allows but need not imply, as `bit_floor 1000 = 512`: each row is `f`'s inputs and then the result expected there. A call whose argument names an overloaded function, as `Pia.Core.Bit.bit_floor` names one for each width, runs once for each overload. The lemmas are named after `symbol f` (`bit_floor_u16`), and each overload takes the example rows its types hold. `examples_at [u32] f rows` gives the rows to the overload whose parameters are those types, for a value whose answer depends on the width.

`piac --test` proves the file as `--verify` does. It then compiles the file with a caller for each run case, `pia_test_case_i`, which calls `f` at the case's parameters under the case's `requires`. Calling through Pia this way picks the overload, the module's symbol and the calling convention, so an extern, an imported function and a local one are called alike. A C harness calls each caller at the row's inputs. The caller carries the case's `ensures`, which piac compiles into it as [a check of each clause](#contracts-as-code) on what `f` returned. The check is evaluated over 128-bit integers, with each operation checked for overflow, so it means what the contract means over unbounded integers: `ensures result + 1 = d` on an `int{-3..1}` result passes at `d = 2`. piac builds the harness with `$CC`, the file's object and the files given by `--test-link=` (objects of the modules the file imports, and C sources or objects that define its externs), runs it, and reports each case:

```console
$ piac --test --test-link=Inputs/test_gen_run.c --test-link=gen.o --iface-path=. test_gen_run.pia
...
test_gen_run.pia:29:1: passed: case 15: 'max_c' meets its ensures at run time [returned 255 at a = 255, b = 254]
test_gen_run.pia:30:1: passed: case 5: 'dec_c' meets its ensures at run time [returned 1 at d = 2]
test_gen_run.pia:31:7: failed: case 3: 'bad_max' returned 0 at a = 0, b = 254, which breaks its ensures
...
37 run cases: 31 passed, 6 failed, 0 not decided
```

On an imported module, with an example:

```ocaml
import Pia.Core.Bit.Bits
import Pia.Test.Gen.Gen as G

@test G.cases Pia.Core.Bit.bit_floor
@test G.examples Pia.Core.Bit.bit_floor [[1000; 512]]
@test G.examples_at [u32] Pia.Core.Bit.countl_one [[4294967295; 32]]
```

```console
$ piac --test --test-link=bit.o --test-link=gen.o --iface-path=. bit_cases.pia
...
bit_cases.pia:4:7: passed: case 3: 'Pia.Core.Bit.bit_floor' (u16) meets its ensures at run time [returned 32768 at x = 65534]
...
bit_cases.pia:5:7: passed: example 1: 'Pia.Core.Bit.bit_floor' (u16) returns what it expects at run time [returned 512 at x = 1000]
...
bit_cases.pia:6:7: passed: example 1: 'Pia.Core.Bit.countl_one' returns what it expects at run time [returned 32 at x = 4294967295]
20 run cases: 20 passed, 0 failed, 0 not decided
```

A clause that decides nothing at a row, such as `a * b` for two `u64`s near the top, which leaves 128 bits, is neither a pass nor a fail, and a case whose every clause decided nothing is reported as not decided. Run cases pass and return only integers and `bool`s so far, or return `()`: a case of a function that takes or returns a record is not run.

`--harness=h.c --test-object=t.o` writes the harness and the file's object and stops, for a build system to link and run: each line the harness prints is `i verdict result f case|example k`, and it exits 1 when a case failed. The verdict is `pass`, `fail`, or the reason nothing was decided (`overflow`, `undefined` or `unfinished`), after `pass-` when some other clause held; piac prints the clauses it left out as it writes the harness. The `pia_test` Bazel rule (`tools/piac/pia.bzl`) does this for a test file and its `deps`, linking their objects and any C `srcs`, with `run_proved = True` for `--run-proved`. `tests/std:bit_cases` and `tests/std:int_cases` run every case and example of `Pia.Core.Bit` and `Pia.Core.Int` this way, on both targets. `--dump-cases` lists every run case with its inputs.

`@test` before an item, such as `@test G.cases bad_max`, keeps it only in `piac --test`: every other build drops it before metaprograms run, so its cases add nothing to an ordinary build's proofs. A program can keep its tests beside its code this way: under `--test` a file's `main` is a function like the others, and the harness has the one that C runs.

### Contracts as code

In a test build, piac compiles an `ensures` into the program it runs ([ADR 0101](adr/0101-property-based-tests.md), section 3). It means at run time what it means in the proof:

- Arithmetic is exact. A value that leaves 128 bits ends the clause as `overflow`.
- A spec function with a body is compiled, with its `requires` checked at each call. A clause that calls one outside its `requires`, divides by zero or reads past the end of a buffer is `undefined`.
- `forall` and `exists` are loops between the bounds their guards give, as in `forall (d in 2 .. n)` or `forall (k : int). 0 <= k && k < n ==> p k`, or over the values of a type of at most 2^24 on each side of zero. The loop stops at the first value that decides.
- `old` reads the value on entry. A buffer is copied then.
- `&&`, `||`, `==>`, `if` and `match` evaluate only the side that decides, so `i < len xs && xs.[i] = 0` reads nothing past the end.
- A clause takes at most 2^26 steps, one for each iteration and each call of a spec function, and recurses at most 10,000 deep. One that needs more is `unfinished`.

So a case can check a prime test against its definition:

```ocaml
let is_prime (n : u32) : bool
  ensures result = (n >= 2 && (forall (d in 2 .. n) (e in 2 .. n). d * e <> n))
= extern "is_prime"

let lemma prime_91 (n : u32) (r : bool) : unit @case(run, is_prime, 1)
  requires n = 91
  ensures r = (n >= 2 && (forall (d in 2 .. n) (e in 2 .. n). d * e <> n))
= ()
```

A `real`, a quantifier with no bounds and a spec function without a body have no value at run time, and a theory's function has the one its [`@reference` model](verifier.md#spec-functions-and-lemmas) gives, if the file has that model. A clause that uses one is left out of the check, and the report says which and why. A case with no clause left is not run.

Each case is evidence at its inputs and never a proof: a clause that holds in every run is still an unproved goal to `piac --verify`. [tests/std/exec_contracts.pia](../tests/std/exec_contracts.pia) has a case of each kind.

### Random values

`Pia.Test.Arb` ([ADR 0101](adr/0101-property-based-tests.md), section 2) draws random values. A generator is an ordinary Pia function, `draw src size w`, that reads 64-bit choices from a `source` and returns a value, so it is proved like any other: every value it returns meets its type's ranges, refinements and invariant. `@derive(arbitrary)` writes one for a type, and `any<t> src size` calls it.

```console
$ piac --emit=interface -o . lib/Pia/Core/Order.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Core/Option.pia
$ piac --emit=interface --iface-path=. -o . lib/Pia/Test/Arb.pia
```

<!-- example: arb.pia -->
```ocaml
import Pia.Core.Order.Ops
import Pia.Core.Option.Optional
import Pia.Test.Arb.Arb as A

let span = type { lo : u32; hi : u32 } where lo <= hi @derive(arbitrary)

let slice = type { off : u32; n : u32 } where off + n <= 4096 && n % 8 = 0
  @derive(arbitrary) @witness({ off = 0; n = 0 })

(* Written by hand: most spans of any use are short. *)
let short (src : inout mutable A.source) (size : u32) : span
= let lo : int{0..1000} = A.unsigned src size 0 1000 in
  let n : int{0..9} = A.unsigned src size 0 9 in
  { lo = lo; hi = lo + n }

let width (seed : u64) (size : u32) : u32
= let log : mutable [u64; 64] = zeros in
  let mem : mutable [u8; 256] = zeros in
  let src : mutable = A.start log mem seed in
  let s = A.any<span> src size in
  s.hi - s.lo
```

```console
$ piac --verify --iface-path=. arb.pia
...
32 proved, 0 failed, 0 skipped
```

`start log mem seed` makes a source that draws from a PCG32 generator and records each choice in `log`. A value with a slice in it borrows the slice from `mem`, so it lives as long as the source does. `replay log mem n` repeats the first `n` choices and then gives 0, and `rewind src n` does so with the source at hand. A choice of 0 always gives the simplest value, and a source whose log is full gives 0 from then on.

| Type | What `@derive(arbitrary)` draws |
| --- | --- |
| an integer or a range `int{lo..hi}` | an edge of the range one time in four, otherwise a value within 2^`size` of the end nearest zero, small ones most often |
| `f32`, `f64` | a small whole number, an ordinary fraction, or any bit pattern, so infinities and NaNs come up too |
| `bool` | either, evenly |
| a record | each field in order. When the fields break its invariant, or a field's `where`, the type's witness is returned instead, and `src.fallbacks` counts it |
| a distinct type | the value it holds |
| a fixed array of up to 64 elements | each element |
| a slice `[t]` | a length up to `size`, then the elements; shorter when `mem` has no room for them |
| `option t` | `None` or a `Some` |
| a variant | a constructor, evenly, then its payload |
| a recursive type | a variant whose parts are drawn at half the size, and at size 0 a constructor with no part of the same type |

The witness is the first combination of the fields' edges that meets the invariant, found as the derive runs. When there is none, name a value with `@witness(e)` on the type. A field the invariant does not mention keeps its drawn value. A type whose draws mostly fall back wants a generator written by hand, as `short` is above.

The invariant is tested in code, by a function whose postcondition is the invariant itself, so a test that accepted a wrong row would not prove. Arithmetic in it that leaves 64 bits saturates. An invariant with a quantifier cannot be tested this way, and its type needs a `draw` of its own: any function `draw : (src : inout mutable source) -> (size : u32) -> (w : want t) -> t` makes `t` meet the concept `Arbitrary`.

A recursive type may hold itself through a slice, or through a generic record of slices such as `type { items : [t]; used : usize }`, and through a `Pia.Mem.Box.box`, which is made on the type's default heap:

<!-- untested: Pia.Mem.Box needs eight more interfaces; tests/std/check_shapes_test.sh runs it -->
```ocaml
let rec tree = type | Leaf | Node of { left : Pia.Mem.Box.box tree; key : u32; right : Pia.Mem.Box.box tree }
  @derive(arbitrary)
```

Since each level halves the size, a value is at most `log2 size` levels deep, which is the measure that proves the generator ends. The derive reads the constructors in the order they are written, except that those with no payload come first and those that hold the type itself come last, so 0 is always the simplest one. A list of children has at most four. A cycle through a record with an invariant, or through any other generic type of another module, needs a `draw` written by hand, and the error says so.

The rest of the module combines generators: `one_of src xs` picks a listed value, `frequency src weights` picks an index in proportion to its weight, to branch on, `fill` and `list_of` fill a buffer, `text src size` draws valid UTF-8, letters first, `map` applies a function to a drawn value, and `filter src size tries p` draws until `p` holds, or gives `None`.

### Properties

`G.check f` ([ADR 0101](adr/0101-property-based-tests.md), sections 1 and 4) tests `f` on random values. The property is `f`'s own contract, so there is nothing else to write: `f` is an `extern`, a function, or a lemma such as `decode (encode m) = Ok m`. The file imports `Pia.Test.Arb`, which draws the values.

<!-- example: middle.pia -->
```ocaml
import Pia.Core.Order.Ops
import Pia.Core.Option.Optional
import Pia.Test.Arb.Arb
import Pia.Test.Gen.Gen as G

let middle (a : u32) (b : u32) : u32
  requires a <= b
  ensures a <= result && result <= b
= extern "middle"

let width (a : u32) (b : u32) : u32
  requires a <= b
  ensures result <= b - a
= middle a b - a

@test G.check_with middle [G.runs 200]
@test G.check width
```

`middle.c` adds the two numbers in 32 bits, `(a + b) / 2`, and halves what is left:

```console
$ piac --test --iface-path=. --test-link=middle.c --test-link=Order.o --test-link=Option.o --test-link=Arb.o --test-link=Gen.o middle.pia
...
36 proved, 0 failed, 0 skipped
middle.pia:16:7: failed: the property 'middle' does not hold at a = 1, b = 4294967295, result = 0 [run 18; 13 rows discarded, seed 206174752047121089, 13 rows made from the solver's; made smaller in 143 replays]
  call: middle 1 4294967295
middle.pia:17:7: failed: the property 'width' does not hold at a = 1, b = 4294967295, result = 4294967295 [run 14; 0 rows discarded, seed 2809587049620857230, 8 rows made from the solver's; made smaller in 80 replays]
  call: width 1 4294967295
2 run cases: 0 passed, 2 failed, 0 not decided
```

Everything is proved first, and what the proof rests on decides what is run:

- **Proved, with nothing trusted.** The property holds for every input, so it is reported as `proved` and not run. `--run-proved` runs it anyway, to test the compiled code.
- **Proved, resting on something trusted.** `width` is proved only if `middle` keeps its contract, which nothing checks. So `width` is run too, and a `passed` line names what its proof rests on.
- **Given up on by the solver.** The property is run, and the report adds the runs to the failed goal: `unproved: the property 'f' held in 100 runs`. They are evidence, not a proof: the goal stays failed and piac exits 1.
- **Refuted.** The counterexample is the error, as for any goal, and nothing is run.

Each run draws a value for each parameter, a small one in the first run and up to `max_size` (100) in the last. A row that `f`'s `requires` refuses is discarded and another drawn. Some `requires` refuse nearly every random row, such as `n = len xs && is_sorted xs && xs.[2] = 7`, so piac also asks Z3 for up to eight rows that meet it, most with short slices. Those run first, and once four drawn rows in a row are refused, most rows are made from them by changing a few of their values, and kept to change again if the `requires` accepts them. The report counts them, `100 rows made from the solver's`. A row is still drawn by the types' generators and tested against the `requires`, whoever suggested it. Parameters with a generator of their own and [containers](#properties-of-containers) are drawn at random beside the solver's values, and a `requires` the parameters' types already give is not asked. When more than nine rows in ten are discarded, the warning `discarding_property` says so; put the bound in the parameter's type, where the generator meets it, or give the parameter a generator of its own. The `ensures` is checked as [above](#contracts-as-code), and a property that stops the program, as C's `abort` does, is reported with the row that did it.

`G.check_with f opts` takes options:

| Option | Meaning |
| --- | --- |
| `G.runs n` | rows that must hold. The default is 100, or `piac --test --runs=N` |
| `G.max_size n` | the size of the last run |
| `G.using "p" gen` | draws the parameter `p` with the function `gen src size` in place of its type's generator |
| `G.build "p" make` | builds the parameter `p` with `make`, from a drawn value of `make`'s one parameter |
| `G.build_with "p" make free` | the same, and calls `free` on it after the run |
| `G.seed n` | the seed. The default is a hash of the function and its options, mixed with `--seed=N`, so every build draws the same rows |

A parameter's type must have a generator: an integer, a range, `bool`, a float, a fixed array, a slice, an `option`, or a type with `@derive(arbitrary)` or a `draw` of its own. A container of the library needs none: [the harness builds it](#properties-of-containers). An `inout` parameter is drawn, passed, and compared with its `old` value. A result is also checked against its type's range, which an extern can break. `tests/std/check.pia` has a property of each kind, and `tests/std/Inputs/check_shapes.pia` has slices, floats, JSON values and trees.

#### Properties of containers

A parameter may be one of the library's containers on the default heaps, such as `Pia.Mem.Vec.vec u32 (Pia.Mem.Heap.global u32) program`, a map or a set of any kind, or a `Pia.Text.String.string`. The harness draws the entries, builds the container by inserting them one at a time, runs the property, and gives the container back, unless the function took it by move:

<!-- untested: the containers need seventeen interfaces; tests/std/check_containers_test.sh runs it -->
```ocaml
let numbers = V.vec u32 (Pia.Mem.Heap.global u32) program

let last (v : numbers) : u32
  requires V.valid v && v.len > 1
  ensures result = v.buf.slot.[v.len - 1]
= c_echo v.buf.slot.[v.len - 1]

@test G.check last
```

```
failed: the property 'last' does not hold at v = [0; 1000], result = 0 [run 8; 13 rows discarded, seed 1180704849892983420; made smaller in 100 replays]
```

- A row shows and keeps the entries, so the case file's row is `last [0; 1000]`, and a map's is `aged [{ key = 0; value = 1000 }] 0`. A map's keys and values, like a vector's elements, need a generator of their own.
- `G.using "v" gen` draws the entries with `gen`: ascending ones, or `Pia.Mem.Map.entry k t` for a map. A string's entries are its bytes, valid UTF-8 unless `gen` says otherwise.
- `V.valid v`, a map's `valid m` and `agree m`, and a sparse map's `owns m` and `lent m` say that the container is sound. The harness proves them of what it builds, so they are never tested on a row, and an `ensures` that states one is proved and not run. A function that changes a container has to state it, or the harness cannot give the container back and its proof says so.
- A row for which memory runs out is discarded.

A type of your own is built by a function you name, from whatever that function takes. An `Err` discards the row:

```ocaml
let counter = type { at : u32; step : u32 }
let counter_of (step : u32) : result counter bool
= if step = 0 then Err false else Ok { at = 0; step = step }
```

`G.check_with next [G.build "c" counter_of]` draws `step`, shows it as `c = 1000`, and keeps the row as `Pia.Test.Gen.replay next 2 [1000]`. This is also how a `box` over a concept is drawn: `make` takes a variant that says which type goes in the box, as in `tests/std/Inputs/check_boxes.pia`.

**Smaller rows.** The first row that fails is seldom the simplest one, so the harness makes it smaller before it reports it. It keeps the choices the generator made, and replays the generator on fewer and lower ones as long as the property still fails: list elements go, and numbers move to the ones nearest zero. Every replay goes through the proved generator and the `requires`, so the row reported is one `f` must accept. `--shrink-budget=N` bounds the replays (500), and 0 reports the row as it was drawn. The `call:` line can be pasted into the REPL.

**Case files.** `piac --test --cases=DIR` also writes each row that failed to `DIR/<file>.cases.pia`, and checks the rows it finds there on every later run:

```ocaml
(* Rows that broke a property of middle.pia, one call to a line. `piac --test
   --cases=DIR` wrote them and checks each one on every build; add your own the
   same way. *)
middle 1 4294967295
width 1 4294967295
```

A row is a call of the function with a value for each parameter, so check the file in, and add the rows you care about by hand. Each one is a test of its own, whatever the seed draws next: it is proved first, run when its proof rests on something trusted, and reported at its line of the case file. A value that no literal writes, such as a tree of boxes, is kept as the choices that draw it, `Pia.Test.Gen.replay shallow 3 [1; 0; 5]`: the property, the size and the choices. Such a row means the same value for as long as the generator draws the same way. Nothing is ever removed from the file for you. In Bazel, `pia_test(cases = "cases/middle.cases.pia", ...)` checks the rows; the file's name must be the test file's.

### Walks over an API

A type used through a sequence of calls, such as a connection or a table in a C library, breaks on sequences and not on single calls. `G.walk T ops abs` ([ADR 0101](adr/0101-property-based-tests.md), section 5) draws sequences of its operations, runs each beside the [reference model](verifier.md#spec-functions-and-lemmas) of the theory `T`, and checks after every call that the two agree. This stack is in C, and its theory says what each call does:

<!-- example: stack.pia -->
```ocaml
@trusted
import Pia.Core.Order.Ops
import Pia.Core.Option.Optional
import Pia.Test.Arb.Arb
import Pia.Test.Gen.Gen as G

let theory Stack = sig
  let sort stack
  let spec empty : stack
  let spec size : (s : stack) -> int
  let spec top : (s : stack) -> u32
  let spec push : (s : stack) -> (v : u32) -> stack
  let axiom empty_size ensures size empty = 0
  let axiom push_size (s : stack) (v : u32) ensures size (push s v) = size s + 1
  let axiom push_top (s : stack) (v : u32) ensures top (push s v) = v
end
let summary = type { n : int; last : u32 }
let model counts : Stack @reference = struct
  let sort stack = summary
  let spec empty : summary = { n = 0; last = 0 }
  let spec size (s : summary) : int = s.n
  let spec top (s : summary) : u32 = s.last
  let spec push (s : summary) (v : u32) : summary = { n = s.n + 1; last = v }
end
let cstack = type { h : u32; spec view : Stack.stack }
let new_ () : u32 = extern "cs_new"
let push_ (h : u32) (v : u32) : unit = extern "cs_push"
let size_ (h : u32) : usize = extern "cs_size"
let top_ (h : u32) : u32 = extern "cs_top"
let c_new () : cstack
  ensures result.view = Stack.empty
= { h = unsafe new_; view = Stack.empty }
let c_push (s : inout mutable cstack) (v : u32) : unit
  requires Stack.size s.view < 5
  ensures s.view = Stack.push (old s.view) v
= unsafe push_ s.h v; s.view <- Stack.push s.view v
let c_size (s : cstack) : usize
  ensures result = Stack.size s.view
= let r = unsafe size_ s.h in (assume r = Stack.size s.view; r)
let c_top (s : cstack) : u32
  requires Stack.size s.view > 0
  ensures result = Stack.top s.view
= let r = unsafe top_ s.h in (assume r = Stack.top s.view; r)
@test G.walk Stack
  [ G.operation "empty" c_new; G.operation "push" c_push; G.operation "size" c_size; G.operation "top" c_top ] ()
```

With a `cs_push` that stores 0 in place of the fourth value, the walk finds the five calls that show it:

```console
$ piac --test --iface-path=. --test-link=stack.c --test-link=Order.o --test-link=Option.o --test-link=Arb.o --test-link=Gen.o stack.pia
...
54 proved, 0 failed, 0 skipped
stack.pia:44:7: failed: the walk 'Stack_walk' does not hold at steps = [Stack_push 0; Stack_push 0; Stack_push 0; Stack_push 1; Stack_top], result = Stack_walk_broke_at 5 [run 17; 0 rows discarded, seed 120098574296745962, 8 rows made from the solver's; made smaller in 278 replays]
  call: Stack_walk [Stack_push 0; Stack_push 0; Stack_push 0; Stack_push 1; Stack_top]
1 run cases: 0 passed, 1 failed, 0 not decided
```

**The operations.** `G.operation "push" c_push` says that `c_push` does what the theory's `push` does.

- The first operation that takes no state makes the one the walk starts from. A walk names exactly one, and it may take arguments and fail: an `Err` discards the row.
- Every other operation takes the state once, `inout` or by value, among arguments that are drawn. It changes the state, inout or by returning the new one, or it reads something, and its result is compared with the theory's.
- `G.operation_giving "pop" c_pop "top"` is one that does both: it changes the state as `pop` does, and returns what `top` said of the state before.
- An operation whose `requires` does not hold in the current state is skipped. One that returns `Err` must leave the state as it was.

**The abstraction.** `abs` gives the theory's value for a state: a spec function, or an ordinary one, whose result needs `@derive(eq)` if it is a record or a variant with payloads. Write `()` when the state cannot be read back, as this C stack's cannot. Its record then holds the theory's value in a spec field, its contracts say how each call changes it, and the walk puts the model's value there when it tests a `requires`.

**What runs.** The proofs see only the theory's axioms, as always. The program that `piac --test` runs is compiled from the same file with each `@reference` model in place of its theory, so the theory's functions have values there. The model decides, so mark one that says what the theory means and not a summary. A walk is always run, since nothing proves what it tests, and a theory with no reference model in the file is an error.

**Machines.** When `T` is a [`machine`](theories.md), the walk also plans rows from the axioms: first the fewest walks that make every transition the operations can, then the ones that make every pair of transitions in a row. A failing one is reported as `planned row 1 of the walk`. What they cannot reach is a note: `the planned rows of the walk over 'Conn' make 5 of the machine's 6 transitions, and 7 of the 7 pairs of those`. A walk whose maker takes arguments has no planned rows.

`G.walk_with T ops abs opts` takes the options of `G.check_with`, and `G.closing finish`, which ends the state after each walk: a `@linear` state needs one. Two operations may share a name, such as a push that fails when the stack is full beside one that requires room. An operation that no walk ever called is reported with the warning `walk_misses`. When the type says that it `@refines` the theory, `--trust-report` and `--evidence=FILE` say which of its functions the walks tested ([verifier.md](verifier.md#spec-functions-and-lemmas)). `tests/std/Inputs/walk.pia` has a walk of each kind, and case files keep a walk's row like any other.

### Theories and concepts

A generator over a theory ([theories.md](theories.md)) or a concept reads it through four more builtins ([ADR 0093](adr/0093-theory-case-spaces-covering-arrays-and-sampling.md), step 4). A theory's or a concept's name, as a top-level call's argument, stands for it, as a function's name does.

| Builtin | Meaning |
| --- | --- |
| `members T` | the sorts, spec functions, axioms and lemmas of the theory `T`, or the requirements and laws of a concept with those of the concepts it includes, as items, in order |
| `member_kind m` | `"sort"`, `"spec"`, `"axiom"`, `"lemma"` (a theory's) or `"law"` (a concept's) |
| `signature s` | `[[types]; result]`: the parameter types and result type of a spec function, a concept's requirement or an arrow type, through its curried arrows; an axiom's, a lemma's or a law's result is `unit` |
| `models T` | `[model; [[sort; carrier]; ...]; status; reference]` for each model of `T` in scope, with each sort's carrier type and a status of `"proved"` (in Pia, or `by lean`), `"foreign"` (its spec functions are `extern`) or `"trusted"` (in a `@trusted` file). An imported theory's model is sealed, so it is one entry with no name and no carriers and the status its interface records; a theory with no model is `"trusted"`. `reference` says whether the model is marked `@reference`, and is false for an imported one |

```ocaml
let theory Gauge = sig
  let sort reading
  let spec value : (r : reading) -> u8
  let axiom value_small (r : reading) ensures value r <= 100
end

let level = type { v : u8 where v <= 100 }

let model levels : Gauge = struct
  let sort reading = level
  let spec value (r : level) : u8 = r.v
end

(* One item per member, named after what it is: Gauge_sort_reading,
   Gauge_spec_value and Gauge_axiom_value_small. *)
let meta reflect (t : syntax) : list =
  map (let (m) => let n = concat (concat (name t) "_")
                                 (concat (concat (member_kind m) "_") (name m)) in
                  `( let $n () : bool = true ))
      (members t)

reflect Gauge
```

`G.terms` and `G.laws` in `Pia.Test.Gen` are built on these: they test a theory's axioms over the terms its constructors build ([theories.md](theories.md#testing-a-theory)). `tests/meta/generators.pia` reads `Gauge`'s signatures and its model `levels` (`reading` is `level`, proved), and the concept `Ord`, whose members include `Same`'s.

### Options, concept laws and atom coverage

Step 6 of [ADR 0093](adr/0093-theory-case-spaces-covering-arrays-and-sampling.md) adds the rest of `Pia.Test.Gen`'s surface:

- **`G.cases_with f opts`** is `G.cases` with options. `G.over "p" dom` gives the parameter `p` the values `dom` in place of its edges. When `dom` is a theory's terms, `G.terms T depth doms`, `p` gets the closed terms of the sort its type names, so a function over a sort is tested on the values the theory builds. `G.budget n` keeps `n` rows instead of 64. `G.cases f` is `G.cases_with f []`.
- **`G.laws_at C t`** proves each law of the concept `C` at the type `t`, over `t`'s edges. The concept's requirements resolve to `t`'s functions where each lemma lands. `G.laws_at_with C t doms budget` sets the domains and rows.
- **Atom coverage.** Each comparison in `f`'s `requires` and `ensures` that the rows' constants decide should be true in some row and false in another. When a pairwise covering array kept only some rows of a product of at most 512, a comparison left one way gets a row of the product that makes it the other way. A comparison no row decides both ways is reported with `note`, at the comparison: `note: no case of 'bump' makes this comparison false`.

A law's lemma is tagged `@case(law, C.law, k)` and reports as `case k: 'Same.reflexive' holds of these values` (`tests/std/test_gen_over.pia`).

### Strength and sampling

Step 3 of [ADR 0093](adr/0093-theory-case-spaces-covering-arrays-and-sampling.md) adds covering arrays of any strength up to 4, and rows sampled from a seed. The work is done by ordinary proved functions in `Pia.Test.Gen`, `cover`, `sample` and `draws`, which the metaprograms call at expansion time (see [Compile-time calls](#compile-time-calls)), so it runs compiled, within the step budget its cost bounds are charged to.

- **`G.strength t`** asks for every combination of values of every `t` parameters in some row, for `t` of 2, 3 or 4. Strength 2 without sampling is step 2's pairwise array, unchanged. Above it, a row starts from the first combination no row covers yet, and each other parameter takes, in turn, the value that covers the most new combinations (the density method of Bryce and Colbourn). The rows come most new combinations first, so a budget too small for the whole array keeps the best of it, and a note says how much it covers: `note: the cases of mix3 cover 240 of the 640 triples of values; a larger budget covers more`. A strength above 2 needs at most 16 parameters of at most 16 values each; past that, the cases cover pairs, and a note says so.
- **The budget is spent in order**: the two corner rows (every parameter at its first value, then at its last), then the covering array, then, with `G.fill_sampled`, rows sampled from the product until the budget is full. A sampled row the constants rule out is dropped, and so is one already kept; at most ten times the rows wanted are drawn.
- **The seed.** Sampled rows come from a PCG32 generator. Its seed is a hash of the function's symbol and its options, so every build draws the same rows and adding a function to the file changes no other function's. `piac --verify --seed=N` (or `--test --seed=N`) mixes `N` into every seed, to explore other rows on purpose, and `G.seed n` sets one function's seed outright. Each sampled case carries its seed, `@case(spec, f, k, seed)`, and reports with it: `case 18 (seed 42): 'pick' meets its ensures`. A note gives the seed of each function's samples.
- **`G.ints lo hi n`** is a domain for `G.over`: `lo`, `hi` and `n` values drawn between them, for a parameter whose range is too large to list. Its seed is a hash of its arguments, mixed with `--seed`.

```ocaml
import Pia.Test.Gen.Gen as G

let mix (a : u8) (b : u8) (c : u8) (d : u8) (e : u8) : u8
  ensures result <= a
= a / 2

let pick (a : u8) (b : u8) (c : u8) (d : u8) : u8
  ensures result <= d
= d

G.cases_with mix [G.strength 3]
G.cases_with pick [G.fill_sampled; G.budget 30; G.seed 42]
```

`mix`'s five parameters have four edges each, 640 triples of values, and its 64 rows cover them all. `tests/std/test_gen_strength.pia` has these, a budget that covers only part of the triples, a default seed changed by `--seed`, and `G.ints`.

## Top-level calls

An item that is a call of a metaprogram, such as `make_byte ()` in column 1, runs it. The items it returns replace the call. A metaprogram may return a list of items, which all replace the call. A metaprogram may also return a call of another metaprogram, which runs in the next pass. An argument may be a lambda, which the metaprogram applies to syntax: `tiled_matmul` in [tests/codegen/tiled_matmul.pia](../tests/codegen/tiled_matmul.pia) takes `(let (v) (x) (y) => `( $v + fast $x * fast $y ))` as the step of its accumulators, and returns three items per instance, a record of the tile's accumulators and two functions, from tile sizes given as integers. `tiled_matmul_simd` in [tests/codegen/tiled_matmul_simd.pia](../tests/codegen/tiled_matmul_simd.pia) is the same kernel on `Pia.Simd`'s vector registers, with the lane count as one more integer.

A module exports a metaprogram by listing it in an interface with its result type, as `let meta define : item` ([ADR 0039](adr/0039-module-and-interface-syntax.md)). The interface artifact carries its definition, and an importer runs it by its qualified name, as `R.define "milli" (R.si "milli")`. The names its quotes use are the defining module's: an importer's own `ratio` does not capture `Pia.Core.Ratio.ratio`. The module must define every metaprogram its interfaces list (tests/modules/metaprograms.pia). An exported metaprogram names another module's items in full, as `Pia.Core.Ratio.num` in `Pia.Time`: an alias is the defining module's own, and its importers need not share it. They do import that module's interface. `Pia.Core.Ratio` is built this way.

An interface may also list what a metaprogram writes. A spec, generic or higher-order function is exported with its definition, so for one the source does not define, `piac --emit=interface` runs the module's metaprograms and writes the definition they made into the artifact as source. The interface's parameter names must be the definition's, so the quote writes them as they are, `$!v`. What that source could not say, such as a definition that binds a name and also uses the module's function of that name, is an error, and no artifact is written (`tests/modules/generated_exports.pia`, `tests/modules/generated_export_errors.pia`). A definition the interface exports may use an item that a metaprogram or a derive writes only if the interface lists that item, as for an item of the source (`tests/modules/generated_listed.pia`).

## Compile-time calls

A metaprogram may call an ordinary function of the program, a `let` with parameters that is not `let meta` ([ADR 0097](adr/0097-metaprograms-call-proved-library-code.md)). The name of such a function is its item, as syntax, as it always was for a generator that reads `params f`; applied to arguments, it runs compiled. The first call of a function takes the items it reaches from the program as the pass sees it, without the top-level calls, expands and generates them on their own, proves every goal, and compiles them for the host into an ORC JIT engine, the engine the REPL runs cells in (`src/comptime/Jit.cpp`). Later calls in the same expansion reuse it. `src/comptime/Comptime.cpp` is the host; the interpreter only sees `ComptimeHost`, so the meta engine keeps no LLVM dependency.

The function is refused, with the reason, unless:

- everything it reaches has a body to compile: no `extern`, and of imported code only what its interface shows the body of, such as `Pia.Mem.Vec`'s generic functions, or carries for compile-time calls (below). An imported function its interface shows only the signature of would be linked from the library's objects, which is not built yet;
- nothing it reaches uses `assume`, and every goal of what it reaches proves. A lowering is never used: the proved Pia body runs, as with `--lower=off`;
- its parameters and result cross, as the C entry point takes them ([codegen.md](codegen.md)):

| Pia | From a metaprogram | Back |
| --- | --- | --- |
| an integer, `bool` | an integer, a bool | the same |
| `[t]`, `[t; n]` of integers or `bool` | a list, or a string as its bytes | `[t; n]` as a list; a slice not yet |
| a record of integers, bools and such records | a list of its fields, in order | a list of its fields |
| `borrowed mutable [t]`, `inout mutable [t]` | `arena` only | |

A mutable slice is memory the function may write, so a metaprogram passes `arena`: memory mapped fresh for that call and unmapped after it, `--meta-memory` MiB (default 256) long, so `len` is that size over the element's. The pages are reserved, not committed, so only what the call touches costs memory. That is what lets library code that allocates run, `Pia.Mem`'s bump allocator over the arena and the `vec`s it lends. A variant, `option` or `result`, does not cross yet.

**Across modules.** A module's exported metaprogram may call the module's own ordinary functions. The interface lists the ones it calls, with their contracts, as any function is listed, and the interface artifact then carries their definitions, and those of the module's functions they call, as `@comptime` items. An importer compiles those definitions to run the call, and does not prove them again: the module's build proved them, as it proves every body an importer links against. `Pia.Test.Gen` calls `cover` and `sample` this way (`tests/meta/comptime_modules.pia`). The meta builtin `test_seed ()` is `piac --seed=N`'s `N`, or 0.

At each call, before anything runs:

1. Each argument must lie in its parameter's type: `square 70000` for a `u16` is an error.
2. Each `requires` is evaluated at the arguments, over mathematical integers in 128 bits (`src/meta/Pure.cpp`). It may call ordinary functions, which run compiled too, and spec functions, whose bodies are evaluated the same way at one step a call; a quantifier or anything else with no value is an error that says so.
3. The call is charged `1 + iterations + calls` steps, its `costs iterations` and `costs calls` bounds at the arguments. A function whose code loops needs `costs iterations`, one that recurses needs `costs calls`, and one that loops and calls needs both; with neither loops nor recursion, the charge is 1 plus the calls its body makes, counted along every path. The bounds are proved, so the charge is an upper bound on the work, and a call that would exceed the budget fails at the call with the bound, before it runs.

`--meta-stats` counts compile-time calls, the time spent running them (`compiled_ms`) and compiling them (`compile_ms`), on the metaprogram that made them, or `(top level)` for an argument of a top-level call.

With `--proof-cache=<dir>`, the object code compiled for a compile-time call is cached too, in `<dir>/compiled`, keyed by a SHA-256 of the function's code as generated, its embeds, the compiler (a `dev` piac by its own file's size and time, since it carries no commit) and the host's triple and CPU. A later run still expands, generates and proves the function, its proofs from the proof cache, and then loads the object instead of optimising and compiling it again, which is most of the time: the six calls of `tests/meta/comptime_buffers.pia` compile in about 0.3 s instead of 0.9 s, and a call that reaches `Pia.Mem.Vec` in 0.7 s instead of 1.9 s. `compiled_functions` and `cached` say how many it compiled and loaded. A build without MLIR (`-DPIA_NO_MLIR`, as the language server is built) has no host, and a compile-time call is an error there that says it needs piac built with MLIR.

## The expansion loop

Expansion runs in passes, to a fixed point (design.md, "Stages"). Each pass looks only at the items that existed when it started:

1. Each `@derive` runs.
2. Each top-level metaprogram call runs.
3. Each binary operator expands.

Code produced in one pass expands in the next. So `@derive(eq)` takes two passes: one makes `eq_pixel`, and the next expands the operators inside it.

A metaprogram sees a type only once it is defined. `fields t` on a record whose field types are not all defined yet defers the derive to the next pass. In this program the derive waits one pass for `make_byte` to define `byte`:

```ocaml
let wide = type { v : byte; w : u8 } @derive(eq)
let meta make_byte () : item = `( let byte = u8 )
make_byte ()
```

The loop stops when a pass changes nothing. A call whose argument is a name that nothing defines yet waits too, since another metaprogram may write it. A metaprogram still waiting then is an error that names what it needed. `--meta-cycles=N` (default 32) caps the passes that may produce code. Reaching the cap is an error that names the metaprograms still producing code. Once expansion stops, the `let meta` items and operator declarations are removed, and Sema sees ordinary code. Sema defines types in dependency order, so a generated type may come after its uses.

## Tests

`tests/meta/*.pia` are lit tests:

| Test | Covers |
| --- | --- |
| `derive.pia` | `@derive(eq)` and record `=`/`<>`, proved; deferral until a later pass defines a type |
| `operators.pia` | a user operator's precedence, renaming and `[toplevel]` resolution |
| `syntax_match.pia` | quoted patterns in a metaprogram's `match`: splices, `$_`, `$!x`, and operators in a pattern expanded as the code's were |
| `errors.pia` | undeclared operators, unknown derives, failing metaprograms, operators for a type |
| `waiting.pia`, `waiting_names.pia` | a derive waiting for a type that is never defined, and a call waiting for a function that another metaprogram writes |
| `subst_syntax.pia` | `subst` of an expression |
| `comptime_models.pia` | a compile-time call in a file whose model uses one of its types |
| `cycles.pia` | `--meta-cycles` and its default |
| `meta_stats.pia` | `--meta-stats`: runs, calls and steps per metaprogram, and a run that ran out of steps |
| `comptime.pia`, `comptime_buffers.pia`, `comptime_cache.pia`, `comptime_errors.pia`, `comptime_interface.pia`, `comptime_modules.pia`, `comptime_specs.pia`, `comptime_stack.pia` | compile-time calls of proved functions: loops and recursion with cost bounds, a `requires` that calls a function or a spec function, a module that claims an interface, strings, lists, records and `arena`, the compiled-code cache, what is refused, and a module's metaprogram calling the module's functions, with an array result and `test_seed`, and `stack f` in a function called at compile time |
| `shadowing.pia`, `builtin_name.pia` | the no-shadowing rule, and that quote binders never trip it |
| `comments.pia` | where comments attach, and that quotes, splices, derives and operators keep them |
| `doc_lint.pia` | a metaprogram that walks `listing ()` and insists on doc comments |
| `generators.pia`, `generator_errors.pia` | the list and signature builtins, a generator that writes one proved case per combination of bounds, and their errors; `tests/std/test_gen.pia` proves what `Pia.Test.Gen` writes |
| `tactic_errors.pia` | `@by` on something other than a lemma, tactics that are not total or pure, and tactics that return something other than proof steps; `tests/verify/tactics.pia` proves what tactics write |
| `literate.pia.md`, `literate_errors.pia.md`, `literate_unclosed.pia.md` | a literate program, proved, and its errors |

## Not yet

- operators for a type
- nested quotes
- a metaprogram's errors are reported at the expansion site, not inside the metaprogram
- module-level prelude import control
