<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/images/brand/logo-dark.svg">
  <img src="docs/images/brand/logo-light.svg" alt="The Pia logo: a lambda followed by the end-of-proof block" width="72">
</picture>

# Pia

**Pia is a programming language whose compiler proves your code correct before it runs.**

Every integer overflow, every array index and every contract in a Pia program is a proof obligation. The compiler discharges them at compile time with interval analysis and the [Z3](https://github.com/Z3Prover/z3) SMT solver. When a proof fails, you get a compile error with a counterexample: concrete inputs that break your code. When every proof succeeds, the checks are gone from the machine code, because they can never fail.

The name is the second half of *Sophia*, and it stands for **Proved In Advance**.

[Documentation](https://pia-lang.dev/) · [Getting started](docs/getting-started.md) · [Demo](docs/demo.md) · [Stream delineation](docs/streams.pia.md) · [Language tour](docs/tour.md) · [How verification works](docs/verification.md) · [The REPL and MCP server](docs/repl.md) · [Compared with other languages](docs/comparison.md) · [Status and roadmap](docs/status.md) · [Release notes](docs/releases/0.3.0.md) · [Contributing](CONTRIBUTORS.md) · [Sponsor](https://github.com/sponsors/deanberris)

**Try it cell by cell.** `pia repl` is a verified REPL: each cell is proved before it runs, and a redefinition that would break the code that uses it is refused. `pia mcp` serves the same session to an agent such as Claude over the Model Context Protocol, with a primer on the language, `:help` topics, a hint on every failed cell and what each proof cost. See [the REPL](docs/repl.md) and [agent skills](docs/agents.md).

**Use it from Claude Code.** The repository is a Claude Code plugin marketplace: `/plugin marketplace add pia-language/pia-lang` and then `/plugin install pia@pia-lang` install the agent skills, the `pia-lsp` language server for `.pia` files and the `pia mcp` REPL server. Both servers need `pia` and `pia-lsp` on your `PATH` ([agent skills](docs/agents.md#claude-code)).

## A first proof

Here is the classic way to average two bytes:

<!-- example: average.pia -->
<!-- expect: fail -->
```ocaml
let average (a : u8) (b : u8) : u8
  ensures 2 * result <= a + b && a + b <= 2 * result + 1
= (a + b) / 2
```

The postcondition after `ensures` says what `average` means. In most languages this compiles, and it is wrong for large inputs, because `a + b` overflows a byte. Pia refuses it, and says why:

```console
$ piac --verify average.pia
average.pia:3:6: failed: '+' does not overflow u8
  counterexample: a = 255, b = 255, result = 510
average.pia:3:11: proved: the divisor is not zero [intervals]
average.pia:3:11: proved: '/' does not overflow u8 [intervals]
average.pia:2:3: proved: the postcondition holds [presburger]
3 proved, 1 failed, 0 skipped
```

The fix is to add in a wider type. Now every goal is proved, including the postcondition and the narrowing of the result back to `u8`:

<!-- example: average_fixed.pia -->
```ocaml
let average (a : u8) (b : u8) : u8
  ensures 2 * result <= a + b && a + b <= 2 * result + 1
= let total : u16 = a + b in total / 2
```

```console
$ piac --verify average_fixed.pia
average_fixed.pia:3:23: proved: '+' does not overflow u16 [intervals]
average_fixed.pia:3:36: proved: the divisor is not zero [intervals]
average_fixed.pia:3:36: proved: '/' does not overflow u16 [intervals]
average_fixed.pia:3:3: proved: the value fits in u8 [presburger]
average_fixed.pia:2:3: proved: the postcondition holds [presburger]
5 proved, 0 failed, 0 skipped
```

Interval analysis settles the easy goals for free, and Z3 settles the rest. The counterexample is the input that breaks your code, so you know what to fix.

The proofs cost nothing at run time: a proved index has no bounds check and a proved sum has no overflow check. When arithmetic should clamp instead of failing, say so with `+|` or `@overflow(saturate)`, and the behaviour is defined, so there is nothing to prove. This loop adds two rows of pixels. The proofs show it is an elementwise map over buffers that cannot overlap, so piac raises it to a linalg map and vectorises it into NEON saturating adds, 64 bytes per iteration:

<!-- example: add_rows.pia -->
```ocaml
module Rows : RowOps

interface RowOps @abi(c) = sig
  let add_rows : (a : [u8]) -> (b : [u8]) -> (dst : out mutable [u8]) -> unit
    requires len a = len dst && len b = len dst
end

let add_rows (a : [u8]) (b : [u8]) (dst : out mutable [u8]) : unit
  requires len a = len dst && len b = len dst
= for i in 0..len dst do dst.[i] <- a.[i] +| b.[i] done
```

```console
$ piac --emit=asm add_rows.pia
...
LBB0_2:
	add	x10, x0, x8
	ldp	q1, q0, [x10, #32]
	ldp	q3, q2, [x10]
	add	x10, x2, x8
	ldp	q5, q4, [x10, #32]
	ldp	q7, q6, [x10]
	uqadd.16b	v3, v3, v7
	uqadd.16b	v2, v2, v6
	uqadd.16b	v1, v1, v5
	uqadd.16b	v0, v0, v4
...
```

The bounds goals inside the loop are proved first: `i < len dst` from the loop's range, and the precondition gives the other two lengths. `piac` generates code only when every goal is proved.

## What is in Pia

- **Proved, not checked.** Overflow, bounds, division by zero, preconditions, postconditions, assertions and quantified properties (`forall`, `exists`) are all proved at compile time. The strongest guarantee is the default, and weaker behaviour such as wrapping arithmetic is opt-in and explicit.
- **An ML-style language.** One `let` for every definition, including types, which are values. Curried functions, records as values, and range types such as `int{0..255}`.
- **Concurrency that is proved.** Generators, functions that wait, tasks and green threads on stacks proved big enough, and `spread`, a parallel loop whose iterations are proved to own what they write, on the CPU's cores or an Apple GPU ([the tour](docs/tour.md#parallel-loops), [the library](docs/library.md#tasks-beside-each-other)).
- **A standard library in Pia.** Allocators that free, vectors, maps and sets, text, JSON, linear algebra, sockets and files, each with contracts that callers prove against ([the library](docs/library.md)).
- **Metaprogramming from day one.** Operators are not built in: `+` is a metaprogram in the prelude that expands to `add`. Derives such as `@derive(eq)` generate code that is then type checked and proved like code you wrote.
- **Built on MLIR.** `piac` lowers Pia to its own MLIR dialects, proves the goals there, then compiles through LLVM to arm64 for Apple silicon, with NEON vectorisation, or to x86_64 Linux with AVX2.
- **Editor support.** A language server shows failed proofs and their counterexamples as you type, and a VS Code extension uses it.
- **A verified REPL.** `pia repl` builds up an environment one definition at a time, like a Lisp REPL, proving each one before it joins and running expressions with a JIT. `pia repl --json` and the MCP server `pia mcp` let scripts and agents use it ([The REPL](docs/repl.md)). A C or Pia program can [embed the same sessions](docs/embedding.md).
- **A build tool.** [`coal`](docs/coal.md) builds packages of modules and links a program only when every goal has a signed proof.

## Status

Pia is early and experimental, and syntax, flags and the ABI can all change between releases; each change that breaks source ships a [migration rule](docs/migrations.md). Built today: modules, generics and concepts, variants and recursive types, floats with proved error bounds, allocators and containers, theories, metaprograms, coroutines, tasks and parallel loops. Not built yet: `dyn`, refinement types on values, nested modules and channel protocols. [Status and roadmap](docs/status.md) has the details, and [the release notes](docs/releases/0.3.0.md) say what is new since 0.2. The first long programs are proved and run: [stream delineation](docs/streams.pia.md) and [sediment transport](docs/sediment.pia.md) over terrain, and [a small LLM](docs/llm.md).

## Installing

CI publishes the tools, built and proved, for macOS on arm64 and Linux on x86_64. This installs the latest, or updates it ([what it does](docs/agents.md)):

```sh
curl -fsSL https://raw.githubusercontent.com/pia-language/pia-lang/main/tools/release/pia-update | sh
```

## Building from source

Pia builds with [Bazel](https://bazel.build) through [Bazelisk](https://github.com/bazelbuild/bazelisk). The first build compiles the parts of LLVM and MLIR that Pia uses, so it takes a while.

```sh
bazel build //tools/piac //tools/pia-lsp //tools/pia
bazel test //...
```

See [Getting started](docs/getting-started.md) for the details, and [`editors/vscode`](editors/vscode/README.md) for the VS Code extension.

CI ([`.github/workflows/ci.yml`](.github/workflows/ci.yml)) runs `bazel build //...` and `bazel test //...` on GitHub-hosted Apple silicon macOS and Linux x86_64 runners for every pull request and every push to `main`. A run saves the Bazel disk cache once per set of dependencies, so only the first run builds LLVM, MLIR and Z3. A run that fails or times out saves what it built under its own key, and a failed run uploads its test logs.

## Learn more

- [Language tour](docs/tour.md): the language as it is implemented today, with every example checked by the test suite
- [How verification works](docs/verification.md): goals, intervals, Z3 and counterexamples
- [The REPL](docs/repl.md): `pia repl`, its JSON mode and the MCP server
- [The standard library](docs/library.md): every module, with what it gives
- [Building packages with coal](docs/coal.md), [embedding sessions](docs/embedding.md) and [coroutine patterns](docs/coroutine-patterns.md)
- [The feature index](docs/features.md): every built feature, with the page that explains it and a proved example
- [Language design](docs/design.md): the whole language as designed, including the parts still to come
- [Compiler architecture](docs/architecture.md), [grammar](docs/grammar.md), [IRGen](docs/irgen.md), [verifier](docs/verifier.md), [codegen](docs/codegen.md) and [metaprograms](docs/meta.md)
- [Architecture Decision Records](docs/adr/README.md): why Pia is the way it is
- [Style guide](docs/style.md): how the compiler, tools and documentation are written, for anyone sending a change

Every example in this README and in the user documentation is a test: `bazel test //tests/docs:doc_examples_test` runs each one through `piac` and compares the output.

## Contributing

Contributions are welcome, including ones written with AI tools, with or without attribution. You own what you submit, and it must pass the proofs and tests. [CONTRIBUTORS.md](CONTRIBUTORS.md) has the details.

## Sponsoring Pia

Pia is built in the open by one person. If you would like to support the work, you can [sponsor it on GitHub](https://github.com/sponsors/deanberris).

## License

Pia is licensed under the Apache License 2.0. See [LICENSE](LICENSE).
