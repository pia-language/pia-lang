// piac: the Pia compiler driver.
//
//   piac --emit=mlir file.pia       lower to the pia dialects and print (M4)
//   piac --verify file.pia          prove the program's obligations (M5)
//   piac --verify --emit=mlir ...   both; the report goes to stderr
//   piac --dump-smt file.pia        verify, printing each SMT query
//   piac --emit=obj -o f.o f.pia    verify, then compile to an object (M6)
//   piac --emit=asm|llvm|core ...   the same, stopping at assembly, LLVM IR
//                                   or the core MLIR dialects
//   piac --emit=msl file.pia        the same, printing the Metal Shading
//                                   Language of each spread placed on the
//                                   GPU instead of compiling it for Metal
//   piac --report=FILE ...          with --emit=obj|asm|llvm|core or
//                                   --verify, also write the goal report
//                                   to FILE, as --verify prints it, so a
//                                   test can read the proof a build did
//                                   instead of proving the module again
//   piac --test file.pia            --verify with the file's @test items,
//                                   then compile the file with a caller
//                                   for each generated run case (an
//                                   extern's rows, G.examples, and with
//                                   --run-proved a proved function's rows)
//                                   and check their ensures at run time
//                                   (ADR 0093): the C harness is built
//                                   with $CC and the --test-link=FILE
//                                   sources or objects, or only written to
//                                   --harness=FILE with the object to
//                                   --test-object=FILE; --dump-cases lists
//                                   the cases and their inputs; --seed=N
//                                   mixes N into every sampled row's seed;
//                                   --runs=N random rows for each property
//                                   (ADR 0101), a failing one made smaller
//                                   in --shrink-budget=N replays (500);
//                                   --cases=DIR keeps failing rows in
//                                   DIR/<file>.cases.pia and checks them
//   piac --allow-unproved=SPEC ...  let --verify and codegen accept unproved
//                                   obligations:
//                                   all of them in function SPEC, or the ones
//                                   at SPEC = file:line or file:line:col
//   piac --optimise-from=trusted    let codegen also use facts whose
//                                   proofs rest on a trusted item (an
//                                   extern's contract, an `assume`, an
//                                   unmodelled axiom), each listed in the
//                                   trust report; =proved, the default,
//                                   uses only proved facts (ADR 0098)
//   piac --solver-timeout=MS ...    give Z3 MS milliseconds per obligation
//                                   (default 600000, a safety net only)
//   piac --solver-rlimit=N ...      give Z3 a deterministic resource limit
//                                   of N per obligation (default
//                                   1200000000, as pia_object passes)
//   piac --solver-cost file.pia     --verify, also printing each proved
//                                   goal's Z3 resource count
//   piac --goal-times file.pia      --verify, also printing how long each
//                                   proved goal took to solve, in ms
//   piac --jobs=N ...               solve goals on N threads (default:
//                                   $PIA_JOBS if set, else one per core;
//                                   the report is the same)
//   piac --verify-only=SPEC ...     --verify only the goals SPEC selects: a
//                                   function, a module (file.pia) or a
//                                   location file:line[:col]; repeatable
//   piac --proof-cache=DIR ...      skip goals proved before, keyed by the
//                                   hash of each query
//   piac --proofs=DIR ...           take each goal a builder-signed
//                                   verdict in DIR proves (ADR 0115)
//   piac --goals=DIR --proofs=DIR   and, by the module's signed manifest
//                                   in DIR, do not even encode those goals
//   piac --slice ...                first try each goal with only the
//                                   assumptions it shares symbols with
//                                   (by default, only in a function with
//                                   a buffer of records, and only when
//                                   that drops a declaration)
//   piac --no-slice ...             always solve each goal's full query
//   piac --no-int-blast ...         bit-blast every goal, nonlinear ones
//                                   too (ADR 0066)
//   piac --no-presburger ...        send affine goals to Z3 too, instead
//                                   of deciding them with FPL (ADR 0020)
//   piac --presburger-check ...     solve the goals FPL proves with Z3 as
//                                   well, failing any Z3 refutes (tests)
//   piac --check-goal-keys ...      with --proof-cache, encode the goals
//                                   whose keys find a proof as well, failing
//                                   any whose query is another one (tests)
//   piac --goal-stats=<file> ...    write one JSON line per goal: the stage
//                                   that decided it, what it cost, and what
//                                   its query holds, quantifiers by origin
//                                   (docs/verifier.md, "Statistics")
//   piac --verify-stats ...         print a summary of the proof work, and
//                                   how long it took, to stderr; with
//                                   theories, each axiom's triggers and the
//                                   axioms each goal was given
//   piac --trust-report ...         with --verify, list the trusted items
//                                   the proofs rest on: today, the axioms
//                                   of theories with no model, and each
//                                   such theory's consistency check
//   piac --trust-report --why ...   also list, for each trusted axiom, the
//                                   goals whose proofs used it
//   piac --lower=off ...            compile each function marked @lower
//                                   from its Pia body, not its MLIR form,
//                                   for differential tests (ADR 0065);
//                                   --lower=on, the default, uses the MLIR
//   piac --check-vacuity ...        with --verify, solve each goal proved
//                                   with a trusted axiom or an `assume`
//                                   again without its negation, and fail
//                                   it if its hypotheses contradict each
//                                   other (ADR 0036, step 7), and each
//                                   extern whose own contract does (#2531)
//   piac --explain-overloads=F:L .. for each overloaded or generic call on
//                                   line L of F, print its candidates,
//                                   why each removed one was, and which
//                                   one it chose, as notes on stderr
//   piac --no-lint[=NAME] ...       turn off every lint, or the one named
//                                   (ADR 0037, docs/idioms.md); repeatable
//   piac --costly-goal=N ...        warn about a goal whose Z3 resource
//                                   count is N or more (default 10% of the
//                                   rlimit); 0 turns the warning off
//   piac --costly-clauses=N ...     likewise for a goal for which Z3 made
//                                   N clauses or more (ADR 0113); 0 off
//   piac --target=<triple> --cpu=<name> -O<n>   code generation options
//   piac --heap-bytes=N ...         address space the default heaps
//                                   reserve, the model's heap_bytes
//                                   (#1375; 256 MiB to 512 GiB)
//   piac -g ...                     DWARF debug info: a line for each
//                                   instruction (#658, docs/codegen.md)
//   piac --version                  print piac's version, the Pia ABI
//                                   version and the solver's (ADR 0073),
//                                   and which signed release it is
//   piac --require-released ...     do nothing and fail unless a signed
//                                   release names this piac (ADR 0111)
//   piac --solver-signature         print the SHA-256 of the pia-solve built
//                                   with this piac (ADR 0115)
//   piac --signature                print the SHA-256 of this piac, measured
//                                   now, which its manifests record
//   piac --library-dir              print where a toolchain keeps the proved
//                                   library that came with this piac
//                                   (ADR 0138), whether it is there or not
//   piac --emit=goals -o DIR f.pia  --verify, but write each SMT goal to
//                                   DIR as a goal file named by its SHA-256
//                                   instead of solving it (ADR 0115), and
//                                   the module's manifest, sealed with
//                                   --signer=ID's key from PIA_BUILDER_KEY;
//                                   --as-obj lists the goals --emit=obj
//                                   would, for a build that compiles it;
//                                   with --obj=F it also compiles F now,
//                                   its goals assumed: `manifest pending`
//   piac --check-proofs F --goals=D --proofs=V -o OUT
//                                   F, marked `manifest checked`, if every
//                                   goal its manifest lists has a signed
//                                   proof (ADR 0115, amendment 1) by the
//                                   key its certificate names as signer: a
//                                   builder's, or with --local-key=K.pub
//                                   that key
//   piac --solve -o DIR GOALS...    decide goal files as pia-solve does,
//                                   writing a .verdict for each to DIR
//   piac --solve --show GOALS...    print goal files, verdicts and manifests
//                                   as text
//   piac migrate [--from=V] [--check] file...
//                                   rewrite old forms to new ones and list
//                                   what needs a person, then prove each
//                                   rewritten file (ADR 0073, section 5)
//   piac --dump-ast file.pia        print the syntax tree
//   piac --dump-expanded file.pia   print it after metaprograms run (M7)
//   piac --meta-cycles=N ...        cap metaprogram expansion at N passes
//   piac --meta-stats ...           print each metaprogram's runs, steps
//                                   and time to stderr (ADR 0097)
//   piac --stats=<file> ...         write each phase's time, the IR and goal
//                                   counts and peak RSS as JSON (ADR 0099)
//   piac --meta-memory=MiB ...      the arena a compile-time call that
//                                   allocates gets (default 256)
//   piac --dump-tokens file.pia     print the token stream
//   piac --check file.pia           parse and report errors only
//   piac --fragment=contracts ...   parse a file of contract clauses
//   piac --comments --dump-ast ...  also print comment nodes (ADR 0029);
//                                   works with --dump-expanded too
//   piac --literate file.pia.md     read Markdown with code in ```pia blocks;
//                                   implied by a .pia.md file name
//
// Exit status: 0 on success, 1 on an error in the program or an obligation
// that does not hold, 2 on a usage error.
//
// Built with -DPIA_NO_MLIR, piac has only the front end and needs no LLVM
// (README, "Front end without Bazel").

#include <algorithm>
#include <array>
#include <cctype>
#include <climits>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <optional>
#include <set>
#include <sstream>
#include <string>
#include <string_view>
#include <vector>

#include "Stats.h"
#include "TestMode.h"
#include "TestRun.h"
#include "meta/Expand.h"
#include "migrate/Migrate.h"
#include "syntax/Embeds.h"
#include "syntax/Init.h"
#include "syntax/Interfaces.h"
#include "syntax/Lean.h"
#include "syntax/Lexer.h"
#include "syntax/Lint.h"
#include "syntax/Parser.h"
#include "syntax/Syntax.h"
#include "version/Version.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/StringMap.h"
#include "llvm/ADT/StringRef.h"

#ifndef PIA_NO_MLIR
#include "CaseFile.h"
#include "Evidence.h"
#include "Needless.h"
#include "Refine.h"
#include "cert/Advisory.h"
#include "cert/Certificate.h"
#include "cert/Release.h"
#include "codegen/Codegen.h"
#include "codegen/ExecutableContracts.h"
#include "codegen/Lowerings.h"
#include "comptime/Comptime.h"
#include "dialect/PiaDialect.h"
#include "gpu/Place.h"
#include "gpu/Spirv.h"
#include "irgen/IRGen.h"
#include "irgen/Refinements.h"
#include "irgen/Suspends.h"
#include "irgen/Target.h"
#include "irgen/Theories.h"
#include "mlir/Dialect/Arith/IR/Arith.h"
#include "mlir/Dialect/Func/IR/FuncOps.h"
#include "mlir/Dialect/MemRef/IR/MemRef.h"
#include "mlir/Dialect/SCF/IR/SCF.h"
#include "mlir/IR/Diagnostics.h"
#include "mlir/IR/MLIRContext.h"
#include "mlir/Parser/Parser.h"
#include "orders/Program.h"
#include "pia-solve/Signature.h"
#include "security/builders/Builders.h"
#include "security/roots/Roots.h"
#include "sema/State.h"
#include "sign/Sign.h"
#include "support/Cat.h"
#include "transforms/ScalarizeRecords.h"
#include "verify/GoalFile.h"
#include "verify/RowSeeds.h"
#include "verify/Varying.h"
#include "verify/Verifier.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/IR/LLVMContext.h"
#include "llvm/IR/Module.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/FileUtilities.h"
#include "llvm/Support/MemoryBuffer.h"
#include "llvm/Support/Path.h"
#include "llvm/Support/Program.h"
#include "llvm/Support/SHA256.h"
#include "llvm/Support/SourceMgr.h"
#include "llvm/Support/raw_ostream.h"
#endif

namespace {

int usage() {
  std::cerr
      << "usage: piac (--verify | --emit=mlir | --dump-ast | "
         "--dump-expanded | --dump-tokens | --check) "
         "[--fragment=contracts] [--meta-cycles=N] [--meta-stats] "
         "[--meta-memory=MiB]\n"
         "             [--literate] [--comments] [--solver-timeout=<ms>]\n"
         "             [--solver-rlimit=<n>] [--solver-cost] [--goal-times] "
         "[--jobs=<n>]\n"
         "             "
         "[--verify-only=<function>|<file.pia>|<file:line[:col]>]...\n"
         "             [--proof-cache=<dir>] [--proofs=<dir> [--goals=<dir>]] "
         "[--slice | --no-slice] "
         "[--no-int-blast] [--no-presburger] [--presburger-check] "
         "[--check-goal-keys] "
         "[--verify-stats] [--goal-stats=<file>] [--stats=<file>] "
         "[--core-file=<file>] "
         "[--trust-report [--why]] "
         "[--check-vacuity]\n"
         "             [--explain-overloads=<file:line>]\n"
         "             [--no-lint[=<name>]]... [--costly-goal=<n>] "
         "[--costly-clauses=<n>]\n"
         "             [--allow-unproved=<function>|<file:line[:col]>]... "
         "[--lean-receipt=<file>]...\n"
         "             [--report=<file>] <file.pia>\n"
         "       piac --test [--run-proved] [--dump-cases] [--seed=N] "
         "[--harness=<out.c> --test-object=<out.o>]\n"
         "             [--runs=N] [--shrink-budget=N] [--cases=<dir>] "
         "[--test-link=<file.c|file.o|file.bc>]...\n"
         "             [--max-orders=<n>] [--anyorder=<out.bc>] <file.pia>, "
         "with "
         "--verify's options\n"
         "       piac --version [--advisories=<dir>]...\n"
         "       piac --require-released ...\n"
         "       piac --solver-signature\n"
         "       piac --signature\n"
         "       piac --library-dir\n"
         "       piac --emit=goals [--signer=<key id>] [--as-obj "
         "[--obj=<out.o>]] "
         "[--goals=<dir>] "
         "-o <dir> "
         "<file.pia>, "
         "with --verify's options\n"
         "       piac --check-proofs <object> --goals=<dir> --proofs=<dir> "
         "[--report-from=<file> --report=<file>] "
         "[--bitcode-from=<file.bc> --bitcode=<out.bc>] "
         "[--local-key=<file.pub>] -o <out.o>\n"
         "       piac --solve [--jobs=<n>] [--solver-timeout=<ms>] "
         "[--signer=<key id>] -o <dir> "
         "<file.goal | dir>...\n"
         "       piac --solve --show <file>...\n"
         "       piac migrate [--from=<version>] [--check] <file>...\n"
         "       piac --emit=interface -o <dir> <file.pia>\n"
         "       piac --emit=imports [-o <file>] <file.pia>\n"
         "       piac --emit=lean [-o <Statements.lean>] <file.pia>\n"
         "       piac --emit=spirv -o <out.spv> <file.mlir>\n"
         "       piac --link [--emit=asm] [--keep-symbols] "
         "[--spread-runtime=<module.bc>]... -o <out.o> "
         "[--target=<triple>] "
         "[--cpu=<name>] [-O<n>] [-g] <module.bc>...\n"
         "       piac --every-order [--max-orders=<n>] [--calls=<f>,<g>...] "
         "<module.bc>...\n"
         "       piac --emit=(obj|bc|asm|llvm|core|msl) [-o <out>] "
         "[--target=<triple>] [--cpu=<name>] [-O<n>] [-g] [--lower=on|off]\n"
         "             [--optimise-from=proved|trusted] "
         "[--allow-unproved=<function>|<file:line[:col]>]... "
         "[--report=<file>] [--bitcode=<out.bc>] [--heap-bytes=<n>] "
         "<file.pia>\n"
         "       Every mode but --emit=interface and --emit=imports takes "
         "[--iface-path=<dir>]... [--iface-dep-path=<dir>]... "
         "[--embed-path=<dir>]... "
         "[--embed=<logical>=<path>]... [--advisories=<dir>]...\n";
  return 2;
}

#ifndef PIA_NO_MLIR
// Leaves no file behind for an object that was refused, so a build cannot
// link it. Removes only a regular file, never a device such as /dev/null.
void discard(llvm::raw_fd_ostream &out, const std::string &output) {
  if (output.empty() || output == "-")
    return;
  out.close();
  llvm::sys::fs::remove(output);
}

// Parses an MLIR file holding a gpu.module, lowers it to SPIR-V and writes
// the binary to `output`.
int emitSpirv(const std::string &file, const std::string &output) {
  mlir::DialectRegistry registry;
  pia::gpu::registerDialects(registry);
  mlir::MLIRContext ctx(registry);
  auto buffer = llvm::MemoryBuffer::getFile(file);
  if (!buffer) {
    std::cerr << file << ": " << buffer.getError().message() << "\n";
    return 1;
  }
  llvm::SourceMgr sm;
  sm.AddNewSourceBuffer(std::move(*buffer), llvm::SMLoc());
  mlir::SourceMgrDiagnosticHandler diagnostics(sm, &ctx);
  mlir::OwningOpRef<mlir::ModuleOp> module =
      mlir::parseSourceFile<mlir::ModuleOp>(sm, &ctx);
  if (!module)
    return 1;
  if (mlir::failed(pia::gpu::lowerToSpirv(*module)))
    return 1;
  llvm::SmallVector<uint32_t> binary;
  if (mlir::failed(pia::gpu::serializeSpirv(*module, binary)))
    return 1;
  std::error_code ec;
  llvm::raw_fd_ostream out(output, ec, llvm::sys::fs::OF_None);
  if (ec) {
    std::cerr << output << ": " << ec.message() << "\n";
    return 1;
  }
  out.write(reinterpret_cast<const char *>(binary.data()),
            binary.size() * sizeof(uint32_t));
  return 0;
}
#endif

#ifndef PIA_NO_MLIR
// --- lemmas proved in Lean (ADR 0061) -------------------------------------

// The statement hash: the SHA-256 of a statement's Lean text and of the
// definitions it uses, in hex.
std::string statementHash(const std::string &text) {
  std::array<uint8_t, 32> digest = llvm::SHA256::hash(llvm::ArrayRef<uint8_t>(
      reinterpret_cast<const uint8_t *>(text.data()), text.size()));
  return llvm::toHex(digest, /*LowerCase=*/true);
}

// The name of the file's module, or "" for a program. An attribute of the
// file, such as `@trusted`, may stand before its `module` line.
std::string moduleName(const pia::syntax::Node &tree) {
  for (const pia::syntax::NodePtr &item : tree.kids)
    if (item->kind == pia::syntax::NodeKind::ModuleHeader)
      return item->text;
  return {};
}

// The Lean namespace of a file's statements: its module, or else its file
// name, as in `Pia.Drop` or `gauss`.
std::string leanNamespace(const pia::syntax::Node &tree,
                          const std::string &file) {
  if (std::string name = moduleName(tree); !name.empty())
    return name;
  std::string base = file.substr(file.find_last_of('/') + 1);
  base = base.substr(0, base.find('.'));
  std::string ns;
  for (char c : base)
    ns += std::isalnum(static_cast<unsigned char>(c)) ? c : '_';
  if (ns.empty() || std::isdigit(static_cast<unsigned char>(ns[0])))
    ns = pia::cat("Pia_", ns);
  return ns;
}

// `piac --emit=lean`'s file: a header naming each statement with its hash,
// which the receipt writer copies, then the definitions.
std::string leanFileText(const pia::syntax::LeanFile &lean,
                         const std::string &file) {
  // Mathlib's ℝ for `real` (ADR 0061); an import comes before anything.
  // A pinned term such as `Real.sin` may be anywhere in Mathlib.
  std::string out;
  if (lean.real)
    out = lean.pinned ? "import Mathlib\n\n"
                      : "import Mathlib.Basic.Real.Basic\n\n";
  out += pia::cat(
      "-- The statements of the lemmas of ", file,
      " proved in Lean, written by\n"
      "-- `piac --emit=lean` (ADR 0061). Do not edit: a receipt names each\n"
      "-- statement by the SHA-256 of its text and the definitions it uses.\n");
  for (const pia::syntax::LeanStatement &s : lean.statements) {
    out += pia::cat("-- pia-lean-statement ", s.lemma, " ", s.theorem, " ",
                    statementHash(s.closure), "\n");
    for (const auto &[member, term] : s.pins)
      out +=
          pia::cat("-- pia-lean-pin ", s.lemma, " ", member, " ", term, "\n");
  }
  return pia::cat(out, "set_option linter.unusedVariables false\n\n",
                  lean.text);
}

// A receipt, which the pia_lean_proof rule writes once Lean has checked a
// proof: `key value` lines, one receipt per `pia-lean-receipt 1` line.
struct LeanReceipt {
  std::string lemma, statement, theorem, toolchain;
  std::vector<std::string> axioms;
};

bool readReceipts(const std::string &path, std::vector<LeanReceipt> &out) {
  std::ifstream in(path);
  if (!in) {
    std::cerr << "piac: cannot open the Lean receipt " << path << "\n";
    return false;
  }
  std::string line;
  bool any = false;
  while (std::getline(in, line)) {
    std::istringstream words(line);
    std::string key;
    if (!(words >> key) || key[0] == '#')
      continue;
    if (key == "pia-lean-receipt") {
      std::string version;
      words >> version;
      if (version != "1") {
        std::cerr << "piac: " << path << ": a Lean receipt of version '"
                  << version << "', and this piac reads version 1\n";
        return false;
      }
      out.emplace_back();
      any = true;
      continue;
    }
    if (!any) {
      std::cerr << "piac: " << path << " is not a Lean receipt\n";
      return false;
    }
    LeanReceipt &r = out.back();
    std::string value;
    if (key == "axioms") {
      while (words >> value)
        r.axioms.push_back(value);
      continue;
    }
    words >> value;
    if (key == "lemma")
      r.lemma = value;
    else if (key == "statement")
      r.statement = value;
    else if (key == "theorem")
      r.theorem = value;
    else if (key == "toolchain")
      r.toolchain = value;
  }
  return true;
}

// Whether a Lean axiom is one that `native_decide` adds, trusting Lean's
// compiler: `Lean.ofReduceBool` and `Lean.trustCompiler`, and, from Lean
// 4.36, one per use named after the theorem,
// `T._native.native_decide.ax_1_1`.
bool trustsCompiler(const std::string &axiom) {
  return axiom == "Lean.ofReduceBool" || axiom == "Lean.trustCompiler" ||
         axiom.find("._native.native_decide.") != std::string::npos;
}

// Whether each lemma's receipt proves the statement it has now. A receipt
// for an older statement is stale, so its goal fails, as ADR 0061 says.
// `trusted` is whether the file is `@trusted`, which a proof that trusts
// Lean's compiler needs.
std::map<std::string, pia::verify::Options::LeanProof>
checkLean(const pia::syntax::LeanFile &lean,
          const std::vector<LeanReceipt> &receipts, bool trusted) {
  std::map<std::string, pia::verify::Options::LeanProof> out;
  for (const pia::syntax::LeanStatement &s : lean.statements) {
    std::string hash = statementHash(s.closure);
    const LeanReceipt *best = nullptr;
    for (const LeanReceipt &r : receipts)
      if (r.lemma == s.lemma &&
          (!best || (r.statement == hash && r.theorem == s.theorem)))
        best = &r;
    if (!best)
      continue;
    pia::verify::Options::LeanProof &p = out[s.lemma];
    p.theorem = best->theorem;
    p.statement = best->statement;
    p.toolchain = best->toolchain;
    p.axioms = best->axioms;
    // The terms are part of the statement, so a receipt whose hash agrees
    // is for these.
    p.theory = s.theory;
    p.pins = s.pins;
    if (best->theorem != s.theorem) {
      p.why = "receipt for another theorem";
      p.hint = pia::cat("the receipt is for the Lean theorem '", best->theorem,
                        "', and the lemma names '", s.theorem, "'");
    } else if (best->statement != hash) {
      p.why = "stale receipt";
      p.hint = "the statement or a definition it uses changed since the "
               "proof was checked; build its pia_lean_proof target again";
    } else {
      // Lean's own axioms, and those of `native_decide`, which trusts the
      // compiler. Anything else, `sorryAx` above all, proves nothing.
      // `native_decide` trusts that Lean's compiler evaluates the decision
      // procedure correctly, which is trust like an `assume`'s: only a
      // `@trusted` file may rely on it (ADR 0061, section 4).
      static const std::set<std::string> allowed = {
          "propext", "Classical.choice", "Quot.sound"};
      for (const std::string &x : best->axioms) {
        if (allowed.count(x))
          continue;
        if (!trustsCompiler(x)) {
          p.why = pia::cat("axiom ", x);
          p.hint = pia::cat("the Lean proof depends on the axiom '", x,
                            "', so it proves nothing");
          break;
        }
        p.trustsCompiler = true;
        if (!trusted) {
          p.why = "native_decide";
          p.hint = "the Lean proof uses native_decide, which trusts Lean's "
                   "compiler; prove it with decide, or mark the file "
                   "@trusted to list the trust in its certificate";
          break;
        }
      }
      p.proved = p.why.empty();
    }
  }
  return out;
}
#endif

// Which lints are on: all but those --no-lint names, or none.
struct LintSwitch {
  bool all = true;
  std::vector<std::string> off;
  bool on(const std::string &name) const {
    if (!all) return false;
    for (const std::string &o : off)
      if (o == name) return false;
    return true;
  }
};

#ifndef PIA_NO_MLIR
// Prints one line per obligation and a summary. Returns whether any failed.
bool report(const std::vector<pia::verify::Outcome> &outcomes, std::ostream &os,
            bool showCost = false, const pia::verify::Stats *stats = nullptr,
            bool showMs = false) {
  using pia::verify::Status;
  int proved = 0, failed = 0, skipped = 0;
  for (const pia::verify::Outcome &o : outcomes) {
    switch (o.status) {
      case Status::Proved:
        ++proved;
        // A goal of a generic's proof over sorts says so, whatever proved
        // it (ADR 0043).
        os << o.where << ": proved: " << o.claim << " ["
           << (o.generic ? "generic" : o.method) << "]";
        if (showCost && o.cost) os << " (cost " << o.cost << ")";
        // The clauses Z3 made (ADR 0113), which count the circuits it
        // bit-blasts during the search, where the resource count does not.
        if (showCost && o.clauses)
          os << " (clauses " << o.clauses << ")";
        // Wall-clock time depends on the machine and the load; cost does
        // not. Both are wanted when a proof is slow but cheap.
        if (showMs && o.ms > 0)
          os << " (" << static_cast<long long>(o.ms) << " ms)";
        os << "\n";
        break;
      case Status::Skipped:
        ++skipped;
        os << o.where << ": skipped: " << o.claim << " [" << o.method << "]\n";
        break;
      case Status::Failed:
        ++failed;
        os << o.where << ": failed: " << o.claim;
        if (o.method != "counterexample") os << " [" << o.method << "]";
        if (o.generic) os << " [generic]";
        os << "\n";
        // A goal with no values to show, false in a model (ADR 0036).
        if (o.counterexample.empty() && !o.model.empty())
          os << "  false in the model '" << o.model << "'\n";
        if (!o.counterexample.empty() || o.folded) {
          os << "  counterexample";
          if (!o.model.empty()) os << " in the model '" << o.model << "'";
          os << ":";
          const char *sep = " ";
          for (const pia::verify::ModelValue &v : o.counterexample) {
            os << sep << v.name << " = " << v.value;
            sep = ", ";
          }
          // The fields only opaque functions read, counted (#1264).
          if (o.folded)
            os << sep << (o.counterexample.empty() ? "" : "and ") << o.folded
               << (o.folded == 1 ? " field" : " fields")
               << " only opaque functions read";
          os << "\n";
        }
        if (!o.hint.empty()) os << "  hint: " << o.hint << "\n";
        break;
    }
  }
  // The generics proved only at their instances, and why (ADR 0043).
  if (stats)
    for (const auto &n : stats->notParametric)
      os << n[0] << ": not proved generically: '" << n[1]
         << "' is proved at each instance, since " << n[2] << " [generic]\n";
  os << proved << " proved, " << failed << " failed, " << skipped
     << " skipped\n";
  return failed > 0;
}

// `--report=<file>`: the report --verify prints, written to `path`.
// pia_library keeps it as an output, so a test checks the goals the build
// proved without proving the module a second time. Returns whether it was
// written.
bool writeReport(const std::string &path,
                 const std::vector<pia::verify::Outcome> &outcomes,
                 const pia::verify::Stats &stats) {
  std::ofstream out(path, std::ios::binary);
  report(outcomes, out, false, &stats);
  out.close();
  if (out)
    return true;
  std::cerr << "piac: cannot write " << path << "\n";
  return false;
}

// Whether `--allow-unproved=spec` accepts the unproved obligation `o`: a
// spec without ':' names a function, and one with ':' is a location,
// "file:line" (any column) or "file:line:col".
bool allows(const std::string &spec, const pia::verify::Outcome &o) {
  if (spec.find(':') == std::string::npos) return o.function == spec;
  return o.where == spec || o.where.rfind(pia::cat(spec, ":"), 0) == 0;
}

// The unproved obligations that no `--allow-unproved` accepts. Counts the
// accepted ones in `allowed`, and warns about each flag that accepts none.
std::vector<const pia::verify::Outcome *> unaccepted(
    const std::vector<pia::verify::Outcome> &outcomes,
    const std::vector<std::string> &allowUnproved, size_t &allowed) {
  std::vector<const pia::verify::Outcome *> out;
  std::vector<bool> used(allowUnproved.size(), false);
  for (const pia::verify::Outcome &o : outcomes) {
    if (o.status != pia::verify::Status::Skipped) continue;
    bool ok = false;
    for (size_t i = 0; i < allowUnproved.size(); ++i)
      if (allows(allowUnproved[i], o)) used[i] = ok = true;
    if (ok)
      ++allowed;
    else
      out.push_back(&o);
  }
  for (size_t i = 0; i < allowUnproved.size(); ++i)
    if (!used[i])
      std::cerr << "piac: warning: --allow-unproved=" << allowUnproved[i]
                << " matches no unproved obligation\n";
  return out;
}

// Asks the solver for rows that meet the requires of each property that will
// run (ADR 0101, section 2), which the generator may seldom draw.
void findRows(mlir::ModuleOp module,
              std::vector<pia::testmode::RunCase> &cases) {
  auto function = [&](const std::string &name) {
    auto f = module.lookupSymbol<mlir::func::FuncOp>(name);
    return f ? f
             : module.lookupSymbol<mlir::func::FuncOp>(
                   std::string(pia::sema::kStatefulPrefix) + name);
  };
  for (pia::testmode::RunCase &c : cases) {
    pia::testmode::Property &p = c.property;
    if (!c.isProperty() || c.isRow() || !p.run)
      continue;
    mlir::func::FuncOp prop = function(p.prop), draw = function(c.caller);
    if (!prop || !draw)
      continue;
    pia::verify::SeedOptions options;
    options.size = p.maxSize;
    options.drawn = p.drawn;
    options.seed = p.seed;
    for (std::vector<uint64_t> &row :
         pia::verify::rowSeeds(module, prop, draw, options))
      p.seeds.emplace_back(row.begin(), row.end());
  }
}

// What the proof made of each property of `piac --test` (ADR 0101, section
// 1). Adds the function of each one the solver gave up on to `gaveUp`, and
// makes its goal one that is not proved rather than one that failed: no
// counterexample says it is false, so its runs are worth having.
void classifyProperties(mlir::ModuleOp module,
                        std::vector<pia::verify::Outcome> &outcomes,
                        std::vector<pia::testmode::RunCase> &cases,
                        bool runProved, std::set<std::string> &gaveUp) {
  for (pia::testmode::RunCase &c : cases) {
    if (!c.isProperty())
      continue;
    // The property's function calls f, by the symbol of the overload the
    // case is for.
    std::set<std::string> called;
    if (auto prop = module.lookupSymbol<mlir::func::FuncOp>(c.property.prop))
      prop.walk([&](mlir::func::CallOp call) {
        llvm::StringRef name = call.getCallee();
        if (name.consume_front(c.function) &&
            (name.empty() ||
             !(llvm::isAlnum(name[0]) || name[0] == '_' || name[0] == '\'')))
          called.insert(call.getCallee().str());
      });
    std::set<std::string> items;
    bool open = false;
    for (const std::string &f : called) {
      for (pia::verify::Outcome &o : outcomes) {
        if (o.function != f || o.status == pia::verify::Status::Proved)
          continue;
        if (o.status == pia::verify::Status::Failed) {
          if (!llvm::StringRef(o.method).starts_with("the solver gave up"))
            continue;
          o.status = pia::verify::Status::Skipped;
        }
        open = true;
        gaveUp.insert(f);
      }
      std::set<std::string> behind =
          pia::verify::trustBehind(module, outcomes, f);
      items.insert(behind.begin(), behind.end());
    }
    pia::testmode::Property &p = c.property;
    p.restsOn.clear();
    for (const std::string &i : items)
      p.restsOn += (p.restsOn.empty() ? "" : ", ") + i;
    p.proof = open            ? pia::testmode::Proof::Unproved
              : items.empty() ? pia::testmode::Proof::Proved
                              : pia::testmode::Proof::Rests;
    // The proof of a walk leaves out what each step is checked against,
    // the reference model.
    if (p.walk && !open) {
      p.proof = pia::testmode::Proof::Tested;
      p.restsOn.clear();
    }
    p.run = runProved || p.proof != pia::testmode::Proof::Proved;
  }
}

// The unproved obligations some `--allow-unproved` accepts, which are
// trusted items (docs/abi.md, "Trusted items"; #1150). A goal written to
// its file by --emit=goals is pia-solve's to decide, not unproved.
std::vector<const pia::verify::Outcome *>
allowedUnproved(const std::vector<pia::verify::Outcome> &outcomes,
                const std::vector<std::string> &allowUnproved) {
  std::vector<const pia::verify::Outcome *> out;
  for (const pia::verify::Outcome &o : outcomes) {
    if (o.status != pia::verify::Status::Skipped || !o.goalFile.empty())
      continue;
    if (std::any_of(allowUnproved.begin(), allowUnproved.end(),
                    [&](const std::string &spec) { return allows(spec, o); }))
      out.push_back(&o);
  }
  return out;
}

// The default --costly-clauses (ADR 0113). See its measurement in
// docs/adr/0113-count-the-clauses-z3-makes.md.
constexpr unsigned long long kCostlyClauses = 20000000;

// The costly_goal lint (ADR 0037): a goal the solver found hard. It reads
// the cost each goal took, so it runs after verification, not on syntax.
// A goal is costly by either of Z3's counts (ADR 0113): its resource count,
// or the clauses it made, which also count the circuits it bit-blasts
// during the search. A threshold of 0 turns that count's check off.
void warnCostly(const std::vector<pia::verify::Outcome> &outcomes,
                unsigned long long threshold, unsigned rlimit,
                unsigned long long clauseThreshold) {
  for (const pia::verify::Outcome &o : outcomes) {
    if (o.status != pia::verify::Status::Proved)
      continue;
    bool byCost = threshold && o.cost >= threshold;
    bool byClauses = clauseThreshold && o.clauses >= clauseThreshold;
    if (!byCost && !byClauses)
      continue;
    if (!byCost) {
      std::cerr << o.where << ": warning: proving that " << o.claim << " in '"
                << o.function << "' made " << o.clauses
                << " clauses, though it cost only " << o.cost
                << "; Z3 bit-blasts each division or remainder it meets "
                   "during the search, which its resource count does not "
                   "count, and a division under a quantifier is the usual "
                   "cause: state the fact without the division, such as a "
                   "shift and a mask by a power of two, or prove it once as "
                   "a 'let lemma'. Re-run it alone with --verify-only="
                << o.where << " [costly_goal]\n";
      continue;
    }
    std::string advice;
    if (o.claim.find("postcondition") != std::string::npos ||
        o.claim.find("invariant") != std::string::npos ||
        o.claim.find("assertion") != std::string::npos)
      advice = "split it into smaller facts proved one at a time with "
               "'assert', or prove the hard step once as a 'let lemma' and "
               "call it";
    else if (o.claim.find("precondition") != std::string::npos)
      advice = "give the callee's parameters range types so the argument's "
               "type carries the fact, or state the bound where the argument "
               "is made";
    else
      advice = "bound the values it depends on with range types so intervals "
               "decide it, or move the step into a function whose contract "
               "states only what it needs";
    std::cerr << o.where << ": warning: proving that " << o.claim << " in '"
              << o.function << "' cost " << o.cost;
    if (rlimit)
      std::cerr << " (" << (o.cost * 100 / rlimit) << "% of the solver's limit)";
    std::cerr << "; " << advice << ". Re-run it alone with --verify-only="
              << o.where << " [costly_goal]\n";
  }
}

// The marks that piac worked out for functions of other modules, and that the
// program is accepted by.
using Relied =
    std::map<std::pair<std::string, unsigned>, pia::irgen::Options::ReliedMark>;

// The symbol by which an object that provides `function` says that a call of
// it does not keep the argument at `param` (ADR 0141, section 4). One that was
// accepted by it names the symbol, so that no link leaves it out.
std::string markWitness(const std::string &function, unsigned param) {
  size_t dot = function.rfind('.');
  return pia::codegen::witnessSymbol(
      dot == std::string::npos ? "" : function.substr(0, dot), "derived",
      pia::cat(function.substr(dot + 1), " ", param, " lent"));
}

// Records in the object the marks of the interfaces it provides, which are in
// no interface's hash, and those of others that it relies on.
void recordMarks(pia::codegen::Options &cg,
                 const std::vector<pia::syntax::InterfaceArtifact> &provided,
                 const Relied &relied) {
  std::string error;
  auto cert = pia::cert::decode(cg.certificate, error);
  if (!cert)
    return;
  std::map<std::pair<std::string, unsigned>, bool> kept;
  for (const pia::syntax::InterfaceArtifact &a : provided)
    for (const auto &d : a.derived()) {
      cert->derived.push_back({d.function, d.param, d.name, d.kept});
      kept[{d.function, d.param}] |= d.kept;
    }
  for (const auto &[at, isKept] : kept)
    if (!isKept)
      cg.providedWitnesses.push_back(markWitness(at.first, at.second));
  for (const auto &[at, mark] : relied) {
    cert->relies.push_back({at.first, at.second, mark.param, false});
    cg.requiredWitnesses.push_back(markWitness(at.first, at.second));
  }
  cg.certificate = pia::cert::encode(*cert);
}

// The derived_mark lint (ADR 0141, section 4): code that is accepted only
// because another module's function does not keep an argument, which piac
// worked out and that module does not promise. It runs once the program's IR
// is made, which finds what depends on what.
void warnMarks(const Relied &relied, const pia::syntax::Node &tree,
               const std::string &file, std::string_view source) {
  for (const auto &[at, mark] : relied) {
    // The function it is in may allow it.
    const pia::syntax::Node *in = nullptr;
    for (const pia::syntax::NodePtr &item : tree.kids)
      if (item->kind == pia::syntax::NodeKind::LetItem &&
          item->flags.find("import") == std::string::npos &&
          item->loc.offset <= mark.at.offset &&
          (!in || in->loc.offset <= item->loc.offset))
        in = item.get();
    if (in && pia::syntax::allowsLint(*in, "derived_mark"))
      continue;
    pia::syntax::Lint l;
    l.name = "derived_mark";
    l.loc = mark.at;
    l.message = pia::cat(
        "this is accepted only because a call of '", at.first,
        "' does not keep '", mark.param,
        "', which piac worked out from its body and its module does not "
        "promise, so a change there may refuse this; to promise it, write "
        "@stores after its type in the interface, with the arguments that it "
        "may keep, as in @stores()");
    pia::syntax::printLint(std::cerr, l, file, source);
  }
}

// The same in the trust report, with the marks of the module's own exports.
void reportMarks(const std::vector<pia::syntax::InterfaceArtifact> &own,
                 const Relied &relied, const std::string &file) {
  bool any = !relied.empty();
  for (const pia::syntax::InterfaceArtifact &a : own)
    any |= !a.derived().empty();
  if (!any)
    return;
  std::cout << "derived marks, worked out by piac and not promised:\n";
  for (const pia::syntax::InterfaceArtifact &a : own)
    for (const auto &d : a.derived())
      std::cout << "  '" << d.function << "' "
                << (d.kept ? "may keep '" : "does not keep '") << d.name
                << "'\n";
  for (const auto &[at, mark] : relied)
    std::cout << "  " << file << ":" << mark.at.line << ":" << mark.at.column
              << ": relies on '" << at.first << "' not keeping '" << mark.param
              << "'\n";
}

std::string obligations(size_t n) {
  return std::to_string(n) + (n == 1 ? " obligation" : " obligations");
}

// Whether the box_dispatch lint is on (ADR 0046, 2026-11-30): set once
// from the lint switches, before anything is compiled.
bool gBoxDispatchLint = true;

// The file being compiled, as its locations name it: the box_dispatch
// lint names only calls in it, since a call in an imported generic's
// instance is in code the program cannot mark or narrow (#1467).
std::string gSourceFile;

// The functions this module's interfaces export without `@trusted`, whose
// contracts importers optimise from as proved (ADR 0098, section 5).
std::set<std::string> gProvedExports;

// Refuses to compile a module one of whose interfaces exports a function
// as proved when the verifier found its proof resting on a trusted item:
// the interface was written before proving, from the source, and must
// never claim more than the proof gives. trustedContracts is written to be
// conservative, so this is a check of piac itself.
bool checkExportMarks(mlir::ModuleOp module) {
  bool ok = true;
  for (auto f : module.getOps<mlir::func::FuncOp>()) {
    llvm::StringRef name = f.getSymName().split('(').first;
    if (!gProvedExports.count(name.str()))
      continue;
    mlir::ArrayAttr items = f->getAttrOfType<mlir::ArrayAttr>("pia.trusted");
    f.walk([&](mlir::Operation *op) {
      if (!items)
        items = op->getAttrOfType<mlir::ArrayAttr>("pia.trusted");
    });
    if (!items || items.empty())
      continue;
    std::cerr << pia::verify::formatLoc(f.getLoc()) << ": error: the "
              << "interface exports '" << name.str()
              << "' as proved, but its proof rests on "
              << mlir::cast<mlir::StringAttr>(items[0]).str()
              << " (a piac bug: its interface should mark it @trusted)\n";
    ok = false;
  }
  return ok;
}

// Whether the function `symbol` may assign the state `key`, itself or through a
// call, and not only through code that comes back.
bool assigns(const pia::irgen::Options::StaticFootprints &footprints,
             const std::string &symbol, const std::string &key) {
  auto w = footprints.assigned.find(symbol);
  return w != footprints.assigned.end() && w->second.contains(key);
}

// Holds each `@changes` to its promise (ADR 0144, section 2): a function that
// has one changes no other state that an interface lists, and one that this
// module exports with none changes no state that its interfaces list.
bool checkChanges(const pia::syntax::Node &tree,
                  const pia::irgen::Options::StaticFootprints &footprints,
                  const pia::sema::ModuleState &state,
                  pia::syntax::Diagnostics &diags) {
  using pia::syntax::Node;
  using pia::syntax::NodeKind;
  struct Said {
    bool entry = false, mark = false;
    std::set<std::string> names;
  };
  std::map<std::string, Said> said;
  auto note = [&](const Node &fn, const Node &attrs, bool entry) {
    Said &s = said[std::string(pia::sema::behindWrapper(fn.text))];
    s.entry |= entry;
    for (const pia::syntax::NodePtr &a : attrs.kids)
      if (a->kind == NodeKind::Attribute && a->text == "changes")
        for (const pia::syntax::NodePtr &arg : a->kids) {
          s.mark |= arg->kind == NodeKind::Name;
          s.names.insert(arg->text);
        }
  };
  // The functions as the program has them, to say where the change is.
  std::multimap<std::string, const Node *> items;
  for (const pia::syntax::NodePtr &item : tree.kids) {
    if (item->kind == NodeKind::Interface)
      for (const pia::syntax::NodePtr &k : item->kids)
        if (k->kind == NodeKind::SigVal && k->flags.empty())
          note(*k, *k->kids[1], true);
    if (item->kind != NodeKind::LetItem || item->kids.size() < 4 ||
        item->flags.find("from:") != std::string::npos)
      continue;
    if (item->kids[1]->kids.size() > 1)
      note(*item, *item->kids[1]->kids[1], false);
    if (item->flags.find("state_entry:") == std::string::npos)
      items.emplace(item->text, item.get());
  }
  // `f`, or `f(u32)` for an overload, or `f<u32>` for a generic's instance.
  auto baseOf = [](const std::string &symbol) {
    return symbol.substr(0, symbol.find_first_of("(<#"));
  };
  // Where the body of `fn` changes `key`.
  auto place = [&](const Node &fn, const std::string &key) {
    const Node *at = nullptr;
    std::string callee;
    pia::syntax::preorder(*fn.kids[3], [&](const Node &n) {
      if (at)
        return false;
      if (const Node *t = pia::sema::assignedPlace(n);
          t && t->kind == NodeKind::Name && t->text == key) {
        at = &n;
        return false;
      }
      if (n.kind == NodeKind::Name)
        for (const auto &[symbol, keys] : footprints.assigned)
          if (keys.contains(key) && baseOf(symbol) == n.text) {
            at = &n;
            callee = pia::sema::behindWrapper(n.text);
            break;
          }
      return true;
    });
    return std::pair(at, callee);
  };
  bool ok = true;
  std::set<std::pair<std::string, std::string>> told;
  for (const auto &[symbol, keys] : footprints.assigned) {
    const std::string base = baseOf(symbol);
    const std::string name(pia::sema::behindWrapper(base));
    auto s = said.find(name);
    if (s == said.end())
      continue;
    for (const std::string &key : keys) {
      auto d = state.states.find(key);
      if (d == state.states.end() || s->second.names.contains(key) ||
          !(s->second.mark ? d->second->listed || d->second->foreign
                           : s->second.entry && d->second->listed))
        continue;
      auto [first, last] = items.equal_range(base);
      if (first == last || !told.emplace(name, key).second)
        continue;
      auto [at, callee] = place(*first->second, key);
      for (auto it = first; !at && it != last; ++it)
        std::tie(at, callee) = place(*it->second, key);
      diags.error(
          at ? at->loc : first->second->loc,
          pia::cat(callee.empty()
                       ? pia::cat("this changes '", key)
                       : pia::cat("a call of '", callee, "' may change '", key),
                   "', which an interface lists, and '", name,
                   "' does not say so: add '", key, "' to the '@changes' ",
                   (s->second.entry ? "of its interface entry"
                                    : "after its result type")));
      ok = false;
    }
  }
  return ok;
}

// Says in the module which listed states an importer takes each exported
// function to leave as they were, for pia-check to hold the wrapper that gets
// them to it: those that neither the entry's `@changes` nor the mark that piac
// adds to it names (ADR 0144, section 2).
void markUnchanged(const pia::syntax::Node &tree, mlir::ModuleOp module,
                   const pia::sema::ModuleState &state,
                   std::map<std::string, pia::syntax::StaticEffects> said) {
  using pia::syntax::NodeKind;
  std::set<std::string> entries;
  for (const pia::syntax::NodePtr &item : tree.kids)
    if (item->kind == NodeKind::Interface)
      for (const pia::syntax::NodePtr &k : item->kids) {
        if (k->kind != NodeKind::SigVal || !k->flags.empty())
          continue;
        entries.insert(k->text);
        pia::syntax::StaticEffects &e = said[k->text];
        for (const pia::syntax::NodePtr &a : k->kids[1]->kids) {
          e.reenters |= pia::syntax::isReenters(*a);
          if (a->text == "changes")
            for (const pia::syntax::NodePtr &arg : a->kids)
              e.changes.insert(arg->text);
        }
      }
  module.walk([&](pia::StateOp op) {
    // `f(u32)` for an overload, and a generic's proof is its definition's.
    llvm::StringRef name = op->getParentOfType<mlir::func::FuncOp>().getName();
    name.consume_front("definition of ");
    name = name.substr(0, name.find_first_of("(<#"));
    // `__pia_state_Logs$Book$lines`, or with no module, `__pia_state_lines`.
    llvm::StringRef key = op.getSymbol();
    key.consume_front("__pia_state_");
    if (auto [module, own] = key.rsplit('$'); !own.empty())
      key = own;
    auto d = state.states.find(key.str());
    if (d == state.states.end() || !(d->second->listed || d->second->foreign) ||
        !entries.contains(name.str()))
      return;
    const pia::syntax::StaticEffects &e = said.at(name.str());
    if (!e.reenters && !e.changes.contains(d->first))
      op->setAttr("pia.unchanged", mlir::UnitAttr::get(op->getContext()));
  });
}

// Refuses a module that exports a function which may do more to its
// caller's statics than its interface says (#1840): importers' proofs keep
// what they know of a static across a call by the marks, and
// syntax::staticEffects reads the source, where what a call means is not
// always known. The author can write the mark that it missed.
bool checkStaticMarks(
    const pia::syntax::Node &tree, mlir::ModuleOp module,
    const pia::irgen::Options::StaticFootprints &footprints,
    const pia::sema::ModuleState &state,
    const std::map<std::string, pia::syntax::StaticEffects> &said,
    pia::syntax::Diagnostics &diags) {
  std::map<std::string, const pia::syntax::Node *> entries;
  std::string name;
  for (const pia::syntax::NodePtr &item : tree.kids) {
    if (item->kind == pia::syntax::NodeKind::ModuleHeader)
      name = item->text;
    if (item->kind == pia::syntax::NodeKind::Interface)
      for (const pia::syntax::NodePtr &k : item->kids)
        if (k->kind == pia::syntax::NodeKind::SigVal && k->flags.empty())
          entries[k->text] = k.get();
  }
  if (entries.empty())
    return true;
  // What each function does, itself and then through its calls.
  std::map<std::string, pia::syntax::StaticEffects> does;
  std::map<std::string, std::set<std::string>> callees;
  for (auto f : module.getOps<mlir::func::FuncOp>()) {
    std::string symbol = f.getSymName().str();
    pia::syntax::StaticEffects &e = does[symbol];
    e.reenters = f->hasAttr("pia.reenters");
    if (auto changes = f->getAttrOfType<mlir::ArrayAttr>("pia.changes"))
      for (auto c : changes.getAsRange<mlir::StringAttr>())
        e.changes.insert(c.str());
    if (auto reads = f->getAttrOfType<mlir::ArrayAttr>("pia.reads"))
      for (auto r : reads.getAsRange<mlir::StringAttr>())
        e.reads.insert(r.str());
    auto w = footprints.writes.find(symbol);
    if (auto held = footprints.footprint.find(symbol);
        held != footprints.footprint.end())
      for (const auto &[key, instance] : held->second) {
        auto family = state.families.find(instance.family);
        if (family == state.families.end())
          continue;
        // A state that another module's interface lists (ADR 0144).
        if (family->second.isState) {
          if (state.states.at(key)->foreign && assigns(footprints, symbol, key))
            e.changes.insert(key);
          continue;
        }
        if (family->second.params.empty())
          continue;
        const bool writes =
            w != footprints.writes.end() && w->second.count(key);
        (writes ? e.changes : e.reads)
            .insert(family->second.module.empty()
                        ? pia::cat(name, ".", family->first)
                        : family->first);
      }
    f.walk([&](mlir::func::CallOp c) {
      callees[symbol].insert(c.getCallee().str());
    });
  }
  for (bool more = true; more;) {
    more = false;
    for (auto &[f, calls] : callees) {
      pia::syntax::StaticEffects &e = does[f];
      auto size = [&] {
        return e.changes.size() + e.reads.size() + e.reenters;
      };
      const size_t before = size();
      for (const std::string &c : calls)
        if (auto it = does.find(c); it != does.end() && c != f) {
          e.changes.insert(it->second.changes.begin(),
                           it->second.changes.end());
          e.reads.insert(it->second.reads.begin(), it->second.reads.end());
          e.reenters |= it->second.reenters;
        }
      more |= size() != before;
    }
  }
  bool ok = true;
  for (auto &[symbol, e] : does) {
    // `f`, or `f(u32)` for an overload; `f<u32>` is a generic's instance.
    std::string base = symbol.substr(0, symbol.find('('));
    auto entry = entries.find(base);
    if (entry == entries.end())
      continue;
    pia::syntax::StaticEffects listed;
    if (auto s = said.find(base); s != said.end())
      listed = s->second;
    if (const pia::syntax::Node &k = *entry->second; k.kids.size() > 1)
      for (const pia::syntax::NodePtr &a : k.kids[1]->kids) {
        listed.reenters |= pia::syntax::isReenters(*a);
        if (a->text == "changes")
          for (const pia::syntax::NodePtr &arg : a->kids)
            listed.changes.insert(
                arg->kind == pia::syntax::NodeKind::StringLit
                    ? arg->text.substr(1, arg->text.size() - 2)
                    : arg->text);
        if (a->text == "reads")
          for (const pia::syntax::NodePtr &arg : a->kids)
            listed.reads.insert(arg->text.substr(1, arg->text.size() - 2));
      }
    if (listed.reenters)
      continue; // any static may change
    std::string changes, reads;
    for (const std::string &c : e.changes)
      if (!listed.changes.count(c))
        changes += pia::cat(changes.empty() ? "@changes(\"" : ", \"", c, "\"");
    for (const std::string &r : e.reads)
      if (!listed.reads.count(r) && !listed.changes.count(r) &&
          !e.changes.count(r))
        reads += pia::cat(reads.empty() ? "@reads(\"" : ", \"", r, "\"");
    std::string missing;
    if (e.reenters) {
      missing = "@reenters";
    } else {
      if (!changes.empty())
        missing = pia::cat(changes, ")");
      if (!reads.empty())
        missing += pia::cat(missing.empty() ? "" : " ", reads, ")");
    }
    if (missing.empty())
      continue;
    const bool onlyReads = !e.reenters && changes.empty();
    diags.error(entry->second->loc,
                pia::cat("'", base, "' may ", (onlyReads ? "read" : "change"),
                         " statics that its interface does not say it does, ",
                         "and importers would ",
                         (onlyReads ? "keep their new values from it"
                                    : "prove from their old values"),
                         "; write ", missing, " after its type"));
    ok = false;
  }
  return ok;
}

// Refuses a module that exports a function which may give different results
// for the same arguments where its interface does not say so: importers'
// proofs take two calls to give the same (#2308), and syntax::impureFunctions
// reads the source. It is written to say more than a function does, never
// less, so this is a check of piac itself.
bool checkImpureMarks(
    const pia::syntax::Node &tree, mlir::ModuleOp module,
    const std::map<std::string, std::string> &impure,
    const std::map<std::string, std::string> &oneTask,
    const std::map<std::string, pia::syntax::StaticEffects> &effects,
    pia::syntax::Diagnostics &diags) {
  std::map<std::string, const pia::syntax::Node *> entries;
  for (const pia::syntax::NodePtr &item : tree.kids)
    if (item->kind == pia::syntax::NodeKind::Interface)
      for (const pia::syntax::NodePtr &k : item->kids) {
        if (k->kind != pia::syntax::NodeKind::SigVal || !k->flags.empty() ||
            impure.contains(k->text) || oneTask.contains(k->text))
          continue;
        auto e = effects.find(k->text);
        bool reenters = e != effects.end() && e->second.reenters;
        if (k->kids.size() > 1)
          for (const pia::syntax::NodePtr &a : k->kids[1]->kids)
            reenters |= pia::syntax::isReenters(*a);
        if (!reenters)
          entries[k->text] = k.get();
      }
  if (entries.empty())
    return true;
  bool ok = true;
  for (mlir::Operation *op : pia::verify::varyingFunctions(module)) {
    auto f = mlir::cast<mlir::func::FuncOp>(op);
    auto entry = entries.find(f.getSymName().split('(').first.str());
    if (entry == entries.end() || f.getNumResults() == 0)
      continue;
    diags.error(entry->second->loc,
                pia::cat("'", entry->first,
                         "' may give different results for the same arguments, "
                         "and its interface does not say so (a piac bug: its "
                         "interface should mark it @impure)"));
    ok = false;
  }
  return ok;
}

// Chooses between overloads told apart by their preconditions, and warns
// at each call through a box whose type is not proved, since it costs a
// load and an indirect call where a proved one costs nothing.
bool chooseOverloads(mlir::ModuleOp module,
                     const pia::verify::Options &options) {
  std::vector<pia::verify::Dispatch> dispatch;
  if (mlir::failed(pia::verify::resolveOverloads(module, options, &dispatch)))
    return false;
  if (gBoxDispatchLint)
    for (const pia::verify::Dispatch &d : dispatch) {
      if (!gSourceFile.empty() &&
          !llvm::StringRef(d.where).starts_with(pia::cat(gSourceFile, ":")))
        continue;
      std::cerr << d.where << ": warning: '" << d.function << "' calls '"
                << d.callee
                << "' through a box whose type is not proved here, so the "
                   "call loads its entry from the box's descriptor; state "
                   "'is<t> b' in the contract, narrow it with 'if is<t> b "
                   "then ...', or use generic code if the types are known "
                   "when compiling, and mark the function "
                   "'@allow(box_dispatch)' where it must be polymorphic at "
                   "run time [box_dispatch]\n";
    }
  return true;
}

// Verifies, then compiles to `mode`'s output. Code is generated only when
// every obligation is proved. A failed one stops it with the verifier's
// report. So does an unproved one (v0 skips some, such as those in loops;
// docs/verifier.md, "Limits of v0"), unless `allowUnproved` accepts it.
// One line, `verify-stats: key=value ...`, that tools/bench reads.
void printStats(const pia::verify::Stats &st) {
  std::cerr << "verify-stats: goals=" << st.goals
            << " unselected=" << st.unselected << " intervals=" << st.intervals
            << " skipped=" << st.skipped << " solved=" << st.solved
            << " cached=" << st.cached << " sliced=" << st.sliced
            << " unsliced=" << st.unsliced << " opaque=" << st.opaque
            << " threads=" << st.threads << " cost=" << st.cost
            << " encode_ms=" << static_cast<long long>(st.encodeMs)
            << " solve_ms=" << static_cast<long long>(st.solveMs)
            << " type=" << st.typeGoals << " type_smt=" << st.typeSmt
            << " type_cost=" << st.typeCost << " contract=" << st.contractGoals
            << " contract_smt=" << st.contractSmt
            << " contract_cost=" << st.contractCost
            << " generic=" << st.genericGoals << " instances=" << st.instances
            << " intblast=" << st.intBlasted << " presburger=" << st.presburger
            << " clauses=" << st.clauses << " cached_cost=" << st.cachedCost
            << " cached_clauses=" << st.cachedClauses
            << " signed=" << st.signedVerdicts << " keyed=" << st.keyed << "\n";
  // Theories (ADR 0036): each axiom's triggers. Their own prefix keeps the
  // line above the only `verify-stats:` line.
  // --check-vacuity's extra queries, on a line of their own.
  if (st.vacuityChecks)
    std::cerr << "verify-stats-vacuity: checks=" << st.vacuityChecks
              << " vacuous=" << st.vacuous << " unknown=" << st.vacuityUnknown
              << " cost=" << st.vacuityCost << "\n";
  // The reachability probes on match arms (#685), likewise.
  if (st.probes)
    std::cerr << "verify-stats-probes: probes=" << st.probes
              << " dead=" << st.deadArms << " cost=" << st.probeCost << "\n";
  // The tracked solves for which axioms each proof used (ADR 0036),
  // likewise: kept out of `cost`, since only the wall clock stops them, and
  // `stopped` says how many it did, whose goals then list every axiom they
  // were given (#716).
  if (st.tracked || st.trackStopped)
    std::cerr << "verify-stats-track: solved=" << st.tracked
              << " stopped=" << st.trackStopped << " cost=" << st.trackCost
              << " clauses=" << st.trackClauses << "\n";
  // The access probes (#807), likewise.
  if (st.accessProbes)
    std::cerr << "verify-stats-accesses: probes=" << st.accessProbes
              << " disjoint=" << st.disjointPairs << " loops=" << st.loopProbes
              << " independent=" << st.independentLoops
              << " cost=" << st.accessCost << "\n";
  // Narrowing the trusted class to unsat cores (#758), likewise.
  if (st.trustCores)
    std::cerr << "verify-stats-trust: solved=" << st.trustCores
              << " narrowed=" << st.trustNarrowed
              << " cost=" << st.trustCoreCost << "\n";
  for (const auto &[axiom, triggers] : st.triggers) {
    std::cerr << "verify-stats-axiom: " << axiom << " triggers=";
    for (size_t i = 0; i < triggers.size(); ++i)
      std::cerr << (i ? " | " : "") << "(" << triggers[i] << ")";
    std::cerr << "\n";
  }
  // The values with which each axiom's `requires` holds (ADR 0102).
  for (const pia::verify::AxiomInstance &a : st.axiomInstances) {
    std::cerr << "verify-stats-instance: " << a.axiom;
    if (!a.model.empty())
      std::cerr << " model=" << a.model;
    for (const pia::verify::ModelValue &v : a.values)
      std::cerr << " " << v.name << "=" << v.value;
    std::cerr << "\n";
  }
}

// A string as a JSON string.
std::string jsonText(const std::string &s) {
  std::string out = "\"";
  for (unsigned char c : s) {
    if (c == '"' || c == '\\') {
      out += '\\';
      out += static_cast<char>(c);
    } else if (c < 0x20) {
      char buf[8];
      std::snprintf(buf, sizeof buf, "\\u%04x", c);
      out += buf;
    } else {
      out += static_cast<char>(c);
    }
  }
  return out + "\"";
}

// `--goal-stats=<file>`: one JSON line per goal (#1142), which
// tools/bench/goal_survey.py sums over the corpus. A goal with no `query`
// was decided without one being built.
bool writeGoalStats(const std::string &path,
                    const std::vector<pia::verify::Outcome> &outcomes) {
  using pia::verify::Status;
  std::ofstream out(path, std::ios::binary);
  for (const pia::verify::Outcome &o : outcomes) {
    out << "{\"where\":" << jsonText(o.where)
        << ",\"function\":" << jsonText(o.function) << ",\"kind\":"
        << jsonText(pia::contract::stringifyObligationKind(o.kind).str())
        << ",\"written\":"
        << (pia::verify::isContractGoal(o.kind) ? "true" : "false")
        << ",\"status\":\""
        << (o.status == Status::Proved   ? "proved"
            : o.status == Status::Failed ? "failed"
                                         : "skipped")
        << "\",\"method\":"
        << jsonText(o.status == Status::Proved ? o.method : std::string())
        << ",\"generic\":" << (o.generic ? "true" : "false")
        << ",\"cached\":" << (o.cached ? "true" : "false")
        << ",\"fallback\":" << (o.fallback ? "true" : "false")
        << ",\"cost\":" << o.cost << ",\"clauses\":" << o.clauses
        << ",\"axioms\":" << o.axioms.size();
    if (const pia::verify::QueryShape &q = o.shape; q.counted)
      out << ",\"query\":{\"asserts\":" << q.asserts << ",\"terms\":" << q.terms
          << ",\"quantifiers\":{\"law\":" << q.laws << ",\"spec\":" << q.specs
          << ",\"contract\":" << q.contracts << ",\"data\":" << q.data
          << "},\"selects\":" << q.selects << ",\"stores\":" << q.stores
          << ",\"applies\":" << q.applies << ",\"nonlinear\":" << q.nonlinear
          << ",\"bit_ops\":" << q.bitOps << "}";
    out << "}\n";
  }
  out.close();
  if (out)
    return true;
  std::cerr << "piac: cannot write " << path << "\n";
  return false;
}

// The axioms each goal over a theory was given (ADR 0036).
void printGoalAxioms(const std::vector<pia::verify::Outcome> &outcomes) {
  for (const pia::verify::Outcome &o : outcomes) {
    if (o.axioms.empty() && !o.fallback) continue;
    std::cerr << "verify-stats-goal: " << o.where << " axioms=";
    for (size_t i = 0; i < o.axioms.size(); ++i)
      std::cerr << (i ? "," : "") << o.axioms[i];
    if (o.fallback) std::cerr << " fallback=all";
    // The axioms the proof used, from its unsat core (ADR 0036).
    if (o.status == pia::verify::Status::Proved) {
      std::cerr << " used=";
      for (size_t i = 0; i < o.axiomsUsed.size(); ++i)
        std::cerr << (i ? "," : "") << o.axiomsUsed[i];
    }
    std::cerr << "\n";
  }
}

// `--trust-report`: what the program's proofs rest on without proof: the
// axioms of theories with no model (ADR 0036), with each such theory's
// consistency check, foreign functions' contracts, `unsafe` calls (#55),
// `assume`s (ADR 0023) and the obligations `--allow-unproved` accepts. Lemmas
// proved in Lean are not trusted, but they rest on Lean and on piac's
// translation, so they have a section of their own (ADR 0061, section 4).
// Whether the refinement goal of `l` was stated and every goal of it was
// proved, so the lowering is not a trusted item (ADR 0065, section 3).
bool loweringProved(const pia::codegen::Lowering &l,
                    const std::vector<pia::verify::Outcome> &outcomes) {
  std::string prefix =
      pia::cat("the lowering of '", l.function, "' meets its contract: ");
  bool stated = false;
  for (const pia::verify::Outcome &o : outcomes) {
    if (!llvm::StringRef(o.claim).starts_with(prefix))
      continue;
    if (o.status != pia::verify::Status::Proved)
      return false;
    stated = true;
  }
  return stated;
}

// A type that refines a sort of a theory (ADR 0102, section 5), as IRGen
// records it in `pia.refines`, with what became of its obligations.
struct Refined {
  std::string type, sort, where;
  unsigned proved = 0, trusted = 0, unproved = 0, specOnly = 0;
  struct Function {
    std::string operation, name; // `Stack.push`, `c_push`
    std::string restsOn;         // the C behind it, if any
  };
  std::vector<Function> functions;
};

// The foreign functions a function calls, itself or through others of the
// module, and what its own proof took on trust, as the trust report's lines
// say it. A wrapper that tells a C handle's theory value by hand is proved
// whatever the C does, so its goals alone do not say that it rests on it.
std::string foreignBehind(mlir::ModuleOp module,
                          const std::vector<pia::verify::Outcome> &outcomes,
                          const std::string &function) {
  std::set<std::string> seen{function}, items;
  std::vector<std::string> todo{function};
  while (!todo.empty()) {
    auto f = module.lookupSymbol<mlir::func::FuncOp>(todo.back());
    todo.pop_back();
    if (!f)
      continue;
    if (f->hasAttr("pia.extern"))
      items.insert(pia::cat("the foreign '", f.getSymName().str(), "'"));
    f.walk([&](mlir::func::CallOp c) {
      if (seen.insert(c.getCallee().str()).second)
        todo.push_back(c.getCallee().str());
    });
  }
  for (const std::string &i :
       pia::verify::trustBehind(module, outcomes, function))
    if (llvm::StringRef(i).contains("'assume "))
      items.insert(i);
  std::string out;
  for (const std::string &i : items)
    out += (out.empty() ? "" : ", ") + i;
  return out;
}

// Marks each function that implements a theory's and rests on C, or on an
// `assume`, as trusted in `pia.refines`, with what it rests on (ADR 0102,
// section 6): `trusted by the foreign 'push_'`. The report and the
// certificate read it there, since codegen changes the module.
void markForeign(mlir::ModuleOp module,
                 const std::vector<pia::verify::Outcome> &outcomes) {
  auto all = module->getAttrOfType<mlir::ArrayAttr>("pia.refines");
  if (!all)
    return;
  mlir::Builder b(module.getContext());
  llvm::SmallVector<mlir::Attribute> types;
  for (mlir::Attribute a : all) {
    llvm::SmallVector<mlir::Attribute> parts(
        mlir::cast<mlir::ArrayAttr>(a).getValue());
    for (size_t i = 3; i + 2 < parts.size(); i += 3) {
      std::string f = mlir::cast<mlir::StringAttr>(parts[i + 1]).str();
      if (f.empty())
        continue;
      if (std::string on = foreignBehind(module, outcomes, f); !on.empty())
        parts[i + 2] = b.getStringAttr(pia::cat("trusted by ", on));
    }
    types.push_back(b.getArrayAttr(parts));
  }
  module->setAttr("pia.refines", b.getArrayAttr(types));
}

std::vector<Refined>
refinedTheories(mlir::ModuleOp module,
                const std::vector<pia::verify::Outcome> &outcomes) {
  std::vector<Refined> out;
  auto all = module->getAttrOfType<mlir::ArrayAttr>("pia.refines");
  if (!all)
    return out;
  std::map<std::string, bool> proved; // a claim -> whether each goal of it is
  for (const pia::verify::Outcome &o : outcomes) {
    auto it = proved.emplace(o.claim, true).first;
    it->second &= o.status == pia::verify::Status::Proved;
  }
  for (mlir::Attribute a : all) {
    std::vector<std::string> parts;
    for (mlir::Attribute s : mlir::cast<mlir::ArrayAttr>(a))
      parts.push_back(mlir::cast<mlir::StringAttr>(s).getValue().str());
    Refined r;
    r.type = parts[0];
    r.sort = parts[1];
    r.where = parts[2];
    for (size_t i = 3; i + 2 < parts.size(); i += 3) {
      if (parts[i + 1].empty()) {
        ++r.specOnly;
        continue;
      }
      auto it =
          proved.find(pia::irgen::implementsClaim(parts[i + 1], parts[i]));
      llvm::StringRef by = parts[i + 2];
      bool trusted = by.consume_front("trusted");
      by.consume_front(" by ");
      ++(trusted                            ? r.trusted
         : it != proved.end() && it->second ? r.proved
                                            : r.unproved);
      r.functions.push_back({parts[i], parts[i + 1], by.str()});
    }
    out.push_back(std::move(r));
  }
  return out;
}

// What the walks say of a function that rests on C.
std::string testedWalks(const pia::cert::Tested &tested,
                        const std::string &operation,
                        const std::string &function) {
  for (const pia::cert::Tested::Walk &w : tested.walks)
    if (w.operation == operation && w.function == function)
      return pia::cat("it held in ", w.runs, w.runs == 1 ? " walk" : " walks",
                      ", seed ", w.seed);
  return "no walk tested it";
}

// The rest of what a run found, below what it says of each function.
void printTested(const pia::cert::Tested &tested, std::ostream &os) {
  for (const auto &[axiom, n] : tested.laws)
    os << "the axiom '" << axiom << "' held at " << n
       << (n == 1 ? " instance" : " instances") << " over its foreign model\n";
  os << "tested by piac " << tested.prover << " on " << tested.target;
  for (const pia::cert::Interface &f : tested.linked)
    os << ", with " << f.name << " (sha256 " << f.hash << ")";
  os << "; a test is evidence, not a proof\n";
}

// `--evidence=FILE` in a build: what `piac --test` wrote of this file (ADR
// 0102, section 8). Evidence about another text of the file is no evidence
// about this one, so it is an error to give it.
bool readTested(const std::string &path, const std::string &source,
                const std::string &file,
                std::optional<pia::cert::Tested> &tested) {
  auto buf = llvm::MemoryBuffer::getFile(path);
  std::string error = "cannot read it";
  std::optional<pia::testmode::Evidence> e;
  if (buf)
    e = pia::testmode::readEvidence((*buf)->getBuffer().str(), error);
  if (!e) {
    std::cerr << "piac: error: the evidence in '" << path
              << "' is not usable: " << error << "\n";
    return false;
  }
  if (e->source != pia::verify::solve::sha256(source)) {
    std::cerr << "piac: error: the evidence in '" << path
              << "' is about another version of " << file
              << "; test this one with 'piac --test --evidence=" << path
              << "'\n";
    return false;
  }
  tested = *e;
  return true;
}

// Whether an object that piac made is in `bytes`: a certificate says so.
bool hasCertificate(llvm::StringRef bytes) {
  std::string error;
  for (size_t at = bytes.find("PIAC"); at != llvm::StringRef::npos;
       at = bytes.find("PIAC", at + 1))
    if (pia::cert::decode(bytes.substr(at), error))
      return true;
  return false;
}

// What a run found, and of what: the source, the prover, the target and the
// foreign code.
pia::testmode::Evidence
evidenceOf(const std::vector<pia::testmode::RunCase> &cases,
           const std::string &source, const std::string &target,
           const std::vector<std::string> &links) {
  pia::testmode::Evidence e = pia::testmode::gather(cases);
  e.source = pia::verify::solve::sha256(source);
  e.prover = std::string(pia::version::prover());
  e.target = target;
  // The foreign code, but not other modules of Pia, whose certificates the
  // link checks.
  for (const std::string &l : links)
    if (auto buf = llvm::MemoryBuffer::getFile(l);
        buf && !hasCertificate((*buf)->getBuffer())) {
      std::string name = llvm::sys::path::filename(l).str();
      // The evidence is lines, and so is the certificate.
      std::replace(name.begin(), name.end(), '\n', '?');
      e.linked.push_back(
          {name, pia::verify::solve::sha256((*buf)->getBuffer())});
    }
  return e;
}

// `--evidence=FILE` in a test run, written only when nothing failed.
bool writeTested(const std::string &path, const pia::testmode::Evidence &e) {
  std::error_code ec;
  llvm::raw_fd_ostream out(path, ec, llvm::sys::fs::OF_None);
  if (!ec)
    out << pia::testmode::writeEvidence(e);
  if (ec || out.has_error()) {
    std::cerr << "piac: cannot write " << path << "\n";
    return false;
  }
  return true;
}

// Where `module`'s own code first has a value that is or holds a secret. Asked
// before the proof, which takes records apart.
std::optional<mlir::Location> firstSecret(mlir::ModuleOp module) {
  auto names = module->getAttrOfType<mlir::ArrayAttr>("pia.secret_types");
  if (!names)
    return std::nullopt;
  std::set<llvm::StringRef> secret;
  for (auto n : names.getAsRange<mlir::StringAttr>())
    secret.insert(n.getValue());
  auto holds = [&](mlir::Type t) {
    return t
        .walk([&](pia::RecordType r) {
          return secret.contains(r.getName().split('<').first)
                     ? mlir::WalkResult::interrupt()
                     : mlir::WalkResult::advance();
        })
        .wasInterrupted();
  };
  for (auto f : module.getOps<mlir::func::FuncOp>()) {
    if (f.isExternal() || f->hasAttr(pia::PiaDialect::getImportAttrName()) ||
        f->hasAttr("pia.spec"))
      continue;
    if (llvm::any_of(f.getArgumentTypes(), holds))
      return f.getLoc();
    std::optional<mlir::Location> at;
    f.walk([&](mlir::Operation *op) {
      if (!llvm::any_of(op->getResultTypes(), holds))
        return mlir::WalkResult::advance();
      at = op->getLoc();
      return mlir::WalkResult::interrupt();
    });
    if (at)
      return at;
  }
  return std::nullopt;
}

void printTrustReport(
    mlir::ModuleOp module, const pia::verify::Stats &stats,
    const std::vector<pia::verify::Outcome> &outcomes,
    const std::map<std::string, pia::verify::Options::LeanProof> &leanProofs,
    const std::vector<std::string> &allowUnproved, bool why, bool lower,
    bool trustedFacts, const std::optional<pia::cert::Tested> &tested,
    const std::optional<mlir::Location> &secret,
    const pia::codegen::Options &codegen, std::ostream &os) {
  // Each trusted theory's consistency check.
  std::map<std::string, const pia::verify::TheoryCheck *> checks;
  for (const pia::verify::TheoryCheck &c : stats.theories) {
    checks[c.theory] = &c;
    os << c.where << ": the theory '" << c.theory << "' is ";
    if (c.status == "consistent")
      os << "consistent: the solver found a witness, a model of its axioms";
    else if (c.status == "inconsistent")
      os << "inconsistent: its axioms contradict each other";
    else
      os << "unchecked: the solver could not decide whether its axioms are "
            "consistent"
         << (c.reason.empty() ? "" : pia::cat(" (", c.reason, ")"));
    os << "\n";
  }
  // The theories not known to tell their values apart (ADR 0102).
  for (const pia::verify::OnePointModel &p : stats.onePoints) {
    os << p.where << ": the theory '" << p.theory << "' ";
    if (p.found)
      os << "has a one-point model, allowed by '@allow(trivial_model)'"
         << (p.shown.empty() ? "" : ": ") << p.shown;
    else
      os << "is unchecked for a one-point model: the solver could not decide"
         << (p.reason.empty() ? "" : pia::cat(" (", p.reason, ")"));
    os << "\n";
  }
  // The models that say what their theories mean (ADR 0102, section 4).
  if (auto references =
          module->getAttrOfType<mlir::ArrayAttr>("pia.references"))
    for (mlir::Attribute r : references) {
      auto [theory, rest] =
          mlir::cast<mlir::StringAttr>(r).getValue().split(' ');
      auto [model, where] = rest.split(' ');
      os << where.str() << ": the theory '" << theory.str()
         << "' means what its reference model '" << model.str() << "' says\n";
    }
  // The types that refine a theory (ADR 0102, section 5): each function that
  // implements one of the theory's was proved to, or is C, whose contract is
  // trusted.
  for (const Refined &r : refinedTheories(module, outcomes)) {
    os << r.where << ": the theory '" << r.sort << "' is refined by '" << r.type
       << "': " << r.proved << (r.proved == 1 ? " operation" : " operations")
       << " proved";
    if (r.trusted)
      os << ", " << r.trusted << " trusted";
    if (r.unproved)
      os << ", " << r.unproved << " unproved";
    if (r.specOnly)
      os << ", " << r.specOnly << " only specified";
    os << "\n";
    for (const Refined::Function &f : r.functions) {
      os << "  '" << f.name << "' implements '" << f.operation << "'";
      if (!f.restsOn.empty())
        os << ", resting on " << f.restsOn;
      if (tested && !f.restsOn.empty())
        os << "; " << testedWalks(*tested, f.operation, f.name);
      os << "\n";
    }
  }
  if (tested)
    printTested(*tested, os);
  // `import T trusting`: the grants.
  if (auto grants = module->getAttrOfType<mlir::ArrayAttr>("pia.trusting"))
    for (mlir::Attribute g : grants) {
      llvm::StringRef text = mlir::cast<mlir::StringAttr>(g).getValue();
      auto [theory, where] = text.split(' ');
      os << where.str() << ": trusting the theory '" << theory.str() << "'\n";
    }
  // What each goal rests on: the axioms its proof used, and, since a call
  // to a lemma assumes what the lemma proved, the axioms behind every
  // lemma its function calls, transitively.
  std::map<std::string, std::set<std::string>> behind;  // function -> axioms
  for (const pia::verify::Outcome &o : outcomes)
    if (o.status == pia::verify::Status::Proved)
      behind[o.function].insert(o.axiomsUsed.begin(), o.axiomsUsed.end());
  // A lemma proved in Lean is behind its callers as `lean <lemma>`, and,
  // if its proof trusts Lean's compiler, as `native_decide <lemma>` too.
  // Its own goal is that its receipt checks, which rests on nothing.
  std::vector<
      std::pair<mlir::func::FuncOp, const pia::verify::Options::LeanProof *>>
      leanFacts;
  for (auto f : module.getOps<mlir::func::FuncOp>()) {
    auto lemma = f->getAttrOfType<mlir::StringAttr>("pia.lean_lemma");
    if (!lemma)
      continue;
    auto it = leanProofs.find(lemma.getValue().str());
    if (it == leanProofs.end() || !it->second.proved)
      continue;
    leanFacts.push_back({f, &it->second});
    std::string name = f.getSymName().str();
    behind[name].insert(pia::cat("lean ", name));
    if (it->second.trustsCompiler)
      behind[name].insert(pia::cat("native_decide ", name));
  }
  std::map<std::string, std::set<std::string>> calls;
  for (auto f : module.getOps<mlir::func::FuncOp>())
    f.walk([&](mlir::func::CallOp c) {
      calls[f.getSymName().str()].insert(c.getCallee().str());
    });
  for (bool changed = true; changed;) {
    changed = false;
    for (auto &[f, callees] : calls)
      for (const std::string &g : callees)
        for (const std::string &a : behind[g])
          changed |= behind[f].insert(a).second;
  }
  auto restsOn = [&](const pia::verify::Outcome &o) {
    std::set<std::string> all(o.axiomsUsed.begin(), o.axiomsUsed.end());
    for (const std::string &g : calls[o.function])
      all.insert(behind[g].begin(), behind[g].end());
    return all;
  };
  // `--why`: the goals whose proofs used a trusted axiom or `assume`
  // (ADR 0036).
  // What else each rests on that nothing proves, such as an extern's
  // contract. Axioms and `assume`s are named above, by unsat cores of their
  // own.
  std::vector<std::set<std::string>> sources;
  if (why) {
    sources = pia::verify::trustSources(module, outcomes);
    for (std::set<std::string> &s : sources)
      std::erase_if(s, [](const std::string &item) {
        return item.starts_with("the axiom ") ||
               item.starts_with("the 'assume ");
      });
  }
  auto usedBy = [&](const std::string &name) {
    std::vector<std::string> users;
    for (size_t i = 0; i < outcomes.size(); ++i)
      if (outcomes[i].status == pia::verify::Status::Proved &&
          (restsOn(outcomes[i]).contains(name) ||
           (why && sources[i].contains(name))))
        users.push_back(outcomes[i].where);
    if (users.empty()) {
      os << "  used by no proved goal\n";
    } else {
      os << "  used by:";
      for (size_t i = 0; i < users.size(); ++i)
        os << (i ? ", " : " ") << users[i];
      os << "\n";
    }
  };
  unsigned n = 0;
  std::set<std::string> trustedAxioms;  // and `assume file:line:col`
  std::set<std::string> told;
  // A lowering's MLIR is trusted to do what the proved body does (ADR
  // 0065, step 1). Its text is known once codegen has spliced in the core
  // types, so this compiles a copy of the module that far. With
  // --lower=off no lowering is used, so none is trusted.
  if (lower) {
    mlir::FailureOr<std::vector<pia::codegen::Lowering>> lowerings =
        pia::codegen::describeLowerings(module);
    if (mlir::failed(lowerings)) {
      os << "piac: the lowerings could not be compiled, so their trusted "
            "items are not listed\n";
    } else {
      for (const pia::codegen::Lowering &l : *lowerings) {
        if (loweringProved(l, outcomes)) {
          os << l.where << ": proved: the lowering of '" << l.function
             << "' to MLIR meets its contract (sha256 " << l.hash << ")\n";
          continue;
        }
        os << l.where << ": trusted: the lowering of '" << l.function
           << "' to MLIR (";
        for (size_t i = 0; i < l.ops.size(); ++i)
          os << (i ? ", " : "") << l.ops[i];
        os << "; sha256 " << l.hash << ")\n";
        if (why)
          usedBy(pia::cat("the lowering of '", l.function, "'"));
        ++n;
      }
    }
  }
  // Float code placed on the GPU is proved from the device's float
  // model, which the litmus battery measures on each GPU family and
  // nothing proves (ADR 0068, section 7).
  for (mlir::Location loop : pia::gpu::placedFloatLoops(module)) {
    os << pia::verify::formatLoc(loop)
       << ": trusted: the GPU's float model, for the floats of this placed "
          "loop (f32 +, - and * rounded to nearest, subnormals read or "
          "returned as zero; ADR 0068, section 7)\n";
    ++n;
  }
  // What is done with a secret takes the same time on the CPUs that were
  // measured, and nothing proves it of others (ADR 0104, section 1).
  if (secret)
    for (const std::string &what : pia::codegen::trustedTiming(codegen)) {
      os << pia::verify::formatLoc(*secret) << ": trusted: " << what
         << " (ADR 0104, section 1)\n";
      ++n;
    }
  for (auto f : module.getOps<mlir::func::FuncOp>()) {
    // A function's copy in a theory's model trusts what the function does.
    if (f->hasAttr("pia.witness_of"))
      continue;
    // A foreign model's extern has no contract of its own: the theory's
    // axioms are its contract, and each is listed below.
    if (auto sym = f->getAttrOfType<mlir::StringAttr>("pia.extern");
        sym && !f->hasAttr("pia.model")) {
      os << pia::verify::formatLoc(f.getLoc())
         << ": trusted: the contract of the foreign function '"
         << f.getSymName().str() << "' (C symbol '" << sym.getValue().str()
         << "')"
         << (f->hasAttr("pia.threadsafe")
                 ? ", and that calls of it may overlap (@threadsafe)"
             : f->hasAttr("pia.serial")
                 ? ", and that only @serial functions use the C state it "
                   "uses (@serial)"
                 : "")
         << "\n";
      if (why)
        usedBy(pia::cat("the contract of the extern '", f.getSymName().str(),
                        "'"));
      ++n;
    }
    // Nothing checks what a C function uses of the stack (ADR 0119).
    if (auto bytes = f->getAttrOfType<mlir::IntegerAttr>("pia.stack_extern")) {
      os << pia::verify::formatLoc(f.getLoc()) << ": trusted: that '"
         << f.getSymName().str() << "' uses at most " << bytes.getInt()
         << " bytes of stack, by @stack\n";
      ++n;
    }
    // A function reference across the C boundary (ADR 0071, step 3).
    if (auto refs = f->getAttrOfType<mlir::ArrayAttr>("pia.trusted_references"))
      for (auto what : refs.getAsRange<mlir::StringAttr>()) {
        os << pia::verify::formatLoc(f.getLoc())
           << ": trusted: " << what.getValue().str() << "\n";
        ++n;
      }
    f.walk([&](mlir::func::CallOp c) {
      if (!c->hasAttr("pia.unsafe")) return;
      os << pia::verify::formatLoc(c.getLoc()) << ": trusted: the unsafe call "
         << "of '" << c.getCallee().str() << "'\n";
      ++n;
    });
    // What a function tells of a secret is proved to be no more than it says
    // in its 'tells' (ADR 0104, section 2). That it may tell this is for
    // people to judge. An instance says what its generic does, and what piac
    // made says what is written elsewhere.
    if (!f->hasAttr("pia.instance_of") && !f->hasAttr("pia.generic_imported") &&
        !f->hasAttr("pia.stand_in_of") && !f.isExternal() &&
        !f->hasAttr(pia::PiaDialect::getImportAttrName())) {
      auto generic = f->getAttrOfType<mlir::StringAttr>("pia.generic_proof");
      std::string of = (generic ? generic.getValue() : f.getSymName()).str();
      of = of.substr(0, of.find('('));
      if (of.find_first_of("@'#[") == std::string::npos &&
          f.getSymName().find("(box_") == llvm::StringRef::npos &&
          !llvm::StringRef(of).starts_with("erased_"))
        for (auto t : f.getBody().front().getOps<pia::contract::TellsOp>()) {
          std::string line = pia::cat(
              pia::verify::formatLoc(t.getLoc()), ": trusted: that '", of,
              "' may tell '",
              t->getAttrOfType<mlir::StringAttr>("pia.text").getValue().str(),
              "'\n");
          if (!told.insert(line).second)
            continue;
          os << line;
          ++n;
        }
    }
    std::set<std::string> views; // a view of records is one for each field
    f.walk([&](pia::ViewOp v) {
      // A cast, and an `unsafe view` of a buffer's own address, are proved
      // to lie in that buffer (ADR 0147). What such a view holds is vouched
      // for where its elements are more than numbers, or are shared cells.
      const bool own = v->hasAttr("pia.within") ||
                       v->hasAttr("pia.of_buffer") || v->hasAttr("pia.fill") ||
                       v->hasAttr("pia.lent");
      auto held = mlir::cast<pia::SliceType>(v.getType()).getElementType();
      const bool cells = mlir::isa<pia::AtomicType>(held);
      const bool fields = v->hasAttr("pia.vouched");
      if (own && !v->hasAttr("pia.raw") && !cells && !fields)
        return;
      std::string line = pia::verify::formatLoc(v.getLoc());
      line += !own ? pia::cat(": trusted: the unsafe view of foreign memory",
                              v->hasAttr("pia.accepted") ? ", accepted," : "")
              : fields ? ": trusted: that the fields of a buffer of records "
                         "lie side by side"
              : cells  ? ": trusted: the view of a buffer's bytes as atomic "
                         "cells"
                      : ": trusted: that a buffer's bytes hold what the unsafe "
                        "view says";
      line += " in '" + f.getSymName().str() + "'\n";
      if (views.insert(line).second) {
        os << line;
        ++n;
      }
    });
    f.walk([&](pia::LoanOp v) {
      os << pia::verify::formatLoc(v.getLoc()) << ": trusted: the unsafe loan "
         << "of a buffer in '" << f.getSymName().str() << "'\n";
      ++n;
    });
    // An `assume` is trusted (ADR 0023): the goals whose proofs used it
    // are those whose unsat core names it.
    f.walk([&](pia::contract::AssumeOp a) {
      // A fact of the language's rules, not the program's (ADR 0098).
      if (a->hasAttr("pia.derived"))
        return;
      std::string where = pia::verify::formatLoc(a.getLoc());
      std::string name = pia::cat("assume ", where);
      trustedAxioms.insert(name);
      os << where << ": trusted: the 'assume' in '" << f.getSymName().str()
         << "'\n";
      if (why)
        usedBy(name);
      ++n;
    });
    // A Lean proof by `native_decide` trusts that Lean's compiler runs
    // the decision procedure correctly, as an `assume` is trusted.
    if (auto lemma = f->getAttrOfType<mlir::StringAttr>("pia.lean_lemma")) {
      auto it = leanProofs.find(lemma.getValue().str());
      if (it != leanProofs.end() && it->second.proved &&
          it->second.trustsCompiler) {
        std::string name = pia::cat("native_decide ", f.getSymName().str());
        trustedAxioms.insert(name);
        os << pia::verify::formatLoc(f.getLoc())
           << ": trusted: Lean's compiler, which native_decide runs in the "
              "Lean proof of '"
           << lemma.getValue().str() << "'\n";
        if (why)
          usedBy(name);
        ++n;
      }
    }
    // A theory with a model is proved consistent by it, and a concept's
    // law or requirement contract in a generic's proof is proved at each
    // type that meets it: nothing trusted.
    if (!pia::verify::isTrustedAxiom(f))
      continue;
    std::string theory;
    if (auto t = f->getAttrOfType<mlir::StringAttr>("pia.theory"))
      theory = t.getValue().str();
    std::string name = f.getSymName().str();
    trustedAxioms.insert(name);
    os << pia::verify::formatLoc(f.getLoc()) << ": trusted: the axiom '" << name
       << "', since the theory '" << theory << "' has ";
    // A foreign model's C is tested against the axioms by `G.laws`, which
    // is evidence, never a proof (ADR 0102, section 6).
    if (auto m = f->getAttrOfType<mlir::StringAttr>("pia.foreign_model"))
      os << "a foreign model, '" << m.getValue().str()
         << "', whose laws are run, not proved\n";
    else
      os << "no model\n";
    if (why) usedBy(name);
    ++n;
  }
  // An obligation accepted unproved is trusted as an `assume` is: nothing
  // shows it holds (docs/abi.md, "Trusted items"; #1150).
  for (const pia::verify::Outcome *o :
       allowedUnproved(outcomes, allowUnproved)) {
    os << o->where << ": trusted: the obligation '" << o->claim << "' in '"
       << o->function << "', accepted by --allow-unproved\n";
    ++n;
  }
  os << n << (n == 1 ? " trusted item\n" : " trusted items\n");
  // The facts the optimiser could use whose goals rest on a trusted item,
  // which only --optimise-from=trusted lets it use (ADR 0098, section 2).
  // They are worked out on a copy, since codegen resolves them again.
  {
    mlir::OwningOpRef<mlir::ModuleOp> copy(module.clone());
    pia::verify::classifyTrust(*copy, outcomes);
    pia::codegen::resolveFacts(*copy, trustedFacts);
    unsigned facts = 0;
    if (auto list =
            (*copy)->getAttrOfType<mlir::ArrayAttr>("pia.resolved_facts"))
      for (auto e : list.getAsRange<mlir::DictionaryAttr>()) {
        auto cls = e.getAs<mlir::StringAttr>("class");
        if (!cls || cls.getValue() != "trusted")
          continue;
        os << pia::verify::formatLoc(mlir::cast<mlir::Location>(e.get("loc")))
           << ": trusted fact: '"
           << e.getAs<mlir::StringAttr>("kind").getValue().str() << "'";
        if (auto name = e.getAs<mlir::StringAttr>("name"))
          os << " of '" << name.getValue().str() << "'";
        os << " in '" << e.getAs<mlir::StringAttr>("function").getValue().str()
           << "' rests on ";
        auto items = e.getAs<mlir::ArrayAttr>("trusted");
        for (size_t i = 0; items && i < items.size(); ++i)
          os << (i ? ", " : "")
             << mlir::cast<mlir::StringAttr>(items[i]).getValue().str();
        os << (trustedFacts ? "; used, by --optimise-from=trusted\n"
                            : "; not used without --optimise-from=trusted\n");
        ++facts;
      }
    if (facts)
      os << facts << (facts == 1 ? " fact rests" : " facts rest")
         << " on a trusted item\n";
  }
  for (auto [f, p] : leanFacts) {
    os << pia::verify::formatLoc(f.getLoc()) << ": lean: '"
       << f->getAttrOfType<mlir::StringAttr>("pia.lean_lemma").getValue().str()
       << "', proved by the Lean theorem '" << p->theorem << "' ("
       << p->toolchain << "; axioms";
    for (const std::string &a : p->axioms)
      os << " " << a;
    os << (p->axioms.empty() ? " none" : "") << "; statement sha256 "
       << p->statement << ")\n";
    // What a theory's Lean model says it means (ADR 0102, section 4).
    if (!p->pins.empty()) {
      os << pia::verify::formatLoc(f.getLoc()) << ": theory: '" << p->theory
         << "' is modelled by ";
      for (size_t i = 0; i < p->pins.size(); ++i)
        os << (i ? ", " : "") << p->pins[i].second << " as "
           << p->pins[i].first;
      size_t at = p->toolchain.find("+mathlib@");
      os << (at == std::string::npos
                 ? pia::cat(" (", p->toolchain, ")")
                 : pia::cat(" (Mathlib ", p->toolchain.substr(at + 9), ")"))
         << "\n";
    } else if (!p->theory.empty()) {
      os << pia::verify::formatLoc(f.getLoc()) << ": theory: '" << p->theory
         << "' is only shown to be consistent, since its Lean model pins no "
            "term, allowed by '@allow(unpinned_model)'\n";
    }
    if (why)
      usedBy(pia::cat("lean ", f.getSymName().str()));
  }
  if (!leanFacts.empty())
    os << leanFacts.size()
       << (leanFacts.size() == 1 ? " lemma proved in Lean, which rests"
                                 : " lemmas proved in Lean, which rest")
       << " on Lean's kernel and on piac's translation of the statement "
          "into Lean\n";
  if (why) {
    // The contracts that other modules' interfaces mark `@trusted`: items of
    // those modules, whose reports list them.
    std::set<std::string> theirs;
    for (const std::set<std::string> &s : sources)
      for (const std::string &item : s)
        if (item.ends_with("in its module"))
          theirs.insert(item);
    for (const std::string &item : theirs) {
      os << "trusted elsewhere: " << item << "\n";
      usedBy(item);
    }
    // A goal that used nothing trusted is fully proved, whatever its file
    // trusts.
    unsigned proved = 0, resting = 0;
    for (size_t i = 0; i < outcomes.size(); ++i) {
      if (outcomes[i].status != pia::verify::Status::Proved)
        continue;
      ++proved;
      std::set<std::string> on = restsOn(outcomes[i]);
      resting += !sources[i].empty() ||
                 std::any_of(on.begin(), on.end(), [&](const std::string &a) {
                   return trustedAxioms.contains(a);
                 });
    }
    os << resting << " of " << proved
       << " proved goals rest on a trusted item; the other "
       << (proved - resting) << " are fully proved\n";
    if (!leanFacts.empty()) {
      unsigned onLean = 0;
      for (const pia::verify::Outcome &o : outcomes) {
        if (o.status != pia::verify::Status::Proved)
          continue;
        for (const std::string &a : restsOn(o))
          if (a.rfind("lean ", 0) == 0) {
            ++onLean;
            break;
          }
      }
      os << onLean << " of " << proved
         << " proved goals use a lemma proved in Lean\n";
    }
  }
}

// The proof engines that discharged at least one goal, for the
// certificate's `engines` line (ADR 0073), in a fixed order: interval
// analysis, Z3, int-blasting, the proof cache, a generic's proof over sorts
// standing for its instances (ADR 0043), Lean, then each library theory
// whose axioms a proof used.
std::vector<std::string>
proofEngines(const std::vector<pia::verify::Outcome> &outcomes,
             const pia::verify::Stats &stats, bool lean) {
  bool intervals = false, presburger = false, smt = false, generic = false;
  bool signedGoals = false;
  std::set<std::string> theories;
  for (const pia::verify::Outcome &o : outcomes) {
    if (o.status != pia::verify::Status::Proved)
      continue;
    intervals |= o.method == "intervals";
    presburger |= o.method == "presburger";
    smt |= o.method == "smt";
    // Compiled before it was solved (#1522): any engine pia-solve runs may
    // prove it, so the certificate names them all, and an advisory against
    // any of them revokes the object.
    if (llvm::StringRef(o.method).starts_with(pia::verify::kSignedMethod))
      presburger = smt = signedGoals = true;
    generic |= o.method == "generic";
    lean |= o.method == "lean";
    // A theory's axiom is named `Theory.axiom`, so its theory is what
    // precedes the last dot. The list also holds other facts, such as an
    // `assume` named by its location, which are not engines.
    for (const std::string &axiom : o.axiomsUsed) {
      bool name =
          !axiom.empty() && std::all_of(axiom.begin(), axiom.end(), [](char c) {
            return std::isalnum(static_cast<unsigned char>(c)) || c == '_' ||
                   c == '.' || c == '\'';
          });
      size_t dot = axiom.rfind('.');
      if (name && dot != std::string::npos && dot > 0)
        theories.insert(axiom.substr(0, dot));
    }
  }
  std::vector<std::string> engines;
  if (intervals)
    engines.push_back("intervals");
  if (presburger)
    engines.push_back("presburger");
  if (smt && (stats.solved > 0 || signedGoals))
    engines.push_back("z3");
  if (stats.intBlasted > 0 || signedGoals)
    engines.push_back("int-blast");
  if (stats.cached > 0)
    engines.push_back("proof-cache");
  if (stats.signedVerdicts > 0)
    engines.emplace_back("signed-verdict");
  if (generic)
    engines.push_back("generic");
  if (lean)
    engines.push_back("lean");
  for (const std::string &t : theories)
    engines.push_back(pia::cat("theory:", t));
  return engines;
}

// Proves the refinement goals of a module's lowerings (ADR 0065,
// section 3), adding their outcomes and statistics. False when they could
// not be stated.
using Refiner = std::function<bool(mlir::ModuleOp, pia::verify::Stats &,
                                   std::vector<pia::verify::Outcome> &)>;

// Compiles a proved module to `mode`'s output, `output`. `outcomes` and
// `stats` are its proof's, which the certificate records.
// The counts `--stats` gates on (ADR 0099): they move only when the IR
// does, so a pass that makes more of it shows up whatever the machine.
uint64_t countOps(mlir::ModuleOp module) {
  uint64_t n = 0;
  module.walk([&](mlir::Operation *) { ++n; });
  return n;
}

uint64_t countInstructions(const llvm::Module &module) {
  uint64_t n = 0;
  for (const llvm::Function &f : module)
    n += f.getInstructionCount();
  return n;
}

void recordVerify(const pia::verify::Stats &st) {
  namespace stats = pia::piac::stats;
  stats::count("goals", st.goals);
  stats::count("solved", st.solved);
  stats::count("cached", st.cached);
  stats::count("keyed", st.keyed);
  stats::count("solver_cost", st.cost);
  stats::count("encode_ms", static_cast<uint64_t>(st.encodeMs));
  stats::count("solve_ms", static_cast<uint64_t>(st.solveMs));
}

// The facts `resolveFacts` kept although their goals rest on a trusted
// item, which only --optimise-from=trusted keeps, as the certificate lists
// them (ADR 0098, section 5).
std::vector<pia::cert::TrustedFact> trustedFactsUsed(mlir::ModuleOp module) {
  std::vector<pia::cert::TrustedFact> out;
  auto list = module->getAttrOfType<mlir::ArrayAttr>("pia.resolved_facts");
  if (!list)
    return out;
  for (auto e : list.getAsRange<mlir::DictionaryAttr>()) {
    auto cls = e.getAs<mlir::StringAttr>("class");
    auto kept = e.getAs<mlir::BoolAttr>("kept");
    if (!cls || cls.getValue() != "trusted" || !kept || !kept.getValue())
      continue;
    pia::cert::TrustedFact f;
    f.kind = e.getAs<mlir::StringAttr>("kind").getValue().str();
    f.function = e.getAs<mlir::StringAttr>("function").getValue().str();
    // The line and column only: the path the source was given by is not
    // part of what the module is, so two builds of it agree.
    mlir::cast<mlir::Location>(e.get("loc"))->walk([&](mlir::Location l) {
      auto at = mlir::dyn_cast<mlir::FileLineColLoc>(l);
      if (!at)
        return mlir::WalkResult::advance();
      f.line = at.getLine();
      f.column = at.getColumn();
      return mlir::WalkResult::interrupt();
    });
    if (auto name = e.getAs<mlir::StringAttr>("name"))
      f.subject = name.getValue().str();
    if (auto goals = e.getAs<mlir::ArrayAttr>("goals"))
      for (auto g : goals.getAsRange<mlir::StringAttr>())
        f.goals.push_back(g.getValue().str());
    if (auto items = e.getAs<mlir::ArrayAttr>("trusted"))
      for (auto i : items.getAsRange<mlir::StringAttr>())
        f.items.push_back(i.getValue().str());
    out.push_back(std::move(f));
  }
  return out;
}

int generateCode(mlir::ModuleOp module, const std::string &mode,
                 const std::string &output, pia::codegen::Options options,
                 const pia::verify::Options &verifyOptions, bool lower,
                 const std::vector<pia::verify::Outcome> &outcomes,
                 const pia::verify::Stats &stats,
                 const std::vector<std::string> &allowUnproved) {
  markForeign(module, outcomes);
  // Only facts whose goals were proved reach LLVM, and with
  // --optimise-from=trusted those that rest on a trusted item (ADR 0098).
  pia::verify::classifyTrust(module, outcomes);
  if (!checkExportMarks(module))
    return 1;
  if (options.executed) {
    module.getContext()
        ->loadDialect<mlir::arith::ArithDialect, mlir::func::FuncDialect,
                      mlir::memref::MemRefDialect, mlir::scf::SCFDialect>();
    if (mlir::failed(pia::codegen::executeContracts(module, *options.executed)))
      return 1;
  }
  pia::codegen::resolveFacts(module, options.trustedFacts);
  std::vector<pia::cert::TrustedFact> usedTrusted = trustedFactsUsed(module);
  pia::codegen::eraseContracts(module);
  // `--emit=msl` stops each placed spread at its Metal source, which needs
  // no Metal toolchain, so the GPU lowering can be read and tested on any
  // host (ADR 0068, section 6).
  std::string msl;
  if (mode == "--emit=msl")
    pia::gpu::collectMsl(&msl);
  std::optional<pia::piac::stats::Phase> lowerPhase;
  lowerPhase.emplace("lower");
  if (mlir::failed(pia::codegen::lowerToCore(module))) return 1;
  if (mode == "--emit=msl") {
    pia::gpu::collectMsl(nullptr);
    std::error_code mslError;
    llvm::raw_fd_ostream mslOut(output.empty() ? "-" : output, mslError,
                                llvm::sys::fs::OF_Text);
    if (mslError) {
      std::cerr << "piac: cannot write " << output << ": " << mslError.message()
                << "\n";
      return 2;
    }
    mslOut << msl;
    return 0;
  }
  // Each lowering replaces a proved body with MLIR nothing proved, so the
  // certificate lists it as a trusted item (ADR 0065, docs/abi.md).
  std::vector<pia::codegen::Lowering> lowerings;
  if (mlir::failed(pia::codegen::applyLowerings(module, lower, &lowerings)))
    return 1;
  lowerPhase.reset();
  pia::piac::stats::count("mlir_ops_core", countOps(module));
  // A lemma proved in Lean is listed with its receipt (ADR 0061, section
  // 4), and one whose proof trusts Lean's compiler is a trusted item too.
  bool anyLean = false;
  for (const auto &[lemma, p] : verifyOptions.leanProofs)
    anyLean |= p.proved;
  // The certificate also names the proof engines that discharged a goal,
  // so an advisory against one engine revokes only what it proved (ADR
  // 0073).
  if (!options.certificate.empty()) {
    std::string error;
    std::optional<pia::cert::Certificate> cert =
        pia::cert::decode(options.certificate, error);
    if (!cert) {
      std::cerr << "piac: internal error: " << error << "\n";
      return 1;
    }
    for (const pia::codegen::Lowering &l : lowerings)
      if (!loweringProved(l, outcomes))
        cert->trusted.push_back({"lowering", l.function, l.hash, l.ops});
    // What implements each theory (ADR 0102, section 5).
    if (auto all = module->getAttrOfType<mlir::ArrayAttr>("pia.refines"))
      for (mlir::Attribute a : all) {
        auto parts = mlir::cast<mlir::ArrayAttr>(a);
        auto part = [&](size_t i) {
          return mlir::cast<mlir::StringAttr>(parts[i]).getValue().str();
        };
        for (size_t i = 3; i + 2 < parts.size(); i += 3)
          cert->refines.push_back({part(0), part(1), part(i), part(i + 1),
                                   part(i + 1).empty()    ? "spec-only"
                                   : !part(i + 2).empty() ? "trusted"
                                                          : "goal"});
      }
    for (const auto &[lemma, p] : verifyOptions.leanProofs) {
      if (!p.proved)
        continue;
      cert->lean.push_back(
          {lemma, p.statement, p.theorem, p.toolchain, p.axioms, p.pins});
      if (!p.trustsCompiler)
        continue;
      std::vector<std::string> compiler;
      for (const std::string &a : p.axioms)
        if (trustsCompiler(a))
          compiler.push_back(a);
      cert->trusted.push_back({"native_decide", lemma, p.statement, compiler});
    }
    cert->engines = proofEngines(outcomes, stats, anyLean);
    // What the optimiser was allowed to believe beyond the proofs (ADR
    // 0098, section 5), so whoever links the object can see it.
    cert->optimiseFrom = options.trustedFacts ? "trusted" : "proved";
    cert->trustedFacts = std::move(usedTrusted);
    // Compiled before its goals were solved: pending until --check-proofs
    // finds a signed proof of each (ADR 0115, amendment 1).
    if (verifyOptions.assumeEncoded) {
      cert->manifest = stats.manifestHash;
      if (verifyOptions.manifestKey)
        cert->signer = verifyOptions.manifestKey->publicKey().id();
    }
    // Each obligation accepted unproved, which flags the module (#1150).
    // The line and column only, as for a trusted fact.
    for (const pia::verify::Outcome *o :
         allowedUnproved(outcomes, allowUnproved)) {
      pia::cert::Unproved u{0, 0, o->function, o->claim};
      auto [rest, column] = llvm::StringRef(o->where).rsplit(':');
      auto [path, line] = rest.rsplit(':');
      (void)path;
      if (line.getAsInteger(10, u.line) || column.getAsInteger(10, u.column))
        u.line = u.column = 0;
      cert->unproved.push_back(std::move(u));
    }
    options.certificate = pia::cert::encode(*cert);
  }

  std::error_code ec;
  llvm::raw_fd_ostream out(output.empty() ? "-" : output, ec,
                           mode == "--emit=obj" || mode == "--emit=bc"
                               ? llvm::sys::fs::OF_None
                               : llvm::sys::fs::OF_Text);
  if (ec) {
    std::cerr << "piac: cannot write " << output << ": " << ec.message()
              << "\n";
    return 2;
  }
  if (mode == "--emit=core") {
    module.print(out);
    return 0;
  }
  // Only what a module exports gets a C entry point (ADR 0039).
  // At -O1 and above, a lowering's linalg ops are vectorised in MLIR at the
  // target's width.
  unsigned vectorBits = 0;
  if (options.optLevel > 0)
    if (std::optional<int64_t> bits =
            pia::irgen::targetModelValue(options.triple, "vector_bits"))
      vectorBits = unsigned(*bits);
  unsigned maskedBits = 0;
  if (vectorBits)
    if (std::optional<int64_t> bits =
            pia::irgen::targetModelValue(options.triple, "masked_bits"))
      maskedBits = unsigned(*bits);
  std::optional<pia::piac::stats::Phase> llvmPhase;
  llvmPhase.emplace("llvm");
  if (mlir::failed(pia::codegen::lowerToLLVM(module, /*exportsOnly=*/true,
                                             options.optLevel, vectorBits,
                                             maskedBits, options.debugInfo)))
    return 1;
  llvm::LLVMContext llvmCtx;
  std::string error;
  std::unique_ptr<llvm::Module> llvmModule =
      pia::codegen::translate(module, llvmCtx, options, error,
                              /*optimise=*/mode != "--emit=bc");
  llvmPhase.reset();
  if (llvmModule)
    pia::piac::stats::count("llvm_ir_instructions",
                            countInstructions(*llvmModule));
  if (!llvmModule) {
    std::cerr << "piac: " << error << "\n";
    return 1;
  }
  if (mode == "--emit=llvm") {
    if (!pia::codegen::printIR(*llvmModule, out, error)) {
      std::cerr << "piac: " << error << "\n";
      return 1;
    }
    return 0;
  }
  // ThinLTO bitcode for a C or C++ link with `-flto=thin` (#490).
  if (mode == "--emit=bc") {
    pia::piac::stats::Phase phase("emit");
    if (!pia::codegen::writeThinLTOBitcode(*llvmModule, options, out, error)) {
      std::cerr << "piac: " << error << "\n";
      return 1;
    }
    return 0;
  }
  // The bitcode `piac --link` optimises with the program's other modules is
  // the unoptimised IR: inlining across modules comes before vectorising.
  if (!options.bitcode.empty()) {
    llvm::LLVMContext bitcodeCtx;
    std::unique_ptr<llvm::Module> unoptimised = pia::codegen::translate(
        module, bitcodeCtx, options, error, /*optimise=*/false);
    if (!unoptimised ||
        !pia::codegen::writeBitcode(*unoptimised, options.bitcode, error)) {
      std::cerr << "piac: " << error << "\n";
      return 1;
    }
  }
  {
    pia::piac::stats::Phase phase("emit");
    if (!pia::codegen::emitObject(*llvmModule, options, out, error,
                                  mode == "--emit=asm")) {
      std::cerr << "piac: " << error << "\n";
      discard(out, output);
      return 1;
    }
  }
  pia::piac::stats::count("object_bytes", out.tell());
  return 0;
}

int compile(mlir::ModuleOp module, const std::string &mode,
            const std::string &output, pia::codegen::Options options,
            const std::vector<std::string> &allowUnproved,
            const pia::verify::Options &verifyOptions, bool verifyStats,
            const std::string &goalStatsPath, bool lower,
            const std::string &reportPath, const Refiner &refine) {
  using pia::verify::Outcome;
  using pia::verify::Status;
  pia::verify::Stats stats;
  if (!chooseOverloads(module, verifyOptions)) {
    std::cerr << "piac: internal error: cannot choose between overloads\n";
    return 1;
  }
  // A lowering's MLIR is checked before anything is proved (ADR 0065).
  if (mlir::failed(pia::codegen::checkLowerings(module)))
    return 1;
  std::vector<Outcome> outcomes;
  {
    pia::piac::stats::Phase phase("verify");
    outcomes = pia::verify::verifyModule(module, verifyOptions, &stats);
    if (stats.coreUnwritten) {
      std::cerr << "piac: " << verifyOptions.coreFile << ": cannot write\n";
      return 2;
    }
    if (!refine(module, stats, outcomes))
      return 1;
  }
  recordVerify(stats);
  if (verifyStats) {
    printStats(stats);
    printGoalAxioms(outcomes);
  }
  if (!goalStatsPath.empty() && !writeGoalStats(goalStatsPath, outcomes))
    return 2;
  // Written before any failure returns, so a failed build still says why.
  if (!reportPath.empty() && !writeReport(reportPath, outcomes, stats))
    return 2;
  bool failed = false;
  for (const Outcome &o : outcomes)
    failed |= o.status == Status::Failed;
  if (failed) {
    report(outcomes, std::cerr, false, &stats);
    return 1;
  }
  size_t allowed = 0;
  std::vector<const Outcome *> unproved =
      unaccepted(outcomes, allowUnproved, allowed);
  if (!unproved.empty()) {
    for (const Outcome *o : unproved)
      std::cerr << o->where << ": unproved: " << o->claim << " [" << o->method
                << "] in '" << o->function << "'\n";
    std::cerr << "piac: error: " << obligations(unproved.size())
              << " not proved, so no code was generated\n"
              << "piac: note: prove " << (unproved.size() == 1 ? "it" : "them")
              << ", or accept specific ones with "
                 "--allow-unproved=<function> or "
                 "--allow-unproved=<file:line[:col]>\n";
    return 1;
  }
  if (allowed > 0) {
    std::cerr << "piac: warning: " << obligations(allowed)
              << " not proved, accepted by --allow-unproved; see "
                 "piac --verify\n";
  }

  return generateCode(module, mode, output, std::move(options), verifyOptions,
                      lower, outcomes, stats, allowUnproved);
}
#endif

}  // namespace

#ifndef PIA_NO_MLIR
// The advisories piac checks itself against (ADR 0073): those compiled in,
// and those in each `--advisories=<dir>`. False, with a message printed,
// when a directory cannot be read.
bool loadAdvisories(int argc, char **argv,
                    std::vector<pia::cert::Advisory> &out) {
  out = pia::cert::builtinAdvisories();
  for (int i = 1; i < argc; ++i) {
    std::string_view arg = argv[i];
    if (arg.rfind("--advisories=", 0) != 0)
      continue;
    std::string error;
    if (!pia::cert::readAdvisories(std::string(arg.substr(13)), out, error)) {
      std::cerr << "piac: " << error << "\n";
      return false;
    }
  }
  return true;
}

// What this piac writes into a certificate about itself, with its solver
// alone when `solverOnly`: a solver advisory makes the proof cache's
// answers untrustworthy, a piac one does not (ADR 0073, section 3).
pia::cert::Certificate toolchain(bool solverOnly) {
  pia::cert::Certificate self;
  if (!solverOnly)
    self.prover = std::string(pia::version::prover());
  self.solvers.push_back({"z3", pia::verify::solverVersion()});
  return self;
}
#endif

#ifndef PIA_NO_MLIR
// The SHA-256 of this piac's own bytes, which a manifest records (ADR
// 0115, decision 8), or empty if it cannot be read.
std::string selfHash(const char *argv0) {
  static int marker;
  std::string self = llvm::sys::fs::getMainExecutable(argv0, &marker);
  auto buf = llvm::MemoryBuffer::getFile(self, /*IsText=*/false,
                                         /*RequiresNullTerminator=*/false);
  if (!buf)
    return "";
  return pia::verify::solve::sha256((*buf)->getBuffer());
}

// The self-check (ADR 0111, section 2): which signed release this piac is,
// by its own measurement and the `piac.release` beside it. `release` stays
// empty, with `why` set, for a piac that no release names. Measuring takes
// about a second, so a piac with no such file is not measured, and only
// what needs the answer asks. It catches a damaged or changed file and keeps
// statements accurate; it is no defence against a piac made to lie, which
// whoever checks the release's signature with another tool is.
struct SelfCheck {
  std::optional<pia::cert::Release> release;
  std::string why;
};
SelfCheck selfCheck(const char *argv0) {
  static int marker;
  SelfCheck self;
  llvm::SmallString<256> path(llvm::sys::path::parent_path(
      llvm::sys::fs::getMainExecutable(argv0, &marker)));
  llvm::sys::path::append(path, llvm::StringRef(pia::cert::kReleaseFileName));
  auto buf = llvm::MemoryBuffer::getFile(path, /*IsText=*/false,
                                         /*RequiresNullTerminator=*/false);
  if (!buf) {
    self.why =
        pia::cat("no ", std::string(pia::cert::kReleaseFileName), " beside it");
    return self;
  }
  std::string error;
  std::optional<pia::cert::Release> release = pia::cert::checkRelease(
      std::string_view((*buf)->getBufferStart(), (*buf)->getBufferSize()),
      pia::roots::trusted(), error);
  if (!release) {
    self.why = pia::cat(path.str().str(), ": ", error);
    return self;
  }
  std::string hash = selfHash(argv0);
  auto file = release->statement.files.find("piac");
  if (file == release->statement.files.end() || file->second != hash) {
    self.why = pia::cat("release ", release->statement.version,
                        " does not name its measurement, ", hash);
    return self;
  }
  self.release = std::move(release);
  return self;
}
#endif

// `piac --version`: what a certificate records about the compiler, which
// signed release it is, and the advisories that revoke this piac or its Z3.
int printVersion(int argc, char **argv) {
  std::cout << "piac " << pia::version::prover() << "\n";
#ifndef PIA_NO_MLIR
  std::cout << "Pia ABI " << pia::cert::kAbiVersion << "\n";
  std::cout << "z3 " << pia::verify::solverVersion() << "\n";
  if (SelfCheck self = selfCheck(argv[0]); self.release)
    std::cout << "release " << self.release->statement.version
              << ", signed by key " << self.release->key << "\n";
  else
    std::cout << "not a released piac: " << self.why << "\n";
  std::vector<pia::cert::Advisory> advisories;
  if (!loadAdvisories(argc, argv, advisories))
    return 2;
  for (const pia::cert::Advisory *a :
       pia::cert::revoking(toolchain(false), advisories))
    std::cout << "revoked by " << a->id << ": " << a->summary << "\n";
#endif
  return 0;
}

// `piac --check-proofs <object> --goals=<dir> --proofs=<dir> -o <file>`
// (ADR 0115, amendment 1): the object `--emit=goals --as-obj --obj=` wrote,
// copied to `output` with its certificate's `manifest pending` line made
// `manifest checked`, if the manifest that line names is in `manifestsDir`
// and every goal it lists has a signed proof in `proofsDir`
// (solve::checkProofs). The bitcode written beside the object, `bitcodeIn`,
// is copied to `bitcodeOut` marked the same way, for `piac --link`, which
// refuses it pending. No front end runs and no solver: it takes seconds.
// The evidence must be sealed by the key the certificate's `signer` line
// names, and that key must be a builder's compiled into this piac, or the
// one in the public key file `localKey`, when given (ADR 0138, section 5).
// 1 when a goal has no proof, 2 when the files cannot be used.
int checkProofsMain(const char *argv0, const std::string &object,
                    const std::string &manifestsDir,
                    const std::string &proofsDir, const std::string &output,
                    const std::string &reportIn, const std::string &reportOut,
                    const std::string &bitcodeIn, const std::string &bitcodeOut,
                    const std::string &localKey) {
  namespace solve = pia::verify::solve;
  pia::cert::Read read = pia::cert::readObject(object);
  if (!read.cert) {
    std::cerr << "piac: " << object << ": "
              << (read.error.empty() ? "has no Pia certificate" : read.error)
              << "\n";
    return 2;
  }
  const pia::cert::Certificate &cert = *read.cert;
  if (cert.manifest.empty() || cert.manifestChecked) {
    std::cerr << "piac: " << object << ": "
              << (cert.manifest.empty()
                      ? "was not compiled before its goals were solved"
                      : "was checked already")
              << "\n";
    return 2;
  }
  // The one key whose evidence counts.
  std::vector<pia::sign::PublicKey> signers = pia::builders::trusted();
  if (!localKey.empty()) {
    auto text = llvm::MemoryBuffer::getFile(localKey, /*IsText=*/true);
    std::optional<pia::sign::PublicKey> key;
    if (text) {
      llvm::StringRef bytes = (*text)->getBuffer();
      key = pia::sign::readPublicKey(
          std::string_view(bytes.data(), bytes.size()));
    }
    if (!key) {
      std::cerr << "piac: " << localKey << ": "
                << (text ? "is not a public key file" : "cannot be read")
                << "\n";
      return 2;
    }
    signers.push_back(*key);
  }
  llvm::erase_if(signers, [&](const pia::sign::PublicKey &key) {
    return key.id() != cert.signer;
  });
  if (signers.empty()) {
    std::cerr << "piac: " << object << ": "
              << (cert.signer.empty()
                      ? "names no signer: compile it with --signer=<key id>"
                      : pia::cat("its proofs are to be signed by key ",
                                 cert.signer,
                                 ", which this piac does not trust"))
              << "\n";
    return 2;
  }
  // The manifest is found by its bytes' hash, which the object records.
  std::optional<std::string> manifest;
  std::error_code ec;
  for (llvm::sys::fs::directory_iterator it(manifestsDir, ec), end;
       !ec && it != end; it.increment(ec)) {
    if (llvm::sys::path::extension(it->path()) != ".manifest")
      continue;
    auto buf = llvm::MemoryBuffer::getFile(it->path(), /*IsText=*/false,
                                           /*RequiresNullTerminator=*/false);
    if (!buf)
      continue;
    // Named by its text, whichever seal it carries (#1525).
    llvm::StringRef bytes = (*buf)->getBuffer();
    std::optional<std::string_view> text = pia::sign::unseal(
        solve::kManifestKind, std::string_view(bytes.data(), bytes.size()),
        signers);
    if (text && solve::sha256(llvm::StringRef(text->data(), text->size())) ==
                    cert.manifest) {
      manifest = bytes.str();
      break;
    }
  }
  if (!manifest) {
    std::cerr << "piac: " << object << ": its manifest " << cert.manifest
              << " is not in " << manifestsDir << "\n";
    return 2;
  }
  solve::ProofCheck check = solve::checkProofs(
      *manifest, proofsDir, selfHash(argv0), pia::solver::signature(), signers);
  if (!check.error.empty()) {
    std::cerr << "piac: " << object << ": " << check.error << "\n";
    return 2;
  }
  if (!check.unproved.empty()) {
    // A key is `fn \t goal \t width \t kind \t where \t claim`.
    for (const std::string &key : check.unproved) {
      llvm::SmallVector<llvm::StringRef, 6> parts;
      llvm::StringRef(key).split(parts, '\t', 5);
      if (parts.size() == 6)
        std::cerr << parts[4].str() << ": unproved: " << parts[5].str()
                  << " in '" << parts[0].str() << "'\n";
      else
        std::cerr << "unproved: " << key << "\n";
    }
    std::cerr << "piac: error: " << object << ": " << check.unproved.size()
              << " of " << check.goals
              << " goals have no signed proof, so the object is not "
                 "checked; prove them with piac --verify\n";
    return 1;
  }
  auto buf = llvm::MemoryBuffer::getFile(object, /*IsText=*/false,
                                         /*RequiresNullTerminator=*/false);
  if (!buf) {
    std::cerr << "piac: " << object << ": cannot be read\n";
    return 2;
  }
  std::string bytes = (*buf)->getBuffer().str();
  std::string pending = pia::cert::manifestLine(cert.manifest, false);
  size_t at = bytes.find(pending);
  if (at == std::string::npos ||
      bytes.find(pending, at + 1) != std::string::npos) {
    std::cerr << "piac: " << object
              << ": the certificate's manifest line is not found once\n";
    return 2;
  }
  bytes.replace(at, pending.size(),
                pia::cert::manifestLine(cert.manifest, true));
  std::string error;
  if (!bitcodeIn.empty() && !pia::codegen::markBitcodeChecked(
                                bitcodeIn, bitcodeOut, cert.manifest, error)) {
    std::cerr << "piac: " << error << "\n";
    return 2;
  }
  llvm::raw_fd_ostream out(output, ec, llvm::sys::fs::OF_None);
  if (ec) {
    std::cerr << "piac: " << output << ": " << ec.message() << "\n";
    return 2;
  }
  out << bytes;
  out.close();
  if (out.has_error()) {
    std::cerr << "piac: " << output << ": cannot be written\n";
    return 2;
  }
  if (reportIn.empty())
    return 0;
  // The goal report the encode step wrote names each goal it assumed by
  // its goal file; each gets the engine its verdict names (#1522).
  auto in = llvm::MemoryBuffer::getFile(reportIn, /*IsText=*/true);
  if (!in) {
    std::cerr << "piac: " << reportIn << ": cannot be read\n";
    return 2;
  }
  std::string text;
  llvm::raw_string_ostream report(text);
  llvm::StringRef rest = (*in)->getBuffer();
  const llvm::StringRef mark = pia::verify::kSignedMethod;
  for (size_t at; (at = rest.find(mark)) != llvm::StringRef::npos;) {
    llvm::StringRef hash = rest.substr(at + mark.size(), 64);
    auto m = check.methods.find(hash.str());
    if (m == check.methods.end()) {
      std::cerr << "piac: " << reportIn << ": goal " << hash.str()
                << " has no signed proof\n";
      return 2;
    }
    report << rest.take_front(at) << m->second;
    rest = rest.drop_front(at + mark.size() + hash.size());
  }
  report << rest;
  llvm::raw_fd_ostream ros(reportOut, ec, llvm::sys::fs::OF_Text);
  if (ec) {
    std::cerr << "piac: " << reportOut << ": " << ec.message() << "\n";
    return 2;
  }
  ros << text;
  return 0;
}

#ifndef PIA_NO_MLIR
// Which of `theories`, declared in `file`, have a one-point model (ADR 0102,
// section 3): this same piac says, asked about those theories alone. None,
// when the file does not compile here.
std::optional<std::set<std::string>>
onePointTheories(const std::string &self, const std::string &file,
                 const std::vector<std::string> &flags,
                 const std::vector<std::string> &theories) {
  llvm::SmallString<128> said;
  if (llvm::sys::fs::createTemporaryFile("piac-migrate", "txt", said))
    return std::nullopt;
  llvm::FileRemover remove(said);
  std::vector<std::string> args = {self, "--verify"};
  args.insert(args.end(), flags.begin(), flags.end());
  for (const std::string &t : theories)
    args.push_back(pia::cat("--verify-only=", t));
  args.push_back(file);
  std::vector<llvm::StringRef> argRefs(args.begin(), args.end());
  llvm::StringRef none = "", out = said;
  if (llvm::sys::ExecuteAndWait(self, argRefs, std::nullopt,
                                {none, out, none}) < 0)
    return std::nullopt;
  auto text = llvm::MemoryBuffer::getFile(said, /*IsText=*/true);
  // The last line of a goal report counts its goals: with none, the file
  // did not compile.
  if (!text || !(*text)->getBuffer().contains(" proved, "))
    return std::nullopt;
  std::set<std::string> found;
  llvm::SmallVector<llvm::StringRef> lines;
  (*text)->getBuffer().split(lines, '\n');
  for (llvm::StringRef line : lines)
    if (line.contains(" [trivial_model: "))
      for (const std::string &t : theories)
        if (line.contains(pia::cat(": the theory '", t, "' ")))
          found.insert(t);
  return found;
}
#endif

// `piac migrate [--from=<version>] [--check] <file>...` (ADR 0073, section
// 5): applies the rewrites of every migration rule introduced after
// `--from` (every rule without it), in place and until none applies, then
// proves each file it changed. A rule's suggestion, which needs a person,
// is listed as `file:line:col: [rule] message`. With --check nothing is
// written, and a rewrite that would apply fails the run; suggestions do
// not, since only a person can tell whether one applies. Other `--` flags,
// such as --iface-path, are passed to the proof.
int migrateMain(int argc, char **argv) {
  std::string from;
  bool check = false;
  std::vector<std::string> files, passed;
  bool sawCommand = false;
  for (int i = 1; i < argc; ++i) {
    std::string arg = argv[i];
    // Flags may come before the command, since wrappers such as
    // tests/lit/run_lit.sh put --target and --cpu first.
    if (!sawCommand && arg == "migrate")
      sawCommand = true;
    else if (arg.rfind("--from=", 0) == 0)
      from = arg.substr(7);
    else if (arg == "--check")
      check = true;
    else if (arg.rfind("--", 0) == 0)
      passed.push_back(arg);
    else
      files.push_back(arg);
  }
  if (files.empty())
    return usage();
  bool pending = false, failed = false;
  for (const std::string &file : files) {
    std::ifstream in(file, std::ios::binary);
    if (!in) {
      std::cerr << "piac: cannot open " << file << "\n";
      return 2;
    }
    std::stringstream buf;
    buf << in.rdbuf();
    const std::string original = buf.str();
    bool literate = pia::syntax::isLiterateFileName(file);
    std::string source = original;
    size_t rewrites = 0;
    std::vector<pia::syntax::Lint> found;
    // Each pass parses again, so a rewrite that makes room for another, or
    // overlaps one, is applied on the next. Rewrites are idempotent, so
    // this ends; the cap only guards against a rule that is not.
    for (int pass = 0; pass < 16; ++pass) {
      pia::syntax::Diagnostics diags;
      pia::syntax::NodePtr tree =
          pia::syntax::parseProgram(source, diags, literate);
      if (diags.hasErrors()) {
        diags.print(std::cerr, file, source);
        return 1;
      }
      found = pia::migrate::find(*tree, source, from, /*builds=*/false);
      if (check)
        break;
      size_t applied = 0;
      std::string next = pia::migrate::apply(source, found, applied);
      if (applied == 0)
        break;
      rewrites += applied;
      source = std::move(next);
    }
    auto write = [&] {
      std::ofstream out(file, std::ios::binary);
      out << source;
      if (!out)
        std::cerr << "piac: cannot write " << file << "\n";
      return bool(out);
    };
    if (!check && source != original && !write())
      return 2;
#ifndef PIA_NO_MLIR
    // The proofs run this same piac, found the way the driver finds itself,
    // since argv[0] may be a bare name from PATH.
    std::string self = llvm::sys::fs::getMainExecutable(
        argv[0], reinterpret_cast<void *>(&migrateMain));
    // The one rule that takes the solver, asked once the rest are applied.
    if (pia::migrate::applies(pia::migrate::trivialModel(), from)) {
      pia::syntax::Diagnostics diags;
      pia::syntax::NodePtr tree =
          pia::syntax::parseProgram(source, diags, literate);
      std::vector<std::string> ask;
      if (!diags.hasErrors())
        ask = pia::migrate::trivialModelCandidates(*tree);
      if (!ask.empty()) {
        auto weak = onePointTheories(self, file, passed, ask);
        if (!weak) {
          std::cerr << "piac: note: " << file
                    << ": its theories were not searched for one-point "
                       "models, since it does not compile here; it may need "
                       "--iface-path\n";
        } else {
          std::vector<pia::syntax::Lint> allow =
              pia::migrate::allowTrivialModel(*tree, source, *weak);
          if (check) {
            found.insert(found.end(), allow.begin(), allow.end());
          } else if (!allow.empty()) {
            size_t applied = 0;
            source = pia::migrate::apply(source, allow, applied);
            rewrites += applied;
            if (!write())
              return 2;
          }
        }
      }
    }
#endif
    for (const pia::syntax::Lint &l : found) {
      bool rewrite = !l.edits.empty() && l.preferred;
      pending |= rewrite;
      std::cout << file << ":" << l.loc.line << ":" << l.loc.column << ": ["
                << l.name << "] " << l.message;
      if (rewrite)
        std::cout << " (piac migrate rewrites it)";
      else if (!l.fixTitle.empty())
        std::cout << " (quick fix: " << l.fixTitle << ")";
      std::cout << "\n";
    }
    if (check || source == original)
      continue;
    std::cout << file << ": " << rewrites
              << (rewrites == 1 ? " rewrite" : " rewrites") << "\n";
#ifndef PIA_NO_MLIR
    // A rewrite is checked by proof, not trusted (ADR 0073, section 5).
    std::cout.flush();
    std::vector<llvm::StringRef> args = {self, "--verify"};
    for (const std::string &p : passed)
      args.push_back(p);
    args.push_back(file);
    std::string error;
    int status =
        llvm::sys::ExecuteAndWait(self, args, std::nullopt, {}, 0, 0, &error);
    if (status != 0) {
      std::cerr << "piac: " << file
                << " does not prove after migrating it; see above\n";
      failed = true;
    }
#endif
  }
  if (check && pending)
    return 1;
  return failed ? 1 : 0;
}

// The folder of the proved library that ships with this piac.
std::string libraryDir(const char *argv0) {
  static int marker;
  llvm::SmallString<256> dir(llvm::sys::fs::getMainExecutable(argv0, &marker));
  llvm::sys::path::remove_filename(dir);
  llvm::sys::path::append(dir, "lib", "pia");
  return dir.str().str();
}

#ifndef PIA_NO_MLIR
// The bitcode in `dir` of Pia.Task.Spread and of every module under it, by
// their lists of imports. None where the library has no such module.
std::vector<std::string> shippedSpreadRuntime(const std::string &dir) {
  std::vector<std::string> found;
  std::set<std::string> seen{"Pia.Task.Spread"};
  std::vector<std::string> next{"Pia.Task.Spread"};
  while (!next.empty()) {
    std::string module = std::move(next.back());
    next.pop_back();
    std::string stem = dir;
    stem += "/";
    stem += module;
    auto list = llvm::MemoryBuffer::getFile(stem + ".imports");
    if (!list || !llvm::sys::fs::exists(stem + ".bc"))
      return {};
    found.push_back(stem + ".bc");
    llvm::SmallVector<llvm::StringRef> lines;
    (*list)->getBuffer().split(lines, '\n', /*MaxSplit=*/-1,
                               /*KeepEmpty=*/false);
    for (llvm::StringRef line : lines)
      if (line.consume_front("import ")) {
        std::string name = line.trim().rsplit('.').first.str();
        if (seen.insert(name).second)
          next.push_back(std::move(name));
      }
  }
  return found;
}

// `piac --link -o <out.o> <a.bc> <b.bc> ...`: links the bitcode that
// `--emit=obj --bitcode=` wrote for each of a program's Pia modules, and
// optimises and compiles it as one unit (ADR 0076, step 6). It proves
// nothing: each module was proved when it was compiled, and the
// certificates and witness symbols it carries still check the link.
//
// If one of them has a `spread`, it takes the modules that run one from
// `--spread-runtime=` or else from the library this piac ships with.
int linkMain(int argc, char **argv) {
  pia::codegen::Options options;
  std::string output;
  std::vector<std::string> inputs;
  bool assembly = false;
  bool namedTarget = false, namedCpu = false;
  for (int i = 1; i < argc; ++i) {
    std::string arg = argv[i];
    // Each module's bitcode carries its own debug info from `piac -g`.
    if (arg == "--link" || arg == "-g")
      continue;
    if (arg == "-o" && i + 1 < argc)
      output = argv[++i];
    else if (arg == "--emit=asm")
      assembly = true;
    else if (arg == "--keep-symbols")
      options.keepLinkSymbols = true;
    else if (arg.starts_with("--spread-runtime="))
      options.spreadRuntime.push_back(arg.substr(17));
    else if (arg.rfind("--target=", 0) == 0) {
      options.triple = arg.substr(9);
      namedTarget = true;
    } else if (arg.rfind("--cpu=", 0) == 0) {
      options.cpu = arg.substr(6);
      namedCpu = true;
    } else if (arg.size() == 3 && arg.rfind("-O", 0) == 0 && arg[2] >= '0' &&
               arg[2] <= '3')
      options.optLevel = arg[2] - '0';
    else if (!arg.empty() && arg[0] == '-')
      return usage();
    else
      inputs.push_back(arg);
  }
  if (output.empty() || inputs.empty())
    return usage();
  // A named target without a CPU gets that target's default CPU, never
  // the host's (#882).
  if (namedTarget && !namedCpu)
    options.cpu = pia::codegen::defaultCpu(options.triple);
  if (options.spreadRuntime.empty() && !namedTarget)
    options.spreadRuntime = shippedSpreadRuntime(libraryDir(argv[0]));
  llvm::LLVMContext llvmCtx;
  std::string error;
  std::unique_ptr<llvm::Module> unit =
      pia::codegen::linkBitcode(inputs, llvmCtx, options, error);
  if (!unit) {
    std::cerr << "piac: " << error << "\n";
    return 1;
  }
  std::error_code ec;
  llvm::raw_fd_ostream out(
      output, ec, assembly ? llvm::sys::fs::OF_Text : llvm::sys::fs::OF_None);
  if (ec) {
    std::cerr << "piac: cannot write " << output << ": " << ec.message()
              << "\n";
    return 2;
  }
  if (!pia::codegen::emitObject(*unit, options, out, error, assembly)) {
    std::cerr << "piac: " << error << "\n";
    discard(out, output);
    return 1;
  }
  return 0;
}

// `piac --every-order <a.bc> <b.bc> ...`: runs the program that the modules
// make in every order its threads could take (#81): each `@anyorder` function
// that `piac --test --anyorder=` compiled, or else its `main`. The exit status
// is 0 if each is true, or `main` gives 0, in every order, 1 if an order goes
// wrong, which it prints, and 2 if it cannot say.
int everyOrderMain(int argc, char **argv) {
  pia::codegen::Options options;
  options.optimiseUnit = false;
  uint64_t most = 1'000'000;
  std::vector<std::string> inputs;
  pia::orders::Calls calls;
  for (int i = 1; i < argc; ++i) {
    llvm::StringRef arg = argv[i];
    if (arg == "--every-order")
      continue;
    if (arg.consume_front("--calls=")) {
      for (llvm::StringRef f : llvm::split(arg, ','))
        calls.functions.insert(f.str());
      continue;
    }
    if (arg.consume_front("--max-orders=")) {
      if (arg.getAsInteger(10, most) || most == 0)
        return usage();
    } else if (arg.starts_with("-")) {
      return usage();
    } else {
      inputs.push_back(arg.str());
    }
  }
  if (inputs.empty())
    return usage();
  auto context = std::make_unique<llvm::LLVMContext>();
  std::string error;
  std::unique_ptr<llvm::Module> unit =
      pia::codegen::linkBitcode(inputs, *context, options, error);
  if (unit) {
    std::vector<pia::orders::Verdict> all = pia::orders::checkProgram(
        std::move(context), std::move(unit), most, error,
        calls.functions.empty() ? nullptr : &calls);
    if (error.empty()) {
      int status = 0;
      for (const pia::orders::Verdict &v : all) {
        // What is asked for with --calls is Lean, so the rest is a comment.
        std::cout << (calls.functions.empty() ? "" : "-- ")
                  << pia::orders::report(v);
        if (!v.holds && status != 1)
          status = v.failed ? 1 : 2;
      }
      if (!calls.functions.empty() && status == 0)
        std::cout << "def calls : List (String × List Nat × List Nat × List "
                     "Act) := [\n  "
                  << llvm::join(calls.seen, ",\n  ") << "]\n";
      return status;
    }
  }
  std::cerr << "piac: " << error << "\n";
  return 2;
}

// Runs a test's `@anyorder` functions in every order (#81), linked with the
// bitcode among its `--test-link` files, or with `--anyorder` only writes the
// file's own bitcode, for a build system to run with `--every-order`.
int runAnyOrder(const std::vector<pia::testmode::AnyOrder> &functions,
                const pia::testmode::RunOptions &test, const std::string &file,
                const std::function<int(const std::string &)> &compile) {
  if (!test.anyOrderPath.empty())
    return compile(test.anyOrderPath);
  llvm::SmallString<128> path;
  if (llvm::sys::fs::createTemporaryFile("piac-anyorder", "bc", path)) {
    std::cerr << "piac: cannot make a file for the program's bitcode\n";
    return 2;
  }
  llvm::FileRemover remove(path);
  if (compile(path.str().str()))
    return 2;
  std::vector<std::string> inputs{path.str().str()};
  for (const std::string &link : test.links)
    if (llvm::StringRef(link).ends_with(".bc"))
      inputs.push_back(link);
  pia::codegen::Options options;
  options.optimiseUnit = false;
  auto context = std::make_unique<llvm::LLVMContext>();
  std::string error;
  std::vector<pia::orders::Verdict> all;
  if (std::unique_ptr<llvm::Module> unit =
          pia::codegen::linkBitcode(inputs, *context, options, error))
    all = pia::orders::checkProgram(std::move(context), std::move(unit),
                                    test.maxOrders, error);
  if (!error.empty()) {
    std::cerr << "piac: " << error << "\n";
    return 2;
  }
  int status = 0;
  for (const auto &[f, v] : llvm::zip(functions, all)) {
    std::cout << file << ":" << f.loc.line << ":" << f.loc.column << ": "
              << pia::orders::report(v);
    if (!v.holds)
      status = 1;
  }
  return status;
}
#endif

// Reads a flag's decimal value, which must lie in [min, max], into `out`.
// Unlike strtoul, it takes no sign, space or empty value.
template <typename T>
bool parseNumber(llvm::StringRef value, uint64_t min, uint64_t max, T &out) {
  uint64_t n = 0;
  if (value.getAsInteger(10, n) || n < min || n > max)
    return false;
  out = static_cast<T>(n);
  return true;
}

// The setter for `arg` in `flags`, and the value it gets: the flag itself
// with no value, or else the prefix of --flag=value up to '=' with the
// rest. An exact match comes first, so a table can hold both
// --lower=on and --stats=.
template <typename Setter>
std::pair<const Setter *, llvm::StringRef>
findFlag(const llvm::StringMap<Setter> &flags, llvm::StringRef arg) {
  if (auto it = flags.find(arg); it != flags.end())
    return {&it->second, {}};
  size_t eq = arg.find('=');
  if (eq == llvm::StringRef::npos)
    return {nullptr, {}};
  if (auto it = flags.find(arg.take_front(eq + 1)); it != flags.end())
    return {&it->second, arg.drop_front(eq + 1)};
  return {nullptr, {}};
}

int main(int argc, char **argv) {
#ifndef PIA_NO_MLIR
  // With any command, and before it does anything: a build that must come
  // from a released compiler stops here. It is taken off the line, so no
  // command needs to know it.
  auto *last = std::remove_if(argv + 1, argv + argc, [](const char *arg) {
    return std::string_view(arg) == "--require-released";
  });
  if (last != argv + argc) {
    argc = static_cast<int>(last - argv);
    if (SelfCheck self = selfCheck(argv[0]); !self.release) {
      std::cerr << "piac: this is not a released piac (" << self.why
                << "), and --require-released refuses it\n";
      return 1;
    }
  }
#endif
  // The command is the first argument that is not a flag.
  for (int i = 1; i < argc; ++i) {
    std::string_view arg = argv[i];
    if (arg.rfind("-", 0) == 0)
      continue;
    if (arg == "migrate")
      return migrateMain(argc, argv);
    break;
  }
  // Anywhere on the line, since wrappers (tests/lit/run_lit.sh) add
  // --target and --cpu to every call.
  for (int i = 1; i < argc; ++i)
    if (std::string_view(argv[i]) == "--version")
      return printVersion(argc, argv);
#ifndef PIA_NO_MLIR
  // The solver signature (ADR 0115): the SHA-256 of the pia-solve built
  // with this piac, which keys its proof cache.
  for (int i = 1; i < argc; ++i)
    if (std::string_view(argv[i]) == "--solver-signature") {
      std::cout << pia::solver::signature() << "\n";
      return 0;
    }
  // A measurement rather than a constant, as `pia-solve --signature` is, for
  // a build tool to key what this piac made by (ADR 0138).
  for (int i = 1; i < argc; ++i)
    if (std::string_view(argv[i]) == "--signature") {
      std::string hash = selfHash(argv[0]);
      if (hash.empty()) {
        std::cerr << "piac: cannot read its own executable\n";
        return 1;
      }
      std::cout << hash << "\n";
      return 0;
    }
  // Beside piac's own file, as the toolchain's download has it.
  for (int i = 1; i < argc; ++i)
    if (std::string_view(argv[i]) == "--library-dir") {
      std::cout << libraryDir(argv[0]) << "\n";
      return 0;
    }
  // Goal files, decided by the solving code pia-solve is built from, with
  // the signature of the pia-solve built with this piac.
  for (int i = 1; i < argc; ++i)
    if (std::string_view(argv[i]) == "--solve") {
      // Code generation's options mean nothing to solving; the lit
      // runner passes every piac a target.
      std::vector<std::string> args;
      for (int j = 1; j < argc; ++j) {
        std::string_view arg = argv[j];
        if (j != i && arg.substr(0, 9) != "--target=" &&
            arg.substr(0, 6) != "--cpu=")
          args.push_back(argv[j]);
      }
      int status = pia::verify::solve::solveCommand("piac", args,
                                                    pia::solver::signature());
      return status == 2 && args.size() < 3 ? usage() : status;
    }
#endif
#ifndef PIA_NO_MLIR
  for (int i = 1; i < argc; ++i)
    if (std::string_view(argv[i]) == "--link")
      return linkMain(argc, argv);
    else if (std::string_view(argv[i]) == "--every-order")
      return everyOrderMain(argc, argv);
#endif
  std::string mode, file, output;
  std::string reportPath; // --report: where to write the goal report too
  std::vector<std::string> allowUnproved;
  std::vector<std::string> ifacePaths;
  // Where the interfaces imported modules import are found, for their
  // definitions only (#1383): Bazel's transitive interfaces.
  std::vector<std::string> ifaceDepPaths;
  pia::syntax::EmbedOptions embedOptions;
  bool contracts = false, verify = false, dumpSmt = false;
  bool literate = false, showComments = false;
  pia::meta::Options meta;
  bool metaStats = false;
  // The arena a compile-time call that allocates gets (ADR 0097).
  uint64_t metaMemoryMiB = 256;
  pia::meta::MetaStats metaStatsSink;
  std::string coreFile;  // --core-file: where to write the core file
  std::string statsPath; // --stats: where to write what this run cost
  std::string goalStatsPath; // --goal-stats: one JSON line per goal
  // Whether a goal is proved must not depend on load: since goals are
  // solved on every core, a wall-clock limit would turn proofs into
  // timeouts on a busy machine. So the deterministic rlimit decides, as in
  // pia_object, and the timeout is only a safety net (ADR 0032).
  unsigned solverTimeoutMs = 600000;
  unsigned solverRlimit = 1200000000;
  unsigned memoryBallastMb = 0;
  bool solverCost = false;
  bool goalTimes = false;
  unsigned jobs = 0;  // 0: one per core
  std::vector<std::string> verifyOnly;
  // Test mode (ADR 0093): `@test` items kept, and run cases checked by a C
  // harness that calls them through the file's object (TestRun.h).
  pia::testmode::RunOptions test;
  // The case file --cases names, and what it holds.
  std::string casesPath, casesText;
  std::vector<pia::testmode::Replay> replays;
  std::vector<pia::testmode::RunCase> runCases;
  std::vector<pia::testmode::AnyOrder> anyOrder;
  std::vector<std::string> leanReceipts;
  std::string proofCache;
  std::string proofsDir;
  // `--goals=<dir>`: the manifests `--emit=goals` wrote (ADR 0115).
  std::string manifestsDir;
  // `--emit=goals --signer=<key id>`: the builder key that seals the
  // manifest, read from the environment (solve::builderKey).
  std::string signer;
  std::optional<pia::sign::SecretKey> manifestKey;
  // `--emit=goals --as-obj`: list and encode the goals as `--emit=obj`
  // with the same flags would, so the build that compiles the module can
  // read the manifest (ADR 0115).
  bool asObject = false;
  // `--emit=goals --as-obj --obj=<file>`: also compile the object, before
  // the goals are solved (ADR 0115, amendment 1).
  std::string objPath;
  // `--check-proofs <object> --goals=<dir> --proofs=<dir> -o <file>`.
  bool checkProofs = false;
  // `--check-proofs --report-from=<file> --report=<file>`: the encode
  // step's goal report, with each assumed goal's engine filled in.
  std::string reportFrom;
  // `--check-proofs --bitcode-from=<file> --bitcode=<file>`: the encode
  // step's bitcode, marked checked with the object.
  std::string bitcodeFrom;
  // `--check-proofs --local-key=<file.pub>`: one more key whose evidence
  // counts, for this run (ADR 0138, section 5).
  std::string localKey;
  int slice = 0;  // 0 automatic, 1 --slice, -1 --no-slice
  bool intBlast = true; // --no-int-blast turns it off (ADR 0066)
  bool presburger = true;       // --no-presburger turns it off (ADR 0020)
  bool presburgerCheck = false; // --presburger-check: Z3 checks FPL's proofs
  bool checkGoalKeys = false;   // --check-goal-keys: encode what they find too
  bool verifyStats = false;
  bool checkVacuity = false;
  bool trustReport = false;
  bool lower = true; // --lower=off compiles lowered functions' bodies
  bool trustWhy = false;
  std::string explainFile;
  unsigned explainLine = 0;
  LintSwitch lints;
  long long costlyGoal = -1;  // -1: 10% of the rlimit
  long long costlyClauses = -1; // -1: kCostlyClauses (ADR 0113)
#ifndef PIA_NO_MLIR
  pia::codegen::Options cg;
  bool namedTarget = false, namedCpu = false;
#endif
  // Values the build gives the target's model of `Target` in place of its
  // own (#1375): `--heap-bytes` sets how much address space the
  // default heaps reserve. The model is then proved against the axioms here.
  std::map<std::string, int64_t> targetValues;
  // Each flag's effect, on one line, keyed by the flag or, for a flag that
  // takes a value, by its prefix up to '=' (#728). A setter gets the value
  // after '=' and returns false when it is not one the flag takes.
  using Setter = std::function<bool(llvm::StringRef)>;
  auto set = [](bool &flag, bool to = true) -> Setter {
    return [&flag, to](llvm::StringRef) {
      flag = to;
      return true;
    };
  };
  auto act = [](std::function<void()> effect) -> Setter {
    return [effect = std::move(effect)](llvm::StringRef) {
      effect();
      return true;
    };
  };
  auto setMode = [&mode](llvm::StringRef name) -> Setter {
    return [&mode, name](llvm::StringRef) {
      mode = name.str();
      return true;
    };
  };
  auto text = [](std::string &to) -> Setter {
    return [&to](llvm::StringRef value) {
      to = value.str();
      return !value.empty();
    };
  };
  auto append = [](std::vector<std::string> &to) -> Setter {
    return [&to](llvm::StringRef value) {
      to.push_back(value.str());
      return !value.empty();
    };
  };
  const llvm::StringMap<Setter> flags = {
      {"--dump-ast", setMode("--dump-ast")},
      {"--dump-expanded", setMode("--dump-expanded")},
      {"--dump-tokens", setMode("--dump-tokens")},
      {"--check", setMode("--check")},
      {"--emit=mlir", setMode("--emit=mlir")},
      {"--emit=core", setMode("--emit=core")},
      {"--emit=llvm", setMode("--emit=llvm")},
      {"--emit=asm", setMode("--emit=asm")},
      {"--emit=obj", setMode("--emit=obj")},
      {"--emit=bc", setMode("--emit=bc")},
      {"--emit=interface", setMode("--emit=interface")},
      {"--emit=imports", setMode("--emit=imports")},
      {"--emit=msl", setMode("--emit=msl")},
      {"--emit=spirv", setMode("--emit=spirv")},
      {"--emit=lean", setMode("--emit=lean")},
      {"--emit=goals", setMode("--emit=goals")},
      {"--lean-receipt=", append(leanReceipts)},
      {"--iface-path=", append(ifacePaths)},
      {"--iface-dep-path=", append(ifaceDepPaths)},
      {"--report=", text(reportPath)},
#ifndef PIA_NO_MLIR
      {"--bitcode=", text(cg.bitcode)},
      {"--target=",
       [&](llvm::StringRef v) {
         cg.triple = v.str();
         namedTarget = true;
         return true;
       }},
      {"--cpu=",
       [&](llvm::StringRef v) {
         cg.cpu = v.str();
         namedCpu = true;
         return true;
       }},
      {"-O0", act([&] { cg.optLevel = 0; })},
      {"-O1", act([&] { cg.optLevel = 1; })},
      {"-O2", act([&] { cg.optLevel = 2; })},
      {"-O3", act([&] { cg.optLevel = 3; })},
      {"-g", set(cg.debugInfo)},
      {"--optimise-from=proved", set(cg.trustedFacts, false)},
      {"--optimise-from=trusted", set(cg.trustedFacts)},
#endif
      {"--allow-unproved=", append(allowUnproved)},
      {"--solver-timeout=",
       [&](llvm::StringRef v) {
         return parseNumber(v, 1, 3600000, solverTimeoutMs);
       }},
      {"--solver-rlimit=",
       [&](llvm::StringRef v) {
         return parseNumber(v, 1, 4000000000ULL, solverRlimit);
       }},
      // Test only: hold this many megabytes of Z3 terms before solving.
      {"--memory-ballast=",
       [&](llvm::StringRef v) {
         return parseNumber(v, 1, 65536, memoryBallastMb);
       }},
      {"--jobs=",
       [&](llvm::StringRef v) { return parseNumber(v, 1, 4096, jobs); }},
      // A partial proof is still a proof run, so --verify-only verifies.
      {"--verify-only=",
       [&](llvm::StringRef v) {
         verify = true;
         verifyOnly.push_back(v.str());
         return !v.empty();
       }},
      // Read by loadAdvisories, which sees every argument.
      {"--advisories=", [](llvm::StringRef v) { return !v.empty(); }},
      {"--proof-cache=", text(proofCache)},
      {"--proofs=", text(proofsDir)},
      {"--goals=", text(manifestsDir)},
      {"--signer=", text(signer)},
      {"--as-obj", act([&] { asObject = true; })},
      {"--obj=", text(objPath)},
      {"--check-proofs", act([&] { checkProofs = true; })},
      {"--report-from=", text(reportFrom)},
      {"--bitcode-from=", text(bitcodeFrom)},
      {"--local-key=", text(localKey)},
      {"--slice", act([&] { slice = 1; })},
      {"--no-slice", act([&] { slice = -1; })},
      {"--no-int-blast", set(intBlast, false)},
      {"--no-presburger", set(presburger, false)},
      {"--presburger-check", set(presburgerCheck)},
      {"--check-goal-keys", set(checkGoalKeys)},
      {"--verify-stats", set(verifyStats)},
      {"--check-vacuity", act([&] { verify = checkVacuity = true; })},
      {"--trust-report", set(trustReport)},
      {"--lower=on", set(lower)},
      {"--lower=off", set(lower, false)},
      {"--why", set(trustWhy)},
      {"--explain-overloads=",
       [&](llvm::StringRef spec) {
         auto [path, line] = spec.rsplit(':');
         if (path.empty() || path.size() == spec.size() ||
             !parseNumber(line, 1, UINT_MAX, explainLine))
           return false;
         explainFile = path.str();
         return true;
       }},
      {"--no-lint", act([&] { lints.all = gBoxDispatchLint = false; })},
      {"--no-lint=",
       [&](llvm::StringRef name) {
         if (!llvm::is_contained(pia::syntax::lintNames(),
                                 std::string_view(name))) {
           std::cerr << "piac: no lint is named '" << name.str() << "'\n";
           return false;
         }
         lints.off.push_back(name.str());
         if (name == "box_dispatch")
           gBoxDispatchLint = false;
         return true;
       }},
      {"--costly-goal=",
       [&](llvm::StringRef v) {
         return parseNumber(v, 0, LLONG_MAX, costlyGoal);
       }},
      {"--costly-clauses=",
       [&](llvm::StringRef v) {
         return parseNumber(v, 0, LLONG_MAX, costlyClauses);
       }},
      {"--heap-bytes=",
       [&](llvm::StringRef v) {
         uint64_t n = 0;
         if (!parseNumber(v, 268435456, 549755813888ULL, n))
           return false;
         targetValues["heap_bytes"] = static_cast<int64_t>(n);
         return true;
       }},
      {"--solver-cost", act([&] { verify = solverCost = true; })},
      {"--goal-times", act([&] { verify = goalTimes = true; })},
      {"--verify", set(verify)},
      {"--dump-smt", act([&] { verify = dumpSmt = true; })},
      {"--fragment=contracts", set(contracts)},
      {"--literate", set(literate)},
      {"--comments", set(showComments)},
      {"--meta-stats", set(metaStats)},
      {"--core-file=",
       [&](llvm::StringRef v) {
         coreFile = v.str();
         return verify = !v.empty();
       }},
      {"--stats=", text(statsPath)},
      {"--goal-stats=", text(goalStatsPath)},
      {"--meta-memory=",
       [&](llvm::StringRef v) {
         return parseNumber(v, 1, 1ULL << 20, metaMemoryMiB);
       }},
      // Mixed into every seed the test generators sample with (ADR 0093,
      // section 4), so CI can explore with the run's number.
      {"--seed=",
       [&](llvm::StringRef v) {
         return parseNumber(v, 0, UINT64_MAX, meta.testSeed);
       }},
      {"--meta-cycles=",
       [&](llvm::StringRef v) {
         return parseNumber(v, 0, UINT_MAX, meta.maxCycles);
       }},
  };
  for (int i = 1; i < argc; ++i) {
    std::string arg = argv[i];
    if (arg == "-o" && i + 1 < argc) {
      output = argv[++i];
      continue;
    }
    if (auto [setter, value] = findFlag(flags, arg); setter) {
      if (!(*setter)(value))
        return usage();
      continue;
    }
    bool badEmbed = false;
    if (pia::syntax::parseEmbedFlag(arg, embedOptions, badEmbed))
      continue;
    if (badEmbed)
      return usage();
    if (pia::testmode::parseFlag(arg, test)) {
      if (!test.badFlag.empty()) {
        std::cerr << "piac: error: " << test.badFlag << "\n";
        return 2;
      }
      verify |= test.enabled;
      continue;
    }
    if (!arg.empty() && arg[0] == '-')
      return usage();
    if (!file.empty()) {
      // A second input would silently replace the first, and an argument
      // like " --verify-only=f", a flag after a space, is one: a shell
      // that does not split a variable passes it so, and the selection
      // is lost without a word (#376).
      std::cerr << "piac: error: more than one input file: '" << file
                << "' and '" << arg << "'";
      for (const std::string &a : {file, arg}) {
        size_t first = a.find_first_not_of(" \t");
        if (first != std::string::npos && first > 0 && a[first] == '-') {
          std::cerr << "; '" << a.substr(first)
                    << "' looks like a flag with a space before it, as an "
                       "unsplit shell variable passes it";
          break;
        }
      }
      std::cerr << "\n";
      return 2;
    }
    file = arg;
  }
  // Accepted for one check of one object, never for a proof run.
  if (!localKey.empty() && !checkProofs)
    return usage();
  if (checkProofs) {
    if (file.empty() || output.empty() || manifestsDir.empty() ||
        proofsDir.empty() || !mode.empty() ||
        reportFrom.empty() != reportPath.empty() ||
        bitcodeFrom.empty() != cg.bitcode.empty())
      return usage();
    return checkProofsMain(argv[0], file, manifestsDir, proofsDir, output,
                           reportFrom, reportPath, bitcodeFrom, cg.bitcode,
                           localKey);
  }
  // From here every return writes the --stats file, failed runs included:
  // a run that ran out of memory or steps is when the numbers matter.
  pia::piac::stats::Writer statsWriter;
  if (!statsPath.empty())
    pia::piac::stats::enable(statsPath);
  // `--emit=goals` is --verify that writes each SMT goal to the output
  // directory instead of solving it (ADR 0115).
  std::string goalsDir;
  if (mode == "--emit=goals") {
    if (output.empty())
      return usage();
    goalsDir = output;
    output.clear();
    if (!signer.empty() &&
        !(manifestKey = pia::verify::solve::builderKey("piac", signer)))
      return 2;
    mode = "--verify";
    verify = true;
  }
  if (asObject && goalsDir.empty())
    return usage();
  // The object is compiled as --emit=obj would, with each goal written to
  // its file instead of solved.
  if (!objPath.empty()) {
    if (!asObject || !verifyOnly.empty())
      return usage();
    mode = "--emit=obj";
    output = objPath;
    verify = false;
  }
  // A core file lists every goal's outcome, so it needs them all, decided.
  if (!coreFile.empty() && (!verifyOnly.empty() || !goalsDir.empty()))
    return usage();
  if (verify && mode.empty()) mode = "--verify";
  if (verify && mode != "--verify" && mode != "--emit=mlir") return usage();
  if (mode.empty() || file.empty()) return usage();
#ifndef PIA_NO_MLIR
  // A hand-written gpu.module, lowered to a SPIR-V binary (ADR 0068, step
  // 1). Step 3 makes the gpu.module from @place(gpu) spreads.
  if (mode == "--emit=spirv") {
    if (output.empty() || verify)
      return usage();
    return emitSpirv(file, output);
  }
#endif
  if (pia::syntax::isLiterateFileName(file)) literate = true;
  gSourceFile = file;
  if (showComments && mode != "--dump-ast" && mode != "--dump-expanded")
    return usage();
  if (literate && contracts) return usage();
  // Only Apple targets have a GPU backend, Metal; on any other a placed
  // spread is the error Gpu_unavailable (ADR 0068, section 5).
  // With no --target or --cpu, piac builds for the machine it runs on, as
  // people expect; naming a target or a CPU is how to cross-compile or
  // build for an older machine (Dean, 2026-11-30).
  // A named target without a CPU gets that target's oldest supported CPU,
  // never the host's, which another architecture's backend would not know
  // (#882).
  if (!namedTarget && !namedCpu) {
    cg.cpu = pia::codegen::hostCpu();
    cg.features = pia::codegen::hostFeatures();
  } else if (namedTarget && !namedCpu)
    cg.cpu = pia::codegen::defaultCpu(cg.triple);
  pia::gpu::setTargetHasMetal(cg.triple.find("apple") != std::string::npos);
  pia::gpu::setKernelDebugInfo(cg.debugInfo);
  bool codegen = mode == "--emit=core" || mode == "--emit=llvm" ||
                 mode == "--emit=asm" || mode == "--emit=obj" ||
                 mode == "--emit=bc" || mode == "--emit=msl";
  // A partial proof never justifies code, so --verify-only implies --verify.
  if (codegen && verify) return usage();
  if (!allowUnproved.empty() && !codegen && !verify) return usage();
  if (!reportPath.empty() && !codegen && !verify)
    return usage();
  if ((mode == "--emit=obj" || mode == "--emit=bc") && output.empty())
    return usage();
#ifndef PIA_NO_MLIR
  if (!cg.bitcode.empty() && mode != "--emit=obj")
    return usage();
#endif
  bool emitInterface = mode == "--emit=interface";
  if (emitInterface && (output.empty() || verify || contracts))
    return usage();
  // With no --jobs, $PIA_JOBS caps the solver threads, so a machine running
  // many piac processes at once (a Bazel test suite, several worktrees) can
  // keep their total near its core count. ~/.bazelrc on a shared machine
  // passes it to tests with --test_env.
  if (jobs == 0) {
    if (const char *env = std::getenv("PIA_JOBS")) {
      char *end = nullptr;
      unsigned long n = std::strtoul(env, &end, 10);
      if (*env != '\0' && *end == '\0' && n > 0 && n <= 4096)
        jobs = static_cast<unsigned>(n);
    }
  }
  bool emitImports = mode == "--emit=imports";
  if (emitImports && (verify || contracts))
    return usage();
  bool emitLean = mode == "--emit=lean";
  if (emitLean && (verify || contracts))
    return usage();
  if (!leanReceipts.empty() && !verify && !codegen)
    return usage();
  if (!output.empty() && !codegen && !emitInterface && !emitImports &&
      !emitLean)
    return usage();
  if ((mode == "--emit=mlir" || mode == "--verify" || codegen) && contracts)
    return usage();
#ifdef PIA_NO_MLIR
  (void)embedOptions;
  (void)solverTimeoutMs;
  (void)solverRlimit;
  (void)solverCost;
  (void)goalTimes;
  (void)jobs;
  (void)slice;
  (void)verifyStats;
  (void)trustReport;
  (void)lower;
  (void)trustWhy;
  (void)explainLine;
  (void)costlyGoal;
  (void)costlyClauses;
  if (mode == "--emit=mlir" || mode == "--verify" || codegen || emitLean) {
    std::cerr << "piac: built without MLIR (-DPIA_NO_MLIR)\n";
    return 2;
  }
#endif

  std::ifstream in(file, std::ios::binary);
  if (!in) {
    std::cerr << "piac: cannot open " << file << "\n";
    return 2;
  }
  std::stringstream buf;
  buf << in.rdbuf();
  std::string source = buf.str();
  // The program's code alone, with a literate file's prose blanked out
  // and its offsets kept: what the passes that read the program's text
  // again, such as a box's expansion, lex as Pia (#1464).
  std::string code =
      literate ? pia::syntax::literateCode(source) : std::string(source);

  pia::syntax::Diagnostics diags;
  if (mode == "--dump-tokens") {
    pia::syntax::LexOptions lex;
    lex.literate = literate;
    for (const pia::syntax::Token &t :
         pia::syntax::tokenize(source, diags, lex)) {
      std::cout << t.loc.line << ":" << t.loc.column << " "
                << pia::syntax::tokenKindName(t.kind);
      if (!t.text.empty()) std::cout << " " << t.text;
      std::cout << "\n";
    }
  } else {
    pia::syntax::NodePtr tree;
    {
      pia::piac::stats::Phase phase("parse");
      tree = contracts ? pia::syntax::parseContractFragment(source, diags)
                       : pia::syntax::parseProgram(source, diags, literate);
    }
    pia::piac::stats::count("source_bytes", source.size());
    // Statics (ADR 0120, section 2), `let node.count ...`, read before
    // imports add their own dotted items, `M.f`.
    std::set<std::string> statics;
    if (tree)
      for (const pia::syntax::NodePtr &k : tree->kids)
        if (k->kind == pia::syntax::NodeKind::LetItem && k->flags.empty() &&
            k->text.find('.') != std::string::npos)
          statics.insert(k->text);
    if (!diags.hasErrors() && mode == "--dump-ast")
      pia::syntax::dump(std::cout, *tree, showComments);
    if (!diags.hasErrors() && emitImports) {
      std::string list = pia::syntax::importList(*tree, diags);
      if (!diags.hasErrors()) {
        std::ofstream to;
        if (!output.empty())
          to.open(output, std::ios::binary);
        std::ostream &out = output.empty() ? std::cout : to;
        out << list << std::flush;
        if (!out) {
          std::cerr << "piac: cannot write "
                    << (output.empty() ? "the imports" : output) << "\n";
          return 2;
        }
      }
    }
    // An interface artifact is the interface as written (ADR 0039), so it
    // needs neither metaprograms nor the verifier.
    // Which exported contracts may rest on a trusted item, read from the
    // source and the imported interfaces' marks (ADR 0098, section 5), on
    // a copy, since the program's own imports are resolved later.
    std::map<std::string, std::string> trustedExports;
    std::map<std::string, pia::syntax::StaticEffects> staticEffects;
    // Those that may call a foreign function only one task may call.
    std::map<std::string, std::string> oneTaskExports;
    // Those that may call any foreign function.
    std::map<std::string, std::string> impureExports;
    // Those that may keep their thread waiting.
    std::map<std::string, std::string> blockingExports;
    // The module's init, its order and what each function needs
    // initialised (ADR 0033), read from the same copy.
    pia::syntax::ModuleInit moduleInit;
    bool initNeeded = emitInterface || codegen || mode == "--verify" ||
                      mode == "--emit=mlir" || mode == "--dump-expanded";
    if (!diags.hasErrors() && !contracts && initNeeded) {
      pia::syntax::NodePtr copy = pia::syntax::clone(*tree);
      pia::syntax::Diagnostics ignored; // resolving the program reports them
      std::vector<pia::syntax::InterfaceArtifact> copyImports;
      pia::syntax::resolveImports(*copy, ifacePaths, ignored, &copyImports,
                                  ifaceDepPaths);
      // What checkImpureMarks holds the module to.
      const bool compiles = mode == "--verify" || mode == "--emit=mlir";
      if (emitInterface || codegen)
        pia::syntax::markValueGenerics(*tree, *copy);
      if (emitInterface || codegen)
        trustedExports = pia::syntax::trustedContracts(*copy);
      if (emitInterface || codegen || mode == "--verify")
        staticEffects = pia::syntax::staticEffects(*copy);
      if (emitInterface || codegen || compiles)
        oneTaskExports = pia::syntax::oneTaskFunctions(*copy);
      if (emitInterface || codegen || compiles)
        impureExports = pia::syntax::impureFunctions(*copy);
      if (emitInterface || codegen)
        blockingExports = pia::syntax::blockingFunctions(*copy);
      if (!ignored.hasErrors())
        moduleInit = pia::syntax::moduleInit(*copy, copyImports, diags);
    }
    // What the program's metaprograms run with.
    if (!contracts && mode != "--dump-ast" && mode != "--check") {
      meta.embeds = embedOptions;
#ifndef PIA_NO_MLIR
      // A metaprogram may size what it writes by the target, as a tile
      // of `target_value "vector_bits" / 32` lanes (ADR 0087).
      meta.target = [&cg, &targetValues](const std::string &name) {
        return pia::irgen::targetModelValue(cg.triple, name, targetValues);
      };
      // A metaprogram may call a proved, ordinary function, which runs
      // compiled (ADR 0097). It is proved first, as the program will be.
      pia::comptime::Options ct;
      ct.file = file;
      ct.source = code;
      ct.verify.timeoutMs = solverTimeoutMs;
      ct.verify.rlimit = solverRlimit;
      ct.verify.jobs = jobs;
      ct.verify.intBlast = intBlast;
      ct.verify.presburger = presburger;
      ct.verify.presburgerCheck = presburgerCheck;
      ct.verify.cacheDir = proofCache;
      ct.meta = meta;
      ct.memoryMiB = metaMemoryMiB;
      meta.comptime = pia::comptime::makeHost(std::move(ct));
#endif
    }
    // An interface may export the definition of a function that one of the
    // module's metaprograms writes, such as a spec function (#1863). It is
    // the one thing an artifact needs metaprograms run for, on a copy, since
    // the interface is otherwise the source as written.
    std::vector<pia::syntax::NodePtr> generated;
    bool fromMeta = !diags.hasErrors() && !contracts &&
                    (emitInterface || codegen) &&
                    pia::syntax::needsGenerated(*tree);
    if (fromMeta) {
      pia::syntax::NodePtr copy = pia::syntax::clone(*tree);
      pia::syntax::Diagnostics ignored; // compiling the program reports them
      pia::syntax::Diagnostics &to = emitInterface ? diags : ignored;
      pia::syntax::resolveImports(*copy, ifacePaths, to, nullptr,
                                  ifaceDepPaths);
      if (!to.hasErrors()) {
        pia::testmode::applyTestItems(*copy, test.enabled);
        pia::testmode::applyAnyOrder(*copy, test.enabled);
        pia::meta::Options options = meta;
        options.generated = &generated;
        pia::meta::expand(*copy, to, options);
      }
    }
    if (!diags.hasErrors() && emitInterface) {
      std::vector<pia::syntax::InterfaceArtifact> artifacts =
          pia::syntax::interfaceArtifacts(
              *tree, source, literate, diags, &embedOptions, &trustedExports,
              file, &moduleInit, &oneTaskExports, &impureExports,
              fromMeta ? &generated : nullptr, &staticEffects,
              &blockingExports);
      // A refused interface leaves no artifact for an importer to read.
      if (diags.hasErrors())
        artifacts.clear();
      for (const pia::syntax::InterfaceArtifact &a : artifacts) {
        std::string path = pia::cat(output, "/", a.fileName());
        std::ofstream out(path, std::ios::binary);
        out << a.text;
        if (!out) {
          std::cerr << "piac: cannot write " << path << "\n";
          return 2;
        }
      }
    }
    // Lints read the program as written, before metaprograms run, so they
    // point at the user's code and not at generated code.
    if (!diags.hasErrors() && !contracts &&
        (mode == "--check" || mode == "--verify" || mode == "--emit=mlir" ||
         mode == "--emit=core" || mode == "--emit=llvm" ||
         mode == "--emit=asm" || mode == "--emit=obj" || mode == "--emit=bc" ||
         mode == "--emit=msl"))
      for (const pia::syntax::Lint &l : pia::syntax::lint(*tree, source))
        if (lints.on(l.name)) pia::syntax::printLint(std::cerr, l, file, source);
    // A deprecated form still compiles for one release, with a warning
    // that names its migration rule (ADR 0073, section 5). No flag turns
    // it off: old source is never accepted silently.
    if (!diags.hasErrors() && !contracts)
      for (pia::syntax::Lint l :
           pia::migrate::find(*tree, source, "", /*builds=*/true)) {
        l.message += pia::cat(" (deprecated by migration rule ", l.name,
                              "; `piac migrate` rewrites it)");
        l.name = "deprecated";
        pia::syntax::printLint(std::cerr, l, file, source);
      }
    // Everything past the syntax tree sees the program after its
    // metaprograms have run (docs/meta.md).
    // Imports bring in the functions of other modules' interfaces, as
    // items whose bodies are elsewhere (ADR 0039).
    // An object defines a witness for each interface its module provides
    // and references one for each it imports (docs/abi.md, Layer 1).
    std::vector<pia::syntax::InterfaceArtifact> provided, imported;
    if (!diags.hasErrors() && (codegen || trustReport)) {
      pia::syntax::Diagnostics ignored; // the module check reports them
      provided = pia::syntax::interfaceArtifacts(
          *tree, source, literate, ignored, &embedOptions, &trustedExports, {},
          &moduleInit, &oneTaskExports, &impureExports,
          fromMeta ? &generated : nullptr, &staticEffects, &blockingExports);
#ifndef PIA_NO_MLIR
      // The functions the interfaces export as proved, which the verifier
      // must find proved without a trusted item (checked in generateCode).
      for (const pia::syntax::NodePtr &item : tree->kids)
        if (item->kind == pia::syntax::NodeKind::Interface)
          for (const pia::syntax::NodePtr &k : item->kids)
            if (k->kind == pia::syntax::NodeKind::SigVal &&
                !trustedExports.count(k->text))
              gProvedExports.insert(k->text);
#endif
    }
    if (!diags.hasErrors() && !contracts && mode != "--dump-ast" &&
        mode != "--check" && !emitInterface && !emitImports)
      pia::syntax::resolveImports(*tree, ifacePaths, diags, &imported,
                                  ifaceDepPaths);
#ifndef PIA_NO_MLIR
    for (const pia::syntax::InterfaceArtifact &a : provided)
      cg.providedWitnesses.push_back(
          pia::codegen::witnessSymbol(a.module, a.name, a.identity()));
    for (const pia::syntax::InterfaceArtifact &a : imported)
      cg.requiredWitnesses.push_back(
          pia::codegen::witnessSymbol(a.module, a.name, a.identity()));
    std::optional<pia::cert::Tested> tested;
    if (!test.enabled && !test.evidencePath.empty() &&
        !readTested(test.evidencePath, source, file, tested))
      return 2;
    if (codegen) {
      pia::cert::Certificate cert;
      cert.tested = tested;
      cert.module = moduleName(*tree);
      cert.abi = pia::cert::kAbiVersion;
      cert.target = cg.triple;
      cert.prover = std::string(pia::version::prover());
      cert.solvers.push_back({"z3", pia::verify::solverVersion()});
      for (const pia::syntax::InterfaceArtifact &a : provided)
        cert.provides.push_back({pia::cat(a.module, ".", a.name),
                                 pia::cert::interfaceHash(a.identity())});
      for (const pia::syntax::InterfaceArtifact &a : imported)
        cert.requires_.push_back({pia::cat(a.module, ".", a.name),
                                  pia::cert::interfaceHash(a.identity())});
      // The init's dependency set, from which the program's init order is
      // computed (ADR 0033).
      if (moduleInit.has)
        cert.init = pia::cert::InitDeps{moduleInit.after, moduleInit.error};
      cg.certificate = pia::cert::encode(cert);
    }
#endif
    if (!diags.hasErrors() && !contracts && mode != "--dump-ast" &&
        mode != "--check" && !emitInterface) {
      pia::testmode::applyTestItems(*tree, test.enabled);
      anyOrder = pia::testmode::applyAnyOrder(*tree, test.enabled);
      // The rows kept of properties that once failed are properties too.
      if (test.enabled && !test.casesDir.empty()) {
        casesPath = pia::testmode::caseFilePath(test.casesDir, file);
        if (std::ifstream rows(casesPath); rows) {
          std::stringstream text;
          text << rows.rdbuf();
          casesText = text.str();
          pia::syntax::Diagnostics rowDiags;
          replays =
              pia::testmode::addRows(*tree, casesText, casesPath, rowDiags);
          if (rowDiags.hasErrors()) {
            rowDiags.print(std::cerr, casesPath, casesText);
            return 1;
          }
        }
      }
      if (metaStats)
        meta.stats = &metaStatsSink;
      std::vector<pia::syntax::Diagnostic> notes;
      meta.notes = &notes;
      {
        pia::piac::stats::Phase phase("expand");
        pia::meta::expand(*tree, diags, meta);
      }
      meta.notes = nullptr;
      for (const pia::syntax::Diagnostic &n : notes)
        pia::syntax::printDiagnostic(std::cerr, n, "note", file, source);
      // Printed even when expansion failed: a run out of steps is when the
      // numbers matter most.
      if (metaStats)
        metaStatsSink.print(std::cerr);
      meta.stats = nullptr;
      // A definition that states no contract takes its interface's (ADR
      // 0077) before the Lean statements are made from it. IRGen does the
      // same for the REPL and the language server; doing it twice changes
      // nothing.
      if (!diags.hasErrors())
        pia::syntax::inheritInterfaceContracts(*tree, diags);
    }
    // Run cases are checked by running, never proved (ADR 0093), so only
    // test mode reads them, and nothing past here sees them. The harness enters
    // their callers, which bind the module's states as `main` does.
    if (!diags.hasErrors() && test.enabled) {
      runCases = pia::testmode::runCases(*tree, diags, test.runProved, replays);
      if (mode != "--dump-expanded" && mode != "--dump-ast")
        pia::testmode::addCallers(*tree, runCases);
    }
    if (!diags.hasErrors() && mode != "--dump-expanded" && mode != "--dump-ast")
      pia::testmode::dropRunCases(*tree);
    // A `main` that waits is run as a task (#78).
    if (!diags.hasErrors() && mode != "--dump-ast") {
      pia::irgen::runMain(*tree);
      pia::irgen::reportMain(*tree);
    }
    // Module state (ADR 0120): every function that uses a state takes it
    // as a buffer, and the functions entered from outside get wrappers that
    // bind the states' globals. An interface is the source as written, whose
    // metaprograms have not run: what a static's type is may not show yet.
    pia::sema::ModuleState moduleState;
    if (!diags.hasErrors() && mode != "--dump-ast" && mode != "--check" &&
        !emitInterface &&
        (!statics.empty() || moduleInit.has || !moduleInit.imported.empty() ||
         std::any_of(tree->kids.begin(), tree->kids.end(),
                     [](const pia::syntax::NodePtr &k) {
                       return pia::sema::isStateItem(*k) ||
                              pia::sema::isImportedStatic(*k) ||
                              pia::syntax::cellsItem(*k);
                     }))) {
      std::vector<std::pair<pia::syntax::SourceLoc, std::string>> errs;
      moduleState = pia::sema::moduleState(*tree, statics, &moduleInit, errs,
                                           pia::testmode::callers(runCases));
      for (auto &[at, msg] : errs)
        diags.error(at, msg);
    }
    if (!diags.hasErrors() && mode == "--dump-expanded")
      pia::syntax::dump(std::cout, *tree, showComments);
#ifndef PIA_NO_MLIR
    // The statements of the lemmas proved in Lean, which their receipts
    // must match (ADR 0061). They are translated after the metaprograms
    // run, so operators are the prelude's builtins.
    pia::syntax::LeanFile lean;
    if (!diags.hasErrors() &&
        (emitLean ||
         ((mode == "--emit=mlir" || mode == "--verify" || codegen) &&
          !pia::syntax::leanLemmas(*tree).empty())))
      lean = pia::syntax::emitLean(*tree, leanNamespace(*tree, file), diags);
    if (!diags.hasErrors() && emitLean) {
      std::string text = leanFileText(lean, file);
      if (output.empty()) {
        std::cout << text;
      } else {
        std::ofstream out(output, std::ios::binary);
        out << text;
        if (!out) {
          std::cerr << "piac: cannot write " << output << "\n";
          return 2;
        }
      }
    }
    std::vector<LeanReceipt> receipts;
    for (const std::string &path : leanReceipts)
      if (!readReceipts(path, receipts))
        return 2;
    if (!diags.hasErrors() &&
        (mode == "--emit=mlir" || mode == "--verify" || codegen)) {
      mlir::MLIRContext ctx;
      pia::irgen::Options irgenOptions;
      irgenOptions.source = code;
      irgenOptions.triple = cg.triple;
      irgenOptions.targetValues = targetValues;
      irgenOptions.embeds = embedOptions;
      irgenOptions.resolvedEmbeds = &cg.embeds;
      irgenOptions.debugNames = cg.debugInfo;
      irgenOptions.debugPlaces = cg.debugInfo && cg.optLevel == 0;
      irgenOptions.debugSets = cg.debugInfo && cg.optLevel > 0;
      irgenOptions.moduleState = &moduleState;
      irgenOptions.keeps = &staticEffects;
      std::map<std::pair<std::string, unsigned>,
               pia::irgen::Options::ReliedMark>
          relied;
      irgenOptions.relied = &relied;
      if (test.enabled) {
        irgenOptions.entryPoints = pia::testmode::callers(runCases);
        irgenOptions.exportMain = false;
        irgenOptions.checked = pia::testmode::checkedProperties(runCases);
      }
      irgenOptions.verifyOnly = verifyOnly;
      // An imported generic's own module proved it: in a file with no
      // generics of its own, its definition is checked only once the file
      // makes an instance of it (#1803).
      irgenOptions.checkImportsOnUseWithoutGenerics = true;
      std::vector<pia::syntax::Diagnostic> explanations;
      auto sameFile = [&](const std::string &a, const std::string &b) {
        auto base = [](const std::string &p) {
          size_t slash = p.find_last_of('/');
          return slash == std::string::npos ? p : p.substr(slash + 1);
        };
        return a == b || base(a) == base(b);
      };
      if (explainLine && sameFile(explainFile, file)) {
        irgenOptions.explainLine = explainLine;
        irgenOptions.explanations = &explanations;
      }
      mlir::OwningOpRef<mlir::ModuleOp> module;
      // Statics of generic types (ADR 0120, section 2): a first run finds
      // which instances each function reaches, through the type arguments
      // of its calls; the second threads their buffers.
      // They hold types of `ctx`, so every module made of `irgenOptions`
      // is made in that context.
      pia::irgen::Options::StaticFootprints footprints;
      if (!moduleState.families.empty()) {
        pia::piac::stats::Phase phase("irgen_footprints");
        pia::irgen::findFootprints(*tree, file, ctx, irgenOptions, moduleState,
                                   footprints);
        irgenOptions.footprints = &footprints;
      }
      pia::piac::Asserted asserted;
      irgenOptions.asserted = &asserted;
      {
        pia::piac::stats::Phase phase("irgen");
        module = pia::irgen::generate(*tree, file, ctx, diags, irgenOptions);
      }
      if (module)
        pia::piac::stats::count("mlir_ops_irgen", countOps(*module));
      if (module && !diags.hasErrors() &&
          !checkChanges(*tree, footprints, moduleState, diags))
        module = nullptr;
      if (module && !diags.hasErrors() &&
          !checkStaticMarks(*tree, *module, footprints, moduleState,
                            staticEffects, diags))
        module = nullptr;
      if (module && !diags.hasErrors() &&
          !checkImpureMarks(*tree, *module, impureExports, oneTaskExports,
                            staticEffects, diags))
        module = nullptr;
      if (module && !diags.hasErrors() && !coreFile.empty())
        markUnchanged(*tree, *module, moduleState, staticEffects);
      if (module && !diags.hasErrors()) {
        if (codegen)
          recordMarks(cg, provided, relied);
        if (lints.on("derived_mark"))
          warnMarks(relied, *tree, file, source);
        if (lints.on("unsafe_hazard"))
          pia::piac::warnHazards(*module, file, source);
        if (lints.on("needless_assert"))
          pia::piac::warnNeedlessAsserts(asserted, *tree, file, source);
      }
      for (const pia::syntax::Diagnostic &d : explanations)
        std::cerr << file << ":" << d.loc.line << ":" << d.loc.column
                  << ": note: " << d.message << "\n";
      if (!module && !diags.hasErrors()) {
        std::cerr << "piac: internal error: the generated IR does not verify\n";
        return 1;
      }
      pia::verify::Options options;
      options.dumpSmt = dumpSmt;
      options.timeoutMs = solverTimeoutMs;
      options.rlimit = solverRlimit;
      // Each goal's cost is always kept, for the costly_goal lint; the
      // report shows it only with --solver-cost.
      options.reportCost = true;
      options.jobs = jobs;
      options.memoryBallastMb = memoryBallastMb;
      options.slice = slice > 0   ? pia::verify::Options::Slice::On
                      : slice < 0 ? pia::verify::Options::Slice::Off
                                  : pia::verify::Options::Slice::Auto;
      options.cacheDir = proofCache;
      options.proofsDir = proofsDir;
      options.trustedKeys = pia::builders::trusted();
      // A proof by a revoked piac or solver is refused by pia-cert later,
      // so say so now. A cache entry is keyed by the solver's version, so
      // with a revoked solver every entry this run could read came from
      // it, and none is read or written (ADR 0073, section 3).
      std::vector<pia::cert::Advisory> advisories;
      if (!loadAdvisories(argc, argv, advisories))
        return 2;
      for (const pia::cert::Advisory *a :
           pia::cert::revoking(toolchain(false), advisories))
        std::cerr << "piac: warning: " << a->id << " revokes this piac ("
                  << pia::version::prover() << ") or its z3 ("
                  << pia::verify::solverVersion() << "): " << a->summary
                  << "; pia-cert will refuse what it proves\n";
      if (!proofCache.empty() &&
          !pia::cert::revoking(toolchain(true), advisories).empty()) {
        std::cerr << "piac: warning: the proof cache is not used, since an "
                     "advisory revokes z3 "
                  << pia::verify::solverVersion() << "\n";
        options.cacheDir.clear();
      }
      if (!proofsDir.empty() &&
          !pia::cert::revoking(toolchain(true), advisories).empty()) {
        std::cerr << "piac: warning: --proofs is not used, since an "
                     "advisory revokes z3 "
                  << pia::verify::solverVersion() << "\n";
        options.proofsDir.clear();
      }
      // Goal files are what is cached, by their names (ADR 0115), so the
      // proof cache is not read: a goal it held would have no file.
      if (!goalsDir.empty()) {
        if (std::error_code ec = llvm::sys::fs::create_directories(goalsDir)) {
          std::cerr << "piac: " << goalsDir << ": " << ec.message() << "\n";
          return 2;
        }
        options.goalsDir = goalsDir;
        options.cacheDir.clear();
        if (!manifestsDir.empty())
          if (std::error_code ec =
                  llvm::sys::fs::create_directories(manifestsDir)) {
            std::cerr << "piac: " << manifestsDir << ": " << ec.message()
                      << "\n";
            return 2;
          }
        options.manifestKey = manifestKey ? &*manifestKey : nullptr;
      }
      options.manifestsDir = manifestsDir;
      options.assumeEncoded = !goalsDir.empty() && codegen;
      // A manifest names the piac that wrote it, and is read only by that
      // piac (ADR 0115, decision 8, C1).
      if (!goalsDir.empty() || !manifestsDir.empty())
        options.compilerHash = selfHash(argv[0]);
      options.intBlast = intBlast;
      options.presburger = presburger;
      options.presburgerCheck = presburgerCheck;
      options.checkGoalKeys = checkGoalKeys;
      options.only = verifyOnly;
      options.coreFile = coreFile;
      options.checkVacuity = checkVacuity;
      // A build that optimises drops the match arms and error handlers a
      // proof shows cannot run (#685), so it asks which those are.
      options.probeArms = (codegen || asObject) && cg.optLevel > 0;
      // A goal that never used the trusted item its function's queries
      // were given keeps its facts (#758): asked only where facts are read.
      options.narrowTrust = codegen || asObject || trustReport || test.enabled;
      options.narrowAll = trustReport && trustWhy;
      options.leanProofs =
          checkLean(lean, receipts, pia::irgen::isTrustedFile(*tree));
      // Which axioms each proof used is only reported by these, and kept
      // in proof cache entries for later runs to report (ADR 0036).
      options.trackAxioms =
          verifyStats || trustReport || checkVacuity || !proofCache.empty();
      // The refinement goals of the lowerings (ADR 0065, section 3): the
      // program again, with each goal appended as Pia, proved for those
      // functions alone. Their goals are reported at the attribute.
      Refiner refine = [&](mlir::ModuleOp m, pia::verify::Stats &stats,
                           std::vector<pia::verify::Outcome> &outcomes) {
        if (!lower)
          return true;
        mlir::FailureOr<std::vector<pia::codegen::Lowering>> lowerings;
        {
          mlir::ScopedDiagnosticHandler quiet(
              m.getContext(),
              [](mlir::Diagnostic &) { return mlir::success(); });
          lowerings = pia::codegen::describeLowerings(m);
        }
        if (mlir::failed(lowerings) || lowerings->empty())
          return true;
        pia::piac::RefinementSource rs;
        if (literate) {
          for (const pia::codegen::Lowering &l : *lowerings)
            rs.trusted.emplace_back(
                l.function, "piac cannot restate a function of a literate "
                            "file yet");
        } else {
          rs = pia::piac::refinementSource(*lowerings, *tree, source);
        }
        // A lowering piac cannot state the refinement goal of is a trusted
        // item, which only a @trusted file may have: a failed goal.
        auto untrusted = [&](const pia::codegen::Lowering &l,
                             const std::string &why, const std::string &hint) {
          pia::verify::Outcome o;
          o.status = pia::verify::Status::Failed;
          o.where = l.where;
          o.function = l.function;
          o.claim =
              pia::cat("the lowering of '", l.function,
                       "' meets its contract: it is proved, since only a file "
                       "marked '@trusted' may have a trusted lowering");
          o.method = why;
          o.hint = pia::cat(hint, " (ADR 0065)");
          outcomes.push_back(std::move(o));
        };
        for (const auto &[function, why] : rs.trusted)
          for (const pia::codegen::Lowering &l : *lowerings)
            if (l.function == function && l.mustProve)
              untrusted(l, why,
                        "lower it to ops piac has a meaning for, or mark the "
                        "file '@trusted' to keep the lowering as a trusted "
                        "item");
        if (rs.refinements.empty())
          return true;
        // The inserts go in from the end, so each offset still holds.
        std::string combined = code;
        std::sort(
            rs.inserts.begin(), rs.inserts.end(),
            [](const auto &x, const auto &y) { return x.first > y.first; });
        for (const auto &[at, text] : rs.inserts)
          combined.insert(at, text);
        combined += rs.text;
        pia::syntax::Diagnostics d2;
        pia::syntax::NodePtr t2 =
            pia::syntax::parseProgram(combined, d2, false);
        if (!d2.hasErrors())
          pia::syntax::resolveImports(*t2, ifacePaths, d2, nullptr,
                                      ifaceDepPaths);
        if (!d2.hasErrors())
          pia::meta::expand(*t2, d2, meta);
        if (!d2.hasErrors())
          pia::syntax::inheritInterfaceContracts(*t2, d2);
        mlir::OwningOpRef<mlir::ModuleOp> m2;
        if (!d2.hasErrors()) {
          pia::irgen::Options o2 = irgenOptions;
          o2.source = combined;
          o2.explainLine = 0;
          o2.explanations = nullptr;
          o2.asserted = nullptr;
          m2 = pia::irgen::generate(*t2, file, ctx, d2, o2);
        }
        if (d2.hasErrors() || !m2) {
          std::cerr << "piac: internal error: the refinement goal of a "
                       "lowering does not compile (ADR 0065):\n";
          d2.print(std::cerr, file, combined);
          std::cerr << rs.text << "\n";
          return false;
        }
        pia::verify::Options o = options;
        o.only.clear();
        o.coreFile.clear();
        std::map<std::string, const pia::piac::Refinement *> goals;
        for (const pia::piac::Refinement &r : rs.refinements) {
          o.only.push_back(r.name);
          goals[r.name] = &r;
        }
        if (mlir::failed(pia::verify::resolveOverloads(*m2, o)))
          return false;
        pia::verify::Stats s2;
        std::set<std::string> stated;
        for (pia::verify::Outcome out :
             pia::verify::verifyModule(*m2, o, &s2)) {
          auto g = goals.find(out.function);
          if (g == goals.end())
            continue;
          out.where = g->second->where;
          out.claim = pia::cat("the lowering of '", g->second->function,
                               "' meets its contract: ", out.claim);
          stated.insert(g->second->function);
          outcomes.push_back(std::move(out));
        }
        // With no goals, the lowering met no contract: it stays trusted.
        for (const pia::codegen::Lowering &l : *lowerings)
          if (l.mustProve && !stated.count(l.function) &&
              !std::count_if(
                  rs.trusted.begin(), rs.trusted.end(),
                  [&](const auto &t) { return t.first == l.function; })) {
            untrusted(l,
                      pia::cat("'", l.function, "' has no 'ensures' to meet"),
                      "give it an 'ensures', or mark the file '@trusted' to "
                      "keep the lowering as a trusted item");
          }
        stats.goals += s2.goals;
        stats.intervals += s2.intervals;
        stats.skipped += s2.skipped;
        stats.solved += s2.solved;
        stats.cached += s2.cached;
        stats.keyed += s2.keyed;
        stats.intBlasted += s2.intBlasted;
        stats.opaque += s2.opaque;
        stats.presburger += s2.presburger;
        stats.cost += s2.cost;
        stats.tracked += s2.tracked;
        stats.trackStopped += s2.trackStopped;
        stats.trackCost += s2.trackCost;
        stats.trackClauses += s2.trackClauses;
        stats.encodeMs += s2.encodeMs;
        stats.solveMs += s2.solveMs;
        stats.contractGoals += s2.contractGoals;
        stats.contractSmt += s2.contractSmt;
        stats.contractCost += s2.contractCost;
        stats.typeGoals += s2.typeGoals;
        stats.typeSmt += s2.typeSmt;
        stats.typeCost += s2.typeCost;
        return true;
      };
      if (module && codegen) {
        return compile(*module, mode, output, cg, allowUnproved, options,
                       verifyStats, goalStatsPath, lower, reportPath, refine);
      } else if (module && verify) {
        pia::verify::Stats stats;
        if (!chooseOverloads(*module, options)) {
          std::cerr << "piac: internal error: cannot choose between "
                       "overloads\n";
          return 1;
        }
        // A lowering's MLIR is checked before anything is proved, in
        // every mode (ADR 0065, step 2).
        if (mlir::failed(pia::codegen::checkLowerings(*module)))
          return 1;
        std::vector<pia::verify::Outcome> outcomes;
        const std::optional<mlir::Location> secret =
            trustReport ? firstSecret(*module) : std::nullopt;
        {
          pia::piac::stats::Phase phase("verify");
          outcomes = pia::verify::verifyModule(*module, options, &stats);
          if (stats.coreUnwritten) {
            std::cerr << "piac: " << coreFile << ": cannot write\n";
            return 2;
          }
          if (!refine(*module, stats, outcomes))
            return 1;
        }
        recordVerify(stats);
        if (verifyStats) {
          printStats(stats);
          printGoalAxioms(outcomes);
        }
        if (!goalStatsPath.empty() && !writeGoalStats(goalStatsPath, outcomes))
          return 2;
        markForeign(*module, outcomes);
        if (trustReport)
          printTrustReport(*module, stats, outcomes, options.leanProofs,
                           allowUnproved, trustWhy, lower, cg.trustedFacts,
                           tested, secret, cg, std::cout);
        if (trustReport)
          reportMarks(provided, relied, file);
        if (checkVacuity && stats.vacuityUnknown)
          std::cerr << "piac: note: --check-vacuity could not decide "
                    << stats.vacuityUnknown << " of " << stats.vacuityChecks
                    << " checked goals within its budget; they stay proved\n";
        // A bound in bytes makes no goal: only the object knows a frame.
        size_t inObject = 0;
        for (auto f : module->getOps<mlir::func::FuncOp>())
          inObject += f->hasAttr("pia.stack_limit") && !f.isExternal() &&
                      !f->hasAttr(pia::PiaDialect::getImportAttrName());
        if (inObject)
          std::cerr << "piac: note: " << inObject
                    << (inObject == 1 ? " stack bound" : " stack bounds")
                    << " in bytes not checked here; compiling the module "
                       "checks each against its frames\n";
        if (!verifyOnly.empty() && stats.goals == 0 &&
            stats.theoriesAsked == 0) {
          std::cerr << "piac: error: --verify-only selects no goal\n";
          return 1;
        }
        bool failed =
            report(outcomes, mode == "--emit=mlir" ? std::cerr : std::cout,
                   solverCost, &stats, goalTimes);
        if (!reportPath.empty() && !writeReport(reportPath, outcomes, stats))
          return 2;
        if (lints.on("costly_goal"))
          warnCostly(outcomes,
                     costlyGoal >= 0
                         ? static_cast<unsigned long long>(costlyGoal)
                         : solverRlimit / 10ull,
                     solverRlimit,
                     costlyClauses >= 0
                         ? static_cast<unsigned long long>(costlyClauses)
                         : kCostlyClauses);
        if (lints.on("needless_loan"))
          pia::piac::warnNeedlessLoans(*tree, file, source, ctx, irgenOptions,
                                       options);
        // A goal that failed is assumed by what follows it.
        if (lints.on("redundant_call") && !failed && verifyOnly.empty())
          pia::piac::warnRedundantCalls(*tree, *module, moduleState, file,
                                        source, ctx, irgenOptions, options);
        if (mode == "--emit=mlir") module->print(llvm::outs());
        // A property the solver gave up on is still run (ADR 0101, section
        // 1). Its runs are evidence beside the goal, which stays unproved.
        std::set<std::string> gaveUp;
        if (test.enabled) {
          classifyProperties(*module, outcomes, runCases, test.runProved,
                             gaveUp);
          failed = std::any_of(outcomes.begin(), outcomes.end(),
                               [](const pia::verify::Outcome &o) {
                                 return o.status == pia::verify::Status::Failed;
                               });
        }
        // A skipped goal is not proved, so it fails verification too unless
        // --allow-unproved accepts it, as it does for codegen.
        size_t allowed = 0;
        std::vector<std::string> testUnproved = allowUnproved;
        // With --emit=goals, a goal written to its file is pia-solve's to
        // decide, not unproved.
        std::vector<pia::verify::Outcome> undecided;
        for (const pia::verify::Outcome &o : outcomes)
          if (o.goalFile.empty())
            undecided.push_back(o);
        std::vector<const pia::verify::Outcome *> open =
            unaccepted(undecided, allowUnproved, allowed);
        size_t unproved = open.size();
        bool runsOpen = test.enabled && !failed && unproved > 0 &&
                        std::all_of(open.begin(), open.end(),
                                    [&](const pia::verify::Outcome *o) {
                                      return gaveUp.count(o->function) > 0;
                                    });
        if (runsOpen)
          testUnproved.insert(testUnproved.end(), gaveUp.begin(), gaveUp.end());
        if (!failed && unproved > 0 && !runsOpen)
          std::cerr << "piac: error: " << obligations(unproved)
                    << " not proved; accept specific ones with "
                       "--allow-unproved=<function> or "
                       "--allow-unproved=<file:line[:col]>\n";
        if (failed || (unproved > 0 && !runsOpen))
          return 1;
        if (test.enabled) {
          findRows(*module, runCases);
          // The goal report went to std::cout; the run's report follows it.
          std::cout.flush();
          // What runs uses a theory's reference model for its functions,
          // which only the model gives values (ADR 0101, section 5). So it
          // is a module of its own, made of the program that was proved.
          mlir::OwningOpRef<mlir::ModuleOp> modelled;
          if (pia::irgen::hasReferenceModel(*tree)) {
            pia::irgen::Options runs = irgenOptions;
            runs.runsModels = true;
            runs.resolvedEmbeds = nullptr;
            runs.explainLine = 0;
            runs.explanations = nullptr;
            modelled = pia::irgen::generate(*tree, file, ctx, diags, runs);
            if (!modelled) {
              diags.print(std::cerr, file, source);
              std::cerr << "piac: internal error: the program does not compile "
                           "with its theories' reference models\n";
              return 1;
            }
            (void)pia::transforms::scalarizeRecords(*modelled);
          }
          int orders = 0;
          if (!anyOrder.empty() && test.harnessPath.empty()) {
            // The search runs a program with a `main`, compiled as written,
            // and what it imports from beside the interfaces, unless the
            // command names bitcode.
            if (llvm::none_of(test.links, [](llvm::StringRef path) {
                  return path.ends_with(".bc");
                }))
              llvm::append_range(test.links, pia::syntax::importedBitcode(
                                                 imported, ifacePaths));
            pia::irgen::Options runs = irgenOptions;
            runs.entryPoints.clear();
            runs.exportMain = true;
            runs.resolvedEmbeds = nullptr;
            runs.explainLine = 0;
            runs.explanations = nullptr;
            runs.debugNames = runs.debugPlaces = true;
            runs.debugSets = false;
            mlir::OwningOpRef<mlir::ModuleOp> program =
                pia::irgen::generate(*tree, file, ctx, diags, runs);
            if (!program) {
              diags.print(std::cerr, file, source);
              return 1;
            }
            (void)pia::transforms::scalarizeRecords(*program);
            pia::codegen::Options code = cg;
            code.debugInfo = true;
            code.optLevel = 0;
            orders =
                runAnyOrder(anyOrder, test, file, [&](const std::string &path) {
                  return generateCode(*program, "--emit=bc", path, code,
                                      options, lower, outcomes, stats,
                                      testUnproved);
                });
            if (orders == 2 || !test.anyOrderPath.empty())
              return orders;
            // What the harness links are objects.
            llvm::erase_if(test.links, [](llvm::StringRef path) {
              return path.ends_with(".bc");
            });
            if (runCases.empty())
              return orders;
          }
          std::vector<Refined::Function> onForeign;
          for (const Refined &r : refinedTheories(*module, outcomes))
            for (const Refined::Function &f : r.functions)
              if (!f.restsOn.empty())
                onForeign.push_back(f);
          int rc = pia::testmode::run(
              runCases, test, file,
              [&](const std::string &path) {
                pia::codegen::ExecutedContracts executed;
                cg.executed = &executed;
                int rc = generateCode(modelled ? *modelled : *module,
                                      "--emit=obj", path, cg, options, lower,
                                      outcomes, stats, testUnproved);
                cg.executed = nullptr;
                // A caller that reaches module state, such as a default
                // heap, is compiled under another name (ADR 0120).
                auto written = [](llvm::StringRef name) {
                  name.consume_front(pia::sema::kStatefulPrefix);
                  return name.str();
                };
                for (const pia::codegen::NotRunnable &n : executed.notRunnable)
                  pia::testmode::leaveOut(runCases, written(n.function), n.why);
                for (const auto &[caller, clauses] : executed.clauses)
                  pia::testmode::settleClauses(runCases, written(caller),
                                               clauses);
                return rc;
              },
              llvm::outs(), llvm::errs());
          if (rc == 0 && (trustReport || !test.evidencePath.empty())) {
            const pia::testmode::Evidence e =
                evidenceOf(runCases, source, cg.triple, test.links);
            // The trust report came before the run, which says more of what
            // rests on C.
            if (trustReport) {
              for (const Refined::Function &f : onForeign)
                std::cout << "'" << f.name << "' implements '" << f.operation
                          << "': " << testedWalks(e, f.operation, f.name)
                          << "\n";
              if (!onForeign.empty() || !e.laws.empty())
                printTested(e, std::cout);
            }
            if (!test.evidencePath.empty() &&
                !writeTested(test.evidencePath, e))
              return 2;
          }
          return rc ? rc : orders ? orders : unproved > 0;
        }
      } else if (module) {
        if (mlir::failed(pia::codegen::checkLowerings(*module)))
          return 1;
        module->print(llvm::outs());
      }
    }
#endif
  }
  if (diags.hasErrors()) {
    pia::testmode::printErrors(std::cerr, diags, file, source, casesPath,
                               casesText);
    return 1;
  }
  return 0;
}
