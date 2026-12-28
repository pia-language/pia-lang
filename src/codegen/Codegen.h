// Codegen v0 (milestone M6): from verified pia IR to an object file.
// docs/codegen.md describes the lowering, the C ABI and the limits.
//
// The stages run in this order, and piac can stop after any of them:
//
//   eraseContracts   drop pia_contract ops and everything only they use
//   lowerToCore      pia to arith, scf, memref and func
//   lowerToLLVM      core dialects to the llvm dialect, plus C entry points
//   translate        llvm dialect to an optimised LLVM module
//   emitObject       LLVM module to an object file (or assembly)

#ifndef PIA_CODEGEN_CODEGEN_H
#define PIA_CODEGEN_CODEGEN_H

#include <memory>
#include <string>
#include <vector>

#include "mlir/IR/BuiltinOps.h"
#include "mlir/Support/LLVM.h"
#include "syntax/Embeds.h"

namespace llvm {
class LLVMContext;
class Module;
class raw_pwrite_stream;
}  // namespace llvm

namespace pia::codegen {

struct ExecutedContracts;

// The targets piac compiles for (ADR 0049). The default is the host piac
// was built for, and `--target` and `--cpu` choose another. Bazel always
// passes both, from the platform it builds for (tools/piac/targets.bzl).
inline constexpr const char *kAppleSiliconTriple = "arm64-apple-macosx14.0.0";
inline constexpr const char *kAppleSiliconCpu = "apple-m1";
inline constexpr const char *kLinuxX86Triple = "x86_64-unknown-linux-gnu";
inline constexpr const char *kLinuxX86Cpu = "x86-64-v3";

// The CPU piac is running on, as LLVM names it ("apple-m3", "znver4"), for
// the default build: one for the machine it runs on (Dean, 2026-11-30).
// The target's oldest supported CPU when LLVM cannot tell.
std::string hostCpu();

// The features of the CPU piac is running on, as `-mattr` takes them
// ("+avx2,-avx512f,..."), to go with hostCpu: a CPU name says what that
// model can do, not what this machine lets code use. A hypervisor can hide
// AVX-512 from a guest whose CPU LLVM still names "znver4" or
// "sapphirerapids", and code built for the name alone dies there with
// SIGILL (#947). Empty when LLVM cannot tell.
std::string hostFeatures();

// The CPU a build for `triple` gets when `--target` names it and `--cpu`
// does not: the oldest CPU Pia supports on that target (`apple-m1` on
// arm64 Apple, `generic` on other AArch64, `x86-64-v3` on x86_64),
// never the host's, which another architecture's backend would not know
// (#882).
std::string defaultCpu(const std::string &triple);

struct Options {
#if defined(__x86_64__) && defined(__linux__)
  std::string triple = kLinuxX86Triple;
  std::string cpu = kLinuxX86Cpu;
#else
  std::string triple = kAppleSiliconTriple;
  std::string cpu = kAppleSiliconCpu;
#endif
  // Target features on top of the CPU's, as `-mattr` takes them. Set to
  // hostFeatures() when the build is for the host, so features the machine
  // hides are turned off (#947); empty for a named CPU.
  std::string features;
  // LLVM's full -O3 pipeline, vectorisers included, by default (Dean,
  // 2026-11-30): Pia is held to C's speed.
  unsigned optLevel = 3;
  // `piac -g`: DWARF line tables (#658, step 1). Debug info must not change
  // the code, so it is added after the MLIR passes and LLVM's see the same
  // instructions either way.
  bool debugInfo = false;
  // `piac --optimise-from=trusted` (ADR 0098): codegen also uses facts
  // whose proofs may rest on a trusted item, and the trust report lists
  // each one. By default only proved facts reach LLVM.
  bool trustedFacts = false;
  // Witness symbols (docs/abi.md, Layer 1): one byte each, defined for
  // every interface the module provides and referenced for every interface
  // it imports, so a link or load against a module whose interface hash
  // differs fails with an undefined `pia$w$...` symbol.
  std::vector<std::string> providedWitnesses, requiredWitnesses;
  // With --emit=obj, also write the module's unoptimised LLVM bitcode here,
  // for `piac --link` (ADR 0076, step 6). Empty writes none.
  std::string bitcode;
  // `piac --link --keep-symbols`: the linked unit's Pia link symbols stay
  // external, for a Pia object compiled apart to call, as the test object
  // of `piac --test --test-link=` does.
  bool keepLinkSymbols = false;
  // `piac --link`: the bitcode of what a `spread` runs on, Pia.Task.Spread and
  // every module under it. linkBitcode takes those that the program does not
  // have already, if a module of it calls `__pia_spread` (Spreads.h). One
  // program has one Pia.Task.Crew this way, so a task that starts a spread is
  // known for one of its crew.
  std::vector<std::string> spreadRuntime;
  // Whether linkBitcode optimises the unit it makes. The search of a
  // program's orders (#81) reads the code as it was written.
  bool optimiseUnit = true;
  // The object's certificate (src/cert/Certificate.h), encoded, put in the
  // target's certificate section. Empty writes none.
  std::string certificate;
  // Raw binary blobs resolved from `@embed` bindings (ADR 0070), emitted
  // directly as LLVM ConstantDataArrays.
  std::vector<syntax::EmbeddedBlob> embeds;
  // In a test build (`piac --test`), the callers' checks are compiled
  // (ExecutableContracts.h), and what has no code is listed here.
  ExecutedContracts *executed = nullptr;
};

// What code that works on secrets trusts of the CPU it runs on, a line each
// for the trust report (ADR 0104, section 1).
std::vector<std::string> trustedTiming(const Options &options);

// The witness symbol of interface `iface` of `module`, whose canonical
// artifact is `text`: `pia$w$<module>$<iface>$<hash>`, the module's dots
// spelled '$', with the first 128 bits of the text's SHA-256 in lowercase
// base32 (docs/abi.md).
std::string witnessSymbol(const std::string &module, const std::string &iface,
                          llvm::StringRef text);

// The symbol under which a module's function keeps its Pia calling
// convention, for importers to call (ADR 0039): `__pia$Image$Png$decode`.
std::string linkSymbol(llvm::StringRef path, llvm::StringRef name);

// Loads every dialect the lowering produces into `ctx`.
void loadDialects(mlir::MLIRContext &ctx);

// Removes contracts once they are proved, with the values only they use.
void eraseContracts(mlir::ModuleOp module);

// Lowers pia types and ops. Reports an error at each op v0 cannot lower.
mlir::LogicalResult lowerToCore(mlir::ModuleOp module);

// Lowers to the llvm dialect. Each public function becomes an internal
// function and a C-callable entry point with the source name (codegen.md,
// "C ABI"). With `exportsOnly`, as when piac compiles a module, only the
// functions a module exports get entry points (ADR 0039): with their C
// name from an `@abi(c)` interface, or mangled with the module's path,
// `pia$Pixels$blend`. Every other function stays internal. Above
// `optLevel` 0, the MLIR passes fold, hoist and unroll first.
//
// `vectorBits`, the target's vector width (its `Target` model's
// `vector_bits`), lets a lowering's linalg ops be vectorised in MLIR
// (src/codegen/Vectorize.h); 0 leaves them to become loops. `maskedBits`,
// the model's `masked_bits`, lets a remainder narrower than a vector be
// one masked vector. With `debugInfo`, every function gets a DWARF
// subprogram and each op's Pia location becomes its line
// (src/codegen/DebugInfo.h). With `redefinable`, as in the REPL, no caller
// is compiled to rely on what the body of a function it calls does.
mlir::LogicalResult lowerToLLVM(mlir::ModuleOp module, bool exportsOnly = false,
                                unsigned optLevel = 3, unsigned vectorBits = 0,
                                unsigned maskedBits = 0, bool debugInfo = false,
                                bool redefinable = false);

// Translates to LLVM IR for the target and, with `optimise`, optimises
// it. Returns null and sets `error` on failure.
std::unique_ptr<llvm::Module>
translate(mlir::ModuleOp module, llvm::LLVMContext &llvmCtx,
          const Options &options, std::string &error, bool optimise = true);

// Writes the module's LLVM bitcode to `path`, for linkBitcode. Returns
// false and sets `error` on failure.
bool writeBitcode(const llvm::Module &module, const std::string &path,
                  std::string &error);

// Copies the bitcode at `from` to `to` with its certificate's line for
// `manifest` made checked in place of pending (ADR 0115, amendment 1),
// once the caller has found a signed proof of every goal in it. Returns
// false, sets `error` and writes nothing when the bitcode's certificate
// does not name that manifest as pending.
bool markBitcodeChecked(const std::string &from, const std::string &to,
                        const std::string &manifest, std::string &error);

// Prints the module as LLVM IR text, numbering its metadata by the
// module's contents (#1535). The printer numbers a node by when the
// context made it, and LLVM's inliner makes alias scope lists while
// iterating a map keyed by pointers, so printing the module itself
// numbers them differently from run to run. A round trip through bitcode,
// whose writer orders metadata by use, makes them in a fixed order.
// Returns false and sets `error` on failure.
bool printIR(const llvm::Module &module, llvm::raw_ostream &out,
             std::string &error);

// Writes the module as ThinLTO bitcode to `out` (#490): LLVM's ThinLTO
// pre-link pipeline at `options.optLevel`, then the bitcode with its
// module summary, as `clang -flto=thin -c` writes it, so a C program
// linked with `-flto=thin` imports and inlines the Pia functions it
// calls. The certificate and the witness symbols are kept (`llvm.used`).
// Returns false and sets `error` on failure.
bool writeThinLTOBitcode(llvm::Module &module, const Options &options,
                         llvm::raw_ostream &out, std::string &error);

// Links the bitcode of a program's Pia modules into one module and
// optimises it as one unit (ADR 0076, step 6): LLVM inlines and vectorises
// across module boundaries. A Pia link symbol (`__pia$...`) is internal to
// the unit, since only Pia modules call it and all of them are here (unless
// `options.keepLinkSymbols`, for a Pia object linked with it later); a C
// entry point and a witness symbol stay external. A module whose goals were
// never checked (`manifest pending` in its certificate) is refused. Returns
// null and sets `error` on failure.
std::unique_ptr<llvm::Module> linkBitcode(const std::vector<std::string> &paths,
                                          llvm::LLVMContext &llvmCtx,
                                          const Options &options,
                                          std::string &error);

// Writes an object file, or assembly. Returns false and sets `error` on
// failure.
bool emitObject(llvm::Module &module, const Options &options,
                llvm::raw_pwrite_stream &os, std::string &error,
                bool assembly = false);

// Decides, after verification and before contracts are erased, which
// facts codegen may give LLVM (ADR 0098): those whose goals were all
// proved, and, when `trusted` (`--optimise-from=trusted`), those whose
// proofs may rest on a trusted item too. A kept `nowrap` op gets
// `pia.fact`; a `pia.apart` not kept is removed. Every fact, kept or not,
// is listed in the module's `pia.resolved_facts`, for the trust report
// and debug info (#658): its kind, class (proved, trusted or unproved),
// whether it was kept, the trusted items it rests on, goal ids
// ("function/index"), location, function and, for a parameter, its index
// and source name; a fact about the whole function, such as `ends` or its
// result's `range`, has `about = "function"`. Classes come from the verifier's
// `pia.goal`, `pia.proved` and `pia.trusted` (classifyTrust), so a module that
// was not verified keeps only facts that rest on no goal. A test build's
// module, which checks contracts as it runs (ADR 0101), keeps none.
void resolveFacts(mlir::ModuleOp module, bool trusted = false);

}  // namespace pia::codegen

#endif  // PIA_CODEGEN_CODEGEN_H
