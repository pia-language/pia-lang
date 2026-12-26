"""Compiler warning options for Pia's own C, C++ and Objective-C targets."""

# Targets with no LLVM or MLIR headers keep every -Wall/-Wextra warning on,
# including -Wunused-parameter, and treat all warnings as errors.
PIA_COPTS = [
    "-Wall",
    "-Wextra",
    "-Werror",
]

# Targets that include LLVM or MLIR headers (including mlir-tblgen's generated
# .inc files) suppress -Wunused-parameter, which those headers trip, while
# keeping every other -Wall/-Wextra warning as an error. MLIR builds as C++17,
# and its headers compare a TypeRange in ways that C++20's reversed operators
# make ambiguous (InferTypeOpInterface.h.inc).
PIA_MLIR_COPTS = [
    "-Wall",
    "-Wextra",
    "-Wno-ambiguous-reversed-operator",
    "-Wno-unused-parameter",
    "-Werror",
]
