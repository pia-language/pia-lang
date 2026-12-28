// pia-lsp: the Pia language server (ADR 0021). It speaks the Language
// Server Protocol on stdin and stdout; editors start it as a subprocess.
//
//   pia-lsp                       serve over stdio
//   pia-lsp --timeout-ms=<n>      per-goal solver timeout (default 10000)
//   pia-lsp --iface-path=<dir>    where imports find interface artifacts, as
//                                 piac's flag; may be given more than once.
//                                 The library beside the binary comes last
//   pia-lsp --piac=<file>         the piac that runs `@anyorder` functions
//                                 (default: the one beside the binary)
//   pia-lsp --version
//
// Built with -DPIA_NO_MLIR it has only the front-end features: syntax
// diagnostics, symbols, hover, definitions and completion.

#include <cstdlib>
#include <iostream>
#include <string>
#include <utility>
#include <vector>

#include "lsp/Server.h"

int main(int argc, char **argv) {
  unsigned timeoutMs = 10000;
  std::vector<std::string> ifacePaths;
  std::string piac;
  pia::lsp::ServerOptions options;
  for (int i = 1; i < argc; ++i) {
    std::string arg = argv[i];
    const std::string timeoutFlag = "--timeout-ms=";
    if (arg == "--version") {
      std::cout << "pia-lsp " << options.version << "\n";
      return 0;
    }
    if (arg.rfind(timeoutFlag, 0) == 0) {
      timeoutMs = static_cast<unsigned>(
          std::strtoul(arg.c_str() + timeoutFlag.size(), nullptr, 10));
      continue;
    }
    const std::string ifaceFlag = "--iface-path=";
    if (arg.starts_with(ifaceFlag) && arg.size() > ifaceFlag.size()) {
      ifacePaths.push_back(arg.substr(ifaceFlag.size()));
      continue;
    }
    const std::string piacFlag = "--piac=";
    if (arg.starts_with(piacFlag)) {
      piac = arg.substr(piacFlag.size());
      continue;
    }
    // VS Code passes --stdio. It is the only transport, so it changes nothing.
    if (arg == "--stdio")
      continue;
    std::cerr << "usage: pia-lsp [--stdio] [--timeout-ms=<n>] "
                 "[--iface-path=<dir>]... [--piac=<file>] [--version]\n";
    return 2;
  }
#ifndef PIA_NO_MLIR
  for (std::string &path : pia::lsp::installedLibrary())
    ifacePaths.push_back(std::move(path));
  options.checker = [timeoutMs, ifacePaths](std::string_view source,
                                            const std::string &path) {
    return pia::lsp::checkProofs(source, path, timeoutMs, ifacePaths);
  };
  if (piac.empty())
    piac = pia::lsp::installedPiac();
  if (!piac.empty())
    options.orders = [piac, ifacePaths](std::string_view source,
                                        const std::string &path,
                                        const std::function<bool()> &stopped) {
      return pia::lsp::checkOrders(source, path, piac, ifacePaths, stopped);
    };
#else
  (void)piac;
  (void)timeoutMs;
  (void)ifacePaths;
#endif
  std::ios::sync_with_stdio(false);
  // std::cerr is tied to std::cout, so a write to it (a library's warning on
  // the proof worker) would flush std::cout outside the server's output lock
  // and split a message (#1184). serve() unties std::cin the same way.
  std::cerr.tie(nullptr);
  return pia::lsp::serve(std::cin, std::cout, std::move(options));
}
