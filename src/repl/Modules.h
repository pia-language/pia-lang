// The compiled modules a session's imports call (ADR 0139, step 2): object
// files piac made, linked into the process once and kept until the session
// ends, so their state lives as long as it does.

#ifndef PIA_REPL_MODULES_H
#define PIA_REPL_MODULES_H

#include <map>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <vector>

#include "cert/Certificate.h"
#include "syntax/Interfaces.h"
#include "llvm/ExecutionEngine/Orc/LLJIT.h"

namespace pia::repl {

class Modules {
public:
  // Runs the drops of the modules' state, in reverse order of their inits.
  ~Modules();

  // Links the objects among `paths` that provide `imported`, and those they
  // need in turn, and runs their inits. Each must provide the interface the
  // importer was proved against, by its certificate's hash, and pass the
  // checks of a link (docs/abi.md, Layer 2). Returns what is wrong, or an
  // empty string. Notes on goals that were accepted unproved go to `notes`.
  std::string load(const std::vector<std::string> &paths,
                   const std::vector<syntax::InterfaceArtifact> &imported,
                   std::vector<std::string> &notes);

  // The address of a symbol the loaded objects define, or null.
  void *find(const std::string &symbol);

  // The address of a routine that a session has with no object loaded: one
  // of the threads' slots (codegen/ThreadSlots.h).
  void *routine(const std::string &symbol);

  // Data that the session's own code defined first and that objects linked
  // later must share: the static of a type's instance (ADR 0120, section 2),
  // of which a program has one, however many objects use it.
  std::string share(const std::string &symbol, void *at);
  void unshare(const std::string &symbol);

private:
  struct Object {
    std::string path;
    cert::Certificate cert;
    bool linked = false;
  };

  std::string read(const std::vector<std::string> &paths);
  std::string start();
  std::string link(Object &object);
  std::string initialise();

  std::vector<std::unique_ptr<Object>> objects_;
  std::set<std::string> read_; // the paths in `objects_`
  std::unique_ptr<llvm::orc::LLJIT> jit_;
  std::set<std::string> ready_;               // modules whose init has run
  std::vector<std::string> inOrder_;          // the same, as they ran
  std::map<std::string, std::string> failed_; // inits that failed, and how
};

} // namespace pia::repl

#endif // PIA_REPL_MODULES_H
