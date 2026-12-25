#ifndef PIA_SYNTAX_COMPILATION_H
#define PIA_SYNTAX_COMPILATION_H

#include <map>
#include <memory>

namespace pia::syntax {

// What the passes over one program note for later passes outside its syntax
// tree, such as the boxes made or the definitions that imports carry. Each
// kind is a type of its own, made empty when first asked for. A process
// that compiles one program needs none of its own; one that holds several,
// such as many REPL sessions, gives each a Compilation, so they neither see
// nor race on each other's notes (#1607).
class Compilation {
public:
  template <typename Notes> Notes &notes() {
    static const char key = 0;
    std::shared_ptr<void> &p = all_[&key];
    if (!p)
      p = std::make_shared<Notes>();
    return *static_cast<Notes *>(p.get());
  }

  // The one the calling thread is working on: that of its innermost
  // CompilationScope, or the process's outside any.
  static Compilation &current();

private:
  std::map<const void *, std::shared_ptr<void>> all_;
};

// Makes `c` the calling thread's current Compilation while in scope.
class CompilationScope {
public:
  explicit CompilationScope(Compilation &c);
  ~CompilationScope();
  CompilationScope(const CompilationScope &) = delete;
  CompilationScope &operator=(const CompilationScope &) = delete;

private:
  Compilation *outer_;
};

} // namespace pia::syntax

#endif // PIA_SYNTAX_COMPILATION_H
