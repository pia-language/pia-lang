// The C interface of an embedded session (src/embed/pia.h, ADR 0139).

#include "embed/pia.h"

#include <atomic>
#include <memory>
#include <new>
#include <string>
#include <string_view>

#include "Stack.h"
#include "repl/Session.h"
#include "support/Cat.h"
#include "verify/Workers.h"

using pia::cat;
using pia::repl::CellResult;
using pia::repl::CellStatus;
using pia::repl::Session;

struct pia_options {
  pia::repl::Options repl;
};

struct pia_result {
  std::string text, json;
  uint64_t work = 0, nodes = 0;
  double ms = 0;
};

struct pia_session {
  explicit pia_session(const pia::repl::Options &options)
      : stack(pia::verify::kWorkerStackBytes) {
    if (stack.valid())
      stack.run([&] { session = std::make_unique<Session>(options); });
  }
  // A session for `make` to fill, on a stack of its own.
  explicit pia_session(
      llvm::function_ref<std::unique_ptr<Session>(pia_session &)> make)
      : stack(pia::verify::kWorkerStackBytes) {
    if (stack.valid())
      session = make(*this);
  }
  ~pia_session() {
    if (session)
      stack.run([&] { session.reset(); });
  }

  pia::embed::Stack stack;
  std::unique_ptr<Session> session;
  std::atomic<bool> busy{false};
};

namespace {

// The defaults of an embedded session: it works on the thread that calls it,
// runs nothing, and bounds what a cell takes.
pia::repl::Options defaults() {
  pia::repl::Options o;
  o.threads = 1;
  o.hostThread = true;
  o.evaluate = false;
  o.limits.work = 200000000;
  o.limits.memoryBytes = uint64_t(1) << 30;
  o.limits.nodes = 2000000;
  o.limits.deadlineMs = 60000;
  return o;
}

pia_status statusOf(CellStatus s) {
  switch (s) {
  case CellStatus::Installed:
    return PIA_INSTALLED;
  case CellStatus::Refused:
    return PIA_REFUSED;
  case CellStatus::OverLimit:
    return PIA_OVER_LIMIT;
  case CellStatus::Cancelled:
    return PIA_CANCELLED;
  }
  return PIA_INVALID;
}

pia_status run(pia_session *s, pia_result **result,
               llvm::function_ref<CellResult()> work) {
  if (s->busy.exchange(true, std::memory_order_acquire))
    return PIA_BUSY;
  CellResult r;
  std::unique_ptr<pia_result> out;
  s->stack.run([&] {
    r = work();
    if (!result)
      return;
    out = std::make_unique<pia_result>();
    out->text = pia::repl::render(r);
    out->json = pia::repl::toJson(r).dump();
    out->work = r.stats.work;
    out->nodes = r.stats.nodes;
    out->ms = r.stats.cellMs;
  });
  s->busy.store(false, std::memory_order_release);
  if (result)
    *result = out.release();
  return statusOf(r.status);
}

// Runs `text` after `command`, such as ":redef ", as one cell.
pia_status submit(pia_session *s, const char *command, const char *text,
                  size_t length, pia_result **result) {
  if (result)
    *result = nullptr;
  if (!s || !text)
    return PIA_INVALID;
  std::string_view cell(text, length);
  // A command is the REPL's, for a person: it can read files and start
  // threads. What a host may do has a function here.
  size_t at = cell.find_first_not_of(" \t\r\n");
  if (at == std::string_view::npos || cell[at] == ':' ||
      cell.find('\0') != std::string_view::npos)
    return PIA_INVALID;
  std::string whole = cat(command, cell);
  return run(s, result, [&] { return s->session->execute(whole); });
}

pia_status setLimit(pia::repl::Limits &l, pia_limit limit, uint64_t value) {
  switch (limit) {
  case PIA_LIMIT_WORK:
    l.work = value;
    return PIA_INSTALLED;
  case PIA_LIMIT_SOLVER_MEMORY:
    l.memoryBytes = value;
    return PIA_INSTALLED;
  case PIA_LIMIT_NODES:
    l.nodes = value;
    return PIA_INSTALLED;
  case PIA_LIMIT_DEADLINE_MS:
    if (value > UINT32_MAX)
      return PIA_INVALID;
    l.deadlineMs = static_cast<unsigned>(value);
    return PIA_INSTALLED;
  }
  return PIA_INVALID;
}

} // namespace

extern "C" {

uint32_t pia_api_version(void) { return PIA_API_VERSION; }

pia_options *pia_options_new(void) {
  return new (std::nothrow) pia_options{defaults()};
}

void pia_options_free(pia_options *options) { delete options; }

pia_status pia_options_set_limit(pia_options *options, pia_limit limit,
                                 uint64_t value) {
  if (!options)
    return PIA_INVALID;
  return setLimit(options->repl.limits, limit, value);
}

void pia_options_set_threads(pia_options *options, unsigned threads) {
  if (!options)
    return;
  options->repl.threads = threads;
  options->repl.hostThread = threads == 1;
}

void pia_options_set_evaluate(pia_options *options, int evaluate) {
  if (options)
    options->repl.evaluate = evaluate != 0;
}

void pia_options_add_interface_path(pia_options *options, const char *path) {
  if (options && path)
    options->repl.interfacePaths.emplace_back(path);
}

void pia_options_add_module(pia_options *options, const char *path) {
  if (options && path)
    options->repl.moduleObjects.emplace_back(path);
}

pia_session *pia_session_new(const pia_options *options) {
  auto s = std::unique_ptr<pia_session>(
      new (std::nothrow) pia_session(options ? options->repl : defaults()));
  return s && s->session ? s.release() : nullptr;
}

pia_status pia_session_fork(pia_session *parent, pia_session **fork) {
  if (fork)
    *fork = nullptr;
  if (!parent || !fork)
    return PIA_INVALID;
  if (parent->busy.exchange(true, std::memory_order_acquire))
    return PIA_BUSY;
  auto s = std::unique_ptr<pia_session>(
      new (std::nothrow) pia_session([&](pia_session &child) {
        std::unique_ptr<Session> made;
        child.stack.run([&] { made = parent->session->fork(); });
        return made;
      }));
  parent->busy.store(false, std::memory_order_release);
  if (!s || !s->session)
    return PIA_INVALID;
  *fork = s.release();
  return PIA_INSTALLED;
}

pia_status pia_session_set_limit(pia_session *session, pia_limit limit,
                                 uint64_t value) {
  if (!session)
    return PIA_INVALID;
  if (session->busy.exchange(true, std::memory_order_acquire))
    return PIA_BUSY;
  pia::repl::Limits limits = session->session->limits();
  pia_status status = setLimit(limits, limit, value);
  session->session->setLimits(limits);
  session->busy.store(false, std::memory_order_release);
  return status;
}

void pia_session_free(pia_session *session) { delete session; }

pia_status pia_submit(pia_session *session, const char *text, size_t length,
                      pia_result **result) {
  return submit(session, "", text, length, result);
}

pia_status pia_redefine(pia_session *session, const char *text, size_t length,
                        pia_result **result) {
  return submit(session, ":redef ", text, length, result);
}

pia_status pia_forget(pia_session *session, const char *name,
                      pia_result **result) {
  return submit(session, ":forget ", name,
                name ? std::char_traits<char>::length(name) : 0, result);
}

pia_status pia_export(pia_session *session, const char *declaration,
                      size_t length, pia_function *function,
                      pia_result **result) {
  if (result)
    *result = nullptr;
  if (function)
    *function = nullptr;
  if (!session || !declaration || !function)
    return PIA_INVALID;
  std::string_view text(declaration, length);
  if (text.find('\0') != std::string_view::npos)
    return PIA_INVALID;
  void *address = nullptr;
  pia_status status = run(session, result, [&] {
    return session->session->exportFunction(text, address);
  });
  *function = reinterpret_cast<pia_function>(address);
  return status;
}

pia_status pia_release(pia_session *session, pia_function function) {
  if (!session || !function)
    return PIA_INVALID;
  if (session->busy.exchange(true, std::memory_order_acquire))
    return PIA_BUSY;
  void *address = reinterpret_cast<void *>(function);
  pia_status status = PIA_INVALID;
  session->stack.run([&] {
    if (session->session->exported(address))
      status = session->session->release(address) ? PIA_INSTALLED : PIA_BUSY;
  });
  session->busy.store(false, std::memory_order_release);
  return status;
}

void pia_cancel(pia_session *session) {
  if (session)
    session->session->cancel();
}

void pia_result_free(pia_result *result) { delete result; }

const char *pia_result_text(const pia_result *result) {
  return result ? result->text.c_str() : nullptr;
}

const char *pia_result_json(const pia_result *result) {
  return result ? result->json.c_str() : nullptr;
}

uint64_t pia_result_work(const pia_result *result) {
  return result ? result->work : 0;
}

uint64_t pia_result_nodes(const pia_result *result) {
  return result ? result->nodes : 0;
}

double pia_result_ms(const pia_result *result) {
  return result ? result->ms : 0;
}

} // extern "C"
