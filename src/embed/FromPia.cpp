// What lib/Pia/Repl.pia calls: src/embed/pia.h with each call's status and
// result behind one handle, since a Pia extern returns one value. A handle is
// a pointer, which Pia holds as a u64.

#include <algorithm>
#include <cstring>
#include <new>

#include "embed/pia.h"

namespace {

struct Receipt {
  pia_status status;
  pia_result *result; // or null
};

// Null if memory runs out, which the functions below read as PIA_INVALID.
Receipt *makeReceipt(pia_status status, pia_result *result) {
  auto *r = new (std::nothrow) Receipt{status, result};
  if (!r)
    pia_result_free(result);
  return r;
}

// Copies as much of the text as fits, and returns how long all of it is.
size_t copy(const char *text, char *to, size_t room) {
  size_t length = text ? std::strlen(text) : 0;
  if (size_t part = std::min(length, room))
    std::memcpy(to, text, part);
  return length;
}

} // namespace

// C names, as in pia.h.
// NOLINTBEGIN(readability-identifier-naming)
extern "C" {

Receipt *pia_repl_submit(pia_session *session, const char *text,
                         size_t length) {
  pia_result *result = nullptr;
  pia_status status = pia_submit(session, text, length, &result);
  return makeReceipt(status, result);
}

Receipt *pia_repl_redefine(pia_session *session, const char *text,
                           size_t length) {
  pia_result *result = nullptr;
  pia_status status = pia_redefine(session, text, length, &result);
  return makeReceipt(status, result);
}

// `name` ends in a NUL.
Receipt *pia_repl_forget(pia_session *session, const char *name) {
  pia_result *result = nullptr;
  pia_status status = pia_forget(session, name, &result);
  return makeReceipt(status, result);
}

// The function, or null if the session does not export it.
pia_function pia_repl_export(pia_session *session, const char *declaration,
                             size_t length) {
  pia_function function = nullptr;
  pia_status status =
      pia_export(session, declaration, length, &function, nullptr);
  return status == PIA_INSTALLED ? function : nullptr;
}

// What exporting it would say.
Receipt *pia_repl_check(pia_session *session, const char *declaration,
                        size_t length) {
  pia_function function = nullptr;
  pia_result *result = nullptr;
  pia_status status =
      pia_export(session, declaration, length, &function, &result);
  if (status == PIA_INSTALLED)
    pia_release(session, function);
  return makeReceipt(status, result);
}

pia_session *pia_repl_fork(pia_session *session) {
  pia_session *fork = nullptr;
  return pia_session_fork(session, &fork) == PIA_INSTALLED ? fork : nullptr;
}

int32_t pia_repl_status(const Receipt *r) {
  return r ? r->status : PIA_INVALID;
}

size_t pia_repl_text(const Receipt *r, char *to, size_t room) {
  return copy(r ? pia_result_text(r->result) : nullptr, to, room);
}

size_t pia_repl_json(const Receipt *r, char *to, size_t room) {
  return copy(r ? pia_result_json(r->result) : nullptr, to, room);
}

uint64_t pia_repl_work(const Receipt *r) {
  return r ? pia_result_work(r->result) : 0;
}

uint64_t pia_repl_nodes(const Receipt *r) {
  return r ? pia_result_nodes(r->result) : 0;
}

void pia_repl_receipt_free(Receipt *r) {
  if (r)
    pia_result_free(r->result);
  delete r;
}

} // extern "C"
// NOLINTEND(readability-identifier-naming)
