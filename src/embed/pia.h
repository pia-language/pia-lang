/* Pia sessions inside another program (ADR 0139, docs/embedding.md).
 *
 * A session is an environment of proved definitions that grows one cell at a
 * time, as in `pia repl`. A cell is installed whole, once everything in it is
 * proved, or not at all. A program may hold any number of sessions. They share
 * nothing, so each may be used on a thread of its own, one thread at a time.
 *
 * A cell is proved on the thread that submits it, and the library starts no
 * threads unless pia_options_set_threads asks for more than one.
 *
 * Functions that take a handle do nothing, or return PIA_INVALID, zero or
 * null, when it is null.
 */
#ifndef PIA_EMBED_PIA_H
#define PIA_EMBED_PIA_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* The version of this interface. pia_api_version says which one the library
 * was built with; a program checks that it is the one it was compiled for. */
#define PIA_API_VERSION 1
uint32_t pia_api_version(void);

typedef struct pia_options pia_options;
typedef struct pia_session pia_session;
typedef struct pia_result pia_result;

typedef enum pia_status {
  PIA_INSTALLED = 0,  /* proved and in place; the only one that changes the
                         session */
  PIA_REFUSED = 1,    /* wrong, or not proved */
  PIA_OVER_LIMIT = 2, /* reached one of the session's limits */
  PIA_CANCELLED = 3,  /* pia_cancel ended it */
  PIA_BUSY = 4,       /* another thread is in the session */
  PIA_INVALID = 5     /* an argument is not usable, or memory ran out */
} pia_status;

/* The limits of one cell. */
typedef enum pia_limit {
  /* Z3's resource count, summed over the cell's goals. The same cell takes
   * the same on every machine. */
  PIA_LIMIT_WORK = 0,
  /* Bytes that Z3 holds at a time, on each solver thread. */
  PIA_LIMIT_SOLVER_MEMORY = 1,
  /* Syntax nodes after expansion, the session's own definitions and imports
   * included. It bounds the memory the compiler's own passes take, which is
   * not counted. */
  PIA_LIMIT_NODES = 2,
  /* Milliseconds of wall clock. It interrupts proving, and is otherwise
   * looked at between passes. */
  PIA_LIMIT_DEADLINE_MS = 3
} pia_limit;

/* Options start at the defaults, and sessions copy them. */
pia_options *pia_options_new(void);
void pia_options_free(pia_options *options);
/* Zero is no limit. */
pia_status pia_options_set_limit(pia_options *options, pia_limit limit,
                                 uint64_t value);
/* Solver threads: 1, the default, is the calling thread; 0 is one per core. */
void pia_options_set_threads(pia_options *options, unsigned threads);
/* Whether a cell may run code: evaluate an expression or a constant, or call
 * compiled code from a metaprogram. Off by default, since no limit stops code
 * that runs. */
void pia_options_set_evaluate(pia_options *options, int evaluate);
/* A directory where `import M.I` finds `M.I.piai`. */
void pia_options_add_interface_path(pia_options *options, const char *path);
/* The object file of a module that cells import. */
void pia_options_add_module(pia_options *options, const char *path);

/* A new session, with the defaults when `options` is null. Null if memory
 * runs out. */
pia_session *pia_session_new(const pia_options *options);
/* A new session that starts with everything `parent` has defined, already
 * proved, and with the values its states have now. The state of compiled
 * modules, and statics, start again, and nothing is exported. From then on the
 * two share nothing, and either may end first. */
pia_status pia_session_fork(pia_session *parent, pia_session **fork);
/* Changes a limit for the cells that follow, as pia_options_set_limit. */
pia_status pia_session_set_limit(pia_session *session, pia_limit limit,
                                 uint64_t value);
/* Ends a session and frees its code. No thread may be in it, nor in a function
 * it exported. */
void pia_session_free(pia_session *session);

/* Submits a cell, `length` bytes of UTF-8 text: definitions, which must be
 * new, or, where the options allow it, expressions. */
pia_status pia_submit(pia_session *session, const char *text, size_t length,
                      pia_result **result);
/* The same for definitions that replace the ones of the same names. */
pia_status pia_redefine(pia_session *session, const char *text, size_t length,
                        pia_result **result);
/* Removes a definition that nothing else uses. */
pia_status pia_forget(pia_session *session, const char *name,
                      pia_result **result);

/* A function of the session that the host calls. It is called through a
 * pointer of its real type, which docs/codegen.md, "C ABI", gives. */
typedef void (*pia_function)(void);

/* Exports a definition. `declaration` is the definition up to its `=`, with
 * the contract that the host relies on, as in
 *
 *   let mean (a : u8) (b : u8) : u8 ensures result <= a || result <= b
 *
 * It is refused unless the definition meets that contract. The pointer is
 * good on any thread until pia_release or pia_session_free. A call runs the
 * newest definition, to its end. A cell that would break the contract, or
 * change what its words mean, is refused. The caller must meet its `requires`
 * and give the pointer its right type: C checks neither.
 *
 * Calls of one function may overlap, except where it uses a state, a static
 * or an imported module: such calls, from the whole session, take turns with
 * each other and with cells that change what they use. */
pia_status pia_export(pia_session *session, const char *declaration,
                      size_t length, pia_function *function,
                      pia_result **result);
/* Ends an export, after which nothing may call it. PIA_BUSY while a call is
 * in progress, and PIA_INVALID if it is not one of the session's. */
pia_status pia_release(pia_session *session, pia_function function);

/* Ends the cell that is in progress, if there is one, as soon as it can. Any
 * thread may call it while the session exists. */
void pia_cancel(pia_session *session);

/* What a cell said. Every call that takes a `pia_result **` stores a result
 * there, or null with PIA_BUSY and PIA_INVALID. The pointer may be null. The
 * strings last until the result is freed. */
void pia_result_free(pia_result *result);
/* As `pia repl` prints it, and as `pia repl --json` does (docs/repl.md). */
const char *pia_result_text(const pia_result *result);
const char *pia_result_json(const pia_result *result);
/* What the cell took: Z3's resource count, syntax nodes and milliseconds. */
uint64_t pia_result_work(const pia_result *result);
uint64_t pia_result_nodes(const pia_result *result);
double pia_result_ms(const pia_result *result);

#ifdef __cplusplus
}
#endif

#endif /* PIA_EMBED_PIA_H */
