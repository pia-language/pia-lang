/* Forking a session (ADR 0139, section 5). */
#include "embed/pia.h"

#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <string.h>

static atomic_int failures = 0;

#define CHECK(c)                                                               \
  do {                                                                         \
    if (!(c)) {                                                                \
      printf("%s:%d: failed: %s\n", __FILE__, __LINE__, #c);                   \
      ++failures;                                                              \
    }                                                                          \
  } while (0)

typedef uint32_t (*fn)(uint32_t);

/* Submits a cell, and returns the work it took. */
static uint64_t cell_at(int line, pia_session *s, const char *text,
                        pia_status want) {
  pia_result *r = NULL;
  pia_status got = strncmp(text, "redef ", 6) == 0
                       ? pia_redefine(s, text + 6, strlen(text + 6), &r)
                       : pia_submit(s, text, strlen(text), &r);
  if (got != want) {
    printf("line %d: %s\n  status %d, not %d:\n%s\n", line, text, got, want,
           pia_result_text(r));
    ++failures;
  }
  uint64_t work = pia_result_work(r);
  pia_result_free(r);
  return work;
}
#define cell(s, text, want) cell_at(__LINE__, s, text, want)

static fn export_at(int line, pia_session *s, const char *text) {
  pia_function f = NULL;
  pia_result *r = NULL;
  if (pia_export(s, text, strlen(text), &f, &r) != PIA_INSTALLED) {
    printf("line %d: %s\n%s\n", line, text, pia_result_text(r));
    ++failures;
  }
  pia_result_free(r);
  return (fn)f;
}
#define exported(s, text) export_at(__LINE__, s, text)

static const char *mid = "let mid (a : u32) (b : u32) (c : u32) : u32 "
                         "requires a < 1000 && b < 1000 && c < 1000 "
                         "ensures result <= 1000000 = (a * b + b * c) / 2";

static void *query(void *arg) {
  pia_session *s = NULL;
  /* Two threads may fork one session: one of them waits its turn. */
  while (pia_session_fork(arg, &s) == PIA_BUSY)
    ;
  CHECK(s != NULL);
  if (!s)
    return NULL;
  cell(s, "let q (x : u32) : u32 requires x < 1000 = mid x 2 x + total",
       PIA_REFUSED);
  cell(s, "let q (x : u32) : u32 requires x < 1000 = mid x 2 x", PIA_INSTALLED);
  fn q = exported(s, "let q (x : u32) : u32 requires x < 1000");
  CHECK(q && q(21) == 42);
  pia_session_free(s);
  return NULL;
}

int main(void) {
  pia_session *s = pia_session_new(NULL), *t = NULL;
  /* The thread sanitizer makes proofs many times slower. */
  pia_session_set_limit(s, PIA_LIMIT_DEADLINE_MS, 0);
  uint64_t work = cell(s, mid, PIA_INSTALLED);
  CHECK(work > 0);
  cell(s, "let total : mutable u32 = 0", PIA_INSTALLED);
  cell(s,
       "let step (n : u32) : u32 = "
       "total <- (if total < 4000000 && n < 10 then total + n else 0); "
       "total",
       PIA_INSTALLED);
  fn step = exported(s, "let step (n : u32) : u32");
  if (!step)
    return 1;
  step(5);

  /* The definitions come proved, and the states with their values. */
  CHECK(pia_session_fork(s, &t) == PIA_INSTALLED);
  if (!t)
    return 1;
  CHECK(cell(t, "let one : u8 = 1", PIA_INSTALLED) == 0);
  cell(t, "let mid : u8 = 1", PIA_REFUSED); /* it is there already */
  fn other = exported(t, "let step (n : u32) : u32");
  if (!other)
    return 1;
  CHECK(other(1) == 6 && step(2) == 7 && other(1) == 7);
  /* An export of the parent does not hold the fork. */
  cell(t, "let sum (n : u32) : u32 = n", PIA_INSTALLED);
  exported(s, "let mid (a : u32) (b : u32) (c : u32) : u32 "
              "requires a < 1000 && b < 1000 && c < 1000 "
              "ensures result <= 1000000");
  cell(s, "redef let mid (a : u32) (b : u32) (c : u32) : u32 = 2000000",
       PIA_REFUSED);
  cell(t, "redef let mid (a : u32) (b : u32) (c : u32) : u32 = 2000000",
       PIA_INSTALLED);
  /* Nor do they share names, limits, or an end. */
  cell(s, "let one : u8 = 1", PIA_INSTALLED);
  CHECK(pia_session_set_limit(t, PIA_LIMIT_NODES, 5) == PIA_INSTALLED);
  cell(t, "let two : u8 = 2", PIA_OVER_LIMIT);
  cell(s, "let two : u8 = 2", PIA_INSTALLED);

  pthread_t threads[4];
  for (int i = 0; i < 4; ++i)
    pthread_create(&threads[i], NULL, query, s);
  for (int i = 0; i < 4; ++i)
    pthread_join(threads[i], NULL);

  pia_session_free(s);
  CHECK(other(1) == 8);
  pia_session_free(t);
  CHECK(pia_session_fork(NULL, &t) == PIA_INVALID && t == NULL);
  if (failures == 0)
    puts("ok");
  return failures != 0;
}
