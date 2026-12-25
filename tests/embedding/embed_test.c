/* The C interface of an embedded session, from C (src/embed/pia.h). */
#include "embed/pia.h"

#include <dirent.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

static int failures = 0;

#define CHECK(c)                                                               \
  do {                                                                         \
    if (!(c)) {                                                                \
      printf("%s:%d: failed: %s\n", __FILE__, __LINE__, #c);                   \
      ++failures;                                                              \
    }                                                                          \
  } while (0)

/* Submits `text` and checks its status, and that it says `says`. */
static void cell(pia_session *s, const char *text, pia_status want,
                 const char *says) {
  pia_result *r = NULL;
  pia_status got = strncmp(text, "redef ", 6) == 0
                       ? pia_redefine(s, text + 6, strlen(text + 6), &r)
                       : pia_submit(s, text, strlen(text), &r);
  const char *out = pia_result_text(r);
  if (got != want || (says && (!out || !strstr(out, says)))) {
    printf("%s\n  status %d, not %d, or it does not say '%s':\n%s\n", text, got,
           want, says ? says : "", out ? out : "(nothing)");
    ++failures;
  }
  pia_result_free(r);
}

/* True only after a search that takes Z3 far longer than this test does. */
static const char *hard =
    "let hard (a : u64) (b : u64) (c : u64) : bool "
    "requires a > 1 && b > 1 && c > 1 && a < 60000 && b < 60000 && c < 60000 "
    "ensures result = false "
    "= a * a * a + b * b * b = c * c * c";

static void test_statuses(void) {
  pia_session *s = pia_session_new(NULL);
  CHECK(s != NULL);
  cell(s, "let inc (a : u8) : u16 ensures result = a + 1 = a + 1",
       PIA_INSTALLED, "inc : (a : u8) -> u16");
  cell(s, "let bad (a : u8) : u8 = a + 1", PIA_REFUSED, "does not overflow u8");
  cell(s, "let inc (a : u8) : u8 = a", PIA_REFUSED, "already defined");
  cell(s, "redef let inc (a : u8) : u16 ensures result = a + 2 = a + 2",
       PIA_INSTALLED, "inc");
  cell(s, "let two : u16 = inc 0", PIA_INSTALLED, "two : u16");
  cell(s, "inc 1", PIA_REFUSED, "does not run expressions");
  cell(s, ":load /etc/passwd", PIA_INVALID, NULL);
  cell(s, " ", PIA_INVALID, NULL);
  CHECK(pia_forget(s, "inc", NULL) == PIA_REFUSED);
  CHECK(pia_forget(s, "two", NULL) == PIA_INSTALLED);
  CHECK(pia_forget(s, "inc", NULL) == PIA_INSTALLED);
  pia_session_free(s);
  CHECK(pia_submit(NULL, "", 0, NULL) == PIA_INVALID);
  CHECK(pia_api_version() == PIA_API_VERSION);
}

static void test_evaluate(void) {
  pia_options *o = pia_options_new();
  pia_options_set_evaluate(o, 1);
  pia_session *s = pia_session_new(o);
  pia_options_free(o);
  cell(s, "let twice (a : u8) : u16 = a + a", PIA_INSTALLED, NULL);
  pia_result *r = NULL;
  CHECK(pia_submit(s, "twice 21", 8, &r) == PIA_INSTALLED);
  CHECK(r && strstr(pia_result_json(r), "\"value\":\"42\""));
  CHECK(pia_result_nodes(r) > 0 && pia_result_ms(r) > 0);
  pia_result_free(r);
  pia_session_free(s);
}

/* Each limit ends the cell, says which it was, and leaves the session as it
 * was: the next cell is fine. */
static void test_limit(pia_limit limit, uint64_t value, const char *text,
                       const char *says) {
  pia_options *o = pia_options_new();
  CHECK(pia_options_set_limit(o, PIA_LIMIT_WORK, 0) == PIA_INSTALLED);
  CHECK(pia_options_set_limit(o, limit, value) == PIA_INSTALLED);
  pia_session *s = pia_session_new(o);
  pia_options_free(o);
  cell(s, text, PIA_OVER_LIMIT, says);
  cell(s, "let small (a : u8) (b : u8) : u8 requires a <= b = b - a",
       PIA_INSTALLED, "small");
  pia_session_free(s);
}

static void *cancel_soon(void *s) {
  usleep(400 * 1000);
  /* While a thread is in the session, another gets no further. */
  CHECK(pia_submit(s, "let x : u8 = 1", 14, NULL) == PIA_BUSY);
  pia_cancel(s);
  return NULL;
}

static void test_cancel(void) {
  pia_options *o = pia_options_new();
  pia_options_set_limit(o, PIA_LIMIT_WORK, 0);
  pia_session *s = pia_session_new(o);
  pia_options_free(o);
  pthread_t t;
  pthread_create(&t, NULL, cancel_soon, s);
  cell(s, hard, PIA_CANCELLED, "cancelled");
  pthread_join(t, NULL);
  pia_cancel(s); /* no cell in progress: nothing to end */
  cell(s, "let x : u8 = 1", PIA_INSTALLED, "x : u8");
  pia_session_free(s);
}

/* The same cell takes the same work, whatever ran before it. */
static void test_work_repeats(void) {
  const char *text = "let mid (a : u32) (b : u32) (c : u32) : u32 "
                     "requires a < 1000 && b < 1000 && c < 1000 "
                     "ensures result <= 1000000 = (a * b + b * c) / 2";
  uint64_t work[2];
  for (int i = 0; i < 2; ++i) {
    pia_session *s = pia_session_new(NULL);
    pia_result *r = NULL;
    CHECK(pia_submit(s, text, strlen(text), &r) == PIA_INSTALLED);
    work[i] = pia_result_work(r);
    pia_result_free(r);
    pia_session_free(s);
  }
  CHECK(work[0] == work[1] && work[0] > 0);
}

static int threads(void) {
  int n = 0;
  DIR *d = opendir("/proc/self/task");
  if (!d)
    return 1; /* not Linux */
  for (struct dirent *e; (e = readdir(d));)
    n += e->d_name[0] != '.';
  closedir(d);
  return n;
}

/* A host's thread, with the small stack macOS gives one. */
static void *small_stack(void *unused) {
  (void)unused;
  char text[40000] = "let long (a : u8) : bool = a = 0";
  size_t n = strlen(text);
  while (n < sizeof text - 20)
    n += (size_t)sprintf(text + n, " || a = %d", (int)(n % 200));
  pia_session *s = pia_session_new(NULL);
  pia_result *r = NULL;
  CHECK(pia_submit(s, text, n, &r) == PIA_INSTALLED);
  pia_result_free(r);
  pia_session_free(s);
  return NULL;
}

int main(void) {
  int before = threads();
  test_statuses();
  test_evaluate();
  test_limit(PIA_LIMIT_NODES, 60,
             "let f (a : bool) : bool = a && a && a && a && a && a && a && a "
             "&& a && a && a && a && a && a && a && a && a && a && a && a && a "
             "&& a && a && a && a && a && a && a && a && a && a && a && a && a",
             "program size");
  test_limit(PIA_LIMIT_DEADLINE_MS, 300, hard, "limit on time, 300 ms");
  test_limit(PIA_LIMIT_WORK, 200000, hard, "limit on proof work, 200000");
  test_limit(PIA_LIMIT_SOLVER_MEMORY, 8u << 20, hard, "solver memory");
  test_work_repeats();
  CHECK(threads() == before); /* the library started none */
  test_cancel();
  pthread_attr_t attr;
  pthread_attr_init(&attr);
  pthread_attr_setstacksize(&attr, 512 * 1024);
  pthread_t t;
  pthread_create(&t, &attr, small_stack, NULL);
  pthread_join(t, NULL);
  if (failures == 0)
    puts("ok");
  return failures != 0;
}
