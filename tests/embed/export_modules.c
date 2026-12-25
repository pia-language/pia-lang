/* Exports that use a compiled module and a static (ADR 0139, section 4),
 * which export_modules_test.py compiles:
 *
 *     export_modules interface-dir object
 */
#include "embed/pia.h"

#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <string.h>

typedef uint32_t (*count_fn)(uint8_t);

static int submit(pia_session *s, int redefine, const char *text) {
  pia_result *r = NULL;
  pia_status got = redefine ? pia_redefine(s, text, strlen(text), &r)
                            : pia_submit(s, text, strlen(text), &r);
  if (got != PIA_INSTALLED)
    printf("%s\n%s\n", text, pia_result_text(r));
  pia_result_free(r);
  return got != PIA_INSTALLED;
}

static count_fn export(pia_session *s, const char *text) {
  pia_function f = NULL;
  pia_result *r = NULL;
  if (pia_export(s, text, strlen(text), &f, &r) != PIA_INSTALLED)
    printf("%s\n%s\n", text, pia_result_text(r));
  pia_result_free(r);
  return (count_fn)f;
}

static void *forty(void *f) {
  for (int i = 0; i < 40; ++i)
    ((count_fn)f)(1);
  return NULL;
}

int main(int argc, char **argv) {
  if (argc != 3)
    return 2;
  pia_options *o = pia_options_new();
  pia_options_add_interface_path(o, argv[1]);
  pia_options_add_module(o, argv[2]);
  pia_session *s = pia_session_new(o);
  pia_options_free(o);
  int bad = submit(s, 0, "import Demo.Tally.Tallies as T");
  bad += submit(s, 0, "let level = type { v : u8 where v <= 100 }");
  bad += submit(s, 0, "let bump (x : u8) : u32 = T.tick x");
  bad += submit(s, 0, "let seen (x : u8) : u32 = T.count8 x");
  bad += submit(s, 0,
                "let raise (x : u8) : u32 = "
                "let l : level = { v = if x < 9 then x else 9 } in T.tick l");
  count_fn bump = export(s, "let bump (x : u8) : u32");
  count_fn seen = export(s, "let seen (x : u8) : u32");
  count_fn raise = export(s, "let raise (x : u8) : u32");
  if (bad || !bump || !seen || !raise)
    return 1;
  /* The module and the session's own code share one count, whichever thread
   * calls, and a new version goes on with it. */
  pthread_t t[2];
  for (int i = 0; i < 2; ++i)
    pthread_create(&t[i], NULL, forty, (void *)bump);
  bad += submit(s, 1, "let bump (x : u8) : u32 = let a : u8 = x in T.tick a");
  for (int i = 0; i < 2; ++i)
    pthread_join(t[i], NULL);
  if (seen(1) != 80 || bump(1) != 81 || seen(1) != 81) {
    printf("the count is %u\n", seen(1));
    ++bad;
  }
  /* The static of a type starts again with the type. */
  if (raise(1) != 1 || raise(1) != 2)
    ++bad;
  bad += submit(s, 1, "let level = type { v : u8 where v <= 50 }");
  if (raise(1) != 1 || seen(1) != 81) {
    printf("after the type changed: %u, %u\n", raise(1), seen(1));
    ++bad;
  }
  /* A fork has the module to itself. */
  pia_session *u = NULL;
  pia_session_fork(s, &u);
  count_fn own = u ? export(u, "let bump (x : u8) : u32") : NULL;
  if (!own || own(1) != 1 || bump(1) != 82 || own(1) != 2) {
    puts("the fork's count is not its own");
    ++bad;
  }
  pia_session_free(u);
  pia_session_free(s);
  if (!bad)
    puts("ok");
  return bad != 0;
}
