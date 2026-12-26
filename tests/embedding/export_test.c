/* Functions of a session that C calls (ADR 0139, section 4). */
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

static void expect(int line, const char *text, pia_status got, pia_status want,
                   const char *says, pia_result *r) {
  const char *out = pia_result_text(r);
  if (got != want || (says && (!out || !strstr(out, says)))) {
    printf("line %d: %s\n  status %d, not %d, or it does not say '%s':\n%s\n",
           line, text, got, want, says ? says : "", out ? out : "(nothing)");
    ++failures;
  }
  pia_result_free(r);
}

static void cell_at(int line, pia_session *s, const char *text, pia_status want,
                    const char *says) {
  pia_result *r = NULL;
  pia_status got = strncmp(text, "redef ", 6) == 0
                       ? pia_redefine(s, text + 6, strlen(text + 6), &r)
                       : pia_submit(s, text, strlen(text), &r);
  expect(line, text, got, want, says, r);
}
#define cell(s, text, want, says) cell_at(__LINE__, s, text, want, says)

static pia_function export_at(int line, pia_session *s, const char *text,
                              pia_status want, const char *says) {
  pia_result *r = NULL;
  pia_function f = NULL;
  pia_status got = pia_export(s, text, strlen(text), &f, &r);
  expect(line, text, got, want, says, r);
  CHECK((f != NULL) == (want == PIA_INSTALLED));
  return f;
}
#define exported(s, text, want, says) export_at(__LINE__, s, text, want, says)

typedef uint8_t (*u8_fn)(uint8_t);
typedef int8_t (*i8_fn)(int8_t);
typedef uint32_t (*sum_fn)(const uint8_t *, uint64_t);
typedef void (*fill_fn)(uint8_t *, uint64_t, uint8_t);
struct pair {
  uint8_t lo;
  uint32_t hi;
};
typedef void (*pair_fn)(uint8_t, struct pair *);

/* A call runs the newest definition, which still meets the contract. */
static void test_contract(void) {
  pia_session *s = pia_session_new(NULL);
  cell(s, "let half (x : u8) : u8 ensures result = x / 2 = x / 2",
       PIA_INSTALLED, NULL);
  exported(s, "let half (x : u8) : u8 ensures result > 0", PIA_REFUSED,
           "failed");
  exported(s, "let half (x : u16) : u8", PIA_REFUSED, NULL);
  exported(s, "let quarter (x : u8) : u8", PIA_REFUSED, "quarter");
  exported(s, "let half (x : u8) : u8 = x let more (x : u8) : u8", PIA_REFUSED,
           NULL);
  exported(s, "half", PIA_REFUSED, NULL);
  u8_fn half = (u8_fn)exported(s, "let half (x : u8) : u8 ensures result <= x",
                               PIA_INSTALLED, "exported half");
  if (!half)
    return;
  CHECK(half(200) == 100);
  /* The old contract is not the host's, so the new body need not meet it. */
  cell(s, "redef let half (x : u8) : u8 ensures result = x / 4 = x / 4",
       PIA_INSTALLED, NULL);
  CHECK(half(200) == 50);
  cell(s, "redef let half (x : u8) : u8 = 7", PIA_REFUSED, "failed");
  cell(s, "redef let half (x : u8) : u16 = 300", PIA_REFUSED, "failed");
  cell(s, "redef let half (x : bool) : u8 = 0", PIA_REFUSED,
       "half as exported");
  CHECK(pia_forget(s, "half", NULL) == PIA_REFUSED);
  CHECK(half(200) == 50);
  /* What it calls changes under it too. */
  cell(s, "let third (x : u8) : u8 ensures result <= x = x / 3", PIA_INSTALLED,
       NULL);
  cell(s, "redef let half (x : u8) : u8 ensures result <= x = third x",
       PIA_INSTALLED, NULL);
  CHECK(half(200) == 66);
  cell(s, "redef let third (x : u8) : u8 ensures result <= x = x / 5",
       PIA_INSTALLED, NULL);
  CHECK(half(200) == 40);
  CHECK(pia_release(s, (pia_function)half) == PIA_INSTALLED);
  CHECK(pia_release(s, (pia_function)half) == PIA_INVALID);
  cell(s, "redef let half (x : u8) : u8 = 7", PIA_INSTALLED, NULL);
  CHECK(pia_forget(s, "half", NULL) == PIA_INSTALLED);
  pia_session_free(s);
}

/* The words of an exported contract keep their meaning. */
static void test_meaning(void) {
  pia_session *s = pia_session_new(NULL);
  cell(s, "let spec most : (x : u8) -> u8 = x", PIA_REFUSED, NULL);
  cell(s, "let spec small (x : u8) : bool = x < 10", PIA_INSTALLED, NULL);
  cell(s, "let level = u8 where v <= 100", PIA_REFUSED, NULL);
  cell(s, "let level = type { v : u8 where v <= 100 }", PIA_INSTALLED, NULL);
  cell(s,
       "let get (l : level) : u8 ensures small result = "
       "if l.v < 10 then l.v else 9",
       PIA_INSTALLED, NULL);
  u8_fn get = (u8_fn)exported(
      s, "let get (l : level) : u8 ensures small result", PIA_INSTALLED, NULL);
  if (!get)
    return;
  CHECK(get(4) == 4 && get(100) == 9);
  cell(s, "redef let spec small (x : u8) : bool = x < 20", PIA_REFUSED,
       "the host relies on 'small'");
  cell(s, "redef let level = type { v : u8 where v <= 50 }", PIA_REFUSED,
       "the host relies on 'level'");
  CHECK(pia_release(s, (pia_function)get) == PIA_INSTALLED);
  cell(s, "redef let level = type { v : u8 where v <= 50 }", PIA_INSTALLED,
       NULL);
  pia_session_free(s);
}

static void test_signatures(void) {
  pia_session *s = pia_session_new(NULL);
  cell(s, "let neg (x : i8) : i8 requires x > -128 = 0 - x", PIA_INSTALLED,
       NULL);
  i8_fn neg = (i8_fn)exported(s, "let neg (x : i8) : i8 requires x > -128",
                              PIA_INSTALLED, NULL);
  CHECK(neg && neg(5) == -5 && neg(-127) == 127);
  cell(s,
       "let first (xs : [u8]) : u32 = "
       "if len xs > 0 then xs.[0] + len xs % 7 else 0",
       PIA_INSTALLED, NULL);
  sum_fn first =
      (sum_fn)exported(s, "let first (xs : [u8]) : u32", PIA_INSTALLED, NULL);
  uint8_t bytes[9] = {200, 1, 2};
  CHECK(first && first(bytes, 9) == 202 && first(bytes, 0) == 0);
  cell(s,
       "let fill (b : out mutable [u8]) (v : u8) : unit = "
       "for i in 0 .. len b do b.[i] <- v done",
       PIA_INSTALLED, NULL);
  fill_fn fill =
      (fill_fn)exported(s, "let fill (b : out mutable [u8]) (v : u8) : unit",
                        PIA_INSTALLED, NULL);
  if (fill)
    fill(bytes, 8, 42);
  CHECK(bytes[0] == 42 && bytes[7] == 42 && bytes[8] == 0);
  cell(s,
       "let pair = type { lo : u8; hi : u32 }\n"
       "let both (x : u8) : pair ensures result.lo = x = "
       "{ lo = x; hi = 70000 }",
       PIA_INSTALLED, NULL);
  pair_fn both = (pair_fn)exported(
      s, "let both (x : u8) : pair ensures result.lo = x", PIA_INSTALLED, NULL);
  struct pair p = {0, 0};
  if (both)
    both(9, &p);
  CHECK(p.lo == 9 && p.hi == 70000);
  pia_session_free(s);
}

struct hammer {
  u8_fn f;
  atomic_int stop, calls;
};

/* `whole` adds two functions that change together, so an odd sum would be
 * half of one version and half of another. */
static void *call_whole(void *arg) {
  struct hammer *h = arg;
  while (!h->stop) {
    uint8_t v = h->f(1);
    if (v % 2 || v == 0)
      ++failures;
    ++h->calls;
  }
  return NULL;
}

static void test_calls_while_it_changes(void) {
  pia_session *s = pia_session_new(NULL);
  cell(s,
       "let a (x : u8) : u8 ensures result <= 100 = 1\n"
       "let b (x : u8) : u8 ensures result <= 100 = 1\n"
       "let whole (x : u8) : u8 = a x + b x",
       PIA_INSTALLED, NULL);
  struct hammer h = {0};
  h.f = (u8_fn)exported(s, "let whole (x : u8) : u8", PIA_INSTALLED, NULL);
  if (!h.f)
    return;
  pthread_t t[3];
  for (int i = 0; i < 3; ++i)
    pthread_create(&t[i], NULL, call_whole, &h);
  /* More versions than there is room for at once: the old ones are freed. */
  for (int i = 2; i < 300 && !failures; ++i) {
    char text[200];
    int n = i % 90 + 1;
    snprintf(text, sizeof text,
             "redef let a (x : u8) : u8 ensures result <= 100 = %d\n"
             "let b (x : u8) : u8 ensures result <= 100 = %d",
             n, n);
    cell(s, text, PIA_INSTALLED, NULL);
    CHECK(h.f(1) == 2 * n);
  }
  h.stop = 1;
  for (int i = 0; i < 3; ++i)
    pthread_join(t[i], NULL);
  CHECK(h.calls > 0);
  pia_session_free(s);
}

typedef uint32_t (*next_fn)(uint32_t);
struct counter {
  next_fn next;
  atomic_int stop;
  uint32_t calls;
};

static void *count(void *arg) {
  struct counter *c = arg;
  while (!c->stop) {
    c->next(1);
    ++c->calls;
  }
  return NULL;
}

/* A state is one thread's at a time, so no step is lost, whoever calls and
 * whatever changes meanwhile. */
static void test_state(void) {
  pia_session *s = pia_session_new(NULL);
  cell(s, "let total : mutable u32 = 0", PIA_INSTALLED, NULL);
  cell(s,
       "let step (n : u32) : u32 = "
       "total <- (if total < 4000000000 && n < 10 then total + n else 0); "
       "total",
       PIA_INSTALLED, NULL);
  cell(s, "let read () : u32 = total", PIA_INSTALLED, NULL);
  struct counter c[2] = {{0}, {0}};
  c[0].next = c[1].next =
      (next_fn)exported(s, "let step (n : u32) : u32", PIA_INSTALLED, NULL);
  uint32_t (*get)(void) =
      (uint32_t(*)(void))exported(s, "let read () : u32", PIA_INSTALLED, NULL);
  if (!c[0].next || !get)
    return;
  pthread_t t[2];
  for (int i = 0; i < 2; ++i)
    pthread_create(&t[i], NULL, count, &c[i]);
  for (int i = 0; i < 20; ++i) {
    char text[250];
    snprintf(text, sizeof text,
             "redef let step (n : u32) : u32 = let k : u32 = %d in "
             "total <- (if total < 4000000000 && n < 10 then total + n else k);"
             " total",
             i);
    cell(s, text, PIA_INSTALLED, NULL);
  }
  c[0].stop = c[1].stop = 1;
  for (int i = 0; i < 2; ++i)
    pthread_join(t[i], NULL);
  CHECK(get() == c[0].calls + c[1].calls && get() > 0);
  cell(s, "redef let total : mutable u32 = 5", PIA_INSTALLED, NULL);
  CHECK(get() == 5);
  pia_session_free(s);
}

typedef uint64_t (*spin_fn)(uint64_t);
struct spin {
  spin_fn f;
  atomic_int started;
  uint64_t got;
};

static void *spin(void *arg) {
  struct spin *p = arg;
  p->started = 1;
  p->got = p->f(400000000);
  return NULL;
}

/* A call that has started ends in the definition it started in, whose code
 * stays until then. */
static void test_long_call(void) {
  const char *body = "let long (n : u64) : u64 = let x : mutable u64 = %d in "
                     "for i in 0 .. n do x <- (x ^ i) & 4095 ; "
                     "x <- (x * 5) & 4095 done; x";
  char text[250];
  pia_session *s = pia_session_new(NULL);
  snprintf(text, sizeof text, body, 1);
  cell(s, text, PIA_INSTALLED, NULL);
  struct spin p = {0};
  p.f = (spin_fn)exported(s, "let long (n : u64) : u64", PIA_INSTALLED, NULL);
  if (!p.f)
    return;
  pthread_t t;
  pthread_create(&t, NULL, spin, &p);
  while (!p.started)
    ;
  for (volatile int i = 0; i < 1000000; ++i)
    ;
  CHECK(pia_release(s, (pia_function)p.f) == PIA_BUSY);
  cell(s, "redef let long (n : u64) : u64 = 77", PIA_INSTALLED, NULL);
  cell(s, "redef let long (n : u64) : u64 = 78", PIA_INSTALLED, NULL);
  CHECK(p.f(1) == 78);
  pthread_join(t, NULL);
  CHECK(p.got < 4096 && p.got != 77);
  CHECK(pia_release(s, (pia_function)p.f) == PIA_INSTALLED);
  pia_session_free(s);
}

/* Exports that `spread`, called from two threads while the session changes
   and frees the code they ran before. */
static void *spread_calls(void *fill) {
  uint8_t bytes[64];
  for (int i = 0; i < 2000; ++i) {
    memset(bytes, 0, sizeof bytes);
    ((fill_fn)fill)(bytes, sizeof bytes, 5);
    for (size_t k = 0; k < sizeof bytes; ++k)
      CHECK(bytes[k] == 5);
  }
  return NULL;
}

static void test_spread(void) {
  pia_session *s = pia_session_new(NULL);
  cell(s,
       "let fill (dst : out mutable [u8]) (v : u8) : unit\n"
       "= spread i in 0 .. len dst do dst.[i] <- v done",
       PIA_INSTALLED, NULL);
  void *fill =
      (void *)exported(s, "let fill (dst : out mutable [u8]) (v : u8) : unit",
                       PIA_INSTALLED, "exported fill");
  if (!fill) {
    pia_session_free(s);
    return;
  }
  pthread_t threads[2];
  for (int i = 0; i < 2; ++i)
    CHECK(pthread_create(&threads[i], NULL, spread_calls, fill) == 0);
  for (int i = 0; i < 6; ++i)
    cell(s,
         i % 2 ? "redef let fill (dst : out mutable [u8]) (v : u8) : unit\n"
                 "= spread i in 0 .. len dst do dst.[i] <- v done"
               : "redef let fill (dst : out mutable [u8]) (v : u8) : unit\n"
                 "= spread k in 0 .. len dst do dst.[k] <- v + 0 done",
         PIA_INSTALLED, NULL);
  for (int i = 0; i < 2; ++i)
    pthread_join(threads[i], NULL);
  pia_session_free(s);
}

int main(void) {
  test_contract();
  test_meaning();
  test_signatures();
  test_calls_while_it_changes();
  test_state();
  test_long_call();
  test_spread();
  CHECK(pia_export(NULL, "", 0, NULL, NULL) == PIA_INVALID);
  if (failures == 0)
    puts("ok");
  return failures != 0;
}
