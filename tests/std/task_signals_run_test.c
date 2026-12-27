// Runs Inputs/task_signals_run.pia (#986, ADR 0119, section 6): tasks of
// Pia.Task.Crew and of Pia.Task.Fibre are sent a signal while they run. Its
// handler uses more stack than a task has, so it has to run on another, which
// the thread has only for as long as tasks run there, unless it had one.

#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

uint32_t crew_poked(uint32_t n);
uint32_t fibres_poked(uint32_t n);

static _Thread_local volatile uint32_t handled;
static char *volatile own;
static size_t own_size;

static void handler(int signal) {
  (void)signal;
  volatile char big[40000];
  for (size_t i = 0; i < sizeof big; i += 512)
    big[i] = (char)i;
  stack_t now;
  if (sigaltstack(NULL, &now) == 0 && (now.ss_flags & SS_ONSTACK))
    handled = handled + 1 + (uint32_t)big[0];
}

uint32_t poke(void) {
  handled = 0;
  raise(SIGUSR1);
  return handled;
}

static int failed;

static void check(const char *what, uint32_t got, uint32_t want) {
  if (got == want)
    return;
  printf("%s: got %u, want %u\n", what, got, want);
  failed = 1;
}

static uint32_t has_one(void) {
  stack_t now;
  return sigaltstack(NULL, &now) == 0 && !(now.ss_flags & SS_DISABLE);
}

int main(void) {
  struct sigaction act;
  memset(&act, 0, sizeof act);
  act.sa_handler = handler;
  act.sa_flags = SA_ONSTACK;
  sigaction(SIGUSR1, &act, NULL);

  // Sanitizers and test runners may have given this thread one.
  stack_t none = {.ss_flags = SS_DISABLE, .ss_size = 65536};
  sigaltstack(&none, NULL);
  check("a crew", crew_poked(1000), 2000);
  check("a stack left by the crew", has_one(), 0);
  check("green threads", fibres_poked(1000), 1000);
  check("a stack left by them", has_one(), 0);

  own_size = 65536;
  own = malloc(own_size);
  stack_t mine = {.ss_sp = own, .ss_size = own_size};
  sigaltstack(&mine, NULL);
  check("a crew where a thread has one", crew_poked(1000), 2000);
  check("green threads where it has one", fibres_poked(1000), 1000);
  stack_t now;
  sigaltstack(NULL, &now);
  check("the thread keeps its own", now.ss_sp == own, 1);
  sigaltstack(&none, NULL);
  free(own);
  return failed;
}
