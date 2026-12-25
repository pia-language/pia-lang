// Runs Inputs/coro_switch_run.pia (ADR 0119, section 5): a chain of stacks that
// switch from each to the next, each with its own pattern in every register a
// call must keep, and its own rounding mode, checked after every switch back.

#include <execinfo.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { kStacks = 4, kRounds = 1000, kWords = 8192 };

void new_stack(uint64_t *c, size_t cn, uint64_t *stack, size_t n,
               uint64_t which);
void go(uint64_t *from, size_t fn, const uint64_t *to, size_t tn);

// Loads the registers a call must keep from `in`, calls `go`, and stores
// them in `out`.
void go_with(uint64_t *from, const uint64_t *to, const uint64_t *in,
             uint64_t *out);

#if defined(__x86_64__)
enum { kKept = 6 };
__asm__(".text\n.globl go_with\n.type go_with, @function\ngo_with:\n"
        "push %rbx\npush %rbp\npush %r12\npush %r13\npush %r14\npush %r15\n"
        "push %rcx\n" // `out`, which leaves rsp aligned for the call
        "mov (%rdx), %rbx\nmov 8(%rdx), %rbp\nmov 16(%rdx), %r12\n"
        "mov 24(%rdx), %r13\nmov 32(%rdx), %r14\nmov 40(%rdx), %r15\n"
        "mov %rsi, %rdx\nmov $8, %esi\nmov $8, %ecx\ncall go\n"
        "pop %rcx\n"
        "mov %rbx, (%rcx)\nmov %rbp, 8(%rcx)\nmov %r12, 16(%rcx)\n"
        "mov %r13, 24(%rcx)\nmov %r14, 32(%rcx)\nmov %r15, 40(%rcx)\n"
        "pop %r15\npop %r14\npop %r13\npop %r12\npop %rbp\npop %rbx\nret\n"
        ".size go_with, .-go_with\n"
        ".section .note.GNU-stack,\"\",@progbits\n.text\n");
// The rounding mode is bits 13 and 14 of mxcsr.
static void set_mode(uint64_t m) {
  uint32_t v = 0x1f80 | (uint32_t)(m << 13);
  __asm__ volatile("ldmxcsr %0" : : "m"(v));
}
static uint64_t get_mode(void) {
  uint32_t v;
  __asm__ volatile("stmxcsr %0" : "=m"(v));
  return (v >> 13) & 3;
}
#elif defined(__aarch64__)
enum { kKept = 19 };
#if defined(__APPLE__)
#define SYM(s) "_" s
#else
#define SYM(s) s
#endif
__asm__(".text\n.globl " SYM("go_with") "\n.p2align 2\n" SYM(
    "go_with") ":\n"
               "sub sp, sp, #176\n"
               "stp x19, x20, [sp]\nstp x21, x22, [sp, #16]\n"
               "stp x23, x24, [sp, #32]\nstp x25, x26, [sp, #48]\n"
               "stp x27, x28, [sp, #64]\nstp x29, x30, [sp, #80]\n"
               "stp d8, d9, [sp, #96]\nstp d10, d11, [sp, #112]\n"
               "stp d12, d13, [sp, #128]\nstp d14, d15, [sp, #144]\n"
               "str x3, [sp, #160]\n"
               "ldp x19, x20, [x2]\nldp x21, x22, [x2, #16]\n"
               "ldp x23, x24, [x2, #32]\nldp x25, x26, [x2, #48]\n"
               "ldp x27, x28, [x2, #64]\nldr x29, [x2, #80]\n"
               "ldp d8, d9, [x2, #88]\nldp d10, d11, [x2, #104]\n"
               "ldp d12, d13, [x2, #120]\nldp d14, d15, [x2, #136]\n"
               "mov x2, x1\nmov x1, #8\nmov x3, #8\nbl " SYM(
                   "go") "\n"
                         "ldr x3, [sp, #160]\n"
                         "stp x19, x20, [x3]\nstp x21, x22, [x3, #16]\n"
                         "stp x23, x24, [x3, #32]\nstp x25, x26, [x3, #48]\n"
                         "stp x27, x28, [x3, #64]\nstr x29, [x3, #80]\n"
                         "stp d8, d9, [x3, #88]\nstp d10, d11, [x3, #104]\n"
                         "stp d12, d13, [x3, #120]\nstp d14, d15, [x3, #136]\n"
                         "ldp x19, x20, [sp]\nldp x21, x22, [sp, #16]\n"
                         "ldp x23, x24, [sp, #32]\nldp x25, x26, [sp, #48]\n"
                         "ldp x27, x28, [sp, #64]\nldp x29, x30, [sp, #80]\n"
                         "ldp d8, d9, [sp, #96]\nldp d10, d11, [sp, #112]\n"
                         "ldp d12, d13, [sp, #128]\nldp d14, d15, [sp, #144]\n"
                         "add sp, sp, #176\nret\n");
// The rounding mode is bits 22 and 23 of fpcr.
static void set_mode(uint64_t m) {
  __asm__ volatile("msr fpcr, %0" : : "r"(m << 22));
}
static uint64_t get_mode(void) {
  uint64_t v;
  __asm__ volatile("mrs %0, fpcr" : "=r"(v));
  return (v >> 22) & 3;
}
#endif

static uint64_t contexts[kStacks + 1][8]; // the last is main's
static uint64_t stacks[kStacks][kWords];
static int turns[kStacks + 1];

static void fail(const char *what, int who, int round) {
  fprintf(stderr, "stack %d, round %d: %s\n", who, round, what);
  exit(1);
}

// Switches from `who` to the next with a pattern of its own, and checks it
// on the way back.
static void turn(int who, int round) {
  uint64_t in[kKept], out[kKept];
  for (int i = 0; i < kKept; ++i)
    in[i] = 0x9e3779b97f4a7c15u * (uint64_t)(1 + who * 100000 + round * 32 + i);
  memset(out, 0, sizeof out);
  uint64_t mode = (uint64_t)(who + round) & 3;
  set_mode(mode);
  ++turns[who];
  go_with(contexts[who], contexts[(who + 1) % (kStacks + 1)], in, out);
  if (get_mode() != mode)
    fail("the rounding mode changed", who, round);
  set_mode(0);
  if (memcmp(in, out, sizeof in))
    fail("a register changed", who, round);
}

void on_stack(uint64_t which) {
  int who = (int)which;
  uint64_t here[1];
  uintptr_t at = (uintptr_t)here, low = (uintptr_t)stacks[who];
  if (at < low || at >= low + sizeof stacks[who])
    fail("it does not run on its stack", who, 0);
  _Alignas(16) char aligned[16];
  if ((uintptr_t)aligned % 16)
    fail("its stack is misaligned", who, 0);
  // A backtrace ends where the stack starts.
  void *frames[64];
  int n = backtrace(frames, 64);
  if (n < 1 || n > 8)
    fail("its backtrace does not end at its first function", who, n);
  for (int round = 0;; ++round)
    turn(who, round);
}

int main(void) {
  void *warm[4];
  backtrace(warm, 4); // loads what it needs on this stack
  for (int i = 0; i < kStacks; ++i)
    new_stack(contexts[i], 8, stacks[i], kWords, (uint64_t)i);
  for (int round = 0; round < kRounds; ++round)
    turn(kStacks, round);
  for (int i = 0; i <= kStacks; ++i)
    if (turns[i] != kRounds)
      fail("it took a different number of turns", i, turns[i]);
  puts("every stack kept its registers");
  return 0;
}
