// What the generated part of the timing battery gives timing.c (battery.py).
#ifndef PIA_TOOLS_TIMING_BATTERY_H
#define PIA_TOOLS_TIMING_BATTERY_H

#include <stdint.h>

// Two operands, of which an instruction uses as many bytes as it takes.
typedef struct {
  uint8_t a[64];
  uint8_t b[64];
} __attribute__((aligned(64))) Operands;

typedef struct {
  // What the check of the compiled code calls it: the mnemonic LLVM prints,
  // and then the registers. On x86-64 that is `.z` for 512 bits, `.k` for a
  // mask and nothing for the rest, and on arm64 `.r` for general registers,
  // `.v` for vectors and `.z` for SVE's.
  const char *key;
  // The form that was timed.
  const char *form;
  // The CPU feature it needs, or "".
  const char *needs;
  // Runs it over and over, each time on what is in `o` and after the last.
  void (*run)(const Operands *o);
  // How many times.
  int times;
} Form;

extern const Form kForms[];
extern const int kFormCount;

#endif // PIA_TOOLS_TIMING_BATTERY_H
