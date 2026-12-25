// A program that embeds a Pia session with what a release ships: a proved
// cell, one that does not prove, and a call of the first one's function.
#include "embed/pia.h"

#include <stdio.h>
#include <string.h>

static pia_status submit(pia_session *s, const char *cell) {
  pia_result *r = NULL;
  pia_status status = pia_submit(s, cell, strlen(cell), &r);
  fputs(pia_result_text(r), stdout);
  pia_result_free(r);
  return status;
}

int main(void) {
  pia_session *s = pia_session_new(NULL);
  if (submit(s, "let sum (a : u8) (b : u8) : u16\n"
                "  ensures result = a + b\n= a + b\n") != PIA_INSTALLED)
    return 1;
  if (submit(s, "let bad (a : u8) : u8\n  ensures result > a\n= a\n") ==
      PIA_INSTALLED)
    return 2;
  pia_function f = NULL;
  const char *declaration = "let sum (a : u8) (b : u8) : u16\n"
                            "  ensures result = a + b\n";
  if (pia_export(s, declaration, strlen(declaration), &f, NULL) !=
      PIA_INSTALLED)
    return 3;
  unsigned three = ((uint16_t(*)(uint8_t, uint8_t))f)(1, 2);
  pia_release(s, f);
  pia_session_free(s);
  return three == 3 ? 0 : 4;
}
