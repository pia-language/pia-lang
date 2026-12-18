// The C entry point of the Pia count-words: countwords.pia reads stdin,
// counts and prints; this only hands its status to the system.

#include <stdint.h>

int32_t cw_main(int32_t u);

int main(void) { return cw_main(0); }
