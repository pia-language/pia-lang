// Stack.cpp's switch, alone: does it get there and back, how deep, and what
// do nested runs and signals do?
#include <cstdio>
#include <cstring>
#include <functional>
#include <thread>
namespace llvm { template <class T> using function_ref = std::function<T>; }
#define LLVM_ADT_STLFUNCTIONALEXTRAS_H
#include "Stack.cpp"
static int deep(int n) {
  volatile char b[4096];
  memset((void *)b, n, sizeof b);
  return n == 0 ? b[7] : deep(n - 1) + b[9] * 0;
}
int main() {
  printf("sizeof ucontext %zu\n", sizeof(ucontext_t)); fflush(stdout);
  for (size_t mb : {8, 64, 256, 1024}) {
    pia::embed::Stack s(mb << 20);
    printf("%zu MB valid %d\n", mb, s.valid()); fflush(stdout);
    int x = 0;
    s.run([&] { x = 1; });
    printf("  ran %d\n", x); fflush(stdout);
    s.run([&] { x = deep(int((mb << 20) / 4096 / 2)); });
    printf("  deep %d\n", x); fflush(stdout);
    s.run([&] { printf("  %f\n", 1.5); fflush(stdout); });
  }
  std::thread([] { pia::embed::Stack s(64 << 20); int x = 0;
    s.run([&] { x = deep(4000); }); printf("thread ok\n"); }).join();
}
