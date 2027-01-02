/* The functions of the C++ library that BoringSSL's objects call, for programs
   that link libpia_tls.a with plain `cc` on Linux, where a machine with a C
   compiler may have no C++ library to link with. Each is weak, so a program
   that has the C++ library may use its own.

   They are defined by the names they have in an object, so that this file
   does not replace a function of the C++ library for its own compiler. */
#include <cstddef>
#include <cstdlib>

/* operator delete(void *), for BoringSSL's own types. They come from its
   allocator and go back to it, so these are only in tables of virtual
   functions. */
__attribute__((weak)) void tlsDelete(void *object) __asm__("_ZdlPv");
void tlsDelete(void *object) { std::free(object); }

/* operator delete(void *, std::size_t). */
__attribute__((weak)) void tlsDeleteSized(void *object,
                                          std::size_t size) __asm__("_ZdlPvm");
void tlsDeleteSized(void *object, std::size_t /*size*/) { std::free(object); }

/* What std::string_view does with a position past its end. BoringSSL is built
   without exceptions, so there it ends the program too. */
__attribute__((weak, noreturn)) void
tlsOutOfRange(const char *format,
              ...) __asm__("_ZSt24__throw_out_of_range_fmtPKcz");
void tlsOutOfRange(const char * /*format*/, ...) { std::abort(); }
