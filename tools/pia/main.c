/* pia is all in pia.cpp, which releases carry in lib/libpia (src/embed), so
   that the tool and the library that programs embed are one copy. The name
   is one that libpia exports: those that start with pia_. */
// NOLINTNEXTLINE(readability-identifier-naming)
int pia_tool_main(int argc, char **argv);

int main(int argc, char **argv) { return pia_tool_main(argc, argv); }
