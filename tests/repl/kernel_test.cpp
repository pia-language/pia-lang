// The asynchronous Kernel over a Session (docs/repl.md, "The session API").

#include "repl/Kernel.h"

#include <atomic>
#include <chrono>
#include <string>
#include <thread>
#include <vector>

#include "syntax/Compilation.h"
#include "gtest/gtest.h"

namespace pia::repl {
namespace {

using namespace std::chrono_literals;

TEST(Kernel, RunsJobsInOrderAndKeepsResults) {
  Kernel k;
  uint64_t a = k.submit("let sum (a : u8) (b : u8) : u16 = a + b");
  uint64_t b = k.submit("sum 2 3");
  EXPECT_EQ(a, 1u);
  EXPECT_EQ(b, 2u);
  Kernel::Status s = k.poll(b, 60s);
  ASSERT_EQ(s.state, Kernel::State::Done);
  ASSERT_TRUE(s.result);
  EXPECT_TRUE(s.result->ok);
  ASSERT_FALSE(s.result->events.empty());
  EXPECT_EQ(s.result->events.back().kind, Event::Kind::Value);
  EXPECT_EQ(s.result->events.back().value, "5");
  // The first job finished before the second started, and is still there.
  Kernel::Status first = k.poll(a);
  EXPECT_EQ(first.state, Kernel::State::Done);
  EXPECT_EQ(k.pending(), 0u);
}

TEST(Kernel, UnknownJobs) {
  Kernel k;
  EXPECT_EQ(k.poll(0).state, Kernel::State::Unknown);
  EXPECT_EQ(k.poll(7).state, Kernel::State::Unknown);
}

TEST(Kernel, PollWithoutWaiting) {
  Kernel k;
  uint64_t j = k.submit("let x : u8 = 1");
  Kernel::Status s = k.poll(j);
  EXPECT_NE(s.state, Kernel::State::Unknown);
  EXPECT_EQ(k.poll(j, 60s).state, Kernel::State::Done);
}

TEST(Compilation, ScopesKeepTheirNotesApart) {
  using syntax::Compilation;
  using syntax::CompilationScope;
  struct Names {
    std::vector<int> all;
  };
  auto here = []() -> std::vector<int> & {
    return Compilation::current().notes<Names>().all;
  };
  here().push_back(1);
  Compilation a, b;
  {
    CompilationScope inA(a);
    EXPECT_TRUE(here().empty());
    here() = {2, 3};
    {
      CompilationScope inB(b);
      EXPECT_TRUE(here().empty());
    }
    EXPECT_EQ(here().size(), 2u);
  }
  EXPECT_EQ(here(), std::vector<int>{1});
}

// Many sessions at once, each with a box over a concept, whose passes keep
// notes outside the syntax tree (#1607).
TEST(Session, ManyOnManyThreads) {
  auto program = [](int side) {
    std::string shape = "Shape" + std::to_string(side);
    std::string area = "area" + std::to_string(side);
    return "let oom = type | OutOfMemory\n"
           "let heap = type | Heap\n"
           "let box = let (@unsized t : type) (r : region) => "
           "type { slot : borrowed(r) mutable [t]; state : int }\n"
           "let meta " +
           shape +
           " (t : type) : concept = sig\n"
           "  let " +
           area +
           " : (s : t) -> u32 ensures result <= 10000\n"
           "end\n"
           "let square = type { side : u8 }\n"
           "let " +
           area +
           " (s : square) : u32 ensures result <= 10000 =\n"
           "  if s.side <= 100 then s.side * s.side else 10000\n"
           "let boxed (z : u8) : u32 =\n"
           "  let v : square = { side = " +
           std::to_string(side) +
           " } in\n"
           "  match make Heap v with\n"
           "  | Ok b -> (let c : mutable box " +
           shape + " = b in " + area +
           " c)\n"
           "  | Err _ -> 0";
  };
  constexpr int kSessions = 80;
  std::vector<std::string> got(kSessions);
  std::atomic<int> next{0};
  std::vector<std::thread> threads;
  for (int t = 0; t < 4; ++t)
    threads.emplace_back([&] {
      for (int i; (i = next++) < kSessions;) {
        Session s;
        CellResult defined = s.execute(program(i));
        CellResult r = s.execute("boxed 0");
        got[i] = defined.ok && r.ok && !r.events.empty()
                     ? r.events.back().value
                     : render(defined) + render(r);
      }
    });
  for (std::thread &t : threads)
    t.join();
  for (int i = 0; i < kSessions; ++i)
    EXPECT_EQ(got[i], std::to_string(i * i));
}

}  // namespace
}  // namespace pia::repl
