// pia-lsp's framing (ADR 0021): the server writes its output stream only as
// whole messages, one flush per `Content-Length` frame. A flush from anywhere
// else, such as a read on an input stream tied to the output the way std::cin
// is tied to std::cout, runs outside the server's output lock and races the
// proof worker's writes, which once doubled a header on stdout (#1184).

#include <cstdlib>
#include <mutex>
#include <sstream>
#include <streambuf>
#include <string>
#include <vector>

#include "lsp/Server.h"
#include "gtest/gtest.h"

namespace {

// An unbuffered output buffer that checks, at every sync, that what was
// written since the last sync is exactly one whole frame. It locks its own
// state so that the check itself stays well defined if two threads race.
class FrameCheckBuf : public std::streambuf {
public:
  std::vector<std::string> bodies;
  std::vector<std::string> errors;

protected:
  int_type overflow(int_type c) override {
    if (traits_type::eq_int_type(c, traits_type::eof()))
      return traits_type::not_eof(c);
    std::lock_guard<std::mutex> lock(mutex_);
    pending_ += traits_type::to_char_type(c);
    return c;
  }

  std::streamsize xsputn(const char *s, std::streamsize n) override {
    std::lock_guard<std::mutex> lock(mutex_);
    pending_.append(s, static_cast<size_t>(n));
    return n;
  }

  int sync() override {
    std::lock_guard<std::mutex> lock(mutex_);
    const std::string header = "Content-Length: ";
    size_t end = pending_.find("\r\n\r\n");
    if (pending_.rfind(header, 0) != 0 || end == std::string::npos) {
      errors.push_back("flush outside a whole frame: '" + pending_ + "'");
      pending_.clear();
      return 0;
    }
    size_t length =
        std::strtoull(pending_.c_str() + header.size(), nullptr, 10);
    std::string body = pending_.substr(end + 4);
    if (body.size() != length)
      errors.push_back("frame says " + std::to_string(length) + " bytes, has " +
                       std::to_string(body.size()) + ": '" + pending_ + "'");
    bodies.push_back(std::move(body));
    pending_.clear();
    return 0;
  }

private:
  std::mutex mutex_;
  std::string pending_;
};

std::string frame(const std::string &body) {
  return "Content-Length: " + std::to_string(body.size()) + "\r\n\r\n" + body;
}

TEST(ServerTest, FlushesOnlyWholeFrames) {
  std::string input =
      frame(R"({"jsonrpc":"2.0","id":1,"method":"initialize","params":{)"
            R"("initializationOptions":{"verify":{"on":"change"}}}})") +
      frame(R"({"jsonrpc":"2.0","method":"initialized","params":{}})");
  // Each change publishes diagnostics from the reader thread and schedules
  // a proof whose results the worker publishes, so both threads write.
  input +=
      frame(R"({"jsonrpc":"2.0","method":"textDocument/didOpen","params":{)"
            R"("textDocument":{"uri":"file:///a.pia","languageId":"pia",)"
            R"("version":1,"text":"let f (a : u8) : u8 = a\n"}}})");
  for (int v = 2; v < 200; ++v) {
    input +=
        frame(R"({"jsonrpc":"2.0","method":"textDocument/didChange",)"
              R"("params":{"textDocument":{"uri":"file:///a.pia",)"
              R"("version":)" +
              std::to_string(v) +
              R"(},"contentChanges":[{"text":"let f (a : u8) : u8 = a\n"}]}})");
    input += frame(R"({"jsonrpc":"2.0","id":)" + std::to_string(v) +
                   R"(,"method":"textDocument/hover","params":{)"
                   R"("textDocument":{"uri":"file:///a.pia"},)"
                   R"("position":{"line":0,"character":4}}})");
  }
  input += frame(R"({"jsonrpc":"2.0","id":1000,"method":"shutdown"})") +
           frame(R"({"jsonrpc":"2.0","method":"exit"})");

  FrameCheckBuf buf;
  std::ostream out(&buf);
  std::istringstream in(input);
  in.tie(&out); // as std::cin is tied to std::cout

  pia::lsp::ServerOptions options;
  options.checker = [](std::string_view, const std::string &) {
    return pia::lsp::ProofReport{};
  };
  EXPECT_EQ(pia::lsp::serve(in, out, std::move(options)), 0);

  for (const std::string &e : buf.errors)
    ADD_FAILURE() << e;
  // initialize, 198 hovers and shutdown answer; didOpen and each didChange
  // publish at least once more.
  EXPECT_GE(buf.bodies.size(), 200u + 199u);
  // serve() gives the input its tie back.
  EXPECT_EQ(in.tie(), &out);
}

} // namespace
