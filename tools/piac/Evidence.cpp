// The evidence of a test run, as text. See Evidence.h.

#include "Evidence.h"

#include <algorithm>
#include <map>
#include <sstream>

#include "support/Cat.h"

namespace pia::testmode {

namespace {

bool isHash(const std::string &s) {
  return s.size() == 64 &&
         s.find_first_not_of("0123456789abcdef") == std::string::npos;
}

// One line after the first, or false when it says nothing known.
bool readLine(const std::string &line, Evidence &e) {
  std::istringstream words(line);
  std::string kind, extra;
  words >> kind;
  if (kind == "source") {
    words >> e.source;
    return isHash(e.source) && !(words >> extra);
  }
  if (kind == "tested-by") {
    std::string piac;
    words >> piac >> e.prover >> e.target;
    return piac == "piac" && !e.target.empty() && !(words >> extra);
  }
  if (kind == "linked") {
    // A file's name may hold spaces, and its hash is the last word.
    size_t cut = line.rfind(' ');
    if (cut <= kind.size())
      return false;
    e.linked.push_back({line.substr(kind.size() + 1, cut - kind.size() - 1),
                        line.substr(cut + 1)});
    return isHash(e.linked.back().hash);
  }
  if (kind == "walk") {
    cert::Tested::Walk w;
    words >> w.operation >> w.function >> w.runs >> w.seed;
    e.walks.push_back(w);
    return words && w.runs > 0 && !(words >> extra);
  }
  if (kind == "law") {
    std::string axiom;
    unsigned long long n = 0;
    words >> axiom >> n;
    e.laws.emplace_back(axiom, n);
    return words && n > 0 && !(words >> extra);
  }
  return false;
}

} // namespace

Evidence gather(const std::vector<RunCase> &cases) {
  Evidence e;
  std::map<std::string, unsigned long long> laws;
  for (const RunCase &c : cases) {
    const Property &p = c.property;
    if (c.law() && c.verdict == "pass")
      ++laws[c.function];
    if (!c.isProperty() || c.isRow() || !p.walk || c.verdict != "pass" ||
        !p.held)
      continue;
    for (const Property::Called &f : p.calls)
      if (f.bit < 0 || (p.called >> f.bit & 1))
        e.walks.push_back({f.operation, f.function, p.held, p.seed});
  }
  e.laws.assign(laws.begin(), laws.end());
  return e;
}

std::string writeEvidence(const Evidence &e) {
  std::string out = cat("pia-evidence 1\nsource ", e.source,
                        "\ntested-by piac ", e.prover, " ", e.target, "\n");
  for (const cert::Interface &f : e.linked)
    out += cat("linked ", f.name, " ", f.hash, "\n");
  for (const cert::Tested::Walk &w : e.walks)
    out += cat("walk ", w.operation, " ", w.function, " ", w.runs, " ", w.seed,
               "\n");
  for (const auto &[axiom, n] : e.laws)
    out += cat("law ", axiom, " ", n, "\n");
  return out;
}

std::optional<Evidence> readEvidence(const std::string &text,
                                     std::string &error) {
  std::istringstream lines(text);
  std::string line;
  if (!std::getline(lines, line) || line != "pia-evidence 1") {
    error = "it does not begin with 'pia-evidence 1'";
    return std::nullopt;
  }
  Evidence e;
  while (std::getline(lines, line))
    if (!readLine(line, e)) {
      error = cat("it has a malformed line: '", line, "'");
      return std::nullopt;
    }
  if (e.source.empty() || e.target.empty()) {
    error = "it does not say what was tested and by which piac";
    return std::nullopt;
  }
  return e;
}

} // namespace pia::testmode
