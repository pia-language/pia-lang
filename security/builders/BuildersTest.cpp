#include "security/builders/Builders.h"

#include <dirent.h>

#include <fstream>
#include <set>
#include <sstream>
#include <string>

#include "gtest/gtest.h"

namespace {

// The `id` line of each key file in security/builders.
std::set<std::string> committedIds() {
  std::set<std::string> ids;
  DIR *dir = opendir("security/builders");
  if (!dir)
    return ids;
  while (dirent *e = readdir(dir)) {
    std::string name = e->d_name;
    if (name.size() < 4 || name.substr(name.size() - 4) != ".pub")
      continue;
    std::ifstream in("security/builders/" + name);
    for (std::string line; std::getline(in, line);)
      if (line.rfind("id ", 0) == 0)
        ids.insert(line.substr(3));
  }
  closedir(dir);
  return ids;
}

TEST(Builders, EveryCommittedKeyIsTrustedUnderItsId) {
  std::set<std::string> trusted;
  for (const pia::sign::PublicKey &k : pia::builders::trusted())
    trusted.insert(k.id());
  EXPECT_EQ(trusted, committedIds());
}

} // namespace
