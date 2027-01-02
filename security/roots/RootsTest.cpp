#include "security/roots/Roots.h"

#include <filesystem>
#include <fstream>
#include <iterator>
#include <set>
#include <string>

#include "gtest/gtest.h"

namespace {

namespace fs = std::filesystem;
using pia::cert::RootKey;

std::string read(const fs::path &path) {
  std::ifstream in(path, std::ios::binary);
  return {std::istreambuf_iterator<char>(in), std::istreambuf_iterator<char>()};
}

TEST(Roots, EveryCommittedRootIsTrustedAndNothingElseIs) {
  std::set<std::string> committed;
  for (const fs::directory_entry &e : fs::directory_iterator("security/roots"))
    if (e.path().extension() == ".pub") {
      std::optional<RootKey> root = pia::cert::decodeRootKey(read(e.path()));
      ASSERT_TRUE(root) << e.path() << " is not a root's key file";
      committed.insert(root->id());
    }
  std::set<std::string> trusted;
  for (const RootKey &root : pia::roots::trusted())
    trusted.insert(root.id());
  EXPECT_EQ(trusted, committed);
}

TEST(Roots, TheThrowawayRootIsNotTrusted) {
  std::optional<RootKey> throwaway =
      pia::cert::decodeRootKey(read("security/roots/test/throwaway-root.pub"));
  ASSERT_TRUE(throwaway);
  for (const RootKey &root : pia::roots::trusted())
    EXPECT_NE(root.id(), throwaway->id());
}

// The log of what the roots signed: a certificate that no root made, or
// that is not under its series' name, does not belong in it.
TEST(Roots, EveryLoggedCertificateIsBySomeRoot) {
  for (const fs::directory_entry &e :
       fs::directory_iterator("security/roots/certificates")) {
    if (e.path().extension() != ".cert")
      continue;
    std::string error;
    std::optional<pia::cert::KeyCertificate> c =
        pia::cert::decodeCertificate(read(e.path()), error);
    ASSERT_TRUE(c) << e.path() << ": " << error;
    EXPECT_EQ(pia::cert::checkCertificate(*c, pia::roots::trusted()), "")
        << e.path();
    EXPECT_EQ(e.path().filename(), "release-" + c->series + ".cert");
  }
}

} // namespace
