// Module statements, envelopes and the object hash (src/cert/Provenance.h,
// ADR 0111 step 2), on objects piac compiled for ELF and Mach-O.

#include "cert/Provenance.h"

#include <fstream>
#include <iterator>
#include <string>

#include "llvm/Object/ObjectFile.h"
#include "llvm/Support/MemoryBuffer.h"
#include "gtest/gtest.h"

using namespace pia::cert;

namespace {

std::string slurp(const std::string &path) {
  std::ifstream in(path, std::ios::binary);
  EXPECT_TRUE(in) << path;
  return {std::istreambuf_iterator<char>(in), std::istreambuf_iterator<char>()};
}

const char *const kObjects[] = {"tests/cert/pixels_elf.o",
                                "tests/cert/pixels_macho.o"};

// The offset in `object` of the first byte of its code section.
std::size_t codeOffset(const std::string &object) {
  auto buffer = llvm::MemoryBuffer::getMemBuffer(object, "o", false);
  auto file =
      llvm::object::ObjectFile::createObjectFile(buffer->getMemBufferRef());
  EXPECT_TRUE(bool(file));
  for (const llvm::object::SectionRef &s : (*file)->sections())
    if (s.isText() && s.getSize() > 0) {
      llvm::StringRef contents = llvm::cantFail(s.getContents());
      return contents.data() - object.data();
    }
  ADD_FAILURE() << "no code section";
  return 0;
}

const pia::sign::SecretKey &testKey() {
  static const pia::sign::SecretKey key = [] {
    std::uint8_t seed[pia::sign::kSeedBytes] = {7};
    return *pia::sign::SecretKey::fromSeed(seed);
  }();
  return key;
}

Statement statementOf(const std::string &object) {
  BuildFacts build;
  build.compilerBytes = "piac";
  build.sources = {{"pixels.pia", "let x = 1"}};
  build.builder = "test";
  std::string error;
  std::optional<Statement> s = statementFor(object, build, error);
  EXPECT_TRUE(s) << error;
  return s.value_or(Statement{});
}

TEST(Provenance, SigningAnObjectKeepsItsHashAndStatement) {
  for (const char *path : kObjects) {
    SCOPED_TRACE(path);
    std::string object = slurp(path);
    Statement s = statementOf(object);
    EXPECT_EQ(s.module, "Image.Pixels");
    ASSERT_EQ(s.ifaces.size(), 2u);
    Envelope e{encode(s), {}};
    std::string error;
    ASSERT_TRUE(addSignature(e, testKey(), "builder", error)) << error;
    std::optional<std::string> once = withEnvelope(object, e, error);
    ASSERT_TRUE(once) << error;
    // A second signature grows the section, which is replaced.
    ASSERT_TRUE(addSignature(e, testKey(), "rebuilder", error)) << error;
    std::optional<std::string> twice = withEnvelope(*once, e, error);
    ASSERT_TRUE(twice) << error;
    for (const std::string *signedObject : {&*once, &*twice}) {
      EXPECT_EQ(encode(statementOf(*signedObject)), encode(s));
      EXPECT_EQ(checkObject(s, *signedObject), "");
    }
    ObjectFacts facts = readObjectFacts(*twice);
    ASSERT_TRUE(facts.envelope);
    ASSERT_EQ(facts.envelope->signatures.size(), 2u);
    for (const EnvelopeSignature &sig : facts.envelope->signatures)
      EXPECT_TRUE(verifySignature(*facts.envelope, sig, testKey().publicKey()));
  }
}

TEST(Provenance, AChangedCodeByteChangesTheObjectHash) {
  for (const char *path : kObjects) {
    SCOPED_TRACE(path);
    std::string object = slurp(path);
    Statement s = statementOf(object);
    std::string tampered = object;
    tampered[codeOffset(object)] ^= 1;
    EXPECT_EQ(checkObject(s, tampered),
              "its code or data is not what the statement names");
  }
}

TEST(Provenance, ASignatureIsBoundToItsRoleAndStatement) {
  Envelope e{encode(statementOf(slurp(kObjects[0]))), {}};
  std::string error;
  ASSERT_TRUE(addSignature(e, testKey(), "producer", error));
  EXPECT_FALSE(addSignature(e, testKey(), "producer", error));
  EXPECT_FALSE(addSignature(e, testKey(), "owner", error));
  Envelope relabelled = e;
  relabelled.signatures[0].role = "release";
  EXPECT_FALSE(verifySignature(relabelled, relabelled.signatures[0],
                               testKey().publicKey()));
  Envelope edited = e;
  edited.statement.back() = ' ';
  EXPECT_FALSE(
      verifySignature(edited, edited.signatures[0], testKey().publicKey()));
}

TEST(Provenance, EnvelopesRoundTripAndRefuseDamage) {
  Envelope e{encode(statementOf(slurp(kObjects[0]))), {}};
  std::string error;
  ASSERT_TRUE(addSignature(e, testKey(), "builder", error));
  std::string bytes = encode(e);
  std::optional<Envelope> back = decodeEnvelope(bytes, error);
  ASSERT_TRUE(back) << error;
  EXPECT_EQ(encode(*back), bytes);
  EXPECT_FALSE(decodeEnvelope(bytes.substr(0, bytes.size() - 1), error));
  EXPECT_FALSE(decodeEnvelope(bytes + "x", error));
  EXPECT_FALSE(decodeEnvelope("PIAENV", error));
}

TEST(Provenance, StatementsAreCanonical) {
  std::string text = encode(statementOf(slurp(kObjects[0])));
  std::string error;
  ASSERT_TRUE(decodeStatement(text, error)) << error;
  EXPECT_FALSE(decodeStatement(text + "builder twice\n", error));
  // Lines out of their fixed order.
  std::size_t release = text.find("release ");
  std::size_t source = text.find("source ");
  std::string swapped =
      text.substr(0, release) +
      text.substr(source, text.find('\n', source) + 1 - source) +
      text.substr(release, source - release) +
      text.substr(text.find('\n', source) + 1);
  EXPECT_FALSE(decodeStatement(swapped, error));
  EXPECT_FALSE(decodeStatement(text.substr(0, text.size() - 1), error));
}

TEST(Provenance, ImportsAreNamedByTheirStatementsHash) {
  // An importer's chain names each import by its statement's hash, read
  // from the statement given; refusing a missing one is provenance_test.sh's.
  std::string object = slurp(kObjects[0]);
  std::string imported = encode(statementOf(object));
  BuildFacts build;
  build.compilerBytes = "piac";
  build.builder = "test";
  build.imports.push_back(imported);
  std::string error;
  std::optional<Statement> s = statementFor(object, build, error);
  ASSERT_TRUE(s) << error;
  ASSERT_EQ(s->imports.size(), 1u);
  EXPECT_EQ(s->imports[0].module, "Image.Pixels");
  EXPECT_EQ(s->imports[0].statement, pia::sign::sha256Hex(imported));
  EXPECT_FALSE(
      statementFor(object, BuildFacts{"piac", {}, {"junk\n"}, "t"}, error));
}

TEST(Provenance, SourceHashIgnoresOrderButNotNames) {
  EXPECT_EQ(sourceHash({{"a.pia", "1"}, {"b.pia", "2"}}),
            sourceHash({{"b.pia", "2"}, {"a.pia", "1"}}));
  EXPECT_NE(sourceHash({{"a.pia", "1"}}), sourceHash({{"c.pia", "1"}}));
}

} // namespace
