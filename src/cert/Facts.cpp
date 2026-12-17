#include "cert/Facts.h"

#include <algorithm>
#include <memory>
#include <tuple>

#include "support/Cat.h"
#include "llvm/BinaryFormat/Dwarf.h"
#include "llvm/DebugInfo/DWARF/DWARFContext.h"
#include "llvm/DebugInfo/DWARF/DWARFDebugLine.h"
#include "llvm/DebugInfo/DWARF/DWARFDie.h"
#include "llvm/DebugInfo/DWARF/DWARFUnit.h"
#include "llvm/Object/ObjectFile.h"
#include "llvm/Support/Error.h"
#include "llvm/Support/Format.h"
#include "llvm/Support/raw_ostream.h"

namespace pia::cert {

namespace {

// The version line each object's section starts with (DebugInfo.cpp).
constexpr llvm::StringLiteral kVersionPrefix = "pia-facts ";
constexpr llvm::StringLiteral kVersion = "1";

// ELF's name, or the section's within `__PIA` on Mach-O.
bool isFactsSection(llvm::StringRef name) {
  return name == ".debug_pia_facts" || name == "__facts";
}

// A record's place, `file:line:col`, split from the right, since a path
// may hold a colon.
bool parsePlace(llvm::StringRef place, DebugFact &f) {
  auto [rest, col] = place.rsplit(':');
  auto [file, line] = rest.rsplit(':');
  if (file.empty() || line.getAsInteger(10, f.line) ||
      col.getAsInteger(10, f.col))
    return false;
  f.file = file.str();
  return true;
}

// The section's records: a version line from each object linked in, and
// a line per fact, its fields split by tabs.
bool readSection(llvm::StringRef text, std::vector<DebugFact> &facts,
                 std::string &error) {
  while (!text.empty()) {
    auto [line, rest] = text.split('\n');
    text = rest;
    // Assemblers pad a section; padding is not a record.
    line = line.trim(llvm::StringRef("\0", 1));
    if (line.empty())
      continue;
    if (line.consume_front(kVersionPrefix)) {
      if (line != kVersion) {
        error = cat("facts section of version ", line.str(),
                    ", which this pia-cert does not read");
        return false;
      }
      continue;
    }
    llvm::SmallVector<llvm::StringRef, 4> fields;
    line.split(fields, '\t');
    DebugFact f;
    if (fields.size() != 4 || !parsePlace(fields[1], f)) {
      error = cat("malformed facts record: ", line.str());
      return false;
    }
    f.function = fields[0].str();
    f.about = fields[2].str();
    f.text = fields[3].str();
    facts.push_back(std::move(f));
  }
  return true;
}

// The `pia.fact` annotations of each subprogram and parameter.
void readAnnotations(llvm::DWARFContext &ctx, std::vector<DebugFact> &facts) {
  using llvm::DWARFDie;
  auto kind = llvm::DILineInfoSpecifier::FileLineInfoKind::RelativeFilePath;
  for (const std::unique_ptr<llvm::DWARFUnit> &unit : ctx.compile_units())
    for (const llvm::DWARFDebugInfoEntry &entry : unit->dies()) {
      DWARFDie die(unit.get(), &entry);
      if (die.getTag() != llvm::dwarf::DW_TAG_LLVM_annotation ||
          llvm::dwarf::toStringRef(die.find(llvm::dwarf::DW_AT_name)) !=
              "pia.fact")
        continue;
      DebugFact f;
      f.text =
          llvm::dwarf::toStringRef(die.find(llvm::dwarf::DW_AT_const_value))
              .str();
      DWARFDie owner = die.getParent(), sub = owner;
      f.about = "function";
      if (owner.getTag() == llvm::dwarf::DW_TAG_formal_parameter ||
          owner.getTag() == llvm::dwarf::DW_TAG_variable) {
        f.about = std::string("param ") + owner.getShortName();
        sub = owner.getParent();
      }
      const char *linkage = sub.getLinkageName();
      f.function = linkage ? linkage : sub.getShortName();
      f.file = owner.getDeclFile(kind);
      f.line = owner.getDeclLine();
      uint64_t low = 0, high = 0, index = 0;
      if (sub.getLowAndHighPC(low, high, index))
        f.address = low;
      facts.push_back(std::move(f));
    }
}

// The first address the line table gives each op fact's place.
void joinLines(llvm::DWARFContext &ctx, std::vector<DebugFact> &facts) {
  auto kind = llvm::DILineInfoSpecifier::FileLineInfoKind::RelativeFilePath;
  for (const std::unique_ptr<llvm::DWARFUnit> &unit : ctx.compile_units()) {
    const llvm::DWARFDebugLine::LineTable *table =
        ctx.getLineTableForUnit(unit.get());
    if (!table)
      continue;
    for (const llvm::DWARFDebugLine::Row &row : table->Rows) {
      if (row.EndSequence)
        continue;
      std::string file;
      if (!table->getFileNameByIndex(row.File, unit->getCompilationDir(), kind,
                                     file))
        continue;
      for (DebugFact &f : facts)
        if (f.about == "op" && f.line == row.Line && f.col == row.Column &&
            f.file == file && (!f.address || row.Address.Address < *f.address))
          f.address = row.Address.Address;
    }
  }
}

} // namespace

bool readFacts(const std::string &path, std::vector<DebugFact> &facts,
               std::string &error) {
  llvm::Expected<llvm::object::OwningBinary<llvm::object::ObjectFile>> file =
      llvm::object::ObjectFile::createObjectFile(path);
  if (!file) {
    error = llvm::toString(file.takeError());
    return false;
  }
  llvm::object::ObjectFile &object = *file->getBinary();
  std::vector<DebugFact> found;
  for (const llvm::object::SectionRef &s : object.sections()) {
    llvm::Expected<llvm::StringRef> name = s.getName();
    if (!name) {
      llvm::consumeError(name.takeError());
      continue;
    }
    if (!isFactsSection(*name))
      continue;
    llvm::Expected<llvm::StringRef> contents = s.getContents();
    if (!contents) {
      error = llvm::toString(contents.takeError());
      return false;
    }
    if (!readSection(*contents, found, error))
      return false;
  }
  std::unique_ptr<llvm::DWARFContext> ctx = llvm::DWARFContext::create(object);
  readAnnotations(*ctx, found);
  joinLines(*ctx, found);
  std::stable_sort(found.begin(), found.end(),
                   [](const DebugFact &a, const DebugFact &b) {
                     return std::tie(a.file, a.line, a.col) <
                            std::tie(b.file, b.line, b.col);
                   });
  facts.insert(facts.end(), found.begin(), found.end());
  return true;
}

std::string format(const DebugFact &f) {
  std::string out;
  llvm::raw_string_ostream os(out);
  os << f.file << ":" << f.line;
  if (f.col)
    os << ":" << f.col;
  os << " " << f.function << " " << f.about;
  if (f.address)
    os << " at " << llvm::format_hex(*f.address, 0);
  os << ": " << f.text;
  return out;
}

} // namespace pia::cert
