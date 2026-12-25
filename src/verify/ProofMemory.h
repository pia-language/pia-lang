// The proofs a session keeps in memory (ADR 0031, ADR 0032): each proved
// goal's entry under the proof cache's key, a hash of the whole query and of
// the solving code. A REPL session proves its whole environment with every
// cell, and this answers each goal that an earlier cell proved.

#ifndef PIA_VERIFY_PROOFMEMORY_H
#define PIA_VERIFY_PROOFMEMORY_H

#include <cstddef>
#include <mutex>
#include <optional>
#include <string>
#include <unordered_map>
#include <vector>

namespace pia::verify {

// Safe to use from the solver threads of one or more verifyModule calls.
class ProofMemory {
public:
  struct Entry {
    // Z3's resource and clause counts, of the query that proved the goal and
    // of every query the goal took.
    unsigned long long cost = 0, clauses = 0;
    unsigned long long totalCost = 0, totalClauses = 0;
    bool presburger = false;       // proved by the Presburger stage
    std::vector<std::string> core; // the axioms the proof used
  };

  // `capacity` bounds the entries kept from one cell to the next.
  explicit ProofMemory(size_t capacity = 100000) : capacity_(capacity) {}

  std::optional<Entry> find(const std::string &key) {
    std::lock_guard<std::mutex> lock(mutex_);
    auto it = entries_.find(key);
    if (it == entries_.end())
      return std::nullopt;
    it->second.used = round_;
    return it->second.entry;
  }

  void store(const std::string &key, Entry entry) {
    std::lock_guard<std::mutex> lock(mutex_);
    entries_[key] = {std::move(entry), round_};
  }

  // Ends a round, such as a REPL cell. Over capacity, the entries this round
  // did not use go: the environment's own proofs were all just used, so what
  // is dropped belongs to definitions that were replaced or never committed.
  void endRound() {
    std::lock_guard<std::mutex> lock(mutex_);
    if (entries_.size() > capacity_)
      for (auto it = entries_.begin(); it != entries_.end();)
        it = it->second.used == round_ ? std::next(it) : entries_.erase(it);
    ++round_;
  }

  // Adds what `other` keeps. A key says all a proof depends on, so a proof
  // is as good here as there.
  void copyFrom(const ProofMemory &other) {
    std::scoped_lock lock(mutex_, other.mutex_);
    for (const auto &[key, kept] : other.entries_)
      entries_.try_emplace(key, Kept{kept.entry, round_});
  }

  size_t size() const {
    std::lock_guard<std::mutex> lock(mutex_);
    return entries_.size();
  }

private:
  struct Kept {
    Entry entry;
    unsigned long long used = 0; // the last round that read or wrote it
  };
  mutable std::mutex mutex_;
  std::unordered_map<std::string, Kept> entries_;
  size_t capacity_;
  unsigned long long round_ = 0;
};

} // namespace pia::verify

#endif // PIA_VERIFY_PROOFMEMORY_H
