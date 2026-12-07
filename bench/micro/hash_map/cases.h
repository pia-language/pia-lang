// The dense hash map's micro benchmark cases (ADR 0117, section 6), for
// bench/micro/driver.cc: each does n operations an iteration, at n keys
// from L1 to well past the last-level cache.
MICRO_CASE(insert, n)
MICRO_CASE(lookup_hit, n)
MICRO_CASE(lookup_miss, n)
MICRO_CASE(walk, n)
MICRO_CASE(erase, n)
MICRO_SIZES(1000, 65536, 1048576, 4194304, 10000000)
MICRO_LANGS(pia, cpp_mix, cpp, absl, ankerl, rust)
