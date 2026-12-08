// The B+ tree's micro benchmark cases (ADR 0117, section 6), for
// bench/micro/driver.cc: each does n operations an iteration, at n keys in
// L1, in L2 and in memory.
MICRO_CASE(insert, n)
MICRO_CASE(lookup_hit, n)
MICRO_CASE(lookup_miss, n)
MICRO_CASE(walk, n)
MICRO_CASE(erase, n)
MICRO_SIZES(1000, 65536, 1048576)
MICRO_LANGS(pia, cpp, absl, boost_flat, rust)
