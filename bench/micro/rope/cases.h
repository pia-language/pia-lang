// The rope micro benchmark cases (ADR 0117, section 6; ADR 0133 step 4;
// #1141): text of n bytes appended in 64-byte pieces, read at scattered
// offsets, searched for a needle at its end and copied out in 64 KiB
// windows, at n from L2 to past the last-level cache.
MICRO_CASE(build, n)
MICRO_CASE(read, n)
MICRO_CASE(find, n)
MICRO_CASE(copy, n)
MICRO_SIZES(65536, 1048576, 16777216)
MICRO_LANGS(pia, cord, rust)
