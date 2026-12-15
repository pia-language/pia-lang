// The text micro benchmark cases (ADR 0117, section 6; #1141): words
// counted in a map keyed by owned strings, n sightings of n / 8 words an
// iteration, at n from L1 to past the last-level cache.
MICRO_CASE(count, n)
MICRO_CASE(recount, n)
MICRO_SIZES(8192, 1048576, 8388608)
MICRO_LANGS(pia, cpp, absl, ankerl, rust)
