// Stackful coroutines (#989), for bench/micro/driver.cc: n resumes of one
// coroutine an iteration, n coroutines made, run to their end and freed,
// and a tree of n keys walked in order by a recursive generator.
MICRO_CASE(resume, n)
MICRO_CASE(spawn, n)
MICRO_CASE(walk, n)
MICRO_SIZES(1000)
MICRO_LANGS(pia, boost, cpp, rust)
