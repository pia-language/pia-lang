// The B+ tree's insert called from more than one place (#1021), for
// bench/micro/driver.cc: each does n inserts an iteration, at n keys in L1,
// in L2 and in memory.
MICRO_CASE(insert, n)
MICRO_CASE(insert_present, n)
MICRO_SIZES(1000, 65536, 1048576)
