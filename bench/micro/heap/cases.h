// The default heap's take and give (#1153), for bench/micro/driver.cc:
// each case does n takes and gives of one block size an iteration, one
// size in each tier of Pia.Mem.Heap (64 B, 4 KiB, 64 KiB and 1 MiB), the
// last past glibc's first mmap threshold.
MICRO_CASE(pair_64, n)
MICRO_CASE(pair_4k, n)
MICRO_CASE(pair_64k, n)
MICRO_CASE(pair_1m, n)
MICRO_CASE(swap_64, n)
MICRO_CASE(swap_4k, n)
MICRO_CASE(swap_64k, n)
MICRO_CASE(swap_1m, n)
MICRO_SIZES(1000)
