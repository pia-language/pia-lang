// The default heap's take and give (#1153), for bench/micro/driver.cc:
// each case does n takes and gives of one block size an iteration, one
// size in each tier of Pia.Mem.Heap (64 B, 4 KiB, 64 KiB and 1 MiB), the
// last past glibc's first mmap threshold. `default_64` is a pair on a
// type's default heap, which every container that names no allocator
// uses, and `box` makes and drops a box of a u64 (#1862).
MICRO_CASE(pair_64, n)
MICRO_CASE(pair_4k, n)
MICRO_CASE(pair_64k, n)
MICRO_CASE(pair_1m, n)
MICRO_CASE(swap_64, n)
MICRO_CASE(swap_4k, n)
MICRO_CASE(swap_64k, n)
MICRO_CASE(swap_1m, n)
MICRO_CASE(default_64, n)
MICRO_CASE(box, n)
MICRO_SIZES(1000)
