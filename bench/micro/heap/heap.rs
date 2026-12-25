// The cases of heap.pia on Rust's global allocator (the system's malloc):
// each times its operations between micro_resume and micro_pause, which
// bench/micro/driver.cc defines, and returns a value made from them.

use std::alloc::{alloc, dealloc, Layout};
use std::hint::black_box;

extern "C" {
    fn micro_resume(x: i32) -> i32;
    fn micro_pause(x: i32) -> i32;
    fn micro_fail(x: i32) -> i32;
}

/// One block of z bytes taken, written and given back, n times an
/// iteration.
fn pair(z: usize, n: i32, iters: i32) -> u64 {
    let layout = Layout::from_size_align(z, 8).unwrap();
    let mut total: u64 = 0;
    unsafe {
        micro_resume(0);
        for it in (0..iters).flat_map(|_| 0..n) {
            let p = alloc(layout);
            if p.is_null() {
                micro_fail(1);
                break;
            }
            *p = it as u8;
            let p = black_box(p);
            total += *p as u64;
            dealloc(p, layout);
        }
        micro_pause(0);
    }
    total
}

/// Two blocks of z bytes, the first given back before the second, n pairs
/// an iteration.
fn swap(z: usize, n: i32, iters: i32) -> u64 {
    let layout = Layout::from_size_align(z, 8).unwrap();
    let mut total: u64 = 0;
    unsafe {
        micro_resume(0);
        for it in (0..iters).flat_map(|_| 0..n) {
            let a = alloc(layout);
            let b = alloc(layout);
            if a.is_null() || b.is_null() {
                micro_fail(1);
                break;
            }
            *a = it as u8;
            *b = (it + 1) as u8;
            let a = black_box(a);
            let b = black_box(b);
            total += *a as u64 + *b as u64;
            dealloc(a, layout);
            dealloc(b, layout);
        }
        micro_pause(0);
    }
    total
}

#[no_mangle]
pub extern "C" fn mb_pair_64(n: i32, iters: i32) -> u64 {
    pair(64, n, iters)
}

#[no_mangle]
pub extern "C" fn mb_pair_4k(n: i32, iters: i32) -> u64 {
    pair(4096, n, iters)
}

#[no_mangle]
pub extern "C" fn mb_pair_64k(n: i32, iters: i32) -> u64 {
    pair(65536, n, iters)
}

#[no_mangle]
pub extern "C" fn mb_pair_1m(n: i32, iters: i32) -> u64 {
    pair(1048576, n, iters)
}

#[no_mangle]
pub extern "C" fn mb_swap_64(n: i32, iters: i32) -> u64 {
    swap(64, n, iters)
}

#[no_mangle]
pub extern "C" fn mb_swap_4k(n: i32, iters: i32) -> u64 {
    swap(4096, n, iters)
}

#[no_mangle]
pub extern "C" fn mb_swap_64k(n: i32, iters: i32) -> u64 {
    swap(65536, n, iters)
}

#[no_mangle]
pub extern "C" fn mb_swap_1m(n: i32, iters: i32) -> u64 {
    swap(1048576, n, iters)
}

#[no_mangle]
pub extern "C" fn mb_default_64(n: i32, iters: i32) -> u64 {
    pair(64, n, iters)
}

/// A u64 in a box, read back and dropped, n times an iteration.
#[no_mangle]
pub extern "C" fn mb_box(n: i32, iters: i32) -> u64 {
    let mut total: u64 = 0;
    unsafe { micro_resume(0) };
    for it in (0..iters).flat_map(|_| 0..n) {
        let b = black_box(Box::new(it as u64));
        total += *b;
    }
    unsafe { micro_pause(0) };
    total
}
