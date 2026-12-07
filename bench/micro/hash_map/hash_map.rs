// The dense hash map's micro benchmark cases (ADR 0117, section 6) on
// std's HashMap, the same cases as hash_map.pia: each builds what it needs,
// then times only its operations between micro_resume and micro_pause,
// which bench/micro/driver.cc defines, and returns a value made from them.
// The map uses std's default hasher (SipHash 1-3) and allocator, starts
// empty and is not presized.

use std::collections::HashMap;

extern "C" {
    fn micro_resume(x: i32) -> i32;
    fn micro_pause(x: i32) -> i32;
}

fn key(i: u64) -> u32 {
    i.wrapping_mul(2654435761) as u32
}

fn filled(n: i32) -> HashMap<u32, u64> {
    let mut m = HashMap::new();
    for i in 0..n as u64 {
        m.insert(key(i), i);
    }
    m
}

fn resume() {
    unsafe {
        micro_resume(0);
    }
}

fn pause() {
    unsafe {
        micro_pause(0);
    }
}

/// n inserts into an empty map, then the map is dropped, both timed.
#[no_mangle]
pub extern "C" fn mb_insert(n: i32, iters: i32) -> u64 {
    let mut total = 0u64;
    resume();
    for _ in 0..iters {
        let m = filled(n);
        total += m.len() as u64;
    }
    pause();
    total
}

/// n lookups of keys the map holds, adding up their values.
#[no_mangle]
pub extern "C" fn mb_lookup_hit(n: i32, iters: i32) -> u64 {
    let m = filled(n);
    let mut hits = 0u64;
    resume();
    for _ in 0..iters {
        for i in 0..n as u64 {
            if let Some(v) = m.get(&key(i)) {
                hits += v;
            }
        }
    }
    pause();
    hits
}

/// n lookups of keys the map lacks, counting any found (0).
#[no_mangle]
pub extern "C" fn mb_lookup_miss(n: i32, iters: i32) -> u64 {
    let m = filled(n);
    let mut found = 0u64;
    resume();
    for _ in 0..iters {
        for i in 0..n as u64 {
            if m.contains_key(&key(i + n as u64)) {
                found += 1;
            }
        }
    }
    pause();
    found
}

/// Every entry, in the map's own order, adding up the keys.
#[no_mangle]
pub extern "C" fn mb_walk(n: i32, iters: i32) -> u64 {
    let m = filled(n);
    let mut sum = 0u64;
    resume();
    for _ in 0..iters {
        for (k, _) in &m {
            sum += *k as u64;
        }
    }
    pause();
    sum
}

/// Every key of a full map, in insertion order; filling and dropping the
/// map are not timed.
#[no_mangle]
pub extern "C" fn mb_erase(n: i32, iters: i32) -> u64 {
    let mut erased = 0u64;
    for _ in 0..iters {
        let mut m = filled(n);
        resume();
        for i in 0..n as u64 {
            if m.remove(&key(i)).is_some() {
                erased += 1;
            }
        }
        pause();
    }
    erased
}
