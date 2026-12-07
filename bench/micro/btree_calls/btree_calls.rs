// The cases of btree_calls.pia on std's BTreeMap: each builds what it
// needs, then times only its operations between micro_resume and
// micro_pause, which bench/micro/driver.cc defines, and returns a value
// made from them.

use std::collections::btree_map::Entry;
use std::collections::BTreeMap;

extern "C" {
    fn micro_resume(x: i32) -> i32;
    fn micro_pause(x: i32) -> i32;
}

fn key(i: u64) -> u32 {
    i.wrapping_mul(2654435761) as u32
}

/// Adds key k with value v unless the map holds k, as std::map::insert
/// does; true when it added it.
fn insert(m: &mut BTreeMap<u32, u64>, k: u32, v: u64) -> bool {
    match m.entry(k) {
        Entry::Vacant(e) => {
            e.insert(v);
            true
        }
        Entry::Occupied(_) => false,
    }
}

fn filled(n: i32) -> BTreeMap<u32, u64> {
    let mut m = BTreeMap::new();
    for i in 0..n as u64 {
        insert(&mut m, key(i), i);
    }
    m
}

/// n inserts into an empty map, then the map is dropped, both timed.
#[no_mangle]
pub extern "C" fn mb_insert(n: i32, iters: i32) -> u64 {
    let mut total = 0u64;
    unsafe { micro_resume(0) };
    for _ in 0..iters {
        let m = filled(n);
        total += m.len() as u64;
    }
    unsafe { micro_pause(0) };
    total
}

/// n inserts of keys the map holds, counting the ones that added a key (0).
#[no_mangle]
pub extern "C" fn mb_insert_present(n: i32, iters: i32) -> u64 {
    let mut m = filled(n);
    let mut added = 0u64;
    unsafe { micro_resume(0) };
    for _ in 0..iters {
        for i in 0..n as u64 {
            added += insert(&mut m, key(i), i) as u64;
        }
    }
    unsafe { micro_pause(0) };
    added
}
