// The text micro benchmark cases (ADR 0117, section 6; #1141) on std's
// HashMap<String, u64>, the same cases as text.pia: it hashes with FNV-1a,
// as Pia.Text.String does, looks a word up by its &str and copies it into
// a String only on a miss. The map starts empty, is not presized, and is
// dropped inside the timed loop that made it.

use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};

extern "C" {
    fn micro_resume(x: i32) -> i32;
    fn micro_pause(x: i32) -> i32;
}

/// FNV-1a over the bytes. A str hashes its bytes and then 0xff, so the
/// terminator is skipped to hash exactly as Pia does.
struct Fnv(u64);

impl Default for Fnv {
    fn default() -> Fnv {
        Fnv(14695981039346656037)
    }
}

impl Hasher for Fnv {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, bytes: &[u8]) {
        let mut h = self.0;
        for &c in bytes {
            h = (h ^ c as u64).wrapping_mul(1099511628211);
        }
        self.0 = h;
    }
    fn write_u8(&mut self, _: u8) {}
}

type Map = HashMap<String, u64, BuildHasherDefault<Fnv>>;

fn mixed(j: u64) -> u64 {
    let mut x = j.wrapping_add(11400714819323198485);
    x = (x ^ (x >> 30)).wrapping_mul(13787848793156543929);
    x = (x ^ (x >> 27)).wrapping_mul(10723151780598845931);
    x ^ (x >> 31)
}

fn spell(j: u64, w: &mut [u8; 16]) -> usize {
    let h = mixed(j);
    let n = 3 + (h % 10) as usize;
    for t in 0..n {
        w[t] = 97 + (((h >> (4 + 5 * t)) & 31) % 26) as u8;
    }
    n
}

fn word_of(i: i32, n: i32) -> u64 {
    (i as u64).wrapping_mul(2654435761) % (n as u64 / 8)
}

fn count_all(m: &mut Map, n: i32) {
    let mut w = [0u8; 16];
    for i in 0..n {
        let k = spell(word_of(i, n), &mut w);
        let b = std::str::from_utf8(&w[..k]).unwrap();
        if let Some(c) = m.get_mut(b) {
            *c += 1;
        } else {
            m.insert(b.to_owned(), 1);
        }
    }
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

/// n sightings into an empty map, then the map is dropped, all timed.
#[no_mangle]
pub extern "C" fn mb_count(n: i32, iters: i32) -> u64 {
    let mut total = 0u64;
    resume();
    for _ in 0..iters {
        let mut m = Map::default();
        count_all(&mut m, n);
        total += m.len() as u64;
    }
    pause();
    total
}

/// n sightings into a map that has every word already.
#[no_mangle]
pub extern "C" fn mb_recount(n: i32, iters: i32) -> u64 {
    let mut m = Map::default();
    count_all(&mut m, n);
    let size0 = m.len() as u64;
    resume();
    for _ in 0..iters {
        count_all(&mut m, n);
    }
    pause();
    size0
}
