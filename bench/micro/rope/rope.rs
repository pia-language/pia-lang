// The rope micro benchmark cases (ADR 0117, section 6; ADR 0133 step 4;
// #1141) on a rope of 4 KiB leaves written here, the same cases and the
// same design as rope.pia's Pia.Text.Rope: every leaf a block of exactly
// 4096 bytes, full but the last, so byte i is in leaf i >> 12 at offset
// i & 4095. The build has no crates, and this is what a Rust program
// without one would write. Search is the same naive scan as Pia's `find`.

extern "C" {
    fn micro_resume(x: i32) -> i32;
    fn micro_pause(x: i32) -> i32;
    fn micro_fail(x: i32) -> i32;
}

const SHIFT: usize = 12;
const LEAF: usize = 1 << SHIFT;

struct Rope {
    leaves: Vec<Vec<u8>>,
    n: usize,
}

impl Rope {
    fn new() -> Rope {
        Rope { leaves: Vec::new(), n: 0 }
    }

    fn append(&mut self, mut w: &[u8]) {
        while !w.is_empty() {
            if self.n & (LEAF - 1) == 0 {
                self.leaves.push(Vec::with_capacity(LEAF));
            }
            let last = self.leaves.last_mut().unwrap();
            let take = w.len().min(LEAF - last.len());
            last.extend_from_slice(&w[..take]);
            self.n += take;
            w = &w[take..];
        }
    }

    fn at(&self, i: usize) -> u8 {
        self.leaves[i >> SHIFT][i & (LEAF - 1)]
    }

    fn found_at(&self, i: usize, p: &[u8]) -> bool {
        p.iter().enumerate().all(|(j, &c)| self.at(i + j) == c)
    }

    fn find(&self, p: &[u8], from: usize) -> Option<usize> {
        if p.len() > self.n - from {
            return None;
        }
        (from..=self.n - p.len()).find(|&i| self.found_at(i, p))
    }

    /// Bytes lo .. hi into the front of dst, a leaf at a time.
    fn copy(&self, lo: usize, hi: usize, dst: &mut [u8]) {
        let mut i = lo;
        while i < hi {
            let e = (((i >> SHIFT) + 1) << SHIFT).min(hi);
            let leaf = &self.leaves[i >> SHIFT];
            dst[i - lo..e - lo].copy_from_slice(&leaf[i & (LEAF - 1)..(i & (LEAF - 1)) + (e - i)]);
            i = e;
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

/// Piece k: 64 letters, or for the last 48 letters then the needle.
fn spell(k: u64, last: bool, w: &mut [u8; 64]) {
    for j in 0..64u64 {
        w[j as usize] = if last && j >= 48 {
            48 + ((j - 48) % 10) as u8
        } else {
            97 + ((k * 31 + j * 7) % 26) as u8
        };
    }
}

fn made(n: i32) -> Rope {
    let mut t = Rope::new();
    let mut w = [0u8; 64];
    let pieces = n as u64 / 64;
    for k in 0..pieces {
        spell(k, k + 1 == pieces, &mut w);
        t.append(&w);
    }
    t
}

const NEEDLE: &[u8; 16] = b"0123456789012345";

#[no_mangle]
pub extern "C" fn mb_build(n: i32, iters: i32) -> u64 {
    let mut total = 0u64;
    resume();
    for _ in 0..iters {
        let t = made(n);
        total += t.n as u64;
    }
    pause();
    total
}

#[no_mangle]
pub extern "C" fn mb_read(n: i32, iters: i32) -> u64 {
    let t = made(n);
    let m = t.n as u64;
    let mut total = 0u64;
    resume();
    for _ in 0..iters {
        let mut x = 0u64;
        for i in 0..n as u64 {
            x ^= t.at(((i * 2654435761) % m) as usize) as u64;
        }
        total ^= x;
    }
    pause();
    total
}

#[no_mangle]
pub extern "C" fn mb_find(n: i32, iters: i32) -> u64 {
    let t = made(n);
    let mut total = 0u64;
    resume();
    for _ in 0..iters {
        match t.find(NEEDLE, 0) {
            Some(i) => total += i as u64,
            None => unsafe {
                micro_fail(2);
            },
        }
    }
    pause();
    total
}

#[no_mangle]
pub extern "C" fn mb_copy(n: i32, iters: i32) -> u64 {
    let t = made(n);
    let mut w = vec![0u8; 65536];
    let mut total = 0u64;
    resume();
    for _ in 0..iters {
        let mut x = 0u64;
        let mut lo = 0;
        while lo < t.n {
            let hi = (lo + 65536).min(t.n);
            t.copy(lo, hi, &mut w);
            x ^= w[0] as u64;
            lo = hi;
        }
        total ^= x;
    }
    pause();
    total
}
